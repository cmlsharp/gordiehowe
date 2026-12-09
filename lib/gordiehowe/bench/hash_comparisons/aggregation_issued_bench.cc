// SPDX-License-Identifier: Apache-2.0
#include <chrono>
#include <cstdio>

#include "bench/cli.h"
#include "gordiehowe/bench/hash_comparisons/issued_rs_bench.h"
#include "gordiehowe/bench/hash_comparisons/signed_payment.h"
#include "gordiehowe/folding/aggregate_merkle_path.h"
#include "gordiehowe/folding/issued_merkle_block.h"
#include "gordiehowe/instances.h"

namespace proofs::gordiehowe::examples::signed_payment_bench {
namespace {

using P = param_sets::V2Params;
using F = P::HashField;
using System = ConstraintSystem<SHA256, F>;
using WalletSystem = emu::Env<P>::Sys;
using Clock = std::chrono::steady_clock;
using Digest = BasicDigest<SHA256>;
using Bytes = folding::WalletBytes;

double ms(Clock::time_point start) {
  return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

Digest wallet_pin(std::span<const uint8_t> program,
                  std::span<const PaymentStatement<Value>> statements) {
  constexpr char network[] = "GH/signed-payment/issued-block/research-network/v1";
  SHA256 hash;
  hash.Update(reinterpret_cast<const uint8_t *>(network), sizeof(network) - 1);
  hash.Update(program.data(), program.size());
  uint8_t count[8];
  u64_to_le(count, statements.size());
  hash.Update(count, sizeof(count));
  for (const auto &st : statements) {
    hash.Update(st.pk.data(), st.pk.size());
    hash.Update(st.id.data(), st.id.size());
  }
  Digest out;
  hash.DigestData(out.data);
  return out;
}

int measure_issued(const bench::Flags &flags) {
  if (bench::apply_common_flags(flags) != P::kId)
    throw bench::UsageError("the signed-wallet aggregate uses --profile v2");
  const size_t b = flags.num("lanes"), d = flags.num("depth");
  const size_t terminal = flags.num("terminal-cells");
  if (terminal < 16 || (flags.given("terminal-cells") && !flags.on("quadratic")))
    throw bench::UsageError("--terminal-cells is a quadratic proof parameter, at least 16");
  if (!b || b > UINT32_MAX || d < 2 || d >= 64 ||
      b > SIZE_MAX / (1024 * d) || !flags.num("reps"))
    throw bench::UsageError("positive lanes and repetitions, path depth in [2,63]");
  emu::Env<P> wallet_env;
  const auto rel = compile_payment<P>(wallet_env, make_payment(0));
  const auto &wallet = rel.typed<WalletSystem>();
  SecureRandomEngine rng;
  size_t input_bytes = 0;
  std::vector<Bytes> issued;
  std::vector<PaymentStatement<Value>> statements;
  for (uint64_t lane = 0; lane < b; ++lane) {
    const auto fixture = make_payment(static_cast<uint32_t>(lane));
    statements.push_back(fixture.statement);
    auto prepared = wallet.compiled().prepare(wallet.statement(fixture.statement));
    issued.push_back(prepared.prove(wallet.witness(fixture.witness), rng));
    input_bytes += issued.back().size();
  }
  const auto pin = wallet_pin(wallet.compiled().digest(), statements);
  auto prepare = [&](size_t i) {
    return wallet.compiled().prepare(wallet.statement(statements[i]));
  };
  const auto start = Clock::now();
  for (size_t i = 0; i < b; ++i)
    if (!prepare(i).verify(issued[i])) return 1;
  const double literal_ms = ms(start);
  auto run = [&](const auto& aggregate, double compile_ms) {
    for (size_t rep = 1; rep <= flags.num("reps"); ++rep) {
      size_t outer_bytes = 0, used = 0;
      const auto proving = Clock::now();
      auto packet = aggregate.prove(pin, issued, prepare, rng, &outer_bytes, &used);
      if (!packet) return 1;
      const double produce_ms = ms(proving);
      const auto verifying = Clock::now();
      const bool ok = aggregate.verify(pin, statements.size(), *packet, prepare);
      const double verify_ms = ms(verifying);
      std::printf("ISSUED_BLOCK outer=%s lanes=%zu depth=%zu rep=%zu wallets_bytes=%zu "
                  "packet_bytes=%zu outer_bytes=%zu paths=%zu literal_verify_ms=%.3f "
                  "compile_ms=%.3f produce_ms=%.3f verify_ms=%.3f accepted=%u\n",
                  flags.on("quadratic") ? "quadratic" : "native", b, d, rep,
                  input_bytes, packet->size(), outer_bytes, used,
                  literal_ms, compile_ms, produce_ms, verify_ms, unsigned(ok));
      std::fflush(stdout);
      if (!ok) return 1;
      if (rep != 1 || !flags.on("check-binding")) continue;
      auto rejected = [&] { return !aggregate.verify(pin, b, *packet, prepare); };
      auto foreign = pin;
      foreign.data[0] ^= 1;
      if (aggregate.verify(foreign, b, *packet, prepare) ||
          aggregate.verify(pin, b + 1, *packet, prepare)) return 1;
      if (b > 1) {
        std::swap(statements.front(), statements.back());
        if (!rejected()) return 1;
        std::swap(statements.front(), statements.back());
      }
      // The residual must fail ordinary wallet verification. Its parsed count
      // and replacement root are independently checked by the block verifier.
      const size_t first_length = u32_of_le(packet->data() + 16);
      const Bytes residual(packet->begin() + 20, packet->begin() + 20 + first_length);
      const auto first = prepare(0);
      if (first.verify(residual)) return 1;
      const auto claim = first.replay_for_merkle_aggregation(
          residual, 1, MerklePathEncoding::kOmitted);
      if (!claim || claim->path_offset < 4) return 1;
      const auto cut = folding::plan_merkle_cut(*claim, d);
      if (!cut) return 1;
      std::vector<size_t> corrupt{16, 20 + first_length - 1, 20 + first_length,
                                  20 + claim->path_offset - 4, packet->size() - 1};
      if (cut->top)
        corrupt.push_back(20 + first_length + (claim->sibling_count - d) * Digest::kLength);
      for (size_t at : corrupt) {
        (*packet)[at] ^= 1;
        if (!rejected()) return 1;
        (*packet)[at] ^= 1;
      }
      packet->push_back(0);
      if (!rejected()) return 1;
      packet->resize(packet->size() - 2);
      if (!rejected()) return 1;
      issued.front().back() ^= 1;
      if (aggregate.prove(pin, issued, prepare, rng)) return 1;
      issued.front().back() ^= 1;
      std::puts("ISSUED_BINDING passed");
    }
    return 0;
  };
  if (flags.on("quadratic")) {
    if (b > UINT32_MAX / 256 / d)
      throw bench::UsageError("the quadratic sibling tape must fit the u32 count format");
    const folding::IssuedMerklePacket aggregate(folding::QuadraticMerklePathProof{b, d, terminal}, 1);
    return run(aggregate, 0);  // Public-circuit generation is charged to each prover and verifier.
  }
  const auto compiling = Clock::now();
  HashEnv<P> env;
  System system("issued-block-merkle-paths");
  auto &domain = system.domain(domain_profile<P>(env.hf, env.rsh), "H");
  folding::MerklePathCircuit<F> relation(domain, b, d);
  auto outer = compile(system, mac_profile<P>("issued-block-merkle-paths"));
  folding::IssuedMerkleBlock<F, System::Compiled> aggregate(relation, *outer, 1);
  return run(aggregate, ms(compiling));
}
}  // namespace
}  // namespace proofs::gordiehowe::examples::signed_payment_bench

int main(int argc, char **argv) {
  using namespace proofs;
  return bench::run_commands(argc, argv, "Aggregate signed V2 wallet proof paths.", {
    {"bench", "prove and verify a block of previously issued wallets",
     [](bench::Flags &f) {
       bench::add_common_flags(f);
       f.flag("lanes", "4", "number of wallets").flag("depth", "4", "selected path length")
           .flag("terminal-cells", "16", "maximum field cells disclosed at either terminal")
           .flag("reps", "1", "aggregate repetitions").toggle("check-binding", "run rejection cases")
           .toggle("quadratic", "prove the selected SHA-256 paths with the two-field aggregate");
     }, gordiehowe::examples::signed_payment_bench::measure_issued},
    {"rs", "measure shared interpolation on issued wallet verifier traces",
     [](bench::Flags& f) {
       bench::add_common_flags(f);
       f.flag("lanes", "4", "number of issued wallets")
           .flag("terminal-cells", "16", "maximum field cells disclosed at either terminal")
           .flag("proof-out", "", "save the first verified endpoint proof to this path")
           .flag("reps", "3", "measurement repetitions")
           .toggle("prove-endpoints", "prove the committed interpolation traces of the issued wallets");
     }, gordiehowe::examples::signed_payment_bench::issued_rs::run}});
}
