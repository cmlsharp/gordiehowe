// SPDX-License-Identifier: Apache-2.0
#include <chrono>
#include <cstdio>

#include "bench/cli.h"
#include "gordiehowe/bench/hash_comparisons/issued_rs_bench.h"
#include "gordiehowe/bench/hash_comparisons/signed_payment.h"
#include "gordiehowe/folding/aggregate_merkle_path.h"
#include "gordiehowe/folding/issued_merkle_block.h"
#include "gordiehowe/folding/signed_wallet_controls.h"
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

int measure_layout(const bench::Flags& flags) {
  if (bench::apply_common_flags(flags) != P::kId)
    throw bench::UsageError("signed packet controls use --profile v2");
  const size_t lanes = flags.num("lanes"), terminal = flags.num("terminal-cells");
  const size_t depth = flags.num("path-depth");
  if (flags.given("proof-out") && !flags.on("prove"))
    throw bench::UsageError("--proof-out requires --prove");
  if (depth > 15) throw bench::UsageError("the signed H opening has height at most 15");
  if (!lanes || lanes > UINT32_MAX || terminal < 16)
    throw bench::UsageError("positive wallet count and at least 16 terminal cells required");
  emu::Env<P> env;
  const auto relation = compile_payment<P>(env, make_payment(0));
  const auto& wallet = relation.typed<WalletSystem>();
  SecureRandomEngine rng;
  std::vector<PaymentStatement<Value>> statements;
  std::vector<Bytes> public_inputs, headers, packets;
  std::vector<uint64_t> lengths;
  std::vector<folding::SignedWalletPath> paths;
  size_t total_bytes = 0, control_bytes = 0;
  for (size_t i = 0; i < lanes; ++i) {
    const auto fixture = make_payment(static_cast<uint32_t>(i));
    const auto local = wallet.compiled().prepare(wallet.statement(fixture.statement));
    std::vector<size_t> section_bytes;
    WalletSystem::ProveOptions options;
    options.domain_bytes = &section_bytes;
    auto packet = local.prove(wallet.witness(fixture.witness), rng, options);
    if (!local.verify(packet)) return 1;
    const auto layout = folding::SignedWalletLayout::from_packet(packet);
    if (!layout || section_bytes.size() != 2) return 1;
    const auto header = layout->header();
    const auto parsed = folding::SignedWalletLayout::from_header(header, packet.size());
    if (!parsed || !parsed->matches_controls(packet)) return 1;
    for (size_t d = 0; d < section_bytes.size(); ++d) {
      const auto [start, end] = parsed->sections()[d];
      if (end - start != section_bytes[d]) return 1;
    }
    if (depth) {
      const auto claim = local.replay_for_merkle_aggregation(packet, 1, MerklePathEncoding::kComplete);
      if (!claim) return 1;
      const auto cut = folding::plan_merkle_cut(*claim, depth);
      if (!cut || !cut->top) {
        std::fprintf(stderr, "wallet %zu has no isolated depth-%zu path\n", i, depth);
        return 1;
      }
      std::vector<Digest> literal;
      folding::split_merkle_path(*claim, *cut, depth, literal);
      const auto checked = folding::check_merkle_remainder<SHA256>(*claim, *cut, depth, literal);
      if (!checked || layout->sibling_offset(1, 0) != claim->path_offset) return 1;
      paths.push_back({i, 1, checked->start, checked->leaf, checked->top, cut->hidden_slots});
    }
    total_bytes += packet.size();
    control_bytes += header.size();
    if (flags.on("prove")) {
      statements.push_back(fixture.statement);
      auto& st = public_inputs.emplace_back(fixture.statement.pk.begin(), fixture.statement.pk.end());
      st.insert(st.end(), fixture.statement.id.begin(), fixture.statement.id.end());
      headers.push_back(header);
      lengths.push_back(packet.size());
      packets.push_back(std::move(packet));
    }
  }
  std::printf("ISSUED_LAYOUT lanes=%zu wallets_bytes=%zu control_bytes=%zu path_edges=%zu accepted=1\n",
              lanes, total_bytes, control_bytes, paths.size()*depth);
  std::fflush(stdout);
  if (!flags.on("prove")) return 0;
  const auto start = Clock::now();
  const auto pin = wallet_pin(wallet.compiled().digest(), statements);
  auto part = folding::SignedWalletControlBlock::make(pin, public_inputs, headers, lengths, terminal, paths);
  if (!part) return 1;
  auto witness = part->assignment(packets);
  if (!witness) return 1;
  const auto roots = folding::aggregate_assignment_roots(part->block, part->program, *witness);
  if (!roots) return 1;
  const double prepare_ms = ms(start);
  const auto proving = Clock::now();
  const auto proof = folding::prove_quadratic_aggregate(part->block, part->program, std::move(*witness));
  if (!proof) return 1;
  const double prove_ms = ms(proving);
  const auto verifying = Clock::now();
  if (!folding::verify_quadratic_aggregate(part->block, part->program, *proof, &*roots)) return 1;
  const double verify_ms = ms(verifying);
  auto incorrect = *roots;
  incorrect[0].data[0] ^= 1;
  if (folding::verify_quadratic_aggregate(part->block, part->program, *proof, &incorrect)) return 1;
  issued_rs::save_verified_proof(flags, *proof);
  std::printf("ISSUED_LAYOUT_PROOF lanes=%zu terminal_cells=%zu wallets_bytes=%zu length_bytes=%zu "
              "control_bytes=%zu framed_bytes=%llu path_edges=%zu binary_equations=%zu proof_bytes=%zu "
              "prepare_roots_ms=%.3f prove_ms=%.3f verify_ms=%.3f accepted=1\n",
              lanes, terminal, total_bytes, 8*lanes, control_bytes, static_cast<unsigned long long>(part->block.capacity),
              paths.size()*depth, part->program.binary.equations, proof->size(), prepare_ms, prove_ms, verify_ms);
  return 0;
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
     }, gordiehowe::examples::signed_payment_bench::issued_rs::run},
    {"layout", "check public run headers against signed wallets and prove their committed packet layout",
     [](bench::Flags& f) {
       bench::add_common_flags(f);
       f.flag("lanes", "1", "number of issued wallets")
           .flag("path-depth", "0", "SHA path edges per wallet on the committed packet tape")
           .flag("proof-out", "", "save the verified packet-layout proof to this path")
           .flag("terminal-cells", "4096", "maximum field cells disclosed at either terminal")
           .toggle("prove", "prove the framing and length controls on the complete two-field packet tape");
     }, gordiehowe::examples::signed_payment_bench::measure_layout}});
}
