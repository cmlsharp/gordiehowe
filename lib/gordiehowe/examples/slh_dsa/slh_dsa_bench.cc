// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include <fstream>
#include <iterator>

#include "bench/bench_hook.h"
#include "bench/cli.h"
#include "gordiehowe/examples/slh_dsa/chain_testing.h"
#include "gordiehowe/examples/slh_dsa/layer_testing.h"

namespace proofs::gordiehowe::examples::slh_dsa {
namespace {

namespace hook = examples::bench_hook;
using bench::Flags;

void checkpoint_flag(Flags &f) {
  f.flag("shake-checkpoint", "round", "SHAKE round checkpoints: round, parity, or pair");
}

ShakePairs checkpoint_mode(const Flags &f, Parameters p) {
  const auto value = f.str("shake-checkpoint");
  if (value == "round") return {};
  if (p.sha2) throw bench::UsageError("paired Keccak rounds require a SHAKE parameter set");
  if (value == "parity") return lib::keccak::PairMode::kParity;
  if (value == "pair") return lib::keccak::PairMode::kFull;
  throw bench::UsageError("--shake-checkpoint must be round, parity, or pair");
}

void flags(Flags &f) {
  hook::add_bench_flags(f);
  checkpoint_flag(f);
  f.flag("variant", "SLH-DSA-SHAKE-128s", "FIPS 205 parameter set")
      .toggle("scalar-wots", "keep one set of SHA2 predicates per WOTS chain step")
      .toggle("bounded-wots", "use the restricted private WOTS slot capacities")
      .toggle("private-layer-node", "benchmark an XMSS layer with a private input root")
      .toggle("uncached-seed",
              "benchmark hashing the entire public seed prefix per WOTS chain step")
      .flag("component", "full",
            "full signature, one XMSS layer (layer) or one WOTS+ chain (chain)");
}

template <class P, class Fn>
void run(const Flags &flags, Fn fn) {
  auto start = hook::Clock::now();
  const std::string part = flags.str("component");
  const Parameters suite = parameters(flags.str("variant"));
  const auto layout = flags.on("scalar-wots") ? WotsLayout::kScalar : WotsLayout::kGrouped;
  const auto pairs = checkpoint_mode(flags, suite);
  const auto schedule = flags.on("bounded-wots") ? WotsSchedule::Bounded : WotsSchedule::Full;
  if (flags.on("uncached-seed") && (!suite.sha2 || part != "chain"))
    throw bench::UsageError("--uncached-seed requires SHA2 and --component chain");
  if (flags.on("scalar-wots") && (!suite.sha2 || part == "chain"))
    throw bench::UsageError("--scalar-wots requires SHA2 and --component full or layer");
  if (flags.on("private-layer-node") && part != "layer")
    throw bench::UsageError("--private-layer-node requires --component layer");
  if (part == "chain") {
    if (schedule == WotsSchedule::Bounded)
      throw bench::UsageError("--bounded-wots requires --component layer or full");
    const std::string name = "slh-dsa-wots-chain" + checkpoint_suffix(pairs);
    hook::Setup setup{name.c_str(), P::kId};
    test::ChainExample<P> t(suite, !flags.on("uncached-seed"), pairs);
    setup.build = hook::ms_since(start);
    start = hook::Clock::now();
    auto c = compile(t.system);
    setup.compile = hook::ms_since(start);
    fn(*c, t.statement(), [&] { return t.witness(); }, setup);
  } else if (part == "layer") {
    const auto ex = test::benchmark_instance(suite, test::Bytes(32, 0x29), schedule, part == "layer");
    const std::string name = suite.name() + ".xmss" +
                             (flags.on("private-layer-node") ? ".private-node" : "") +
                             (schedule == WotsSchedule::Bounded ? ".bounded" : "") +
                             checkpoint_suffix(pairs);
    hook::Setup setup{name.c_str(), P::kId};
    start = hook::Clock::now();
    test::LayerExample<P> t(suite, ex, schedule, flags.on("private-layer-node"), pairs, layout);
    setup.build = hook::ms_since(start);
    std::fprintf(stderr, "%s keccak=%zu sha256=%zu sha512=%zu\n", name.c_str(), t.keccak,
                 t.sha256, t.sha512);
    start = hook::Clock::now();
    const auto c = compile(t.system);
    setup.compile = hook::ms_since(start);
    fn(*c, t.statement, [&] { return t.witness; }, setup);
  } else if (part == "full") {
    const auto ex = test::benchmark_instance(suite, test::Bytes(32, 0x29), schedule, part == "layer");
    start = hook::Clock::now();
    const std::string name = suite.name() + (schedule == WotsSchedule::Bounded ? ".bounded" : "") +
                             checkpoint_suffix(pairs);
    hook::Setup setup{name.c_str(), P::kId};
    Possession<P> t(ex.msg.size(), ex.ctx.size(), false, suite, schedule, pairs, layout);
    setup.build = hook::ms_since(start);
    std::fprintf(stderr, "%s compressions=%zu build_ms=%.1f\n", suite.name().c_str(),
                 t.permutations, setup.build);
    start = hook::Clock::now();
    auto c = compile(t.system);
    setup.compile = hook::ms_since(start);
    fn(*c, t.statement(ex.pk, ex.ctx), [&] { return t.witness(ex.sig, ex.msg); }, setup);
  } else {
    throw bench::UsageError("--component must be full, layer, or chain");
  }
}
void input_flags(Flags &f) {
  checkpoint_flag(f);
  f.flag("profile", "v2q", "GordieHowe parameter set")
      .toggle("bounded-wots", "use the restricted private WOTS slot capacities")
      .flag("variant", "SLH-DSA-SHAKE-128s", "FIPS 205 parameter set")
      .flag("key", "", "raw FIPS public key")
      .flag("context", "", "context file (default empty)")
      .flag("message", "", "message file");
}

std::string path(const Flags &f, const std::string &name) {
  if (!f.given(name) || f.str(name).empty())
    throw bench::UsageError("missing path for --" + name);
  return f.str(name);
}

test::Bytes read_file(const std::string &filename) {
  std::ifstream in(filename, std::ios::binary);
  if (!in) throw std::runtime_error("cannot open " + filename);
  test::Bytes data((std::istreambuf_iterator<char>(in)), {});
  if (in.bad()) throw std::runtime_error("cannot read " + filename);
  return data;
}

int file_command(const Flags &f, bool proving) {
  const Parameters suite = parameters(f.str("variant"));
  const auto pairs = checkpoint_mode(f, suite);
  const auto key = read_file(path(f, "key"));
  if (key.size() != suite.key_bytes())
    throw bench::UsageError("incorrect public key length for --variant");
  const auto ctx = f.given("context") ? read_file(path(f, "context")) : test::Bytes{};
  if (!proving && f.given("message") == f.given("message-bytes"))
    throw bench::UsageError(
        "specify one of --message (disclosed) and --message-bytes (hidden)");
  const bool disclose = proving ? f.on("disclose-message") : f.given("message");
  const auto msg = proving || disclose ? read_file(path(f, "message")) : test::Bytes{};
  const size_t len = proving || disclose ? msg.size() : f.num("message-bytes");
  const auto blob = read_file(path(f, proving ? "signature" : "proof"));
  if (proving && blob.size() != suite.sig_bytes())
    throw bench::UsageError("incorrect signature length for --variant");
  const auto output = proving ? path(f, "out") : std::string{};
  const auto schedule = f.on("bounded-wots") ? WotsSchedule::Bounded : WotsSchedule::Full;
  if (proving && schedule == WotsSchedule::Bounded) {
    bool eligible;
    if (!test::verifies({key, blob, msg, ctx}, nullptr, suite, schedule, &eligible))
      throw std::invalid_argument(eligible ? "invalid SLH-DSA signature"
                                           : "bounded WOTS capacities exceeded; use the full schedule");
  }
  return param_sets::with_profile(f.str("profile"), [&](auto p) {
    Possession<decltype(p)> t(len, ctx.size(), disclose, suite, schedule, pairs);
    const auto c = compile(t.system);
    const test::Bytes empty;
    auto prep = c->prepare(t.statement(key, ctx, disclose ? msg : empty));
    if (!proving) return prep.verify(blob) ? 0 : 1;
    SecureRandomEngine rng;
    const auto proof = prep.prove(t.witness(blob, disclose ? empty : msg), rng);
    if (!prep.verify(proof))
      throw std::invalid_argument("signature rejected by possession circuit");
    std::ofstream out(output, std::ios::binary);
    out.write(reinterpret_cast<const char *>(proof.data()), proof.size());
    out.close();
    if (!out) throw std::runtime_error("cannot write " + output);
    return 0;
  });
}
int counts_command(const Flags &flags) {
  const size_t len = flags.num("message-bytes");
  const auto schedule = flags.on("bounded-wots") ? WotsSchedule::Bounded : WotsSchedule::Full;
  std::puts("variant\tsignature_bytes\tkeccak\tsha256\tsha512\tuncached_sha2_blocks");
  for (auto p : kSizes) {
    for (bool sha2 : {false, true}) {
      p.sha2 = sha2;
      const auto ex = test::benchmark_instance(p, test::Bytes(len, 0x29), schedule);
      const auto key = test::Host::bytes(ex.pk), sig = test::Host::bytes(ex.sig),
                 msg = test::Host::bytes(ex.msg);
      auto evaluate = [&](bool cached) {
        test::Host op;
        const auto root = Verification<test::Host>(op, p, cached, schedule)
                              .root(key, sig, len ? &msg : nullptr, nullptr)
                              .packed();
        if (!op.eligible || !std::equal(root.begin(), root.end(), ex.pk.begin() + p.n))
          throw std::logic_error("reference signature verification failed");
        return op;
      };
      const auto cached = evaluate(true);
      const auto uncached = sha2 ? evaluate(false) : cached;
      std::printf("%s\t%zu\t%zu\t%zu\t%zu\t%zu\n", p.name().c_str(), p.sig_bytes(),
                  cached.permutations, cached.sha256_blocks, cached.sha512_blocks,
                  uncached.sha256_blocks + uncached.sha512_blocks);
    }
  }
  return 0;
}
}  // namespace
}  // namespace proofs::gordiehowe::examples::slh_dsa

int main(int argc, char **argv) {
  namespace slh = proofs::gordiehowe::examples::slh_dsa;
  return proofs::bench::run_commands(
      argc, argv, "FIPS 205 signature possession.",
      {{"counts", "evaluate all twelve suites and count constrained hash blocks",
        [](slh::Flags &f) {
          f.flag("message-bytes", "32", "message length, empty context")
              .toggle("bounded-wots", "count the restricted private WOTS slot capacities");
        },
        slh::counts_command},
       {"bench", "prove and verify a fresh OpenSSL signature", slh::flags,
        [](const slh::Flags &f) {
          return slh::hook::bench_command(
              f, [&f](auto p, auto fn) { slh::run<decltype(p)>(f, fn); });
        }},
       {"prove", "write a proof from raw FIPS 205 inputs",
        [](slh::Flags &f) {
          slh::input_flags(f);
          f.flag("signature", "", "private SLH-DSA signature")
              .flag("out", "", "output proof file")
              .toggle("disclose-message", "bind the message as public input");
        },
        [](const slh::Flags &f) { return slh::file_command(f, true); }},
       {"verify", "check a possession proof (exit 0 on success)",
        [](slh::Flags &f) {
          slh::input_flags(f);
          f.flag("message-bytes", "", "length of the private message")
              .flag("proof", "", "proof file");
        },
        [](const slh::Flags &f) { return slh::file_command(f, false); }}});
}
