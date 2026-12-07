// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include <fstream>
#include <iterator>

#include "bench/bench_hook.h"
#include "bench/cli.h"
#include "gordiehowe/examples/slh_dsa/chain_testing.h"

namespace proofs::gordiehowe::examples::slh_dsa {
namespace {

namespace hook = examples::bench_hook;
using bench::Flags;

void flags(Flags &f) {
  hook::add_bench_flags(f);
  f.flag("component", "full", "full SLH-DSA proof or one WOTS+ chain (chain)");
}

template <class P, class Fn>
void run(const Flags &flags, Fn fn) {
  auto start = hook::Clock::now();
  const std::string part = flags.str("component");
  if (part == "chain") {
    hook::Setup setup{"slh-dsa-wots-chain", P::kId};
    test::ChainExample<P> t;
    setup.build = hook::ms_since(start);
    start = hook::Clock::now();
    auto c = compile(t.system);
    setup.compile = hook::ms_since(start);
    fn(*c, t.statement(), [&] { return t.witness(); }, setup);
  } else if (part == "full") {
    const auto ex = test::signed_example(test::Bytes(32, 0x29), {});
    start = hook::Clock::now();
    hook::Setup setup{"slh-dsa-shake-128s", P::kId};
    Possession<P> t(ex.msg.size(), ex.ctx.size());
    setup.build = hook::ms_since(start);
    std::fprintf(stderr, "SLH-DSA-SHAKE-128s permutations=%zu build_ms=%.1f\n",
                 t.permutations, setup.build);
    start = hook::Clock::now();
    auto c = compile(t.system);
    setup.compile = hook::ms_since(start);
    fn(*c, t.statement(ex.pk, ex.ctx), [&] { return t.witness(ex.sig, ex.msg); }, setup);
  } else {
    throw bench::UsageError("--component must be full or chain");
  }
}
void input_flags(Flags &f) {
  f.flag("profile", "v2q", "GordieHowe parameter set")
      .flag("key", "", "raw 32-byte FIPS public key")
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
  const auto key = read_file(path(f, "key"));
  if (key.size() != kKeyBytes) throw bench::UsageError("expected a 32-byte public key");
  const auto ctx = f.given("context") ? read_file(path(f, "context")) : test::Bytes{};
  if (!proving && f.given("message") == f.given("message-bytes"))
    throw bench::UsageError(
        "specify one of --message (disclosed) and --message-bytes (hidden)");
  const bool disclose = proving ? f.on("disclose-message") : f.given("message");
  const auto msg = proving || disclose ? read_file(path(f, "message")) : test::Bytes{};
  const size_t len = proving || disclose ? msg.size() : f.num("message-bytes");
  const auto blob = read_file(path(f, proving ? "signature" : "proof"));
  if (proving && blob.size() != kSigBytes)
    throw bench::UsageError("expected a 7856-byte signature");
  const auto output = proving ? path(f, "out") : std::string{};
  return param_sets::with_profile(f.str("profile"), [&](auto p) {
    Possession<decltype(p)> t(len, ctx.size(), disclose);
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
}  // namespace
}  // namespace proofs::gordiehowe::examples::slh_dsa

int main(int argc, char **argv) {
  namespace slh = proofs::gordiehowe::examples::slh_dsa;
  return proofs::bench::run_commands(
      argc, argv, "SLH-DSA-SHAKE-128s signature possession.",
      {{"bench", "prove and verify a fresh OpenSSL signature", slh::flags,
        [](const slh::Flags &f) {
          return slh::hook::bench_command(
              f, [&f](auto p, auto fn) { slh::run<decltype(p)>(f, fn); });
        }},
       {"prove", "write a proof from raw FIPS 205 inputs",
        [](slh::Flags &f) {
          slh::input_flags(f);
          f.flag("signature", "", "private 7856-byte signature")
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
