// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The SLH-DSA proof of possession's bench executable (slh_dsa.h):
// slh_dsa_bench COMMAND [FLAG...], every command at the parameter set
// --variant (SLH-DSA-SHA2-128s, the default, or SLH-DSA-SHAKE-128s) on the
// example of slh_dsa_testing.h (a 32-byte message, no context).
//   serve                    a report_bench worker (bench_hook.h,
//                            bench/harness.h)
//   bench                    the same records and --reps proofs without
//                            report_bench
//   compile, prove, verify   the split-process stages (bench_hook.h's
//                            split_commands)

#include <stdexcept>
#include <utility>
#include <vector>

#include "bench/bench_hook.h"
#include "bench/cli.h"
#include "gordiehowe/examples/slh_dsa/slh_dsa.h"
#include "gordiehowe/examples/slh_dsa/slh_dsa_testing.h"

namespace proofs::gordiehowe::examples::slh_dsa {
namespace {

namespace hook = examples::bench_hook;

void add_variant_flag(bench::Flags &f) {
  f.flag("variant", kSha2_128s.name,
         "the parameter set: SLH-DSA-SHA2-128s or SLH-DSA-SHAKE-128s");
}
const Parameters &variant(const bench::Flags &f) {
  try {
    return parameters(f.str("variant"));
  } catch (const std::invalid_argument &e) {
    throw bench::UsageError(e.what());
  }
}

// The compiled system of the flags' set at profile P, handed to FN with its
// statement, witness and setup record.
template <class P, class Fn>
void with_system(const bench::Flags &f, Fn fn) {
  const Parameters &params = variant(f);
  const support::Instance in = support::benchmark_example(params);
  const auto start = hook::Clock::now();
  const Env<P> env;
  hook::Setup su{params.tag, P::kId};
  su.load_start = start;
  auto t0 = hook::Clock::now();
  Possession<P> t(env, in.msg.size(), in.ctx.size(), params);
  su.build = hook::ms_since(t0);
  t0 = hook::Clock::now();
  const auto c = compile(t.system, compile_profile<P>(params));
  su.compile = hook::ms_since(t0);
  fn(*c, t.statement(in.pk, in.ctx), [&] { return t.witness(in.sig, in.msg); }, su);
}
auto systems(const bench::Flags &f) {
  return [&f](auto p, auto fn) { with_system<decltype(p)>(f, fn); };
}

// The verifier's system (its domain only, as the relation declares it),
// handed to FN with its compile profile and setup record.
template <class P, class Fn>
void with_verifier(const bench::Flags &f, Fn fn) {
  const Parameters &params = variant(f);
  const Env<P> env;
  hook::Setup su{params.tag, P::kId};
  typename Env<P>::Sys s(params.name);
  Possession<P>::declare_domain(s, env);
  fn(s, compile_profile<P>(params), su);
}
auto verifiers(const bench::Flags &f) {
  return [&f](auto p, auto fn) { with_verifier<decltype(p)>(f, fn); };
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::slh_dsa

int main(int argc, char **argv) {
  namespace app = proofs::gordiehowe::examples::slh_dsa;
  namespace hook = proofs::gordiehowe::examples::bench_hook;
  using proofs::bench::Flags;
  std::vector<proofs::bench::Command> commands{
      {"serve", "a report_bench worker",
       [](Flags &f) {
         hook::add_serve_flags(f);
         app::add_variant_flag(f);
       },
       [](const Flags &f) { return hook::serve_command(f, app::systems(f)); }},
      {"bench", "the worker's records and --reps proofs, alone",
       [](Flags &f) {
         hook::add_bench_flags(f);
         app::add_variant_flag(f);
       },
       [](const Flags &f) { return hook::bench_command(f, app::systems(f)); }}};
  for (auto &c : hook::split_commands(app::add_variant_flag, app::systems, app::verifiers))
    commands.push_back(std::move(c));
  return proofs::bench::run_commands(
      argc, argv, "The SLH-DSA proof of possession's benches.", commands);
}
