// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The ML-DSA native proof of possession's bench executable
// (mldsa_native.h): mldsa_native_bench COMMAND [FLAG...].
//   serve    a report_bench worker (bench_hook.h, bench/harness.h)
//   bench    the same records and --reps proofs without report_bench
//   export   the plan export and realized program (plan_export.h)
//   report   the compile report, with each domain's sizes on one line
//   compile, prove, verify
//            one proof's stages, each in its own process, through a runtime file (bench_hook.h's split stages)
// serve, bench and report take --packing, a packing ablation
// (mldsa_native.h's PackingAblation: config mldsa-native-nobitpack or
// -subfieldrows), and --param-set, the parameter set (mldsa_bench_flags.h:
// config mldsa-native at ML-DSA-44, mldsa65-native or mldsa87-native).
// export writes ML-DSA-44's plan.

#include <cstdio>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "bench/bench_hook.h"
#include "bench/cli.h"
#include "gordiehowe/examples/shared/ablation_testing.h"
#include "gordiehowe/examples/mldsa/mldsa_bench_flags.h"
#include "gordiehowe/examples/mldsa/mldsa_native_fixture.h"

namespace proofs::gordiehowe::examples::mldsa {
namespace {

namespace hook = examples::bench_hook;

// The system at the parameter set S as the bench builds it under the
// ablations --ablation and --packing name, compiled, and handed to FN with
// its statement, witness and setup record.
template <class P, class S, class Fn>
void with_system(const bench::Flags &f, Fn fn) {
  const std::string which = ablation::from_flag(f.str("ablation"));
  const PackingAblation pk = ablation::packing(f);
  const auto &ex = support::benchmark_example<S>();
  const Existing<S> old{ex};
  const auto sig = old.signature();
  const auto start = hook::Clock::now();
  Env<P> env;
  const std::string config = ablation::config(
      std::string(S::kConfigStem) + "-native" + packing_suffix(pk), which);
  hook::Setup su{config.c_str(), P::kId};
  su.load_start = start;
  auto t0 = hook::Clock::now();
  const auto tp = ablation::build(
      [&](const BuildOptions &o) {
        return std::make_unique<MLDSANativeSystem<P, S>>(
            env, ex.msg.size(), ex.ctx.size(), pk, o);
      },
      [](const auto &s) -> const auto & { return *s.compile(); }, t0, which);
  auto &t = *tp;
  su.build = hook::ms_since(t0) - hook::relation_compile_ms(t);
  su.compile = hook::relation_compile_ms(t);
  const auto c = t.compile();
  fn(*c, t.statement(ex.pkey, ex.ctx), [&] { return t.witness(ex.msg, sig); },
     su);
}
auto systems(const bench::Flags &f) {
  return [&f](auto p, auto fn) {
    with_param_set_flag(f, [&](auto s) {
      with_system<decltype(p), decltype(s)>(f, fn);
    });
  };
}
// The verifier's system at the parameter set S (its domains only, as the
// relation declares them), handed to FN with its compile profile and
// setup record.
template <class P, class S, class Fn>
void with_verifier(const bench::Flags &f, Fn fn) {
  const std::string which = ablation::from_flag(f.str("ablation"));
  const PackingAblation pk = ablation::packing(f);
  Env<P> env;
  const std::string config = ablation::config(
      std::string(S::kConfigStem) + "-native" + packing_suffix(pk), which);
  hook::Setup su{config.c_str(), P::kId};
  typename Env<P>::Sys s(mldsa_native_name<S>());
  mldsa_native_domains<P>(s, env, pk);
  fn(s, ablation::verifier_options(which).profile(compile_profile<P, S>(pk)),
     su);
}
auto verifiers(const bench::Flags &f) {
  return [&f](auto p, auto fn) {
    with_param_set_flag(f, [&](auto s) {
      with_verifier<decltype(p), decltype(s)>(f, fn);
    });
  };
}

int export_plans(const bench::Flags &f) {
  const std::string profile = bench::apply_common_flags(f);
  const std::string dir = hook::export_dir(f);
  param_sets::with_profile(profile, [&](auto p) {
    using P = decltype(p);
    const std::string path =
        support::export_plan<P>(dir, f.str("commit"), f.str("run-id"));
    std::printf("GH_EXPORT_PLAN profile=%s path=%s\n", P::kId, path.c_str());
  });
  return 0;
}

// The compile report and sizes, and one honest proof.
int report(const bench::Flags &f) {
  const std::string profile = bench::apply_common_flags(f);
  bool ok = false;
  param_sets::with_profile(profile, [&](auto p) {
    with_param_set_flag(f, [&](auto set) {
      using P = decltype(p);
      using S = decltype(set);
      Fixture<P, S> fx(support::benchmark_example<S>(), ablation::packing(f));
      const std::string r = fx.c->report();
      std::printf("%s", r.c_str());
      for (const char *d : {"A", "H"}) {
        const auto s = domain_size(r, d);
        std::printf("GH_MLDSA_SIZE profile=%s set=%s domain=%s layers=%zu "
                    "quad=%zu inputs=%zu public=%zu committed=%zu nw=%zu "
                    "nq=%zu affine=%zu\n",
                    P::kId, S::kName, d, s.layers, s.quad, s.inputs,
                    s.publics, s.committed, s.nw, s.nq, s.affine);
      }
      ok = fx.prove_verify();
    });
  });
  return ok ? 0 : 1;
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::mldsa

int main(int argc, char **argv) {
  namespace app = proofs::gordiehowe::examples::mldsa;
  namespace hook = proofs::gordiehowe::examples::bench_hook;
  namespace ablation = proofs::gordiehowe::examples::ablation;
  using proofs::bench::Flags;
  std::vector<proofs::bench::Command> commands{
      {"serve", "a report_bench worker",
        [](Flags &f) {
          hook::add_serve_flags(f);
          ablation::add_flag(f);
          ablation::add_packing_flag(f);
          app::add_param_set_flag(f);
        },
        [](const Flags &f) { return hook::serve_command(f, app::systems(f)); }},
       {"bench", "the worker's records and --reps proofs, alone",
        [](Flags &f) {
          hook::add_bench_flags(f);
          ablation::add_flag(f);
          ablation::add_packing_flag(f);
          app::add_param_set_flag(f);
        },
        [](const Flags &f) { return hook::bench_command(f, app::systems(f)); }},
       {"export", "the plan export and realized program",
        hook::add_export_flags, app::export_plans},
       {"report", "the compile report and each domain's sizes",
        [](Flags &f) {
          proofs::bench::add_common_flags(f);
          ablation::add_packing_flag(f);
          app::add_param_set_flag(f);
        },
        app::report}};
  // compile, prove and verify, each in its own process (bench_hook.h's
  // split stages; benchmarks/peak_mem.py).
  for (auto &c : hook::split_commands(
           [](Flags &f) {
             ablation::add_flag(f);
             ablation::add_packing_flag(f);
             app::add_param_set_flag(f);
           },
           [](const Flags &f) { return app::systems(f); },
           [](const Flags &f) { return app::verifiers(f); }))
    commands.push_back(std::move(c));
  return proofs::bench::run_commands(
      argc, argv, "The ML-DSA native proof of possession's benches.", commands);
}
