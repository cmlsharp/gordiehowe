// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The Falcon emulated proof of possession's bench executable
// (falcon_emulated.h): falcon_emulated_bench COMMAND [FLAG...], every
// command at the set --falcon-set (512, the default, or 1024).
//   serve             a report_bench worker (bench_hook.h, bench/harness.h)
//   bench             the same records and --reps proofs without
//                     report_bench
//   export            the plan export and realized program (plan_export.h)
//   witness-profile   where the witness time goes, by node
//   compile, prove, verify   the split-process stages (bench_hook.h's
//                     split_commands)

#include <algorithm>
#include <cstdio>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "bench/bench_hook.h"
#include "bench/cli.h"
#include "bench/timing.h"
#include "gordiehowe/examples/shared/ablation_testing.h"
#include "gordiehowe/examples/falcon/falcon_emulated_fixture.h"

namespace proofs::gordiehowe::examples::falcon::emulated {
namespace {

namespace hook = examples::bench_hook;

void add_set_flag(bench::Flags &f) {
  f.flag("falcon-set", "512", "the Falcon parameter set: 512 or 1024");
}

// The system of set S as the bench builds it under the ablation
// --ablation names, compiled, and handed to FN with its statement, witness
// and setup record.
template <class P, class S, class Fn>
void with_system(const bench::Flags &f, Fn fn) {
  const std::string which = ablation::from_flag(f.str("ablation"));
  const Instance in = bench_instance<S>();
  const auto start = hook::Clock::now();
  Env<P> env;
  const std::string config =
      ablation::config(std::string(S::kTag) + "-emulated", which);
  hook::Setup su{config.c_str(), P::kId};
  su.load_start = start;
  auto t0 = hook::Clock::now();
  const auto tp = ablation::build(
      [&](const BuildOptions &o) {
        return std::make_unique<FalconEmulatedSystem<P, S>>(
            env, in.msg.size(), o);
      },
      [](const auto &s) -> const auto & { return *s.compile(); }, t0, which);
  auto &t = *tp;
  su.build = hook::ms_since(t0) - hook::relation_compile_ms(t);
  su.compile = hook::relation_compile_ms(t);
  const auto c = t.compile();
  fn(*c, t.statement(in.hhat),
     [&] { return t.witness(in.nonce, in.msg, in.s2); }, su);
}
auto systems(const bench::Flags &f) {
  return [&f](auto p, auto fn) {
    instance::with_set(f.str("falcon-set"), [&](auto s) {
      with_system<decltype(p), decltype(s)>(f, fn);
    });
  };
}
// The verifier's system at the set S (its domains only, as the relation
// declares them), handed to FN with its compile profile and setup record.
template <class P, class S, class Fn>
void with_verifier(const bench::Flags &f, Fn fn) {
  const std::string which = ablation::from_flag(f.str("ablation"));
  Env<P> env;
  const std::string config =
      ablation::config(std::string(S::kTag) + "-emulated", which);
  hook::Setup su{config.c_str(), P::kId};
  typename Env<P>::Sys s(falcon_emulated_name<S>());
  falcon_emulated_domains<P>(s, env);
  fn(s, ablation::verifier_options(which).profile(compile_profile<P>()), su);
}
auto verifiers(const bench::Flags &f) {
  return [&f](auto p, auto fn) {
    instance::with_set(f.str("falcon-set"), [&](auto s) {
      with_verifier<decltype(p), decltype(s)>(f, fn);
    });
  };
}

int export_plans(const bench::Flags &f) {
  const std::string profile = bench::apply_common_flags(f);
  const std::string dir = hook::export_dir(f);
  param_sets::with_profile(profile, [&](auto p) {
    instance::with_set(f.str("falcon-set"), [&](auto s) {
      using P = decltype(p);
      using S = decltype(s);
      const std::string path = export_plan<P, S>(
          dir, f.str("commit"), f.str("run-id"), bench_instance<S>().msg.size());
      std::printf("GH_EXPORT_PLAN profile=%s path=%s\n", P::kId,
                  path.c_str());
    });
  });
  return 0;
}

// Where the witness time goes: the prover calls the tamper hook right
// after each generator, bit view and pad copy, so the time between two
// calls is the later node's generator, its type check and any derived
// views evaluated in between. --reps proofs; the median per node, largest
// first.
template <class P, class S>
void witness_profile_at(size_t reps) {
  using T = FalconEmulatedSystem<P, S>;
  Env<P> env;
  const Instance in = bench_instance<S>();
  T t(env, in.msg.size());
  const auto c = t.compile();
  const auto prep = c->prepare(t.statement(in.hhat));
  SecureRandomEngine rng;
  std::map<size_t, std::vector<double>> per;
  std::vector<double> total;
  for (size_t r = 0; r < reps; ++r) {
    const auto w = t.witness(in.nonce, in.msg, in.s2);
    std::vector<std::pair<size_t, hook::Clock::time_point>> at;
    at.reserve(128);
    typename T::Sys::ProveOptions opt;
    ProveTimes pt;
    opt.times = &pt;
    opt.tamper = [&](size_t id, typename T::Sys::Value &) {
      at.push_back({id, hook::Clock::now()});
    };
    prep.prove(w, rng, opt);
    for (size_t i = 1; i < at.size(); ++i)
      per[at[i].first].push_back(
          std::chrono::duration<double, std::milli>(at[i].second -
                                                    at[i - 1].second)
              .count());
    total.push_back(pt.witness);
  }
  std::vector<std::pair<double, size_t>> rows;
  double listed = 0;
  for (auto &[id, v] : per) {
    rows.push_back({bench::median(v), id});
    // mac.value's interval spans the commitment and the first challenge
    // round.
    if (t.cs.graph().nodes[id].name != "mac.value")
      listed += bench::median(v);
  }
  std::sort(rows.rbegin(), rows.rend());
  std::printf("GH_WITNESS profile=%s median witness %.3f ms; not between "
              "two hooks (the first generator, h2p.shake.r0.value.words, and "
              "mac.value) %.3f ms\n",
              P::kId, bench::median(total), bench::median(total) - listed);
  for (const auto &[ms, id] : rows)
    std::printf("GH_WITNESS %-34s %8.3f ms\n",
                t.cs.graph().nodes[id].name.c_str(), ms);
}
int witness_profile(const bench::Flags &f) {
  const std::string profile = bench::apply_common_flags(f);
  const size_t reps = f.num("reps");
  param_sets::with_profile(profile, [&](auto p) {
    instance::with_set(f.str("falcon-set"), [&](auto s) {
      witness_profile_at<decltype(p), decltype(s)>(reps);
    });
  });
  return 0;
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::falcon::emulated

int main(int argc, char **argv) {
  namespace app = proofs::gordiehowe::examples::falcon::emulated;
  namespace hook = proofs::gordiehowe::examples::bench_hook;
  namespace ablation = proofs::gordiehowe::examples::ablation;
  using proofs::bench::Flags;
  std::vector<proofs::bench::Command> commands{
      {"serve", "a report_bench worker",
        [](Flags &f) {
          hook::add_serve_flags(f);
          ablation::add_flag(f);
          app::add_set_flag(f);
        },
        [](const Flags &f) { return hook::serve_command(f, app::systems(f)); }},
       {"bench", "the worker's records and --reps proofs, alone",
        [](Flags &f) {
          hook::add_bench_flags(f);
          ablation::add_flag(f);
          app::add_set_flag(f);
        },
        [](const Flags &f) { return hook::bench_command(f, app::systems(f)); }},
       {"export", "the plan export and realized program",
        [](Flags &f) {
          hook::add_export_flags(f);
          app::add_set_flag(f);
        },
        app::export_plans},
       {"witness-profile", "the witness time by node, median over --reps",
        [](Flags &f) {
          proofs::bench::add_common_flags(f);
          app::add_set_flag(f);
          f.flag("reps", "20", "the proofs to time");
        },
        app::witness_profile}};
  // compile, prove and verify, each in its own process (bench_hook.h's
  // split stages; benchmarks/peak_mem.py).
  for (auto &c : hook::split_commands(
           [](Flags &f) {
             ablation::add_flag(f);
             app::add_set_flag(f);
           },
           [](const Flags &f) { return app::systems(f); },
           [](const Flags &f) { return app::verifiers(f); }))
    commands.push_back(std::move(c));
  return proofs::bench::run_commands(
      argc, argv, "The Falcon emulated proof of possession's benches.",
      commands);
}
