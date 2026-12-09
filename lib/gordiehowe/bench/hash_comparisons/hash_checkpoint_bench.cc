// SPDX-License-Identifier: Apache-2.0

#include "bench/bench_hook.h"
#include "gordiehowe/bench/hash_comparisons/keccak_compare_test.h"
#include "gordiehowe/examples/shared/setup.h"

namespace proofs::gordiehowe::examples::keccak_compare {
namespace {

int measure(const bench::Flags &flags) {
  const auto profile = bench::apply_common_flags(flags);
  const auto count = flags.num("perms"), reps = flags.num("reps");
  if (!count || !reps)
    throw bench::UsageError("perms and reps must be positive");
  const auto mode = flags.str("checkpoint");
  Checkpoint checkpoint;
  if (mode == "round")
    checkpoint = Checkpoint::kRound;
  else if (mode == "pair")
    checkpoint = Checkpoint::kPair;
  else if (mode == "parity")
    checkpoint = Checkpoint::kPairParity;
  else
    throw bench::UsageError("checkpoint must be round, pair or parity");

  return param_sets::with_profile(profile, [&](auto p) {
    using P = decltype(p);
    Env<P> env;
    KeccakSystem<P> app(env, Preset::kPerms, Mode::kBatched, false, 0, count,
                        checkpoint);
    auto compiled = compile(app.cs, mac_profile<P>("keccak-checkpoints"));
    if (flags.on("plan")) std::puts(compiled->report().c_str());
    const auto ok = bench_hook::run(
        *compiled, app.statement(), [&] { return app.witness(); },
        {"keccak-checkpoints", P::kId}, bench_hook::hook_options(flags), reps);
    return ok ? 0 : 1;
  });
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::keccak_compare

int main(int argc, char **argv) {
  namespace app = proofs::gordiehowe::examples;
  return proofs::bench::run_commands(
      argc, argv, "Keccak checkpoint comparison.",
      {{"bench", "prove and verify independent Keccak-f permutations",
        [](proofs::bench::Flags &f) {
          app::bench_hook::add_bench_flags(f);
          f.flag("perms", "1", "number of permutations")
              .flag("checkpoint", "round", "round, pair or parity")
              .toggle("plan", "print the compiled prover plan");
        },
        app::keccak_compare::measure}});
}
