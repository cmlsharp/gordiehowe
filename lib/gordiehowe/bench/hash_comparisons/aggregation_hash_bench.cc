// SPDX-License-Identifier: Apache-2.0
// Calibration for the payment aggregation study. The input is a single
// SHA-256 preimage with exactly the requested number of padded blocks.

#include <limits>
#include <string>

#include "bench/bench_hook.h"
#include "gordiehowe/bench/hash_comparisons/sha256_compare_test.h"
#include "gordiehowe/examples/shared/setup.h"

namespace proofs::gordiehowe::examples {
namespace {

int measure(const bench::Flags &flags) {
  const auto profile = bench::apply_common_flags(flags);
  const size_t blocks = flags.num("blocks");
  const size_t reps = flags.num("reps");
  if (blocks == 0 || blocks > std::numeric_limits<size_t>::max() / 512 ||
      reps == 0)
    throw bench::UsageError("supply a positive block count and repetition count");
  const std::string label = "aggregation-sha256-" + std::to_string(blocks);
  return param_sets::with_profile(profile, [&](auto p) {
    using P = decltype(p);
    sha256_compare::Env<P> env;
    sha256_compare::ShaSystem<P> app(env, blocks,
                                     sha256_compare::Column::kBatched, {});
    const auto circuit = compile(app.cs, mac_profile<P>("aggregation-sha256"));
    const bench_hook::Setup setup{label.c_str(), P::kId};
    const bool ok = bench_hook::run(
        *circuit, app.statement(), [&] { return app.witness(); }, setup,
        bench_hook::hook_options(flags), reps);
    return ok ? 0 : 1;
  });
}

}  // namespace
}  // namespace proofs::gordiehowe::examples

int main(int argc, char **argv) {
  namespace app = proofs::gordiehowe::examples;
  return proofs::bench::run_commands(
      argc, argv, "Aggregation cost calibration.",
      {{"bench", "prove and verify a SHA-256 workload",
        [](proofs::bench::Flags &f) {
          app::bench_hook::add_bench_flags(f);
          f.flag("blocks", "150", "padded SHA-256 blocks");
        },
        app::measure}});
}
