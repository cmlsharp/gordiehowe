// SPDX-License-Identifier: Apache-2.0
// Calibration for the payment aggregation study. The input is a single
// SHA-256 preimage with exactly the requested number of padded blocks.

#include <limits>
#include <string>

#include "bench/bench_hook.h"
#include "gordiehowe/bench/hash_comparisons/sha256_compare_test.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/folding/lane_batch.h"

namespace proofs::gordiehowe::examples {
namespace {

// A real native proof for independently hashed private messages and ordered
// public digests. Each message has its own SHA padding and initial state.
template <class P>
bool prove_lanes(const bench::Flags &flags, size_t blocks, size_t count, size_t reps) {
  sha256_compare::Env<P> env;
  using Sys = typename sha256_compare::Env<P>::Sys;
  using Elt = typename P::HashField::Elt;
  Sys system{"gh-folded-sha256"};
  auto &domain = system.domain(sha256_compare::h_profile<P>(env, {}), "H");
  auto message = sha256_compare::workload(blocks);
  auto lanes = folding::fold_instances(system, "preimages", count, [&](const Scope &scope) {
    return sha256_preimage::sha256_preimage(scope, domain, message.size(),
                                           lib::sha256::Sha256Mode::kBatched);
  });
  auto bits = [&](const std::vector<uint8_t> &bytes) {
    std::vector<Elt> out;
    out.reserve(8 * bytes.size());
    for (uint8_t byte : bytes)
      for (unsigned j = 0; j < 8; ++j)
        out.push_back((byte >> j) & 1 ? env.hf.one() : env.hf.zero());
    return out;
  };
  typename Sys::Assignment statement, witness;
  for (size_t i = 0; i < count; ++i) {
    u64_to_le(message.data(), i);
    witness.set(lanes[i].witness.message, bits(message));
    statement.set(lanes[i].statement.digest, bits(sha256_compare::openssl_sha256(message)));
  }
  auto circuit = compile(system, mac_profile<P>("gh-folded-sha256"));
  const std::string label = "folded-sha256-" + std::to_string(count) + "x" + std::to_string(blocks);
  return bench_hook::run(*circuit, statement, [&] { return witness; }, {label.c_str(), P::kId},
                         bench_hook::hook_options(flags), reps);
}

int measure(const bench::Flags &flags) {
  const auto profile = bench::apply_common_flags(flags);
  const size_t blocks = flags.num("blocks");
  const size_t reps = flags.num("reps");
  const size_t lanes = flags.num("lanes");
  if (blocks == 0 || lanes == 0 || reps == 0 ||
      blocks > std::numeric_limits<size_t>::max() / 512 / lanes)
    throw bench::UsageError("supply positive block, lane and repetition counts that fit the host");
  const std::string label = "aggregation-sha256-" + std::to_string(blocks);
  return param_sets::with_profile(profile, [&](auto p) {
    using P = decltype(p);
    if (lanes > 1) return prove_lanes<P>(flags, blocks, lanes, reps) ? 0 : 1;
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
          f.flag("blocks", "150", "padded SHA-256 blocks per message")
              .flag("lanes", "1", "independent message/digest pairs in one native proof");
        },
        app::measure}});
}
