// SPDX-License-Identifier: Apache-2.0
#include <chrono>
#include <cstdio>

#include "bench/cli.h"
#include "gordiehowe/bench/hash_comparisons/sha256_block_fold_fixture.h"

namespace proofs::gordiehowe::folding::sha256_step {
int measure(const bench::Flags &flags) {
  const size_t n = flags.num("blocks"), reps = flags.num("reps");
  if (!std::has_single_bit(n) || n > 64 || reps < 1)
    throw bench::UsageError(
        "blocks must be a power of two in [1,64], reps positive");
  using F = param_sets::ROMParams::HashField;
  using Clock = std::chrono::steady_clock;
  const F f;
  const auto m = fixture(n);
  const BlockFold<F, SHA256> fold(f);
  for (size_t i = 0; i < reps; ++i) {
    auto start = Clock::now();
    const auto proof = fold.prove(m.steps, m.bytes, m.digest);
    auto mid = Clock::now();
    const bool ok = fold.verify(m.steps, m.bytes, m.digest, proof);
    auto stop = Clock::now();
    if (!ok) return 1;
    using Ms = std::chrono::duration<double, std::milli>;
    std::printf(
        "blocks=%zu sites=%zu rounds=%zu sumcheck_bytes=%zu "
        "prover_ms=%.3f dense_verify_ms=%.3f\n",
        n, operands(m.steps[0]).size() * 32, proof.size(),
        proof.size() * 3 * F::kBytes, Ms(mid - start).count(),
        Ms(stop - mid).count());
  }
  return 0;
}
}  // namespace proofs::gordiehowe::folding::sha256_step

int main(int argc, char **argv) {
  return proofs::bench::run_commands(
      argc, argv, "SHA-256 block-index fold.",
      {{"bench", "benchmark the sumcheck and dense terminal opening",
        [](proofs::bench::Flags &f) {
          f.flag("blocks", "8", "number of SHA-256 blocks")
              .flag("reps", "3", "number of repetitions");
        },
        proofs::gordiehowe::folding::sha256_step::measure}});
}
