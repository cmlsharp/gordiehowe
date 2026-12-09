// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#include <chrono>
#include <cstdio>
#include "bench/cli.h"
#include "gordiehowe/bench/hash_comparisons/sha256_block_fold_fixture.h"
#include "gordiehowe/folding/sha256_packed_fold.h"

namespace proofs::gordiehowe::folding::sha256_step {
int measure_packed(const bench::Flags &flags) {
  using Clock = std::chrono::steady_clock;
  using Ms = std::chrono::duration<double, std::milli>;
  const size_t n = flags.num("blocks"), reps = flags.num("reps");
  if (!std::has_single_bit(n) || n > 256 || !reps)
    throw bench::UsageError("blocks must be a power of two up to 256 and reps must be positive");
  const PackedBlockFold::F f;
  const PackedBlockFold fold(f);
  const auto m = fixture(n);
  std::vector<Block> blocks;
  for (const auto &step : m.steps) blocks.push_back(step.block);
  for (size_t trial = 1; trial <= reps; ++trial) {
    const auto start = Clock::now();
    const auto steps = instances(blocks);
    const auto proof = fold.prove(steps, m.bytes, m.digest);
    const auto mid = Clock::now();
    if (!proof || !fold.verify(m.bytes, m.digest, *proof)) return 1;
    const auto end = Clock::now();
    std::printf("blocks=%zu trial=%zu trace_bytes=%zu proof_bytes=%zu prove_ms=%.3f verify_ms=%.3f\n",
                n, trial, n*kStepBytes, proof->size(), Ms(mid-start).count(), Ms(end-mid).count());
    std::fflush(stdout);
  }
  return 0;
}
}
int main(int argc, char **argv) {
  return proofs::bench::run_commands(argc, argv, "Verify a SHA-256 digest from packed step commitments.",
      {{"bench", "measure the complete coded SHA-256 block proof", [](proofs::bench::Flags &f) {
        f.flag("blocks","8","number of padded blocks").flag("reps","3","number of repetitions");
      }, proofs::gordiehowe::folding::sha256_step::measure_packed}});
}
