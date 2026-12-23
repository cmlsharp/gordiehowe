// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_THREADS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_THREADS_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <memory>
#include <optional>
#include <vector>

#include "gordiehowe/threads.h"
#include "util/parallel.h"

namespace proofs::gordiehowe::folding {

// The aggregate's threading knob (gordiehowe/threads.h): under GH_THREADS=multi
// the aggregate prover and verifier run their kernels' chunks
// (util/parallel.h) and their per-wallet tasks on a fork-join pool of
// min(available cores, 32) threads, the calling thread among them. A caller
// that already installed a runner keeps it. Chunk boundaries depend only on
// the work's size, and every reduction is an exact field sum, so a proof is
// the same bytes in both modes.
class AggregateThreads {
 public:
  explicit AggregateThreads(bool multithreaded = default_multithreaded()) {
    if (parallel::current != nullptr || !multithreaded) return;
    const size_t n = std::min(internal::available_cores(), 2 * parallel::kChunks);
    if (n < 2) return;
    pool_ = std::make_unique<internal::TaskPool>(n - 1);
    runner_.pool = pool_.get();
    scope_.emplace(&runner_);
  }
  AggregateThreads(const AggregateThreads&) = delete;
  AggregateThreads& operator=(const AggregateThreads&) = delete;

 private:
  // The aggregate's chunks go to any idle thread of the pool. The pool
  // keeps a kernel's chunks on the opening thread's L3 (threads.h), which
  // suits the system prover's kernels; the aggregate's sweep gigabytes of
  // terms and codeword, where every core's bandwidth counts.
  struct AnyThread : parallel::Runner {
    internal::TaskPool* pool = nullptr;
    void run(size_t n, const std::function<void(size_t)>& fn) override {
      pool->run(n, fn, 0, false);
    }
  };
  std::unique_ptr<internal::TaskPool> pool_;
  AnyThread runner_;
  std::optional<parallel::Scope> scope_;
};

// Chunks per aggregate kernel under a runner.
inline constexpr size_t kAggregateChunks = 64;

// The grain of a kernel over N items: kAggregateChunks chunks under a
// runner, one chunk without (util/parallel.h grain_for), and never below
// MIN items.
inline size_t aggregate_grain(size_t n, size_t min = 4096) {
  return std::max(parallel::grain_for(n, kAggregateChunks), min);
}

// The sums over [0, N) of K field values: FN(BEGIN, END, OUT) adds a
// chunk's contributions to OUT, and the chunks' partials are added in chunk
// order. Field addition is exact, so the result does not depend on the
// chunking.
template <size_t K, class F, class Fn>
std::array<typename F::Elt, K> aggregate_sums(const F& f, size_t n, size_t grain, Fn&& fn) {
  std::array<typename F::Elt, K> zero;
  zero.fill(f.zero());
  const size_t chunks = parallel::chunks(n, grain);
  std::vector<std::array<typename F::Elt, K>> partial(chunks, zero);
  parallel::for_chunks(n, grain, [&](size_t begin, size_t end) {
    fn(begin, end, partial[begin / grain]);
  });
  for (const auto& p : partial)
    for (size_t i = 0; i < K; ++i) f.add(zero[i], p[i]);
  return zero;
}

// TASK(I) for each I in [0, N) as separate tasks of the calling thread's
// runner: coarse, independent work items such as wallet replays.
inline void aggregate_tasks(size_t n, const std::function<void(size_t)>& task) {
  if (parallel::current == nullptr || n < 2) {
    for (size_t i = 0; i < n; ++i) task(i);
    return;
  }
  parallel::current->run(n, task);
}

}  // namespace proofs::gordiehowe::folding
#endif
