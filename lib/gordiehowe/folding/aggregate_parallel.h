// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// Threads for the outer aggregation prover and verifier. With
// GH_THREADS=multi a proof or a verification of the outer argument starts
// the fork-join pool the ordinary prover uses (gordiehowe/threads.h) and
// installs it as the calling thread's runner (util/parallel.h); its kernels
// then split their loops into chunks: the sixteen rows of an encoding, the
// leaves of a commitment, a GKR round's sum over the wiring terms, the folds
// and the query weights. Single-threaded, every kernel runs as one chunk in
// its original order.
//
// The chunks' partial results are field sums, which are exact, so a proof's
// bytes are the same in both modes and for any number of threads.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_PARALLEL_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_PARALLEL_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdlib>
#include <memory>
#include <vector>

#if defined(__APPLE__)
#include <sys/sysctl.h>
#endif

#include "gordiehowe/threads.h"
#include "util/parallel.h"

namespace proofs::gordiehowe::folding {

// The pool for the scope, when the threading knob is on and the calling
// thread has no runner yet; the caller's runner otherwise.
class AggregateThreads {
 public:
  AggregateThreads()
      : pool_(make()), scope_(pool_ ? pool_.get() : parallel::current) {}
  AggregateThreads(const AggregateThreads&) = delete;
  AggregateThreads& operator=(const AggregateThreads&) = delete;
  // The pool this scope started, for coarse tasks (internal::run_tasks);
  // null single-threaded or when the caller already had a runner.
  internal::TaskPool* pool() const { return pool_.get(); }

  // The threads of the pool, the calling thread among them: the cores of
  // the highest performance level where the system has several levels
  // (Apple silicon), every available core otherwise. The pool's idle
  // workers spin, and a kernel ends when its slowest chunk does, so a
  // thread on an efficiency core costs more than it adds: on an M2 Pro the
  // two-wallet aggregate proves in the same time on 8 and on 12 threads,
  // and a serial task handed to a worker (the pin) must not land on a core
  // a third as fast. GH_AGGREGATE_THREADS overrides the count.
  static size_t threads() {
    if (const char* e = std::getenv("GH_AGGREGATE_THREADS")) {
      const size_t n = std::strtoull(e, nullptr, 10);
      if (n > 0) return n;
    }
    size_t n = internal::available_cores();
#if defined(__APPLE__)
    int fast = 0;
    size_t size = sizeof(fast);
    if (sysctlbyname("hw.perflevel0.logicalcpu", &fast, &size, nullptr, 0) == 0 &&
        fast > 0)
      n = std::min(n, static_cast<size_t>(fast));
#endif
    return std::min(n, size_t{2} * parallel::kChunks);
  }

 private:
  static std::unique_ptr<internal::TaskPool> make() {
    if (!default_multithreaded() || parallel::current != nullptr) return nullptr;
    const size_t n = threads();
    if (n < 2) return nullptr;
    return std::make_unique<internal::TaskPool>(n - 1);
  }
  std::unique_ptr<internal::TaskPool> pool_;
  parallel::Scope scope_;
};

// The chunks the outer kernels aim for: four times the ordinary kernels'
// sixteen. A pool on a machine with slow and fast cores (four efficiency
// and eight performance cores on an M2 Pro) finishes a kernel when its
// slowest chunk does, and with sixteen chunks a slow core holds one
// sixteenth of the work for about three times as long as a fast one; with
// sixty-four the fast cores take most of the chunks meanwhile.
inline constexpr size_t kAggregateChunks = 4 * parallel::kChunks;

// The grain of a loop of N cheap iterations: one chunk without a runner, and
// chunks of at least MIN_GRAIN otherwise, so that a short loop is not split
// into tasks that cost more than their work.
inline size_t aggregate_grain(size_t n, size_t min_grain = 1024) {
  return std::max(min_grain, parallel::grain_for(n, kAggregateChunks));
}

// The K field sums FN accumulates over [0, N): FN(begin, end, sums) adds a
// chunk's terms to SUMS, which starts at zero, and the chunks' sums are
// added in chunk order.
template <class F, size_t K, class Fn>
std::array<typename F::Elt, K> chunked_sum(const F& f, size_t n, Fn fn,
                                           size_t min_grain = 1024) {
  using E = typename F::Elt;
  std::array<E, K> zero;
  zero.fill(f.zero());
  const size_t grain = aggregate_grain(n, min_grain);
  const size_t nc = parallel::chunks(n, grain);
  if (nc < 2) {
    auto sums = zero;
    if (n) fn(size_t{0}, n, sums);
    return sums;
  }
  std::vector<std::array<E, K>> part(nc, zero);
  parallel::for_chunks(n, grain, [&](size_t b, size_t e) {
    auto sums = zero;
    fn(b, e, sums);
    part[b / grain] = sums;
  });
  auto sums = zero;
  for (const auto& p : part)
    for (size_t k = 0; k < K; ++k) f.add(sums[k], p[k]);
  return sums;
}

}  // namespace proofs::gordiehowe::folding
#endif
