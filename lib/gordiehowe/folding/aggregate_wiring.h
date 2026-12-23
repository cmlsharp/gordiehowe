// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_WIRING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_WIRING_H_

#include <algorithm>
#include <bit>
#include <cstddef>
#include <vector>

#include "gordiehowe/folding/aggregate_threads.h"

namespace proofs::gordiehowe::folding {

template <class E>
struct AggregateWiringTerm {
  size_t left, right;
  E weight;
};

// Order by interleaved address bits, comparing the most significant pair
// first and the left bit first within each pair. Dropping a pair of low
// bits preserves this order, so identical remaining monomials are adjacent.
template <class E>
bool aggregate_wiring_order(const AggregateWiringTerm<E>& a, const AggregateWiringTerm<E>& b) {
  const auto left = std::bit_width(a.left ^ b.left), right = std::bit_width(a.right ^ b.right);
  return left >= right ? a.left < b.left : a.right < b.right;
}

// The N terms {ADDRESS(I), WEIGHT(I)} in aggregate_wiring_order, every
// address below SLOTS. A term's bucket interleaves the top bits of its two
// addresses, so the buckets follow this order. Each chunk counts its terms
// per bucket, the counts fix each chunk's place in each bucket, each chunk
// writes its terms there, and then each bucket is sorted. Terms equal in
// this order have equal addresses, and the folds below only add the
// weights of equal addresses, so their relative order changes no fold.
template <class E, class Address, class Weight>
std::vector<AggregateWiringTerm<E>> aggregate_wiring(size_t n, size_t slots, Address address,
                                                     Weight weight) {
  const size_t width = std::bit_width(std::max<size_t>(slots, 2) - 1);
  const size_t top = std::min<size_t>(width, 8), shift = width - top;
  const size_t buckets = size_t{1} << (2 * top);
  // Spread the bits of an 8-bit X to the even positions.
  auto spread = [](size_t x) {
    x = (x | x << 4) & 0x0f0f;
    x = (x | x << 2) & 0x3333;
    return (x | x << 1) & 0x5555;
  };
  auto bucket = [&](size_t left, size_t right) {
    return spread(left >> shift) << 1 | spread(right >> shift);
  };
  const size_t grain = aggregate_grain(n);
  std::vector<size_t> at(parallel::chunks(n, grain) * buckets);
  parallel::for_chunks(n, grain, [&](size_t begin, size_t end) {
    size_t* count = at.data() + begin / grain * buckets;
    for (size_t i = begin; i < end; ++i) {
      const auto [left, right] = address(i);
      ++count[bucket(left, right)];
    }
  });
  std::vector<size_t> starts(buckets + 1);
  size_t total = 0;
  for (size_t b = 0; b < buckets; ++b) {
    starts[b] = total;
    for (size_t c = 0; c < at.size(); c += buckets) {
      const size_t count = at[c + b];
      at[c + b] = total;
      total += count;
    }
  }
  starts[buckets] = total;
  auto terms = parallel::presized<AggregateWiringTerm<E>>(n);
  parallel::for_chunks(n, grain, [&](size_t begin, size_t end) {
    size_t* next = at.data() + begin / grain * buckets;
    for (size_t i = begin; i < end; ++i) {
      const auto [left, right] = address(i);
      terms[next[bucket(left, right)]++] = {left, right, weight(i)};
    }
  });
  parallel::for_chunks(buckets, std::max<size_t>(1, buckets / (8 * kAggregateChunks)),
                       [&](size_t begin, size_t end) {
    for (size_t b = begin; b < end; ++b)
      std::sort(terms.begin() + starts[b], terms.begin() + starts[b + 1], aggregate_wiring_order<E>);
  });
  return terms;
}

// Bind the low bit of one hand to R. Binding the right hand merges terms
// whose addresses become equal: each chunk merges its own run, then the
// runs are joined in chunk order, a run's first term merging into the
// previous run's last when their addresses agree.
template <class F>
void aggregate_fold_wiring(const F& f, std::vector<AggregateWiringTerm<typename F::Elt>>& terms,
                           size_t hand, const typename F::Elt& r) {
  const auto complement = f.subf(f.one(), r);
  const size_t grain = aggregate_grain(terms.size());
  if (!hand) {
    parallel::for_chunks(terms.size(), grain, [&](size_t begin, size_t end) {
      for (size_t i = begin; i < end; ++i) {
        auto& t = terms[i];
        f.mul(t.weight, (t.left & 1) ? r : complement);
        t.left >>= 1;
      }
    });
    return;
  }
  std::vector<size_t> runs(parallel::chunks(terms.size(), grain));
  parallel::for_chunks(terms.size(), grain, [&](size_t begin, size_t end) {
    size_t used = begin;
    for (size_t i = begin; i < end; ++i) {
      const auto& t = terms[i];
      const size_t left = t.left, right = t.right >> 1;
      const auto weight = f.mulf(t.weight, (t.right & 1) ? r : complement);
      if (used > begin && terms[used-1].left == left && terms[used-1].right == right)
        f.add(terms[used-1].weight, weight);
      else
        terms[used++] = {left, right, weight};
    }
    runs[begin / grain] = used - begin;
  });
  size_t used = 0;
  for (size_t c = 0; c < runs.size(); ++c) {
    size_t from = c * grain;
    const size_t end = from + runs[c];
    if (used && from < end && terms[used-1].left == terms[from].left &&
        terms[used-1].right == terms[from].right)
      f.add(terms[used-1].weight, terms[from++].weight);
    if (used != from) std::move(terms.begin() + from, terms.begin() + end, terms.begin() + used);
    used += end - from;
  }
  terms.resize(used);
}

}  // namespace proofs::gordiehowe::folding
#endif
