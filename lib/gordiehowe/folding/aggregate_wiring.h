// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_WIRING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_WIRING_H_

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <type_traits>
#include <vector>

#include "gordiehowe/folding/aggregate_parallel.h"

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

// The bits of x at the even positions: bit i of a 32-bit x at position 2i.
inline uint64_t aggregate_spread_bits(uint64_t x) {
  x = (x | (x << 16)) & 0x0000ffff0000ffffull;
  x = (x | (x << 8)) & 0x00ff00ff00ff00ffull;
  x = (x | (x << 4)) & 0x0f0f0f0f0f0f0f0full;
  x = (x | (x << 2)) & 0x3333333333333333ull;
  x = (x | (x << 1)) & 0x5555555555555555ull;
  return x;
}

// TERMS (a vector or parallel::Buffer of AggregateWiringTerm) in
// aggregate_wiring_order, every address below 2^ADDRESS_BITS. The order is
// that of the interleaved address, the left bit above the right at each
// position, so each term gets that integer as its key; the keys are split
// by their leading bits into buckets (a counting pass and a scattering pass,
// both in chunks), the buckets are sorted on the runner's threads
// (aggregate_parallel.h) and the terms are gathered in the keys' order.
// Terms with equal addresses end in their original order. Addresses of more
// than 32 bits fall back to a comparison sort.
template <class Terms>
void aggregate_sort_wiring(Terms& terms, size_t address_bits) {
  using E = std::remove_cvref_t<decltype(terms[0].weight)>;
  const size_t n = terms.size();
  if (address_bits > 32 || n > UINT32_MAX) {
    std::sort(terms.begin(), terms.end(), aggregate_wiring_order<E>);
    return;
  }
  struct Key {
    uint64_t code;
    uint32_t index;
  };
  constexpr size_t kBucketBits = 12, kBuckets = size_t{1} << kBucketBits;
  const size_t code_bits = 2 * address_bits;
  const size_t shift = code_bits > kBucketBits ? code_bits - kBucketBits : 0;
  const size_t grain = aggregate_grain(n, size_t{1} << 14);
  const size_t chunks = parallel::chunks(n, grain);
  parallel::Buffer<Key> keys(n), sorted(n);
  // count[c * kBuckets + j]: chunk c's keys in bucket j, then the position
  // of the first of them in SORTED.
  std::vector<size_t> count(chunks * kBuckets, 0), start(kBuckets + 1, 0);
  parallel::for_chunks(n, grain, [&](size_t b, size_t e) {
    size_t* mine = &count[(b / grain) * kBuckets];
    for (size_t i = b; i < e; ++i) {
      keys[i] = {(aggregate_spread_bits(terms[i].left) << 1) |
                     aggregate_spread_bits(terms[i].right),
                 static_cast<uint32_t>(i)};
      ++mine[keys[i].code >> shift];
    }
  });
  size_t total = 0;
  for (size_t j = 0; j < kBuckets; ++j) {
    start[j] = total;
    for (size_t c = 0; c < chunks; ++c) {
      const size_t here = count[c * kBuckets + j];
      count[c * kBuckets + j] = total;
      total += here;
    }
  }
  start[kBuckets] = total;
  parallel::for_chunks(n, grain, [&](size_t b, size_t e) {
    size_t* next = &count[(b / grain) * kBuckets];
    for (size_t i = b; i < e; ++i) sorted[next[keys[i].code >> shift]++] = keys[i];
  });
  parallel::for_each(kBuckets, 16, [&](size_t j) {
    std::sort(sorted.begin() + start[j], sorted.begin() + start[j+1],
              [](const Key& a, const Key& b) {
                return a.code != b.code ? a.code < b.code : a.index < b.index;
              });
  });
  Terms out(n);
  parallel::for_chunks(n, aggregate_grain(n), [&](size_t b, size_t e) {
    for (size_t i = b; i < e; ++i) out[i] = terms[sorted[i].index];
  });
  terms.swap(out);
}

// Binds the low bit of one hand's address at r. The products are
// independent, so they run in chunks (aggregate_parallel.h). Binding the
// right hand completes a pair of bits, after which identical monomials are
// adjacent and are merged: each chunk merges its own runs in place, a run
// that crosses a chunk boundary is closed by one addition per boundary, and
// the chunks' survivors are then moved, in chunks, into SCRATCH, which
// becomes the terms. The merged weights are field sums, so they are the
// same for any chunking.
template <class F, class Terms>
void aggregate_fold_wiring(const F& f, Terms& terms, size_t hand, const typename F::Elt& r,
                           Terms& scratch) {
  using Term = AggregateWiringTerm<typename F::Elt>;
  const auto complement = f.subf(f.one(), r);
  const size_t n = terms.size();
  const size_t grain = aggregate_grain(n, 4096);
  parallel::for_chunks(n, grain, [&](size_t b, size_t e) {
    for (size_t i = b; i < e; ++i) {
      auto& t = terms[i];
      size_t& index = hand ? t.right : t.left;
      f.mul(t.weight, (index & 1) ? r : complement);
      index >>= 1;
    }
  });
  if (!hand) return;
  const auto same = [](const Term& a, const Term& b) {
    return a.left == b.left && a.right == b.right;
  };
  const size_t chunks = parallel::chunks(n, grain);
  // A chunk's runs, merged in place from its first term on.
  std::vector<size_t> first(chunks), count(chunks);
  parallel::for_chunks(n, grain, [&](size_t b, size_t e) {
    size_t used = b;
    for (size_t i = b; i < e; ++i) {
      if (used > b && same(terms[used-1], terms[i]))
        f.add(terms[used-1].weight, terms[i].weight);
      else
        terms[used++] = terms[i];
    }
    first[b / grain] = b;
    count[b / grain] = used - b;
  });
  if (chunks < 2) {
    terms.resize(chunks ? count[0] : 0);
    return;
  }
  // A chunk whose first term continues the run before it gives that term up.
  std::vector<size_t> offset(chunks);
  size_t total = 0, last = SIZE_MAX;
  for (size_t c = 0; c < chunks; ++c) {
    if (count[c] && last != SIZE_MAX && same(terms[last], terms[first[c]])) {
      f.add(terms[last].weight, terms[first[c]].weight);
      ++first[c];
      --count[c];
    }
    offset[c] = total;
    total += count[c];
    if (count[c]) last = first[c] + count[c] - 1;
  }
  if (scratch.size() < total) scratch.resize(total);
  parallel::for_each(chunks, 1, [&](size_t c) {
    std::copy_n(terms.begin() + first[c], count[c], scratch.begin() + offset[c]);
  });
  terms.swap(scratch);
  terms.resize(total);
}

// The same with a scratch of its own, for a caller that folds once.
template <class F, class Terms>
void aggregate_fold_wiring(const F& f, Terms& terms, size_t hand, const typename F::Elt& r) {
  Terms scratch;
  aggregate_fold_wiring(f, terms, hand, r, scratch);
}

}  // namespace proofs::gordiehowe::folding
#endif
