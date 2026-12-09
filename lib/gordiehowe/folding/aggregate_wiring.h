// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_WIRING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_WIRING_H_

#include <bit>
#include <cstddef>
#include <vector>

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

template <class F>
void aggregate_fold_wiring(const F& f, std::vector<AggregateWiringTerm<typename F::Elt>>& terms,
                           size_t hand, const typename F::Elt& r) {
  const auto complement = f.subf(f.one(), r);
  if (!hand) {
    for (auto& t : terms) {
      f.mul(t.weight, (t.left & 1) ? r : complement);
      t.left >>= 1;
    }
    return;
  }
  size_t used = 0;
  for (const auto& t : terms) {
    const size_t left = t.left, right = t.right >> 1;
    const auto weight = f.mulf(t.weight, (t.right & 1) ? r : complement);
    if (used && terms[used-1].left == left && terms[used-1].right == right)
      f.add(terms[used-1].weight, weight);
    else
      terms[used++] = {left, right, weight};
  }
  terms.resize(used);
}

}  // namespace proofs::gordiehowe::folding
#endif
