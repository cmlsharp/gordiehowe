// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_WIRING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_WIRING_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <span>
#include <vector>

namespace proofs::gordiehowe::folding {

template <class E>
struct AggregateWiringTerm {
  size_t left, right;
  E weight;
};

// Group by the left slot only. Dropping a low bit on either side preserves
// this order. Within a row, last[right] is a one-based output position, so
// an entry at or before the start of the row belongs to an older row.
template <class F>
void aggregate_merge_wiring(const F& f, std::vector<AggregateWiringTerm<typename F::Elt>>& terms,
                            std::span<size_t> last) {
  if (terms.size() < 2) return;
  std::fill(last.begin(), last.end(), 0);
  size_t used = 0, start = 0;
  for (const auto& t : terms) {
    if (used && terms[used-1].left != t.left) start = used;
    auto& pos = last[t.right];
    if (pos > start) {
      f.add(terms[pos-1].weight, t.weight);
    } else {
      terms[used++] = t;
      pos = used;
    }
  }
  terms.resize(used);
}

template <class F>
void aggregate_fold_wiring(const F& f, std::vector<AggregateWiringTerm<typename F::Elt>>& terms,
                           size_t hand, const typename F::Elt& r, std::span<size_t> last) {
  const std::array factors{f.subf(f.one(), r), r};
  for (auto& t : terms) {
    auto& slot = hand ? t.right : t.left;
    f.mul(t.weight, factors[slot & 1]);
    slot >>= 1;
  }
  aggregate_merge_wiring(f, terms, last);
}

// Sum the two diagonal products and the mixed product of the two linear
// factors. Evaluate at eta once for the whole round. The other hand has
// already been evaluated at its Boolean slot for each term.
template <class F>
std::array<typename F::Elt, 2> aggregate_round(
    const F& f, const std::vector<AggregateWiringTerm<typename F::Elt>>& terms,
    size_t hand, const std::array<std::vector<typename F::Elt>, 2>& values,
    const typename F::Elt& eta) {
  std::array<typename F::Accum, 2> diagonal{};
  typename F::Accum cross{};
  for (const auto& t : terms) {
    const size_t index = hand ? t.right : t.left;
    const size_t other = hand ? t.left : t.right;
    const auto base = f.mulf(t.weight, values[1-hand][other]);
    f.mac(diagonal[index & 1], base, values[hand][index]);
    f.mac(cross, base, values[hand][index ^ 1]);
  }
  const auto lo = f.reduce(diagonal[0]), hi = f.reduce(diagonal[1]);
  const auto c = f.subf(f.one(), eta);
  auto at_eta = f.mulf(f.mulf(c, c), lo);
  f.add(at_eta, f.mulf(f.mulf(c, eta), f.reduce(cross)));
  f.add(at_eta, f.mulf(f.mulf(eta, eta), hi));
  return {lo, at_eta};
}

}  // namespace proofs::gordiehowe::folding
#endif
