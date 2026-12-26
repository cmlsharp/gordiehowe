// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The zerocheck's eq weights eq(rho, t), t < 2^logs, as two factors
// eq(rho, t) = lo[t mod 2^h] hi[t >> h], h = ceil(logs / 2): about
// 2 sqrt(2^logs) entries (gordiehowe/compiler/field_skip.h's masked skip).
// A round drops the lowest variable, e'_i = e_2i + e_2i+1 (halve), inside
// lo; once lo has fewer than kMinBlock entries the weights become one
// table (flat) of at most kMinBlock / 2 times hi's entries.
//
// Readers take them by blocks (eq_blocks): rows split at lo's boundaries,
// the block's weights lo[a] and its factor hi[k], applied once to the
// block's sum. Field arithmetic is exact, so hi[k] sum_a lo[a] x_a gives
// the same elements as the full table. Readers that need the products
// take them per tile of rows (eq_span). The weights are public (rho is a
// challenge): blocks and factors depend on the sizes only.

#ifndef PRIVACY_PROOFS_ZK_LIB_SUMCHECK_EQ_WEIGHTS_H_
#define PRIVACY_PROOFS_ZK_LIB_SUMCHECK_EQ_WEIGHTS_H_

#include <algorithm>
#include <cstddef>
#include <utility>
#include <vector>

#include "arrays/eqs.h"
#include "util/panic.h"

namespace proofs {

template <class F>
class EqWeights {
 public:
  using Elt = typename F::Elt;
  // The fewest weights per block; below it the weights are one table.
  static constexpr size_t kMinBlock = 32;

  // eq(RHO, t) for t < 2^LOGS, at least MIN_BLOCK weights per block
  // (smaller only in gordiehowe/compiler/op_counts.h's samples).
  EqWeights(const F &f, size_t logs, const Elt *rho,
            size_t min_block = kMinBlock)
      : f_(&f), min_block_(min_block) {
    const size_t h = (logs + 1) / 2;
    lo_ = table(f, h, rho);
    hi_ = table(f, logs - h, rho + h);
    if (lo_.size() < min_block_) flatten();
  }
  // Any weights W, as one table (tests).
  EqWeights(const F &f, std::vector<Elt> w) : f_(&f), flat_(std::move(w)) {
    check(!flat_.empty(), "eq weights: no weight");
  }

  size_t size() const {
    return flat_.empty() ? lo_.size() * hi_.size() : flat_.size();
  }
  // Whether the weights are one table, and its size per block otherwise.
  bool flat() const { return !flat_.empty(); }
  size_t block() const { return flat_.empty() ? lo_.size() : size(); }

  // Drops the lowest variable: e'_i = e_2i + e_2i+1 over half the rows.
  void halve() {
    const F &f = *f_;
    check(size() >= 2, "eq weights: halving one weight");
    std::vector<Elt> &v = flat_.empty() ? lo_ : flat_;
    const size_t half = v.size() / 2;
    for (size_t i = 0; i < half; ++i) v[i] = f.addf(v[2 * i], v[2 * i + 1]);
    v.resize(half);
    if (flat_.empty() && lo_.size() < min_block_) flatten();
  }

  // FN(s0, s1, w, hk) for the blocks of rows B <= t < E: W the weights of
  // rows s0 .. s1 (W[0] is row s0's), HK the block's factor, null when
  // the weights are one table (the factor one).
  template <class Fn>
  void blocks(size_t b, size_t e, Fn &&fn) const {
    if (!flat_.empty()) {
      if (b < e) fn(b, e, flat_.data() + b, static_cast<const Elt *>(nullptr));
      return;
    }
    const size_t nlo = lo_.size();
    while (b < e) {
      const size_t k = b / nlo, s1 = std::min(e, (k + 1) * nlo);
      fn(b, s1, lo_.data() + (b - k * nlo), &hi_[k]);
      b = s1;
    }
  }

  // The weights of rows T .. T + N: the table's, or their products into
  // BUF (N entries).
  const Elt *span(size_t t, size_t n, Elt *buf) const {
    if (!flat_.empty()) return flat_.data() + t;
    const F &f = *f_;
    const size_t nlo = lo_.size();
    size_t i = 0;
    while (i < n) {
      const size_t k = (t + i) / nlo, a0 = (t + i) - k * nlo;
      const size_t m = std::min(n - i, nlo - a0);
      for (size_t a = 0; a < m; ++a) buf[i + a] = f.mulf(lo_[a0 + a], hi_[k]);
      i += m;
    }
    return buf;
  }

 private:
  static std::vector<Elt> table(const F &f, size_t logn, const Elt *rho) {
    const size_t n = size_t(1) << logn;
    if (logn == 0) return std::vector<Elt>(1, f.one());
    const Eqs<F> eq(logn, n, rho, f);
    std::vector<Elt> out(n);
    for (size_t i = 0; i < n; ++i) out[i] = eq.at(i);
    return out;
  }
  // The weights as one table: flat[k nlo + a] = lo[a] hi[k].
  void flatten() {
    const F &f = *f_;
    const size_t nlo = lo_.size();
    flat_.resize(nlo * hi_.size());
    for (size_t k = 0; k < hi_.size(); ++k)
      for (size_t a = 0; a < nlo; ++a)
        flat_[k * nlo + a] = f.mulf(lo_[a], hi_[k]);
    lo_.clear();
    lo_.shrink_to_fit();
    hi_.clear();
    hi_.shrink_to_fit();
  }

  const F *f_;
  size_t min_block_ = kMinBlock;
  std::vector<Elt> lo_, hi_, flat_;
};

// The blocks and spans of a table of weights E (any vector of elements):
// one block, the factor one.
template <class V, class Fn>
void eq_blocks(const V &e, size_t b, size_t en, Fn &&fn) {
  using Elt = typename V::value_type;
  if (b < en) fn(b, en, e.data() + b, static_cast<const Elt *>(nullptr));
}
template <class G, class Fn>
void eq_blocks(const EqWeights<G> &e, size_t b, size_t en, Fn &&fn) {
  e.blocks(b, en, fn);
}
template <class V>
const typename V::value_type *eq_span(const V &e, size_t t, size_t,
                                      typename V::value_type *) {
  return e.data() + t;
}
template <class G>
const typename G::Elt *eq_span(const EqWeights<G> &e, size_t t, size_t n,
                               typename G::Elt *buf) {
  return e.span(t, n, buf);
}

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_SUMCHECK_EQ_WEIGHTS_H_
