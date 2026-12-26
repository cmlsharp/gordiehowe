// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The weights of a GKR input row in their structured form. A sumcheck's
// input claim weighs the N inputs by
//
//     W[i] = sum_k lo_k[i mod 2^s] hi_k[i div 2^s] + v[i],
//
// a sum of tensor products (the monomial weights of the single-hand
// sumcheck's last round challenges, or the two-hand sumcheck's two eq
// tables, the second scaled by alpha) and a sparse part v (the single-hand
// sumcheck's alpha qr), nonzero only at positions the circuit fixes: the
// wires its last layer's terms name as h[0] (SingleHand's Index), never a
// test of a value. The tables hold about 2 sqrt(N) entries each and the
// sparse part one entry per such wire, so no array of N weights is held:
// a consumer reads W in runs (add, fill), each run's products formed from
// the tables as it goes. Field arithmetic is exact, so every W[i] is the
// element the dense weights held, whatever the order of its products.

#ifndef PRIVACY_PROOFS_ZK_LIB_SUMCHECK_INPUT_WEIGHTS_H_
#define PRIVACY_PROOFS_ZK_LIB_SUMCHECK_INPUT_WEIGHTS_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <span>
#include <vector>

#include "algebra/mul_batch.h"
#include "util/panic.h"

namespace proofs {

template <class Field>
class InputWeights {
 public:
  using Elt = typename Field::Elt;
  // One tensor product: entry i is lo[i mod 2^s] hi[i div 2^s].
  struct Tensor {
    std::vector<Elt> lo, hi;
  };

  size_t size() const { return n_; }

  // The monomial weights prod_j z_j^(bit_j(i)) for i < N, as the tables of
  // the low s = floor(|z| / 2) challenges and of the others, by doubling: a
  // doubling step scales the table's first half by one challenge in one
  // batch (algebra/mul_batch.h).
  static Tensor monomial_tables(const std::vector<Elt> &z, size_t n,
                                const Field &F) {
    if (n == 0) return {};
    check(z.size() >= 64 || ((n - 1) >> z.size()) == 0,
          "input weights: monomial tables");
    const size_t s = split(z.size());
    const auto table = [&F](const Elt *zs, size_t m) {
      std::vector<Elt> t(m);
      t[0] = F.one();
      size_t len = 1;
      for (size_t j = 0; len < m; ++j) {
        const size_t top = std::min(len, m - len);
        std::copy(t.begin(), t.begin() + top, t.begin() + len);
        scale_batch(F, t.data() + len, zs[j], top);
        len += top;
      }
      return t;
    };
    return Tensor{table(z.data(), lo_size(n, s)),
                  table(z.data() + s, hi_size(n, s))};
  }
  // The eq table eq(q, i) = prod_j (bit_j(i) ? q_j : 1 - q_j) for i < N <=
  // 2^LOGN, as the tables of the low s = floor(LOGN / 2) points and of the
  // others, each by the recurrence of arrays/eqs.h (v (1 - q) as v - q v).
  static Tensor eq_tables(const Elt *q, size_t logn, size_t n,
                          const Field &F) {
    if (n == 0) return {};
    check(logn >= 64 || ((n - 1) >> logn) == 0, "input weights: eq tables");
    const size_t s = split(logn);
    const auto table = [&F](const Elt *qs, size_t bits, size_t m) {
      std::vector<Elt> t(m);
      t[0] = F.one();
      for (size_t l = bits; l-- > 0;) {
        const size_t nl = 1 + ((m - 1) >> l);
        size_t i = 1 + ((nl - 1) >> 1);
        if (2 * i - 1 >= nl) {
          --i;
          const Elt v = t[i], qv = F.mulf(qs[l], v);
          t[2 * i] = F.subf(v, qv);
        }
        while (i-- > 0) {
          const Elt v = t[i], qv = F.mulf(qs[l], v);
          t[2 * i] = F.subf(v, qv);
          t[2 * i + 1] = qv;
        }
      }
      return t;
    };
    const size_t nlo = lo_size(n, s);
    return Tensor{table(q, s, nlo), table(q + s, logn - s, hi_size(n, s))};
  }

  // The weights of N inputs from tables of S low bits (lo_size, hi_size).
  InputWeights() = default;
  InputWeights(size_t n, size_t s) : n_(n), s_(s) {}
  // Adds the tensor T (its tables at least lo_size, hi_size entries).
  void add_tensor(Tensor t) {
    check(t_.size() < kTensors, "input weights: at most kTensors tensors");
    check(t.lo.size() >= lo_size(n_, s_) && t.hi.size() >= hi_size(n_, s_),
          "input weights: a tensor's tables");
    t_.push_back(std::move(t));
  }
  // The sparse part: V[j] at AT[j], AT increasing and below N.
  void set_sparse(std::vector<uint32_t> at, std::vector<Elt> v) {
    check(at.size() == v.size(), "input weights: the sparse part");
    for (size_t j = 0; j < at.size(); ++j)
      check(at[j] < n_ && (j == 0 || at[j - 1] < at[j]),
            "input weights: the sparse part's positions");
    at_ = std::move(at);
    v_ = std::move(v);
  }
  // Sets W[I] to zero (a test's hook): the sparse part at I cancels the
  // tensors' sum there.
  void zero(size_t i, const Field &F) {
    check(i < n_, "input weights: a position");
    const Elt t = F.negf(tensors(i, F));
    const auto it = std::lower_bound(at_.begin(), at_.end(), uint32_t(i));
    const size_t j = size_t(it - at_.begin());
    if (it != at_.end() && *it == i) {
      v_[j] = t;
    } else {
      at_.insert(it, uint32_t(i));
      v_.insert(v_.begin() + long(j), t);
    }
  }

  // W[I].
  Elt at(size_t i, const Field &F) const {
    Elt w = tensors(i, F);
    const auto it = std::lower_bound(at_.begin(), at_.end(), uint32_t(i));
    if (it != at_.end() && *it == i) F.add(w, v_[size_t(it - at_.begin())]);
    return w;
  }
  // OUT[i - B] = W[i] for B <= i < E.
  void fill(size_t b, size_t e, Elt *out, const Field &F) const {
    check(b <= e && e <= n_, "input weights: a run");
    const Elt zero = F.zero();
    for (size_t i = b; i < e; ++i) out[i - b] = zero;
    add(out, b, e, nullptr, F);
  }
  // A reader of runs (add): the scale C (none when null), the block whose
  // hi entries times C it holds, and the sparse part's first entry at or
  // past the end of its last run. Runs read in increasing order reuse
  // both, so a run of one input costs one product per tensor.
  static constexpr size_t kTensors = 2;
  struct Cursor {
    explicit Cursor(const Elt *scale) : c(scale) {}
    const Elt *c;
    size_t h = std::numeric_limits<size_t>::max(), j = 0, end = 0;
    std::array<Elt, kTensors> ch{};
  };
  // TO[i - B] += C W[i] (W[i] when C is null) for B <= i < E, C CUR's
  // scale: per block of 2^s inputs, each tensor's hi entry times C (once
  // per block while CUR holds it), then one product per input and tensor;
  // then C times the sparse part's entries in the run.
  void add(Elt *to, size_t b, size_t e, Cursor &cur, const Field &F) const {
    check(b <= e && e <= n_, "input weights: a run");
    const size_t mask = (size_t(1) << s_) - 1, nt = t_.size();
    for (size_t i = b; i < e;) {
      const size_t h = i >> s_, stop = std::min(e, (h + 1) << s_);
      if (h != cur.h) {
        for (size_t k = 0; k < nt; ++k)
          cur.ch[k] =
              cur.c != nullptr ? F.mulf(*cur.c, t_[k].hi[h]) : t_[k].hi[h];
        cur.h = h;
      }
      Elt *const out = to + (i - b);
      for (size_t k = 0; k < nt; ++k) {
        const Elt *const lo = t_[k].lo.data() + (i & mask);
        const Elt ch = cur.ch[k];
        for (size_t j = 0; j < stop - i; ++j) F.add(out[j], F.mulf(lo[j], ch));
      }
      i = stop;
    }
    // A fresh cursor, or a run before the last one's end, searches.
    size_t j = cur.j;
    if (cur.end == 0 || b < cur.end)
      j = size_t(std::lower_bound(at_.begin(), at_.end(), uint32_t(b)) -
                 at_.begin());
    else
      while (j < at_.size() && at_[j] < b) ++j;
    for (; j < at_.size() && at_[j] < e; ++j)
      F.add(to[at_[j] - b], cur.c != nullptr ? F.mulf(*cur.c, v_[j]) : v_[j]);
    cur.j = j;
    cur.end = e;
  }
  // ADD with a cursor of its own.
  void add(Elt *to, size_t b, size_t e, const Elt *c, const Field &F) const {
    Cursor cur(c);
    add(to, b, e, cur, F);
  }

  // The bytes the weights hold (tables and sparse part).
  size_t bytes() const {
    size_t n = at_.size() * (sizeof(uint32_t) + sizeof(Elt));
    for (const Tensor &t : t_) n += (t.lo.size() + t.hi.size()) * sizeof(Elt);
    return n;
  }

  // The low bits of a split of B index bits, and the tables' sizes for N
  // entries.
  static size_t split(size_t bits) { return bits / 2; }
  static size_t lo_size(size_t n, size_t s) {
    return std::min(n, size_t(1) << s);
  }
  static size_t hi_size(size_t n, size_t s) {
    return n == 0 ? 0 : ((n - 1) >> s) + 1;
  }

 private:
  Elt tensors(size_t i, const Field &F) const {
    const size_t mask = (size_t(1) << s_) - 1;
    Elt w = F.zero();
    for (const Tensor &t : t_) F.add(w, F.mulf(t.lo[i & mask], t.hi[i >> s_]));
    return w;
  }

  size_t n_ = 0, s_ = 0;
  std::vector<Tensor> t_;
  std::vector<uint32_t> at_;
  std::vector<Elt> v_;
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_SUMCHECK_INPUT_WEIGHTS_H_
