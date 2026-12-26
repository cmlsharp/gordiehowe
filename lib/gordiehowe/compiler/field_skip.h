// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the masked univariate-skip zerocheck over any field, for
// batched relations on field-element operands (word-level relations in
// characteristic 2, any relation in odd characteristic).
//
// This is sumcheck/boolean_skip.h's generic-Q path with a masked
// zerocheck, written for a field of any characteristic and operands that
// are field elements:
//   - the relation Q is a polynomial over the operand field, every monomial
//     reading an operand (Q(0) = 0, so the zero rows that pad the instances
//     to a power of two satisfy it);
//   - the instances t = r w + z put z, the skip variable, on a w-point
//     domain: the additive GF(2^8) subspace of the binary skip in
//     characteristic 2 (SkipByteField's elements 0..w-1), and the integers
//     0..w-1 otherwise, extended to D(w-1)+1 points (0..D(w-1)) with
//     closed-form Lagrange weights;
//   - the rounds bind r from its low bit, with eq(rho, X) = 1 - rho - X +
//     2 rho X, which is 1 + rho + X in characteristic 2;
//   - every message m = x + P is masked by a committed pad P; the terminal
//     check claim = eq Q(m - P) expands over pad monomials, a monomial of
//     degree >= 2 a committed product cell.
// The verifier's claim has two forms (MaskedFieldSkip::selector_free). In
// the prefixed form, the published formats', the running claim carries the
// product of the factors eq(rho_i, s_i) of the rounds so far, and the
// terminal check is the one above with eq that product. In the
// selector-free form, the V2 format's, the claim carries no such factor:
//     c' = c + sum_{d=1..D} (s^d - rho_i) (q_d - pad),
// and the terminal check is claim = Q(m - P). The prover's messages are the
// same in both forms.
// The linear terminal (MaskedFieldSkip's LINEAR, for Q of any degree D >=
// 2) has no product cell under a constraint. With x the terminal operand
// values and p their pads,
//     Q(x + r p) = Q(x) + sum_{k=1..D-1} r^k E_k(x, p) + r^D Q_D(p),
// E_k the coefficient of r^k and Q_D the part of Q of degree D. The pads
// hold D - 1 masks p_D,k, uniform, and p_top, which an honest prover sets
// to Q_D(p) and no constraint checks. After the rounds the prover sends d_k
// = E_k(x, p) - p_D,k for k = 1..D-1 (one field element each, in order),
// receives r uniform in the field without zero, and sends m_j = x_j + r
// p_j; the terminal check is
//     claim = eq (Q(m) - sum_{k=1..D-1} r^k (d_k + p_D,k) - r^D p_top),
// (without the factor eq in the selector-free form), affine in the pads,
// and the opening reads x_j = m_j - r p_j. As a polynomial in r the check's
// difference has constant term Q(x) - claim and its other coefficients
// fixed before r, so a false claim on x passes for at most D nonzero r.
// The expansion is an identity of polynomials, in any characteristic, so
// every degree D >= 2 has the terminal (a relation of degree 1 has no
// product cell to avoid and keeps its plain terminal). The messages d_k are
// masked by independent uniform pads and m by r p with r nonzero, as at
// degree 2.
// A relation that merges several, Q = sum_i g_i Q_i with scales g_i drawn
// after the pads are committed (batch.h's MergedOperands: g_i = gamma^i),
// has one such pad per merged relation, p_top,i, which an honest prover
// sets to Q_i,D(p), and the check reads r^D sum_i g_i p_top,i in place of
// r^D p_top: Q_D(p) = sum_i g_i Q_i,D(p) depends on the scales, the
// Q_i,D(p) do not (a merged relation of degree below D has Q_i,D = 0). The
// E_k depend on the scales too, but the prover sends them after the scales
// are drawn. The constant term of the check's polynomial in r is still
// claim - Q(x) and its other coefficients are fixed before r, so the bound
// is the same.
// The terminal operand claims, combined with challenges u, are a linear
// claim on the table's coordinates (the operand map's adjoint), which the
// domain's packing tree opens: the row
//     sum_c A_c W_c + c sum_j u_j P_j = sum_j u_j m_j - constant,
// c the pads' scale in a terminal operand's value x_j = m_j - c P_j: the
// linear terminal's challenge r, and one with product cells.
// The prover's skip values, binds, round sums and folds stop at the live
// rows, the first ceil(instances / w) of the 2^logs rows: the zero rows
// after them add nothing to any message. The live count is fixed by the
// batch's shape, so every loop bound is public. Under a runner
// (util/parallel.h) the round sums and folds run in chunks, the sums added
// in chunk order.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_FIELD_SKIP_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_FIELD_SKIP_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "arrays/eqs.h"
#include "gf2k/gf2_128_x4.h"
#include "gordiehowe/compiler/prover_scratch.h"
#include "gordiehowe/compiler/test_switches.h"
#include "gordiehowe/core.h"
#include "ligero/ligero_param.h"
#include "random/transcript.h"
#include "sumcheck/boolean_skip.h"
#include "sumcheck/eq_weights.h"
#include "util/panic.h"
#include "util/parallel.h"
#include "util/prover_profile.h"

namespace proofs::gordiehowe::compiler {

// A monomial of a relation of degree at most 2 on a round's tables: its
// operands' rows (Y null: degree 1) and its coefficient (UNIT: one, no
// scaling).
template <class F>
struct SkipQuadratic {
  const typename F::Elt *x, *y;
  bool unit;
  typename F::Elt coeff;
};

// The masked skip's loops over pairs of rows (MaskedFieldSkip's fold and
// quadratic_round_sums) on several pairs at once: each takes the pairs from
// B on that it can and returns the first it left, which the caller's loop
// of F's own operations runs from. This one takes none, so a field without
// a specialization, CountingField among them (op_counts.h), runs the
// caller's loop on every pair. A specialization gives the elements the
// caller's loop gives; only the instructions differ.
template <class F>
struct SkipPairs {
  using Elt = typename F::Elt;
  // DST[i] = SRC[2i] + S (SRC[2i + 1] - SRC[2i]) for pairs i from B
  // below E; DST may be SRC.
  static size_t fold(const F &, const Elt *, Elt *, const Elt &, size_t b,
                     size_t) {
    return b;
  }
  // ACC[0] += e_i q1_i and, at degree 2, ACC[1] += e_i q2_i for pairs i
  // from B below E (quadratic_round_sums).
  static size_t quadratic(const F &, const std::vector<SkipQuadratic<F>> &,
                          const Elt *, unsigned, size_t b, size_t,
                          std::vector<typename F::Accum> &) {
    return b;
  }
};

#if defined(GF2_128_X4)
// GF(2^128): four pairs per 512-bit register, a lane per pair
// (gf2k/gf2_128_x4.h): the products are the field's, and the round sums
// add the same unreduced products, so the elements are the ones of F's
// own loops. The pair count is public (the live rows), so the split between
// these blocks and the caller's loop is too.
template <size_t kSub>
struct SkipPairs<GF2_128<kSub>> {
  using F = GF2_128<kSub>;
  using Elt = typename F::Elt;
  static_assert(sizeof(Elt) == 16, "a GF(2^128) element is 128 bits");

  static size_t fold(const F &, const Elt *src, Elt *dst, const Elt &s,
                     size_t b, size_t e) {
    const __m512i sv = _mm512_broadcast_i32x4(s.n);
    // Pairs i .. i + 3 read rows 2i .. 2i + 7, all loaded before entries
    // i .. i + 3 are written, and later blocks read rows from 2i + 8 on:
    // in place, no row is written before it is read.
    for (; b + 4 <= e; b += 4) {
      __m512i x0, x1;
      gf2_128_pairs_x4(src + 2 * b, x0, x1);
      const __m512i d = _mm512_xor_si512(x1, x0);
      _mm512_storeu_si512(dst + b,
                          _mm512_xor_si512(x0, gf2_128_mul_x4(sv, d)));
    }
    return b;
  }

  static size_t quadratic(const F &, const std::vector<SkipQuadratic<F>> &ms,
                          const Elt *e, unsigned degree, size_t b, size_t en,
                          std::vector<typename F::Accum> &acc) {
    Gf2_128AccumX4 a1, a2;
    for (; b + 4 <= en; b += 4) {
      __m512i q1 = _mm512_setzero_si512(), q2 = _mm512_setzero_si512();
      for (const SkipQuadratic<F> &mm : ms) {
        const __m512i c = _mm512_broadcast_i32x4(mm.coeff.n);
        __m512i x0, x1;
        gf2_128_pairs_x4(mm.x + 2 * b, x0, x1);
        const __m512i dx = _mm512_xor_si512(x1, x0);
        if (mm.y == nullptr) {
          q1 = _mm512_xor_si512(q1, mm.unit ? dx : gf2_128_mul_x4(c, dx));
          continue;
        }
        __m512i y0, y1;
        gf2_128_pairs_x4(mm.y + 2 * b, y0, y1);
        const __m512i dy = _mm512_xor_si512(y1, y0);
        __m512i t1 = _mm512_xor_si512(gf2_128_mul_x4(dx, y0),
                                      gf2_128_mul_x4(x0, dy));
        __m512i t2 = gf2_128_mul_x4(dx, dy);
        if (!mm.unit) {
          t1 = gf2_128_mul_x4(t1, c);
          t2 = gf2_128_mul_x4(t2, c);
        }
        q1 = _mm512_xor_si512(q1, t1);
        q2 = _mm512_xor_si512(q2, t2);
      }
      const __m512i ev = _mm512_loadu_si512(e + b);
      a1.mac(ev, q1);
      if (degree == 2) a2.mac(ev, q2);
    }
    a1.add_into(acc[0].acc);
    if (degree == 2) a2.add_into(acc[1].acc);
    return b;
  }
};
#endif

// The pairs below which fold_pairs runs on the calling thread: a wave of
// fewer pairs costs more in its barrier than its chunks save.
inline constexpr size_t kFoldSerialPairs = 4096;

// fold_pairs' waves over the pairs i < HALF: cuts W with W[0] = 0 and
// W.back() = HALF (HALF 0: W = {0}). Wave 0, [0, W[1]), runs in order on
// the calling thread; wave k > 0, [W[k], W[k + 1]), runs in chunks under
// the runner. On the calling thread alone (THREADED false) there is one
// wave. Otherwise wave 0 is the first SERIAL pairs (at least 1) and wave
// k > 0 is [x, min(2x, HALF)) for x = W[k], x doubling.
inline std::vector<size_t> fold_waves(size_t half, size_t serial,
                                      bool threaded) {
  std::vector<size_t> w{0};
  if (half == 0) return w;
  size_t x = threaded ? std::min(half, std::max<size_t>(serial, 1)) : half;
  w.push_back(x);
  for (; x < half; x *= 2) w.push_back(std::min(2 * x, half));
  return w;
}

// V's pairs i < HALF folded at S in place: v_i = v_2i + s (v_2i+1 - v_2i),
// with SkipPairs' blocks (KERNELS) and F's own operations after them.
// Pair i reads entries 2i and 2i + 1 and writes entry i, which pair i / 2
// reads. On the calling thread the pairs run in order, so no entry is
// written before it is read. Under a runner the pairs run in the waves of
// fold_waves: wave 0 in order, then waves [x, min(2x, HALF)), x doubling.
// Such a wave reads entries from 2x on, which no earlier wave wrote, and
// writes entries [x, 2x), which the pairs below x, all in earlier waves,
// have read. A wave's chunk [b, e) reads [2b, 2e) and writes [b, e), so
// its chunks share no entry; SkipPairs' blocks stay inside them. The
// entries are those of the pairs in order.
template <class F>
void fold_pairs(const F &f, typename F::Elt *v, const typename F::Elt &s,
                size_t half, bool kernels,
                size_t serial = kFoldSerialPairs) {
  using Elt = typename F::Elt;
  auto pairs = [&](size_t b, size_t en) {
    const size_t from = kernels ? SkipPairs<F>::fold(f, v, v, s, b, en) : b;
    for (size_t i = from; i < en; ++i) {
      const Elt x0 = v[2 * i], x1 = v[2 * i + 1];
      v[i] = f.addf(x0, f.mulf(s, f.subf(x1, x0)));
    }
  };
  const std::vector<size_t> w =
      fold_waves(half, serial, parallel::current != nullptr);
  if (w.size() < 2) return;
  pairs(0, w[1]);
  for (size_t k = 1; k + 1 < w.size(); ++k) {
    const size_t x = w[k], n = w[k + 1] - x;
    parallel::for_chunks(n, parallel::grain_for(n, parallel::kChunks),
                         [&](size_t b, size_t en) { pairs(x + b, x + en); });
  }
}

// A relation over K operands: a sum of monomials coeff * prod_t x_{op_t},
// coefficients in the operand field (as elements of F).
template <class F>
struct FieldRelation {
  using Elt = typename F::Elt;
  struct Monomial {
    Elt coeff;
    std::vector<unsigned> ops;  // sorted operand indices, with repetition
    // Its fields for a runtime file (state_io.h).
    template <class A>
    void fields(A &a) {
      a(coeff, ops);
    }
  };
  std::string name;
  unsigned operands = 0;
  std::vector<Monomial> monomials;
  // A relation that merges several, sum_i PART_SCALE[i] Q_i: monomial k
  // belongs to Q_{PART[k]}, its coefficient the scale times Q_i's. Both
  // empty: one relation.
  std::vector<unsigned> part;
  std::vector<Elt> part_scale;
  size_t parts() const { return part_scale.empty() ? 1 : part_scale.size(); }
  template <class A>
  void fields(A &a) {
    a(name, operands, monomials, part, part_scale);
  }
  unsigned degree() const {
    size_t d = 0;
    for (const auto &m : monomials) d = std::max(d, m.ops.size());
    return unsigned(d);
  }
  Elt eval(const F &f, const Elt *x) const {
    Elt s = f.zero();
    for (const auto &m : monomials) {
      Elt p = m.coeff;
      for (unsigned j : m.ops) f.mul(p, x[j]);
      f.add(s, p);
    }
    return s;
  }
  // Why it is no batched relation, or "".
  std::string error() const {
    if (operands == 0 || monomials.empty()) return "no operand or monomial";
    for (size_t i = 0; i < monomials.size(); ++i) {
      if (monomials[i].ops.empty())
        return "monomial " + std::to_string(i) + " is constant; Q has no "
               "constant term";
      for (unsigned j : monomials[i].ops)
        if (j >= operands)
          return "monomial " + std::to_string(i) + " reads operand " +
                 std::to_string(j) + " of " + std::to_string(operands);
    }
    return "";
  }
};

// The skip domain: D(w-1)+1 points, the first w the instances' skip
// coordinates, and Lagrange weights over any prefix of them.
template <class F>
class SkipDomain {
 public:
  using Elt = typename F::Elt;
  SkipDomain() = default;
  SkipDomain(const F &f, unsigned width, unsigned degree)
      : w_(width), npts_(degree * (width - 1) + 1) {
    check(width >= 1, "skip width");
    points_.resize(npts_);
    if constexpr (F::kCharacteristicTwo) {
      check(npts_ <= 256, "binary skip: D (w - 1) + 1 <= 256");
      using Small = typename SkipByteField<F>::type;
      Small s;
      for (unsigned i = 0; i < npts_; ++i)
        points_[i] = f.of_scalar_field(s.of_scalar(i).unpack().u64());
    } else {
      // The points 0..npts-1 are distinct iff the characteristic is at
      // least npts, i.e. no i in [1, npts) is zero in F.
      for (unsigned i = 1; i < npts_; ++i)
        if (f.of_scalar(i) == f.zero())
          fail("odd-characteristic skip: the characteristic is below "
               "D (w - 1) + 1 = " + std::to_string(npts_) +
               ", so the skip points 0..npts-1 collide");
      for (unsigned i = 0; i < npts_; ++i) points_[i] = f.of_scalar(i);
    }
  }
  unsigned width() const { return w_; }
  unsigned points() const { return npts_; }
  const Elt &point(unsigned i) const { return points_[i]; }
  // Lagrange weights at R over the first N points.
  std::vector<Elt> basis(const F &f, unsigned n, const Elt &r) const {
    std::vector<Elt> l(n, f.zero());
    for (unsigned i = 0; i < n; ++i)
      if (r == points_[i]) {
        l[i] = f.one();
        return l;
      }
    Elt prod = f.one();
    for (unsigned j = 0; j < n; ++j) f.mul(prod, f.subf(r, points_[j]));
    for (unsigned i = 0; i < n; ++i) {
      Elt den;
      if constexpr (F::kCharacteristicTwo) {
        den = f.one();
        for (unsigned j = 0; j < n; ++j)
          if (j != i) f.mul(den, f.subf(points_[i], points_[j]));
      } else {
        // Consecutive integers: prod_{j != i} (i - j) = (-1)^(n-1-i) i!
        // (n-1-i)!.
        den = f.one();
        for (unsigned k = 1; k <= i; ++k) f.mul(den, f.of_scalar(k));
        for (unsigned k = 1; k + i < n; ++k) f.mul(den, f.of_scalar(k));
        if ((n - 1 - i) & 1) den = f.negf(den);
      }
      l[i] = f.mulf(prod, f.invertf(f.mulf(den, f.subf(r, points_[i]))));
    }
    return l;
  }

 private:
  unsigned w_ = 1, npts_ = 1;
  std::vector<Elt> points_;
};

template <class F>
class MaskedFieldSkip;

// The first round of the masked skip, by operand type: the skip values and
// the operands bound at the skip point. The rounds after it, the masking
// and the verifier's rows are MaskedFieldSkip's, whatever the operands.
template <class F>
class SkipOperands {
 public:
  using Elt = typename F::Elt;
  virtual ~SkipOperands() = default;
  // S(x) = sum_r e_r Q(sum_z L_z(x) op(r w + z)) at the skip points
  // w .. D (w - 1), unmasked; E has 2^logs weights. The rows from
  // sk.live_rows() on are zero and add nothing.
  // The eq weights E (MaskedFieldSkip::prove's), as two factors
  // (sumcheck/eq_weights.h): read by blocks (eq_blocks) or by spans of
  // rows (eq_span).
  using Weights = EqWeights<F>;
  virtual std::vector<Elt> skip_values(const MaskedFieldSkip<F> &sk,
                                       const Weights &e) const = 0;
  // A bound operand's table (util/parallel.h's Buffer: the binds write
  // every entry in their chunks).
  using Table = parallel::Buffer<Elt>;
  // Operand j of row r with the skip variable bound at R: K tables of
  // 2^logs entries, or of the live rows and one zero when fewer
  // (BasicBooleanSkip::bound_rows), zero beyond the instances (from
  // sk.live_rows() on), written into OUT, whose tables keep their capacity (prover_scratch.h).
  virtual void bind_into(const MaskedFieldSkip<F> &sk, const Elt &r,
                         std::vector<Table> &out) const = 0;
  std::vector<Table> bind(const MaskedFieldSkip<F> &sk, const Elt &r) const {
    std::vector<Table> out;
    bind_into(sk, r, out);
    return out;
  }
  // Whether bind_rows binds ranges of rows: the prover then runs the first
  // round on rows bound tile by tile and binds the tables folded at its
  // challenge, K tables of 2^logs / 2 entries where bind_into's are of
  // 2^logs (MaskedFieldSkip::prove).
  virtual bool binds_rows() const { return false; }
  // bind_rows' basis at R (the operand type's).
  virtual std::vector<Elt> row_basis(const MaskedFieldSkip<F> &,
                                     const Elt &) const {
    return {};
  }
  // Operand j of rows LO <= i < HI with the skip variable bound at R (BASIS
  // = row_basis(sk, r)), into OUT[j][i - LO], as bind_into writes them.
  virtual void bind_rows(const MaskedFieldSkip<F> &,
                         const std::vector<Elt> &, size_t, size_t,
                         Elt *const *) const {
    check(false, "bind_rows: not bound by ranges");
  }
};

// Field-element operands: OPS[t][j] is operand j of instance t, evaluated
// generically in F.
template <class F>
class FieldSkipOperands final : public SkipOperands<F> {
 public:
  using Elt = typename F::Elt;
  // Borrows OPS, or owns them.
  explicit FieldSkipOperands(const std::vector<std::vector<Elt>> &ops)
      : ops_(&ops) {}
  explicit FieldSkipOperands(std::vector<std::vector<Elt>> &&ops)
      : own_(std::move(ops)), ops_(&own_) {}
  std::vector<Elt> skip_values(const MaskedFieldSkip<F> &sk,
                               const typename SkipOperands<F>::Weights &e) const override {
    const F &f = sk.f;
    const unsigned w = sk.dom.width();
    std::vector<Elt> out, x(sk.K);
    const size_t live = std::min(e.size(), sk.live_rows());
    for (unsigned pt = w; pt < sk.dom.points(); ++pt) {
      const auto l = sk.dom.basis(f, w, sk.dom.point(pt));
      Elt sv = f.zero();
      // Per block of weights, its sum times its factor (eq_blocks); one
      // table's one block sums into SV directly.
      eq_blocks(e, 0, live, [&](size_t r0, size_t r1, const Elt *we,
                                const Elt *hk) {
        Elt part = f.zero();
        Elt &to = hk == nullptr ? sv : part;
        for (size_t r = r0; r < r1; ++r) {
          for (unsigned j = 0; j < sk.K; ++j) {
            Elt v = f.zero();
            for (unsigned z = 0; z < w; ++z) f.add(v, f.mulf(l[z], op(f, r * w + z, j)));
            x[j] = v;
          }
          f.add(to, f.mulf(we[r - r0], sk.rel.eval(f, x.data())));
        }
        if (hk != nullptr) f.add(sv, f.mulf(*hk, part));
      });
      out.push_back(sv);
    }
    return out;
  }
  using Table = typename SkipOperands<F>::Table;
  void bind_into(const MaskedFieldSkip<F> &sk, const Elt &r,
                 std::vector<Table> &o) const override {
    const F &f = sk.f;
    const unsigned w = sk.dom.width();
    const size_t n = size_t(1) << sk.layout.logs;
    const size_t live = std::min(n, sk.live_rows());
    const auto lr = sk.dom.basis(f, w, r);
    o.resize(sk.K);
    // The live rows and one zero after them (BasicBooleanSkip::bound_rows).
    for (unsigned j = 0; j < sk.K; ++j)
      parallel::fill(o[j], live < n ? live + 1 : n, f.zero());
    for (unsigned j = 0; j < sk.K; ++j)
      for (size_t i = 0; i < live; ++i)
        for (unsigned z = 0; z < w; ++z)
          f.add(o[j][i], f.mulf(lr[z], op(f, i * w + z, j)));
  }

 private:
  Elt op(const F &f, size_t t, unsigned j) const {
    return t < ops_->size() ? (*ops_)[t][j] : f.zero();
  }
  std::vector<std::vector<Elt>> own_;
  const std::vector<std::vector<Elt>> *ops_;
};

template <class F>
class MaskedFieldSkip {
 public:
  using Elt = typename F::Elt;
  using Term = LigeroLinearConstraint<F>;
  using Table = typename SkipOperands<F>::Table;
  struct Proof {
    std::vector<Elt> skip;                // (D-1)(w-1) values
    std::vector<std::vector<Elt>> rounds;  // D coefficients per round
    // The linear terminal's d_1..d_{D-1} (empty otherwise).
    std::vector<Elt> cross;
    std::vector<Elt> terminal;            // K values
  };
  struct Layout {
    size_t logs = 0, terminal = 0, product = 0, count = 0;
  };
  struct Expr {
    Elt known;
    std::vector<std::pair<size_t, Elt>> terms;
  };
  // Rows over witness indices (A, B: the row says sum A w = B).
  struct Context {
    std::vector<Term> a;
    std::vector<Elt> b;
    Elt r;
    std::vector<Elt> s;
    std::vector<Elt> u;
    std::vector<Elt> terminal;
    // The pad's coefficient in a terminal operand's value, x_j = m_j -
    // PAD_SCALE P_j: one, or the linear terminal's challenge.
    Elt pad_scale;
  };

  const F &f;
  FieldRelation<F> rel;
  SkipDomain<F> dom;
  unsigned K = 0, D = 0;
  size_t rows = 0;  // instances
  Layout layout;
  std::vector<std::vector<unsigned>> products;
  std::vector<LigeroQuadraticConstraint> pad_quadratic;

  // The linear terminal (the header's): requested by LINEAR_TERMINAL and
  // run for a relation of degree D >= 2. Its pads after the terminal's are
  // p_D,1..p_D,D-1 (from layout.product, middle_pad) and p_top, one per
  // merged relation (rel.parts(), from top_pad).
  bool linear = false;
  // A test's cheating prover: it masks its terminal values as if the
  // linear terminal's challenge were zero (m_j = x_j), which the verifier,
  // whose challenge is never zero, must reject.
  bool test_zero_challenge = false;
  // The zerocheck point rho is drawn one coordinate per challenge point: the
  // point open before rho (a merged batch's gamma) closes, and each
  // coordinate's point closes after its draw (its write-back absorbed), so
  // the next coordinate's stream is keyed by a transcript that holds the
  // earlier ones. Soundness per round: with rho_1..rho_{i-1} fixed, the
  // claim sum_x eq(rho, x) Q(x) = 0 is, as a polynomial in the remaining
  // coordinates, nonzero for a violated relation, and linear in rho_i, so
  // it becomes the zero polynomial for at most one value of rho_i: error
  // 1 / |K| per coordinate, in place of logs / |K| for the point drawn in
  // one message. The prover sends nothing between the coordinates and
  // computes nothing more.
  bool coordinate_points = false;
  // The fewest eq weights per block; smaller only in op_counts.h's samples.
  size_t eq_min_block = EqWeights<F>::kMinBlock;
  // The verifier's claim in the multilinear rounds is the selector-free one
  // (rows_of): the claim after round i is the round polynomial's value at
  // s_i, with no factor eq(rho_l, s_l) of that round or an earlier one, and
  // the terminal check compares it with Q at the terminal operands as it
  // is. With g the implied round polynomial (c - rho_i sum_d q_d) + sum_d
  // q_d X^d, the weighted endpoint sum (1 - rho_i) g(0) + rho_i g(1) is the
  // claim c for every message, and c' = g(s_i); a false claim leaves a
  // nonzero difference of degree at most D with the true round polynomial,
  // so a round has at most D bad challenges, where the prefixed form has D
  // + 1 (at the root of eq(rho_i, .) its later claims are all zero). The
  // prover does not read the flag: its messages are the same.
  bool selector_free = false;

  MaskedFieldSkip(const F &field, FieldRelation<F> relation, size_t instances,
                  unsigned width, bool linear_terminal = false)
      : f(field), rel(std::move(relation)), K(rel.operands), D(rel.degree()),
        rows(instances) {
    linear = linear_terminal && D >= 2;
    dom = SkipDomain<F>(f, width, D);
    size_t n = 1;
    while (n * width < rows) {
      n *= 2;
      ++layout.logs;
    }
    layout.terminal = extra() + D * layout.logs;
    layout.product = layout.terminal + K;
    if (linear) {
      layout.count = top_pad() + rel.parts();
      return;
    }
    products = pad_monomials();
    layout.count = layout.product + products.size();
    for (size_t i = 0; i < products.size(); ++i) {
      const auto &m = products[i];
      std::vector<unsigned> prefix(m.begin(), m.end() - 1);
      const size_t x = prefix.size() == 1 ? layout.terminal + prefix[0]
                                          : layout.product + product_index(prefix);
      pad_quadratic.push_back({x, layout.terminal + m.back(), layout.product + i});
    }
  }

  unsigned width() const { return dom.width(); }
  size_t extra() const { return size_t(D - 1) * (dom.width() - 1); }
  size_t round_pad(size_t i, unsigned d) const { return extra() + D * i + d; }
  // The linear terminal's coefficients d_1..d_{D-1} (0 without it), their
  // masks' first pad and the first p_top.
  size_t middles() const { return linear ? D - 1 : 0; }
  size_t middle_pad(size_t k = 0) const { return layout.product + k; }
  size_t top_pad() const { return layout.product + middles(); }
  size_t message_elts() const {
    return extra() + D * layout.logs + middles() + K;
  }
  // The rows that may be nonzero, ceil(instances / w) of the 2^logs: the
  // rows after them are the zero padding. Their operands are zero and Q
  // has no constant term, so they add nothing to the skip values or a
  // round's sums, and a pair of them folds to zero. A count the batch's
  // shape fixes: public.
  size_t live_rows() const {
    // The full_rows test switch (test_switches.h): all 2^logs rows; the
    // live-row tests compare the two proofs byte for byte.
    if (test_switches().full_rows) return size_t(1) << layout.logs;
    return (rows + dom.width() - 1) / dom.width();
  }

  template <class RNG>
  void fill_pads(Elt *p, RNG &rng) const {
    for (size_t i = 0; i < layout.product; ++i) p[i] = rng.elt(f);
    if (linear) {
      // The pads are filled on the relation at unit scales (a merged
      // batch's layout skip): p_top,i = Q_i,D(p).
      for (const auto &g : rel.part_scale)
        check(g == f.one(), "the terminal's pads are filled at unit scales");
      for (size_t k = 0; k < middles(); ++k) p[middle_pad(k)] = rng.elt(f);
      for (size_t i = 0; i < rel.parts(); ++i)
        p[top_pad() + i] = top(p + layout.terminal, i);
      return;
    }
    for (size_t i = 0; i < products.size(); ++i) {
      const auto &q = pad_quadratic[i];
      p[q.z] = f.mulf(p[q.x], p[q.y]);
    }
  }

  // The prover on the field operands OPS[t][j], operand j of instance t
  // (t < rows); messages masked by PADS.
  template <class Hash>
  Proof prove(const std::vector<std::vector<Elt>> &ops,
              BasicTranscript<Hash> &ts, const Elt *pads) const {
    const FieldSkipOperands<F> first(ops);
    return prove(first, ts, pads);
  }

  // The prover: the first round from OPS (the operand type's evaluation),
  // then the rounds on the bound operands; messages masked by PADS. When
  // OPS binds ranges of rows (SkipOperands::binds_rows), the first
  // sumcheck round reads rows bound tile by tile and the tables are bound
  // already folded at its challenge: K tables of 2^logs / 2 entries, never
  // 2^logs, and the same messages. The bound tables are SCRATCH's when
  // given (prover_scratch.h), this call's own otherwise. The eq weights
  // are two factors of about sqrt(2^logs) entries each
  // (sumcheck/eq_weights.h), never a table of 2^logs.
  template <class Hash>
  Proof prove(const SkipOperands<F> &ops, BasicTranscript<Hash> &ts,
              const Elt *pads, BatchScratch<F> *scratch = nullptr) const {
    const size_t n = size_t(1) << layout.logs;
    size_t pad = 0;
    auto mask = [&](Elt &v) { f.add(v, pads[pad++]); };
    const std::vector<Elt> rho = draw_point(ts);
    BatchScratch<F> own;
    BatchScratch<F> &buf = scratch != nullptr ? *scratch : own;
    auto eq_scope = std::make_unique<profiling::Scope>("batch.eq_weights");
    EqWeights<F> e(f, layout.logs, rho.data(), eq_min_block);
    eq_scope.reset();
    Proof proof;
    {
      // The phase timers (util/prover_profile.h).
      profiling::Scope sc("batch.skip_values");
      proof.skip = ops.skip_values(*this, e);
    }
    check(proof.skip.size() == extra(), "skip values");
    for (auto &v : proof.skip) mask(v);
    ts.write(proof.skip.data(), 1, proof.skip.size(), f);
    const Elt rs = challenge(ts);
    std::vector<Table> &o = buf.bound;
    // Rounds: e holds eq(rho_{>i}, .) after dropping eq(rho_i, .).
    size_t m = n;
    if (m > 1) e.halve();
    // The tables' live rows; the rows after them are zero.
    size_t live = std::min(n, live_rows());
    if (m > 1 && ops.binds_rows()) {
      // The first round on the rows bound tile by tile, then the tables
      // bound and folded at its challenge in one pass: the same messages
      // and tables as binding whole tables and folding them.
      const size_t half = std::min(m / 2, (live + 1) / 2);
      const std::vector<Elt> basis = ops.row_basis(*this, rs);
      auto msg_scope =
          std::make_unique<profiling::Scope>("batch.rounds.message");
      std::vector<Elt> msg = bound_message(ops, basis, e, half);
      msg_scope.reset();
      for (auto &v : msg) mask(v);
      proof.rounds.push_back(msg);
      ts.write(msg.data(), 1, msg.size(), f);
      const Elt s = challenge(ts);
      {
        profiling::Scope bind_scope("batch.bind");
        bind_folded(ops, basis, s, half, m / 2, o);
      }
      if (m >= 4) e.halve();
      live = half;
      m /= 2;
    } else {
      profiling::Scope bind_scope("batch.bind");
      ops.bind_into(*this, rs, o);
      check(o.size() == K, "bound operands");
      // The live rows and one zero after them, which the rounds' pairs read
      // (index 2 half - 1 <= live), or all N.
      for (const auto &v : o)
        check(v.size() == (live < n ? live + 1 : n), "bound operand rows");
    }
    profiling::Scope rounds_scope("batch.rounds");
    while (m > 1) {
      // The pairs that read a live row; the pairs after them are zero.
      const size_t half = std::min(m / 2, (live + 1) / 2);
      auto msg_scope =
          std::make_unique<profiling::Scope>("batch.rounds.message");
      std::vector<Elt> msg = round_message(o, e, half);
      msg_scope.reset();
      for (auto &v : msg) mask(v);
      proof.rounds.push_back(msg);
      ts.write(msg.data(), 1, msg.size(), f);
      const Elt s = challenge(ts);
      profiling::Scope fold_scope("batch.rounds.fold");
      for (unsigned j = 0; j < K; ++j) fold(o[j], s, half, m / 2);
      if (m >= 4) e.halve();
      live = half;
      m /= 2;
    }
    for (unsigned j = 0; j < K; ++j) proof.terminal.push_back(o[j][0]);
    if (linear) {
      // d_k = E_k(x, p) - p_D,k, then m_j = x_j + r p_j.
      const Elt *const p = pads + layout.terminal;
      proof.cross = middle(proof.terminal.data(), p);
      for (size_t k = 0; k < middles(); ++k)
        f.sub(proof.cross[k], pads[middle_pad(k)]);
      write_middles(ts, proof.cross);
      Elt r = nonzero_challenge(ts);
      if (test_zero_challenge) r = f.zero();
      for (unsigned j = 0; j < K; ++j)
        f.add(proof.terminal[j], f.mulf(r, p[j]));
    } else {
      for (auto &v : proof.terminal) mask(v);
    }
    if (!buf.keep) release(o);
    return proof;
  }

  // One round's message, unmasked: the D sums over the pairs i < HALF.
  // Under a runner the pairs run in chunks (util/parallel.h), each chunk's
  // sums reduced and added in chunk order: the same field elements.
  template <class E>
  std::vector<Elt> round_message(const std::vector<Table> &o, const E &e,
                                 size_t half) const {
    const size_t grain = parallel::grain_for(half, parallel::kChunks);
    std::vector<std::vector<typename F::Accum>> part(
        parallel::chunks(half, grain), std::vector<typename F::Accum>(D));
    parallel::for_chunks(half, grain, [&](size_t b, size_t en) {
      std::vector<const Elt *> x(K);
      std::vector<typename F::Accum> blk;
      eq_blocks(e, b, en, [&](size_t s0, size_t s1, const Elt *we,
                              const Elt *hk) {
        for (unsigned j = 0; j < K; ++j) x[j] = o[j].data() + 2 * s0;
        block_sums(x.data(), we, s1 - s0, hk, blk, part[b / grain]);
      });
    });
    std::vector<Elt> msg(D, f.zero());
    for (const auto &acc : part)
      for (unsigned d = 0; d < D; ++d) f.add(msg[d], f.reduce(acc[d]));
    return msg;
  }

  // The pairs a bound tile holds (bound_message, bind_folded): K tables of
  // 2 kBindTile entries, 32 KB each in GF(2^128).
  static constexpr size_t kBindTile = 1024;

  // round_message's message on OPS' rows bound at BASIS tile by tile
  // (SkipOperands::bind_rows), the pairs i < HALF: the same sums.
  template <class E>
  std::vector<Elt> bound_message(const SkipOperands<F> &ops,
                                 const std::vector<Elt> &basis, const E &e,
                                 size_t half) const {
    const size_t grain = parallel::grain_for(half, parallel::kChunks);
    std::vector<std::vector<typename F::Accum>> part(
        parallel::chunks(half, grain), std::vector<typename F::Accum>(D));
    parallel::for_chunks(half, grain, [&](size_t b, size_t en) {
      std::vector<Elt> tile(size_t(K) * 2 * kBindTile);
      std::vector<Elt *> x(K);
      std::vector<const Elt *> y(K);
      std::vector<typename F::Accum> blk;
      for (unsigned j = 0; j < K; ++j) x[j] = tile.data() + j * 2 * kBindTile;
      for (size_t t = b; t < en; t += kBindTile) {
        const size_t te = std::min(en, t + kBindTile);
        ops.bind_rows(*this, basis, 2 * t, 2 * te, x.data());
        eq_blocks(e, t, te, [&](size_t s0, size_t s1, const Elt *we,
                                const Elt *hk) {
          for (unsigned j = 0; j < K; ++j)
            y[j] = tile.data() + j * 2 * kBindTile + 2 * (s0 - t);
          block_sums(y.data(), we, s1 - s0, hk, blk, part[b / grain]);
        });
      }
    });
    std::vector<Elt> msg(D, f.zero());
    for (const auto &acc : part)
      for (unsigned d = 0; d < D; ++d) f.add(msg[d], f.reduce(acc[d]));
    return msg;
  }

  // OPS' rows bound at BASIS and folded at S into O: K tables of M2
  // entries, entry i < HALF the fold of rows 2i and 2i + 1 (fold), the
  // entries from HALF on zero; O's tables keep their capacity.
  void bind_folded(const SkipOperands<F> &ops, const std::vector<Elt> &basis,
                   const Elt &s, size_t half, size_t m2,
                   std::vector<Table> &o) const {
    o.resize(K);
    std::vector<Elt *> out(K);
    for (unsigned j = 0; j < K; ++j) {
      o[j].resize(m2);
      out[j] = o[j].data();
    }
    parallel::for_chunks(m2, parallel::grain_for(m2, parallel::kChunks),
                         [&](size_t b, size_t en) {
      std::vector<Elt> tile(size_t(K) * 2 * kBindTile);
      std::vector<Elt *> x(K);
      for (unsigned j = 0; j < K; ++j) x[j] = tile.data() + j * 2 * kBindTile;
      const size_t fe = std::min(en, std::max(b, half));
      for (size_t t = b; t < fe; t += kBindTile) {
        const size_t te = std::min(fe, t + kBindTile);
        ops.bind_rows(*this, basis, 2 * t, 2 * te, x.data());
        for (unsigned j = 0; j < K; ++j) {
          const Elt *const src = x[j];
          Elt *const dst = out[j] + t;
          for (size_t i = 0; i < te - t; ++i)
            dst[i] = f.addf(src[2 * i],
                            f.mulf(s, f.subf(src[2 * i + 1], src[2 * i])));
        }
      }
      for (unsigned j = 0; j < K; ++j)
        std::fill(out[j] + fe, out[j] + en, f.zero());
    });
  }

  // The sums of the N pairs of operands X (operand j's row r at X[j][r])
  // under one block's weights W into ACC: with factor HK (eq_blocks), the
  // block's sums go to BLK first, then HK times each into ACC; without
  // one, straight into ACC.
  void block_sums(const Elt *const *x, const Elt *w, size_t n, const Elt *hk,
                  std::vector<typename F::Accum> &blk,
                  std::vector<typename F::Accum> &acc) const {
    if (hk == nullptr) {
      pair_sums(x, w, 0, n, acc);
      return;
    }
    blk.assign(D, typename F::Accum{});
    pair_sums(x, w, 0, n, blk);
    for (unsigned d = 0; d < D; ++d) f.mac(acc[d], *hk, f.reduce(blk[d]));
  }

  // The sums of the pairs BEGIN <= i < END of operands X (operand j's row
  // r at X[j][r]) under weights E, into ACC, by the relation's degree.
  void pair_sums(const Elt *const *x, const Elt *e, size_t begin, size_t end,
                 std::vector<typename F::Accum> &acc) const {
    if (D <= 2)
      quadratic_round_sums(x, e, begin, end, acc);
    else if (D <= 4)
      round_sums<4>(x, e, begin, end, acc);
    else
      round_sums<0>(x, e, begin, end, acc);
  }

  // Folds table V at S over its pairs i < HALF of M2 in place
  // (fold_pairs). Entry HALF, which the next round's last pair may read, is
  // the fold of two zero rows: zero. It is written after every pair, since
  // pair HALF / 2 reads it.
  void fold(Table &v, const Elt &s, size_t half, size_t m2) const {
    fold_pairs(f, v.data(), s, half, !test_switches().skip_pairs_off);
    if (half < m2) v[half] = f.zero();
  }

  // round_sums for Q of degree at most 2: per monomial c x y, q_1 gets
  // c (dx y0 + x0 dy) and q_2 gets c dx dy; per monomial c x, q_1 gets c dx.
  void quadratic_round_sums(const Elt *const *o, const Elt *e, size_t begin,
                            size_t end,
                            std::vector<typename F::Accum> &acc) const {
    std::vector<SkipQuadratic<F>> ms;
    for (const auto &mono : rel.monomials)
      ms.push_back({o[mono.ops[0]],
                    mono.ops.size() > 1 ? o[mono.ops[1]] : nullptr,
                    mono.coeff == f.one(), mono.coeff});
    const size_t from =
        test_switches().skip_pairs_off
            ? begin
            : SkipPairs<F>::quadratic(f, ms, e, D, begin, end, acc);
    for (size_t i = from; i < end; ++i) {
      Elt q1 = f.zero(), q2 = f.zero();
      for (const SkipQuadratic<F> &mm : ms) {
        const Elt x0 = mm.x[2 * i];
        const Elt dx = f.subf(mm.x[2 * i + 1], x0);
        if (mm.y == nullptr) {
          f.add(q1, mm.unit ? dx : f.mulf(mm.coeff, dx));
          continue;
        }
        const Elt y0 = mm.y[2 * i];
        const Elt dy = f.subf(mm.y[2 * i + 1], y0);
        Elt t1 = f.addf(f.mulf(dx, y0), f.mulf(x0, dy));
        Elt t2 = f.mulf(dx, dy);
        if (!mm.unit) {
          f.mul(t1, mm.coeff);
          f.mul(t2, mm.coeff);
        }
        f.add(q1, t1);
        f.add(q2, t2);
      }
      f.mac(acc[0], e[i], q1);
      if (D == 2) f.mac(acc[1], e[i], q2);
    }
  }

  // One round's sums: ACC[d - 1] += e_i q_d over the pairs BEGIN <= i <
  // END, where q(X) = Q(x0 + X dx) on the operands' rows 2i and 2i + 1
  // (q_0 is not sent). DM > 0 bounds the degree at compile time
  // (fixed-size buffers); DM = 0 is any degree.
  template <unsigned DM>
  void round_sums(const Elt *const *o, const Elt *e, size_t begin,
                  size_t end, std::vector<typename F::Accum> &acc) const {
    constexpr size_t kBuf = DM > 0 ? DM + 1 : 1;
    using Buf = std::conditional_t<(DM > 0), std::array<Elt, kBuf>,
                                   std::vector<Elt>>;
    // The monomials with their operands' rows; coefficient one skips its
    // scaling.
    struct Mono {
      std::vector<const Elt *> x;
      bool unit;
      Elt coeff;
    };
    std::vector<Mono> ms;
    for (const auto &mono : rel.monomials) {
      Mono mm{{}, mono.coeff == f.one(), mono.coeff};
      for (unsigned j : mono.ops) mm.x.push_back(o[j]);
      ms.push_back(std::move(mm));
    }
    Buf q, p;
    if constexpr (DM == 0) {
      q.resize(D + 1);
      p.resize(D + 1);
    }
    for (size_t i = begin; i < end; ++i) {
      for (unsigned d = 1; d <= D; ++d) q[d] = f.zero();
      for (const Mono &mm : ms) {
        const size_t deg = mm.x.size();
        {
          const Elt x0 = mm.x[0][2 * i];
          const Elt dx = f.subf(mm.x[0][2 * i + 1], x0);
          p[0] = mm.unit ? x0 : f.mulf(mm.coeff, x0);
          p[1] = mm.unit ? dx : f.mulf(mm.coeff, dx);
        }
        for (size_t t = 1; t < deg; ++t) {
          const Elt x0 = mm.x[t][2 * i];
          const Elt dx = f.subf(mm.x[t][2 * i + 1], x0);
          p[t + 1] = f.mulf(p[t], dx);
          for (size_t d = t; d >= 1; --d) {
            p[d] = f.mulf(p[d], x0);
            f.add(p[d], f.mulf(p[d - 1], dx));
          }
          if (t + 1 < deg) p[0] = f.mulf(p[0], x0);
        }
        for (size_t d = 1; d <= deg; ++d) f.add(q[d], p[d]);
      }
      for (unsigned d = 0; d < D; ++d) f.mac(acc[d], e[i], q[d + 1]);
    }
  }

  // Replays the transcript and emits the terminal check row over the pads
  // at witness index BASE + pad; draws u after the terminal values.
  template <class Hash>
  Context rows_of(const Proof &proof, BasicTranscript<Hash> &ts,
                  size_t base) const {
    Context ctx;
    const unsigned w = dom.width();
    const std::vector<Elt> rho = draw_point(ts);
    ts.write(proof.skip.data(), 1, proof.skip.size(), f);
    ctx.r = challenge(ts);
    const auto l = dom.basis(f, dom.points(), ctx.r);
    Expr claim{f.zero(), {}};
    for (size_t j = 0; j < proof.skip.size(); ++j)
      add(claim, message(proof.skip[j], base + j), l[w + j]);
    if (selector_free) {
      // claim = q0 + rho_i sum_d q_d fixes q0; the next claim is
      //   claim + sum_d (s^d - rho_i) q_d.
      for (size_t i = 0; i < layout.logs; ++i) {
        const auto &q = proof.rounds[i];
        ts.write(q.data(), 1, q.size(), f);
        const Elt s = challenge(ts);
        ctx.s.push_back(s);
        Elt sd = f.one();
        for (unsigned d = 0; d < D; ++d) {
          f.mul(sd, s);
          add(claim, message(q[d], base + round_pad(i, d)),
              f.subf(sd, rho[i]));
        }
      }
      Expr last = claim;
      if (linear) {
        // claim - (Q(m) - sum_k r^k (d_k + p_D,k) - r^D p_top) = 0.
        linear_check(proof, ts, ctx, last, base, f.one());
      } else {
        // claim - Q(m - P) = 0.
        ctx.pad_scale = f.one();
        add(last, terminal_expr(proof.terminal, base), f.mone());
      }
      row(ctx, last);
      ts.write(proof.terminal.data(), 1, K, f);
      ctx.terminal = proof.terminal;
      for (unsigned j = 0; j < K; ++j) ctx.u.push_back(challenge(ts));
      return ctx;
    }
    // claim = prefix (q0 + rho_i sum_d q_d) fixes q0; the next claim is
    //   eq_i(s) claim + prefix eq_i(s) sum_d (s^d - rho_i) q_d.
    Elt prefix = f.one();
    for (size_t i = 0; i < layout.logs; ++i) {
      const auto &q = proof.rounds[i];
      ts.write(q.data(), 1, q.size(), f);
      const Elt s = challenge(ts);
      ctx.s.push_back(s);
      const Elt eq_i = eq(rho[i], s);
      f.mul(prefix, eq_i);
      Expr next{f.zero(), {}};
      add(next, claim, eq_i);
      Elt sd = f.one();
      for (unsigned d = 0; d < D; ++d) {
        f.mul(sd, s);
        add(next, message(q[d], base + round_pad(i, d)),
            f.mulf(prefix, f.subf(sd, rho[i])));
      }
      claim = next;
    }
    Expr last = claim;
    if (linear) {
      // claim - prefix (Q(m) - sum_k r^k (d_k + p_D,k) - r^D p_top) = 0.
      linear_check(proof, ts, ctx, last, base, prefix);
    } else {
      // claim - prefix Q(m - P) = 0.
      ctx.pad_scale = f.one();
      add(last, terminal_expr(proof.terminal, base), f.negf(prefix));
    }
    row(ctx, last);
    ts.write(proof.terminal.data(), 1, K, f);
    ctx.terminal = proof.terminal;
    for (unsigned j = 0; j < K; ++j) ctx.u.push_back(challenge(ts));
    return ctx;
  }

  // Instance weights of the opening: eq(s, r) L_z(r_skip) for t = r w + z.
  // A parallel::Buffer (the verification's workspace), every entry written.
  parallel::Buffer<Elt> instance_weights(const Context &ctx) const {
    const unsigned w = dom.width();
    const size_t n = size_t(1) << layout.logs;
    Eqs<F> eqs(layout.logs, n, ctx.s.data(), f);
    const auto lr = dom.basis(f, w, ctx.r);
    parallel::Buffer<Elt> out(rows);
    for (size_t t = 0; t < rows; ++t)
      out[t] = f.mulf(eqs.at(t / w), lr[t % w]);
    return out;
  }

  // The opening row: sum_c A_c W_c + sum_j u_j P_j = sum_j u_j m_j - CONSTANT.
  // Appends its sparse pad terms and right-hand side; its dense part (A)
  // is the caller's form.
  void opening_row(Context &ctx, const Elt &constant, size_t base) const {
    Expr e{f.negf(constant), {}};
    for (unsigned j = 0; j < K; ++j)
      add(e, terminal_value(ctx, j, base), ctx.u[j]);
    // e = sum u_j (m_j - c P_j) - constant = A.W, c the pads' scale; as a
    // row, the pads move to the left: A.W + sum u_j c P_j = sum u_j m_j -
    // constant.
    for (auto &t : e.terms) t.second = f.negf(t.second);
    for (auto t : e.terms) ctx.a.push_back({ctx.b.size(), t.first, t.second});
    ctx.b.push_back(e.known);
  }

  template <class Hash>
  Elt challenge(BasicTranscript<Hash> &t) const {
    return f.sample([&](size_t n, uint8_t *b) { t.bytes(b, n); });
  }
  // The zerocheck point rho, layout.logs coordinates: at one challenge
  // point, or one point per coordinate (coordinate_points).
  template <class Hash>
  std::vector<Elt> draw_point(BasicTranscript<Hash> &t) const {
    std::vector<Elt> rho(layout.logs);
    if (coordinate_points) t.close_open_point();
    for (auto &x : rho) {
      x = challenge(t);
      if (coordinate_points) t.close_open_point();
    }
    return rho;
  }
  // The first nonzero element DRAW returns: of uniform field elements, one
  // uniform in the field without zero.
  template <class Draw>
  static Elt first_nonzero(const F &f, Draw &&draw) {
    Elt r = draw();
    while (r == f.zero()) r = draw();
    return r;
  }
  // A challenge uniform in the field without zero, by rejection: whole
  // field draws on consecutive bytes of T's open challenge point (no write
  // falls between the attempts), drawn again while zero. The attempts are
  // bounded by the point's stream budget: the read that passes it marks T
  // exhausted, the sampler stops, and the proof is refused by the prover
  // and rejected by the verifier (gordiehowe/system.h), whatever the
  // element returned. There is no fallback element.
  template <class Hash>
  Elt nonzero_challenge(BasicTranscript<Hash> &t) const {
    Elt r = challenge(t);
    while (r == f.zero() && !t.exhausted()) r = challenge(t);
    return r;
  }
  // Terminal operand j's value x_j = m_j - c P_j as an expression over its
  // pad (CTX.pad_scale the scale c).
  Expr terminal_value(const Context &ctx, unsigned j, size_t base) const {
    return Expr{ctx.terminal[j],
                {{base + layout.terminal + j, f.negf(ctx.pad_scale)}}};
  }
  // The linear terminal's middle coefficients E_1(x, p)..E_{D-1}(x, p),
  // those of r^1..r^{D-1} in Q(x + r p): per monomial c prod_t x_{a_t}, the
  // coefficients of c prod_t (x_{a_t} + r p_{a_t}), expanded one factor at a
  // time. A monomial of degree e < D adds to E_1..E_e (its E_e is its own
  // top part, c prod_t p_{a_t}).
  std::vector<Elt> middle(const Elt *x, const Elt *p) const {
    std::vector<Elt> out(middles(), f.zero());
    // c[k]: the coefficient of r^k of the factors expanded so far.
    std::vector<Elt> c(D + 1);
    for (const auto &m : rel.monomials) {
      c[0] = m.coeff;
      size_t e = 0;
      for (unsigned a : m.ops) {
        c[e + 1] = f.mulf(c[e], p[a]);
        for (size_t k = e; k >= 1; --k)
          c[k] = f.addf(f.mulf(c[k], x[a]), f.mulf(c[k - 1], p[a]));
        f.mul(c[0], x[a]);
        ++e;
      }
      for (size_t k = 1; k <= e && k < D; ++k) f.add(out[k - 1], c[k]);
    }
    return out;
  }
  // The part of degree D of merged relation I (of Q itself when it merges
  // none) at the pads, with the relation's coefficients as they are: the
  // honest p_top,i when the scales are one.
  Elt top(const Elt *p, size_t i = 0) const {
    Elt e = f.zero();
    for (size_t k = 0; k < rel.monomials.size(); ++k) {
      const auto &m = rel.monomials[k];
      if (m.ops.size() != D) continue;
      if (!rel.part.empty() && rel.part[k] != i) continue;
      Elt t = m.coeff;
      for (unsigned a : m.ops) f.mul(t, p[a]);
      f.add(e, t);
    }
    return e;
  }

 private:
  // The linear terminal's d_1..d_{D-1} into the transcript, one field
  // element each in order.
  template <class Hash>
  void write_middles(BasicTranscript<Hash> &ts,
                     const std::vector<Elt> &d) const {
    check(d.size() == middles(), "linear terminal: D - 1 coefficients");
    for (const Elt &x : d) ts.write(x, f);
  }
  // The linear terminal's check on LAST, the claim: replays d and draws r,
  // then LAST -= PREFIX (Q(m) - sum_k r^k (d_k + p_D,k) - r^D p_top), PREFIX
  // one in the selector-free form.
  template <class Hash>
  void linear_check(const Proof &proof, BasicTranscript<Hash> &ts,
                    Context &ctx, Expr &last, size_t base,
                    const Elt &prefix) const {
    write_middles(ts, proof.cross);
    const Elt r = nonzero_challenge(ts);
    ctx.pad_scale = r;
    f.sub(last.known, f.mulf(prefix, rel.eval(f, proof.terminal.data())));
    // power: prefix r^k.
    Elt power = f.mulf(prefix, r);
    for (size_t k = 0; k < middles(); ++k) {
      f.add(last.known, f.mulf(power, proof.cross[k]));
      last.terms.push_back({base + middle_pad(k), power});
      f.mul(power, r);
    }
    top_terms(last, base, power);
  }
  // The terminal row's terms on the pads p_top,i: COEF times the scale of
  // each merged relation (COEF on the one p_top without a merge).
  void top_terms(Expr &last, size_t base, const Elt &coef) const {
    for (size_t i = 0; i < rel.parts(); ++i)
      last.terms.push_back(
          {base + top_pad() + i,
           rel.part_scale.empty() ? coef : f.mulf(coef, rel.part_scale[i])});
  }
  Elt eq(const Elt &rho, const Elt &x) const {
    // 1 - rho - x + 2 rho x
    Elt v = f.subf(f.subf(f.one(), rho), x);
    const Elt rx = f.mulf(rho, x);
    return f.addf(v, f.addf(rx, rx));
  }
  // Q(m - P) as an expression over the pads and their products.
  Expr terminal_expr(const std::vector<Elt> &m, size_t base) const {
    std::map<std::vector<unsigned>, Elt> coef;
    for (const auto &mono : rel.monomials) {
      const auto &fs = mono.ops;
      for (size_t mask = 0; mask < (size_t(1) << fs.size()); ++mask) {
        Elt c = mono.coeff;
        std::vector<unsigned> pads;
        for (size_t t = 0; t < fs.size(); ++t) {
          if ((mask >> t) & 1) {
            pads.push_back(fs[t]);
            c = f.negf(c);
          } else {
            f.mul(c, m[fs[t]]);
          }
        }
        std::sort(pads.begin(), pads.end());
        auto it = coef.find(pads);
        if (it == coef.end())
          coef.emplace(pads, c);
        else
          f.add(it->second, c);
      }
    }
    Expr e{f.zero(), {}};
    for (const auto &[pads, c] : coef) {
      if (pads.empty()) {
        f.add(e.known, c);
        continue;
      }
      const size_t at = pads.size() == 1 ? layout.terminal + pads[0]
                                         : layout.product + product_index(pads);
      e.terms.push_back({base + at, c});
    }
    return e;
  }
  // The products' order: by size, then lexicographic.
  static bool product_less(const std::vector<unsigned> &a,
                           const std::vector<unsigned> &b) {
    return a.size() != b.size() ? a.size() < b.size() : a < b;
  }
  // The multisets of at least two operands that divide a monomial, each
  // once and sorted, in product_less's order. A product's prefix is again
  // one of them, so each has a quadratic constraint (the constructor).
  std::vector<std::vector<unsigned>> pad_monomials() const {
    std::vector<std::vector<unsigned>> out;
    for (const auto &mono : rel.monomials) {
      std::vector<unsigned> fs = mono.ops;
      std::sort(fs.begin(), fs.end());
      // Its divisors, each once: one operand's powers at a time.
      std::vector<std::vector<unsigned>> divisors(1);
      for (size_t i = 0, j; i < fs.size(); i = j) {
        j = size_t(std::upper_bound(fs.begin(), fs.end(), fs[i]) - fs.begin());
        const size_t n = divisors.size();
        for (size_t k = 0; k < n; ++k) {
          std::vector<unsigned> d = divisors[k];
          for (size_t power = i; power < j; ++power) {
            d.push_back(fs[i]);
            divisors.push_back(d);
          }
        }
      }
      for (auto &d : divisors)
        if (d.size() >= 2) out.push_back(std::move(d));
    }
    std::sort(out.begin(), out.end(), product_less);
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
  }
  size_t product_index(const std::vector<unsigned> &m) const {
    const auto it =
        std::lower_bound(products.begin(), products.end(), m, product_less);
    check(it != products.end() && *it == m, "pad monomial");
    return size_t(it - products.begin());
  }
  void add(Expr &dst, const Expr &src, const Elt &factor) const {
    f.add(dst.known, f.mulf(factor, src.known));
    for (auto t : src.terms) dst.terms.push_back({t.first, f.mulf(factor, t.second)});
  }
  Expr message(const Elt &x, size_t at) const {
    // The unmasked value x - P.
    return Expr{x, {{at, f.mone()}}};
  }
  // A row from an expression that must vanish: sum terms w = -known.
  void row(Context &c, const Expr &e) const {
    for (auto t : e.terms) c.a.push_back({c.b.size(), t.first, t.second});
    c.b.push_back(f.negf(e.known));
  }
};

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_FIELD_SKIP_H_
