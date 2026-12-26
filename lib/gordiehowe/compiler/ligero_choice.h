// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the Ligero parameters of a tableau from the per-round target.
//
// The round errors are those of the paper's Ligero lemma (lem:ligero,
// sections/be-commitment.tex) at an agreement threshold A, k <= A <= N, with
// rho repetitions of the low-degree test (LigeroMode::ldt_reps):
//
//   commit   (B / (|K| - 1))^rho    B the line certificate's exceptional count
//   test     1 / |K| (split masks), l / |K| (untested masks)
//   column   ((A-1)_t + (m)_t + s (k-1)_t) / (N)_t
//            m = 2k - 1 (split masks) or the Johnson agreement a (untested)
//            s = 1 when the tableau has subfield rows
//
// the Lean's TreeLayout.Masking.bounds (formal/GordieHowe/ProofSystem/
// Ligero/MaskRow/Layout.lean) with the joint subfield term
// (Numbers.proofError). Untested masks take the Lean's
// UntestedMaskRow.Parameters at a = johnsonAgreement N (2k - 2) and
// l = listBound N (2k - 2) a (MaskedConstraintList.lean), and need
// a + 1 <= N and N (2k - 2) < (a + 1)^2.
//
// and the parameters follow this rule:
//   1. A_lo is the least A >= max(k, isqrt(N (k-1))) whose least
//      certificate count B meets the commit round at 2^-s, i.e.
//      B^rho 2^s <= (|K| - 1)^rho;
//   2. t is the least t whose column round at A_lo meets 2^-s;
//   3. at that t, A in [A_lo, A_hi] minimizes max(commit, column).
//
// Each challenge is charged its own error (the paper's thm:backend(2); the
// Lean's FieldRoundsLe, formal/GordieHowe/ProofSystem/Program/
// FieldDomain.lean, and fieldForkError_le, FieldFJ.lean): every round is
// checked against 2^-s on its own, and no other round's error is added to
// the column round. The rounds this choice meets are the commit, the test
// and the column; the domain's masked inner-product rounds (its batches
// summed, each GKR round, the packing combinations) are checked apart, in
// compiled_domain.h's check_own_rounds, which also checks the phases.
// B is the least count of the unique-decoding certificate (BCIKS20: B = N
// when A >= N - floor((N-k)/2)) and the weighted Johnson certificates
// (DKT26, ArkLib's IsJohnsonWeightedCertificate) with 1 <= m <= 120 and
// 1 <= Bj <= min(250, 2D + 1, floor((mA - 1)/D)), D = k - 1.
//
// The search returns the certificate the
// enumeration of that space returns (best_line_exhaustive: the least count,
// the first in (m, Bj) order to reach it) without visiting all of it. A
// count grows with Bj and h, so a certificate's least count at h = Bj bounds
// every larger Bj: line_search stops Bj once that bound exceeds the best
// count so far (or the commit budget), and admits a certificate by
// comparing products, with no 128-bit division. Every weighted count
// exceeds N, so at unique decoding it visits nothing. Where a weighted
// count could reach 2^62 (at thresholds A just above a certificate's slope
// root, for large N; random tableaux reach counts above 2^64 from N near
// 8 * 10^5) the enumeration's 64-bit cast could wrap, and line_search
// enumerates instead (line_bounds_hold). A_lo's walk asks only whether
// some count meets the budget, and stops at the first that does. Step 3
// stops at the first A whose column round reaches the best max: the
// computed column round does not fall as A grows.
//
// Masking: this choice solves one masking; compiled_domain.h's size search
// takes the one of the smaller predicted proof, split masks on a tie
// (split masks need 2t <= k).
//
// The polynomial opening test (LigeroMasking::kPolynomial, ligero/
// ligero_param.h) has its own rounds and rule, choose_polynomial below.
//
// The column round is compared in long double: each falling-factorial ratio
// is a product of t <= N factors below one, with relative error far below
// the factor (A/N or 1 + t/A) between neighbouring t or A. The commit and
// test rounds are compared exactly against floor((|K| - 1)/2^s) and
// floor(|K|/2^s).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_LIGERO_CHOICE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_LIGERO_CHOICE_H_

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <map>
#include <mutex>
#include <optional>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "ligero/ligero_param.h"
#include "sumcheck/circuit_id.h"

namespace proofs::gordiehowe::compiler {

// A natural number as little-endian 64-bit limbs: the order of a field.
struct FieldOrder {
  std::vector<uint64_t> limbs;

  static FieldOrder of_u64(uint64_t x) { return FieldOrder{{x}}; }
  // P^D.
  static FieldOrder power(uint64_t p, uint64_t d) {
    FieldOrder r = of_u64(1);
    for (uint64_t i = 0; i < d; ++i) r = r.times(p);
    return r;
  }
  FieldOrder times(uint64_t x) const {
    FieldOrder r;
    unsigned __int128 carry = 0;
    for (uint64_t l : limbs) {
      const unsigned __int128 v = (unsigned __int128)l * x + carry;
      r.limbs.push_back(uint64_t(v));
      carry = v >> 64;
    }
    if (carry != 0) r.limbs.push_back(uint64_t(carry));
    return r;
  }
  FieldOrder minus_one() const {
    FieldOrder r = *this;
    for (auto &l : r.limbs)
      if (l-- != 0) break;
    return r;
  }
  // floor(x / 2^s), saturated at UINT64_MAX.
  uint64_t shifted(size_t s) const {
    const size_t q = s / 64, b = s % 64;
    std::vector<uint64_t> r;
    for (size_t i = q; i < limbs.size(); ++i) {
      uint64_t v = limbs[i] >> b;
      if (b != 0 && i + 1 < limbs.size()) v |= limbs[i + 1] << (64 - b);
      r.push_back(v);
    }
    for (size_t i = 1; i < r.size(); ++i)
      if (r[i] != 0) return UINT64_MAX;
    return r.empty() ? 0 : r[0];
  }
  double log2() const {
    double r = 0;
    for (size_t i = limbs.size(); i-- > 0;)
      r = r * 18446744073709551616.0 + double(limbs[i]);
    return std::log2(r);
  }
  FieldOrder times(const FieldOrder &o) const {
    FieldOrder r;
    r.limbs.assign(limbs.size() + o.limbs.size(), 0);
    for (size_t i = 0; i < limbs.size(); ++i) {
      unsigned __int128 carry = 0;
      for (size_t j = 0; j < o.limbs.size(); ++j) {
        const unsigned __int128 v =
            (unsigned __int128)limbs[i] * o.limbs[j] + r.limbs[i + j] + carry;
        r.limbs[i + j] = uint64_t(v);
        carry = v >> 64;
      }
      r.limbs[i + o.limbs.size()] = uint64_t(carry);
    }
    return r;
  }
  FieldOrder pow(size_t e) const {
    FieldOrder r = of_u64(1);
    for (size_t i = 0; i < e; ++i) r = r.times(*this);
    return r;
  }
  // x 2^s.
  FieldOrder shl(size_t s) const {
    FieldOrder r;
    r.limbs.assign(limbs.size() + s / 64 + 1, 0);
    for (size_t i = 0; i < limbs.size(); ++i) {
      const unsigned __int128 v = (unsigned __int128)limbs[i] << (s % 64);
      r.limbs[i + s / 64] |= uint64_t(v);
      r.limbs[i + s / 64 + 1] |= uint64_t(v >> 64);
    }
    return r;
  }
  // *this + o.
  FieldOrder plus(const FieldOrder &o) const {
    FieldOrder r;
    const size_t n = std::max(limbs.size(), o.limbs.size());
    unsigned __int128 carry = 0;
    for (size_t i = 0; i < n; ++i) {
      carry += i < limbs.size() ? limbs[i] : 0;
      carry += i < o.limbs.size() ? o.limbs[i] : 0;
      r.limbs.push_back(uint64_t(carry));
      carry >>= 64;
    }
    if (carry != 0) r.limbs.push_back(uint64_t(carry));
    return r;
  }
  // floor(*this / x), x > 0.
  FieldOrder div_small(uint64_t x) const {
    FieldOrder r;
    r.limbs.assign(limbs.size(), 0);
    unsigned __int128 rem = 0;
    for (size_t i = limbs.size(); i-- > 0;) {
      const unsigned __int128 v = (rem << 64) | limbs[i];
      r.limbs[i] = uint64_t(v / x);
      rem = v % x;
    }
    while (r.limbs.size() > 1 && r.limbs.back() == 0) r.limbs.pop_back();
    return r;
  }
  // log2 of a number of any size (log2() above overflows past 2^1024): from
  // its top 128 bits.
  double log2_wide() const {
    size_t top = limbs.size();
    while (top > 0 && limbs[top - 1] == 0) --top;
    if (top == 0) return -INFINITY;
    const double hi = double(limbs[top - 1]);
    const double lo = top >= 2 ? double(limbs[top - 2]) : 0;
    return std::log2(hi * 18446744073709551616.0 + lo) +
           64.0 * (double(top) - 2);
  }
  // *this <= o.
  bool le(const FieldOrder &o) const {
    const size_t n = std::max(limbs.size(), o.limbs.size());
    for (size_t i = n; i-- > 0;) {
      const uint64_t a = i < limbs.size() ? limbs[i] : 0;
      const uint64_t b = i < o.limbs.size() ? o.limbs[i] : 0;
      if (a != b) return a < b;
    }
    return true;
  }
  // The number in decimal.
  std::string decimal() const {
    FieldOrder x = *this;
    std::string out;
    auto zero = [](const FieldOrder &y) {
      for (uint64_t l : y.limbs)
        if (l != 0) return false;
      return true;
    };
    while (!zero(x)) {
      unsigned __int128 rem = 0;
      for (size_t i = x.limbs.size(); i-- > 0;) {
        const unsigned __int128 v = (rem << 64) | x.limbs[i];
        x.limbs[i] = uint64_t(v / 10);
        rem = v % 10;
      }
      out.insert(out.begin(), char('0' + int(rem)));
    }
    return out.empty() ? "0" : out;
  }
};

// The largest B (at most UINT64_MAX) with (B / X)^REPS <= 2^-(HALF/2),
// exactly: B^REPS 2^(HALF/2) <= X^REPS for an even HALF, and B^(2 REPS)
// 2^HALF <= X^(2 REPS) for an odd one (a target of a whole number of bits
// and a half).  One repetition at a whole target: floor(X / 2^(HALF/2)),
// saturated.
inline uint64_t power_budget(const FieldOrder &x, size_t half, size_t reps) {
  if (half % 2 == 0 && reps == 1) return x.shifted(half / 2);
  const size_t e = half % 2 == 0 ? reps : 2 * reps;
  const size_t sh = half % 2 == 0 ? half / 2 : half;
  const FieldOrder rhs = x.pow(e);
  auto ok = [&](uint64_t b) {
    return FieldOrder::of_u64(b).pow(e).shl(sh).le(rhs);
  };
  uint64_t lo = 0, hi = UINT64_MAX;
  if (ok(hi)) return hi;
  while (hi - lo > 1) {
    const uint64_t mid = lo + (hi - lo) / 2;
    if (ok(mid))
      lo = mid;
    else
      hi = mid;
  }
  return lo;
}

// Whether N / (|K| - U) <= (N + 1) / |K|, that is (N + 1) U <= |K|: an
// event of numerator N for a challenge drawn outside a set of U elements,
// read as a numerator over |K|.
inline bool excluded_within_unit(const FieldOrder &order, uint64_t n,
                                 uint64_t u) {
  if (n == UINT64_MAX) return false;
  return FieldOrder::of_u64(n + 1).times(u).le(order);
}

// The largest B (at most UINT64_MAX) with (B / (|K| - 1))^REPS <= G / |K|,
// exactly: B^REPS |K| <= G (|K| - 1)^REPS (the commit budget at the target
// G/|K| of a fallback domain, compiled_domain.h's choose_tableau).
inline uint64_t ratio_budget(const FieldOrder &order, uint64_t g,
                             size_t reps) {
  const FieldOrder rhs = order.minus_one().pow(reps).times(g);
  auto ok = [&](uint64_t b) {
    return FieldOrder::of_u64(b).pow(reps).times(order).le(rhs);
  };
  uint64_t lo = 0, hi = UINT64_MAX;
  if (ok(hi)) return hi;
  while (hi - lo > 1) {
    const uint64_t mid = lo + (hi - lo) / 2;
    if (ok(mid))
      lo = mid;
    else
      hi = mid;
  }
  return lo;
}

// A per-round target eps as an exact number: a half-bit rung 2^-(HALF / 2)
// when NUM is zero, and the rational NUM / DEN otherwise (the last rung, "NUM
// over the challenge set": DEN is one less than the smallest field among a
// system's domains, DomainImpl::round_goal, and HALF then names the largest
// half-bit rung that is no smaller, for the estimates that read half bits).
// A round of error X / Y, X bad challenges of a challenge set of Y, meets
// the target when X / Y <= eps, compared in integers.
struct RoundGoal {
  size_t half = 0;
  uint64_t num = 0;
  FieldOrder den;
  // (X / Y)^POWER <= eps.
  bool meets(const FieldOrder &x, const FieldOrder &y, size_t power) const {
    // X^POWER DEN <= NUM Y^POWER.
    if (num != 0) return x.pow(power).times(den).le(y.pow(power).times(num));
    // X^(2 POWER) 2^HALF <= Y^(2 POWER).
    return x.pow(2 * power).shl(half).le(y.pow(2 * power));
  }
  // The largest B (at most UINT64_MAX) with B / SET <= eps: the numerator a
  // round over a challenge set of SET elements may have.
  uint64_t budget(const FieldOrder &set) const {
    if (num == 0) return power_budget(set, half, 1);
    auto ok = [&](uint64_t b) { return meets(FieldOrder::of_u64(b), set, 1); };
    uint64_t lo = 0, hi = UINT64_MAX;
    if (ok(hi)) return hi;
    while (hi - lo > 1) {
      const uint64_t mid = lo + (hi - lo) / 2;
      if (ok(mid))
        lo = mid;
      else
        hi = mid;
    }
    return lo;
  }
  // The largest h with 2^-(h / 2) >= NUM / DEN: NUM^2 2^h <= DEN^2.
  static size_t half_below(uint64_t num, const FieldOrder &den) {
    const FieldOrder n2 = FieldOrder::of_u64(num).pow(2), d2 = den.pow(2);
    size_t h = 0;
    while (n2.shl(h + 1).le(d2)) ++h;
    return h;
  }
  // -log2 eps.
  double bits() const {
    return num == 0 ? double(half) / 2 : den.log2() - std::log2(double(num));
  }
  std::string str() const {
    if (num == 0)
      return "2^-" + std::to_string(half / 2) + (half % 2 ? ".5" : "");
    return std::to_string(num) + "/(M - 1), M the smallest field of the "
           "system's domains (" + std::to_string(num) + "/" + den.decimal() +
           ")";
  }
};

// The commit round's budget at REPS repetitions and the target 2^-s: the
// largest count B with B^REPS 2^s <= (|K| - 1)^REPS, i.e. (B / (|K| -
// 1))^REPS <= 2^-s.  One repetition: floor((|K| - 1) / 2^s), saturated.
inline uint64_t commit_budget(const FieldOrder &order, size_t s, size_t reps) {
  return power_budget(order.minus_one(), 2 * s, reps);
}

// A line certificate at threshold A: its exceptional count, and either
// unique decoding or the weighted Johnson parameters (m, Bj, H).
struct LineCertificate {
  uint64_t count = 0;
  bool unique_decoding = false;
  uint64_t m = 0, bj = 0, h = 0;
  std::string name() const {
    if (unique_decoding) return "unique decoding";
    return "weighted Johnson (m, Bj, H) = (" + std::to_string(m) + ", " +
           std::to_string(bj) + ", " + std::to_string(h) + ")";
  }
};

// The parameters of one tableau (N, k) at the per-round target 2^-s: the
// opened columns, the masking, the low-degree repetitions, the agreement
// threshold and its certificate, the untested masks' agreement a (0 with
// split masks), and each round's -log2 (commit: all REPS repetitions).
struct LigeroChoice {
  size_t N = 0, k = 0, t = 0;
  LigeroMasking masking = LigeroMasking::kSplit;
  size_t reps = 1;
  // The profile's target, in half bits, and whether the tableau is the
  // fallback (compiled_domain.h's choose_tableau): one of the domain's own
  // rounds besides Ligero's exceeds the profile's target, and the tableau
  // is planned at the largest of them, GOAL_NUM/|K| (IP_BITS = -log2 of
  // it); GOAL_NUM is 0 otherwise.
  size_t half = 0;
  bool fallback = false;
  uint64_t goal_num = 0;
  double ip_bits = 0;
  // The agreement threshold, and the untested masks' agreement a and list
  // size l (0 with split masks).
  size_t A = 0, a = 0, l = 0;
  LineCertificate cert;
  double commit = 0, test = 0, column = 0;
  // The polynomial opening test (masking kPolynomial, choose_polynomial):
  // the batching degree S; A is then the agreement cutoff and L the bound
  // on the systems of capacity at least A, REPS the batching round's
  // repetitions, CERT unused, and COMMIT, TEST and COLUMN the batching, the
  // constraint and the column round's -log2.
  size_t s = 0;
  // The evaluation test (LigeroMode::poly_evaluation): one repetition, no
  // bound on the systems (L = 0), A the cutoff k + 2s + 1, COMMIT the
  // batching round's -log2 (mu alone), TEST that of the largest of the
  // rounds between the batching and the column round (EVAL_ROUNDS sumcheck
  // rounds over the k - t witness positions, the first at 2 / (|K| - 1)
  // when EVAL_FIRST_RESTRICTED, k - t no power of two, and the others at
  // 2 / |K|; gamma with alphal at 2 / |K|, rho at 1 / |K|), and COLUMN the
  // column round's.
  bool evaluation = false;
  size_t eval_rounds = 0;
  bool eval_first_restricted = false;
  // The evaluation test's column-round grind w (LigeroMode::grind_bits; 0:
  // none): the column round's charged error is its bound times 2^-w, which
  // COLUMN (its -log2) includes.
  unsigned grind_bits = 0;
};
// Its fields for a runtime file (state_io.h).
template <class A>
void state_fields(A &a, LineCertificate &x) {
  a(x.count, x.unique_decoding, x.m, x.bj, x.h);
}
template <class A>
void state_fields(A &a, LigeroChoice &x) {
  a(x.N, x.k, x.t, x.masking, x.reps, x.half, x.fallback, x.goal_num,
    x.ip_bits, x.A, x.a, x.l, x.cert, x.commit, x.test, x.column, x.s,
    x.evaluation, x.eval_rounds, x.eval_first_restricted, x.grind_bits);
}

namespace ligero_choice_detail {

using I128 = __int128;

// floor(x / y) for y > 0.
inline I128 floor_div(I128 x, I128 y) {
  I128 q = x / y;
  if ((x % y != 0) && (x < 0)) --q;
  return q;
}

// ArkLib's weighted Johnson certificate (WeightedCertificate.lean) at
// (n, D, A, m, Bj): the ceiling of johnsonWeightedRefinedExceptionCount at
// its H, when the certificate and lineCertificate_of_weightedJohnson's side
// conditions hold.
inline std::optional<LineCertificate> weighted(uint64_t n, uint64_t D,
                                               uint64_t A, uint64_t m,
                                               uint64_t bj) {
  if (m < 1 || bj < 1 || !(D * bj < m * A)) return std::nullopt;
  if (!(1 <= D && D + 1 <= A && A <= n && bj <= 2 * D + 1))
    return std::nullopt;
  const I128 mA = I128(m) * A, Bj = bj, d = D, N = n;
  const I128 nw = (Bj + 1) * mA - d * Bj * (Bj + 1) / 2;
  const I128 w = mA * Bj * (Bj + 1) / 2 - d * Bj * (Bj + 1) * (2 * Bj + 1) / 6;
  const I128 u = std::min<I128>(Bj, I128(m) - 1);
  const I128 r = (u + 1) * I128(m) - u * (u + 1) / 2;
  const I128 t = I128(m) * u * (u + 1) / 2 - u * (u + 1) * (2 * u + 1) / 6;
  const I128 slope = nw - N * r;
  if (slope <= 0) return std::nullopt;
  const I128 h = std::max<I128>(Bj, floor_div(w - N * t, slope));
  const I128 num = ((2 * Bj - 1) * h + (N - d - 1) * Bj) * (A - d) +
                   (N - d) * (h + Bj + (2 * d - 1) * h * (2 * Bj - 1));
  const I128 den = I128(A) - d;
  LineCertificate c;
  c.count = uint64_t((num + den - 1) / den);
  c.m = m;
  c.bj = bj;
  c.h = uint64_t(h);
  return c;
}

constexpr uint64_t kMaxM = 120, kMaxBj = 250;

// The definition of the line certificate at threshold A: the least
// exceptional count over the unique-decoding certificate and the weighted
// Johnson certificates of the search space, the first in (m, Bj) order to
// reach it. line_search returns the same certificate faster, and falls back
// to this enumeration where its bounds do not hold.
inline std::optional<LineCertificate> best_line_exhaustive(uint64_t N,
                                                           uint64_t k,
                                                           uint64_t A) {
  if (A < k || A > N) return std::nullopt;
  const uint64_t D = k - 1;
  std::optional<LineCertificate> best;
  if (N <= A + (N - k) / 2) {
    LineCertificate c;
    c.count = N;
    c.unique_decoding = true;
    best = c;
  }
  for (uint64_t m = 1; m <= kMaxM; ++m) {
    const uint64_t top = std::min({kMaxBj, 2 * D + 1, (m * A - 1) / D});
    for (uint64_t bj = 1; bj <= top; ++bj) {
      const auto c = weighted(N, D, A, m, bj);
      if (c && (!best || c->count < best->count)) best = c;
    }
  }
  return best;
}

// tri[b] = b (b + 1)/2 and pyr[b] = b (b + 1)(2b + 1)/6, 0 <= b <= kMaxBj.
struct BjSums {
  int64_t tri[kMaxBj + 1], pyr[kMaxBj + 1];
};
inline const BjSums &bj_sums() {
  static const BjSums s = [] {
    BjSums r;
    for (int64_t b = 0; b <= int64_t(kMaxBj); ++b) {
      r.tri[b] = b * (b + 1) / 2;
      r.pyr[b] = b * (b + 1) * (2 * b + 1) / 6;
    }
    return r;
  }();
  return s;
}

// line_search's bounds. Each weighted certificate (m, Bj) at A has
//   slope = (Bj + 1) m A - K,   w - N t = m tri(Bj) A - J
// (K = D tri(Bj) + N r and J = D pyr(Bj) + N t do not depend on A), so
//   (w - N t) / slope = Bj/2 + R / slope,   R = (Bj K - 2 J)/2,
// and h <= max(Bj, Bj/2 + R / slope). Its count is ceil((c1 h + c0) /
// (A - D)), where c1 and c0 grow with Bj. The search's loop needs N < 2^36
// (each product below 2^63) and every count below 2^62 (the count
// best_line_exhaustive compares, weighted's cast to 64 bits, is then exact).
// That holds where
//   - h <= max(Bj, m A tri(Bj)) (slope >= 1, w - N t <= w) bounds every
//     count below 2^62 (line_bounds_coarse), or
//   - A >= a_base and A lies in no certificate's window (line_danger): at
//     Bj = Bmax = min(kMaxBj, 2D + 1), Hs(A) = 2^61 (A - D)/c1 - (N + 1) -
//     Bmax/2 grows with A, the count at h = Bmax/2 + Hs(A) is below 2^61 + 2
//     (c0 <= c1 (N + 1)), a_base is the least A with Hs(A) >= Bmax/2, and a
//     certificate with R > 0 has the window of A where 1 <= slope <= R /
//     Hs(A_s), A_s its window's least A: outside it R / slope < Hs(A).
inline bool line_bounds_coarse(uint64_t N, uint64_t D, uint64_t A) {
  if (D == 0 || N >= (uint64_t{1} << 36)) return false;
  const long double b = (long double)std::min(kMaxBj, 2 * D + 1);
  const long double n = N, d = D, a = A, den = a - d;
  const long double h =
      std::max(b, (long double)kMaxM * a * b * (b + 1) / 2);
  const long double c1 =
      (2 * b - 1) * den + (n - d) * (1 + (2 * d - 1) * (2 * b - 1));
  const long double c0 = b * ((n - d - 1) * den + (n - d));
  return (c1 * h + c0) / den + 1 < std::ldexp((long double)1, 62);
}

struct LineDanger {
  // The least A at which the windows decide (N + 1 when none does).
  uint64_t a_base = 0;
  // Disjoint windows [lo, hi], in order.
  std::vector<std::pair<uint64_t, uint64_t>> windows;
};

// The windows of (N, k), and a_base.
inline LineDanger line_danger(uint64_t N, uint64_t k) {
  const uint64_t D = k - 1;
  const BjSums &s = bj_sums();
  const uint64_t bmax = std::min(kMaxBj, 2 * D + 1);
  const long double n = N, d = D, b = bmax;
  auto hs = [&](uint64_t A) {
    const long double den = (long double)A - d;
    const long double c1 =
        (2 * b - 1) * den + (n - d) * (1 + (2 * d - 1) * (2 * b - 1));
    return std::ldexp((long double)1, 61) * den / c1 - (n + 1) - b / 2;
  };
  LineDanger r;
  uint64_t lo = k, hi = N + 1;
  while (lo < hi) {
    const uint64_t mid = lo + (hi - lo) / 2;
    if (hs(mid) >= b / 2)
      hi = mid;
    else
      lo = mid + 1;
  }
  r.a_base = lo;
  if (r.a_base > N) return r;
  std::vector<std::pair<uint64_t, uint64_t>> w;
  for (uint64_t m = 1; m <= kMaxM; ++m) {
    for (uint64_t bj = 1; bj <= bmax; ++bj) {
      const uint64_t u = std::min(bj, m - 1);
      const I128 a1 = I128(bj + 1) * m;
      const I128 K = I128(D) * s.tri[bj] +
                     I128(N) * (I128(u + 1) * m - s.tri[u]);
      const I128 J = I128(D) * s.pyr[bj] +
                     I128(N) * (I128(m) * s.tri[u] - s.pyr[u]);
      const I128 r2 = I128(bj) * K - 2 * J;
      if (r2 <= 0) continue;
      // The least A >= a_base with slope >= 1.
      const I128 a_s = std::max<I128>(r.a_base, K / a1 + 1);
      if (a_s > I128(N)) continue;
      // The integer slopes at most R / Hs(A_s), with a relative margin of
      // 2^-30 for the long double's rounding.
      const long double cap = (long double)r2 / 2 / hs(uint64_t(a_s)) *
                              (1 + std::ldexp((long double)1, -30));
      if (cap < 1) continue;
      const I128 smax = cap >= n * (long double)a1 ? I128(N) * a1 : I128(cap);
      const I128 a_e = std::min<I128>(N, (K + smax) / a1);
      if (a_e < a_s) continue;
      w.emplace_back(uint64_t(a_s), uint64_t(a_e));
    }
  }
  std::sort(w.begin(), w.end());
  for (const auto &x : w) {
    if (!r.windows.empty() && x.first <= r.windows.back().second + 1)
      r.windows.back().second = std::max(r.windows.back().second, x.second);
    else
      r.windows.push_back(x);
  }
  return r;
}

// Whether line_search's bounds hold at (N, k, A); line_danger is computed
// once per (N, k), where the coarse bound fails.
inline bool line_bounds_hold(uint64_t N, uint64_t k, uint64_t A) {
  const uint64_t D = k - 1;
  if (line_bounds_coarse(N, D, A)) return true;
  if (D == 0 || N >= (uint64_t{1} << 36)) return false;
  static std::mutex mu;
  static std::map<std::pair<uint64_t, uint64_t>, LineDanger> memo;
  std::lock_guard<std::mutex> lock(mu);
  auto it = memo.find({N, k});
  if (it == memo.end())
    it = memo.emplace(std::make_pair(N, k), line_danger(N, k)).first;
  const LineDanger &g = it->second;
  if (A < g.a_base) return false;
  auto w = std::upper_bound(
      g.windows.begin(), g.windows.end(), A,
      [](uint64_t a, const std::pair<uint64_t, uint64_t> &x) {
        return a < x.first;
      });
  return w == g.windows.begin() || std::prev(w)->second < A;
}

// The least count at threshold A that is at most LIMIT, the certificate
// best_line_exhaustive returns when its count is at most LIMIT, and none
// otherwise; with ANY, the first certificate found whose count is at most
// LIMIT (whether one exists).
//
// A weighted count is ceil(num / (A - D)), num = c1 h + c0, where c1 and c0
// grow with Bj and h >= Bj. So the count is at most L iff c1 h + c0 <= L (A
// - D), and the least count of a given Bj (h = Bj) grows with Bj. The search
// keeps L = min(best - 1, LIMIT): it stops Bj at the first Bj whose least
// count exceeds L, and admits a certificate iff c1 h + c0 <= L (A - D),
// computing h = max(Bj, floor((w - N t) / slope)) with one 64-bit division
// (none when w - N t < Bj slope). Every weighted count exceeds N (at Bj = 1,
// h >= 1: N - D + ceil((N - D)(2D + 1) / (A - D)) > N), so at unique
// decoding no weighted certificate is admitted. A certificate it admits is
// weighted's, recomputed.
inline std::optional<LineCertificate> line_search(uint64_t N, uint64_t k,
                                                  uint64_t A, uint64_t limit,
                                                  bool any) {
  if (A < k || A > N) return std::nullopt;
  const uint64_t D = k - 1;
  if (!line_bounds_hold(N, k, A)) {
    const auto c = best_line_exhaustive(N, k, A);
    if (c && c->count <= limit) return c;
    return std::nullopt;
  }
  using U128 = unsigned __int128;
  const int64_t *tri = bj_sums().tri, *pyr = bj_sums().pyr;
  const uint64_t den = A - D;
  const uint64_t bj_top = std::min(kMaxBj, 2 * D + 1);
  U128 c1[kMaxBj + 1], c0[kMaxBj + 1];
  for (uint64_t b = 1; b <= bj_top; ++b) {
    c1[b] = U128(2 * b - 1) * den +
            U128(N - D) * (1 + U128(2 * D - 1) * (2 * b - 1));
    c0[b] = U128(b) * (U128(N - D - 1) * den + (N - D));
  }
  std::optional<LineCertificate> best;
  uint64_t L = limit;
  if (N <= A + (N - k) / 2 && N <= limit) {
    LineCertificate c;
    c.count = N;
    c.unique_decoding = true;
    if (any) return c;
    best = c;
    L = N - 1;
  }
  U128 l_den = U128(L) * den;
  // The largest Bj whose least count is at most L.
  uint64_t bj_lim = bj_top;
  auto shrink = [&] {
    while (bj_lim > 0 && c1[bj_lim] * bj_lim + c0[bj_lim] > l_den) --bj_lim;
  };
  shrink();
  const int64_t n = int64_t(N), d = int64_t(D);
  for (uint64_t m = 1; m <= kMaxM && bj_lim > 0; ++m) {
    const int64_t mi = int64_t(m), mA = int64_t(m * A);
    const uint64_t top = std::min(bj_lim, (m * A - 1) / D);
    for (uint64_t bj = 1; bj <= top && bj <= bj_lim; ++bj) {
      const int64_t b = int64_t(bj);
      const int64_t u = std::min(b, mi - 1);
      const int64_t slope =
          (b + 1) * mA - d * tri[b] - n * ((u + 1) * mi - tri[u]);
      if (slope <= 0) continue;
      const int64_t x = mA * tri[b] - d * pyr[b] - n * (mi * tri[u] - pyr[u]);
      const uint64_t h = x < b * slope ? bj : uint64_t(x / slope);
      if (c1[bj] * h + c0[bj] > l_den) continue;
      best = weighted(N, D, A, m, bj);
      if (any) return best;
      L = best->count - 1;
      l_den = U128(L) * den;
      shrink();
    }
  }
  return best;
}

// The least count at threshold A as best_line_exhaustive finds it.
inline std::optional<LineCertificate> best_line(uint64_t N, uint64_t k,
                                                uint64_t A) {
  return line_search(N, k, A, UINT64_MAX, false);
}

// line_search, remembered for the process: the planner asks for the same
// (N, k, A) across tableaus, maskings, repetitions and domains. Each
// (N, k, A) keeps its certificate once a search has found the least count,
// and otherwise the largest LIMIT below which a search found none.
inline std::optional<LineCertificate> line_search_cached(uint64_t N,
                                                         uint64_t k,
                                                         uint64_t A,
                                                         uint64_t limit,
                                                         bool any) {
  struct Known {
    bool exact = false;
    std::optional<LineCertificate> best;
    // No count is at most below.
    uint64_t below = 0;
  };
  static std::mutex mu;
  static std::map<std::tuple<uint64_t, uint64_t, uint64_t>, Known> memo;
  const auto key = std::make_tuple(N, k, A);
  {
    std::lock_guard<std::mutex> lock(mu);
    auto it = memo.find(key);
    if (it != memo.end()) {
      const Known &e = it->second;
      if (e.exact) {
        if (e.best && e.best->count <= limit) return e.best;
        return std::nullopt;
      }
      if (limit <= e.below) return std::nullopt;
    }
  }
  const auto c = line_search(N, k, A, limit, any);
  std::lock_guard<std::mutex> lock(mu);
  Known &e = memo[key];
  if (!e.exact) {
    if (c && !any) {
      e.exact = true;
      e.best = c;
    } else if (!c) {
      e.below = std::max(e.below, limit);
    }
  }
  return c;
}

// (x)_t / (N)_t, zero when t > x.
inline long double ratio(size_t x, size_t N, size_t t) {
  if (t > x) return 0;
  long double r = 1;
  for (size_t i = 0; i < t; ++i) r *= (long double)(x - i) / (N - i);
  return r;
}

inline size_t isqrt(uint64_t x) {
  uint64_t s = uint64_t(std::sqrt((long double)x));
  while (s * s > x) --s;
  while ((s + 1) * (s + 1) <= x) ++s;
  return size_t(s);
}

// MaskedConstraintList.johnsonAgreement N d: the least a with
// d (N - 1) <= a (a + 1).
inline size_t johnson_agreement(size_t N, size_t d) {
  const size_t s = isqrt(uint64_t(d) * (N - 1));
  return uint64_t(d) * (N - 1) <= uint64_t(s) * (s + 1) ? s : s + 1;
}

// MaskedConstraintList.listBound N d a = N (a + 1 - d) / ((a + 1)^2 - N d),
// natural subtraction and division, when UntestedMaskRow.Parameters'
// a + 1 <= N and N d < (a + 1)^2 hold; none otherwise.
inline std::optional<uint64_t> list_bound(size_t N, size_t d, size_t a) {
  const unsigned __int128 a1 = a + 1, nd = (unsigned __int128)N * d;
  if (!(a1 <= N && nd < a1 * a1)) return std::nullopt;
  const unsigned __int128 num = a1 >= d ? (unsigned __int128)N * (a1 - d) : 0;
  return uint64_t(num / (a1 * a1 - nd));
}

// The rounds of one tableau at target 2^-s, for one masking.
struct Tableau {
  size_t N, k, s;
  // floor((|K| - 1)/2^s) and floor(|K|/2^s).
  uint64_t commit_budget, test_budget;
  bool subfield_rows;
  double log2_order;
  LigeroMasking masking;
  // The low-degree repetitions.
  size_t reps = 1;
  // The mask term's x: 2k - 1 (split) or a (untested).
  size_t mask_x() const {
    return masking == LigeroMasking::kSplit ? 2 * k - 1
                                            : johnson_agreement(N, 2 * k - 2);
  }
  long double column(size_t A, size_t t) const {
    return ratio(A - 1, N, t) + ratio(mask_x(), N, t) +
           (subfield_rows ? ratio(k - 1, N, t) : 0);
  }
  // The target in half bits (2 s; odd for a target of a whole number of
  // bits and a half), and 2^-(HALF/2); or, when GOAL_NUM is nonzero, the
  // target GOAL_NUM/|K|.
  size_t half = 0;
  uint64_t goal_num = 0;
  long double goal() const {
    if (goal_num != 0)
      return (long double)goal_num * std::exp2l(-(long double)log2_order);
    return half != 0 ? std::exp2l(-(long double)half / 2)
                     : std::ldexp((long double)1, -int(s));
  }
  // The column round alone against the target.
  bool column_ok(size_t A, size_t t) const { return column(A, t) <= goal(); }
};

// The least t and the chosen A for one masking, or none when a round cannot
// meet the target.
inline std::optional<LigeroChoice> solve(const Tableau &tb) {
  const size_t N = tb.N, k = tb.k;
  if (k < 2 || k > N) return std::nullopt;
  // The test round: 1/|K| or l/|K|, l = listBound N (2k - 2) a, against
  // the test budget.
  uint64_t l = 1;
  if (tb.masking != LigeroMasking::kSplit) {
    const auto lb = list_bound(N, 2 * k - 2, tb.mask_x());
    if (!lb) return std::nullopt;
    l = *lb;
  }
  if (l > tb.test_budget) return std::nullopt;
  // The commit round fixes A_lo. Whether a count meets the budget takes the
  // first certificate within it; the chosen A's takes the least.
  auto line = [&](size_t A) {
    return line_search_cached(N, k, A, tb.commit_budget, false);
  };
  auto commit_ok = [&](size_t A) {
    return line_search_cached(N, k, A, tb.commit_budget, true).has_value();
  };
  size_t a_lo = std::max(k, isqrt(uint64_t(N) * (k - 1)));
  while (a_lo <= N && !commit_ok(a_lo)) ++a_lo;
  if (a_lo > N) return std::nullopt;
  // The least t at A_lo: doubling, then bisection (the column round falls
  // with t).
  size_t hi = 1;
  while (!tb.column_ok(a_lo, hi)) {
    hi *= 2;
    if (hi > N) return std::nullopt;
  }
  size_t lo = hi > 1 ? hi / 2 + 1 : 1;
  while (lo < hi) {
    const size_t mid = (lo + hi) / 2;
    if (tb.column_ok(a_lo, mid))
      hi = mid;
    else
      lo = mid + 1;
  }
  const size_t t = lo;
  if (tb.masking == LigeroMasking::kSplit && 2 * t > k) return std::nullopt;
  // A_hi: the largest A whose column round meets the target at t (the
  // column round grows with A).
  size_t alo = k, ahi = N;
  while (alo < ahi) {
    const size_t mid = (alo + ahi + 1) / 2;
    if (tb.column_ok(mid, t))
      alo = mid;
    else
      ahi = mid - 1;
  }
  const size_t a_hi = alo;
  // A in [A_lo, A_hi] minimizing max(commit, column), the least such A. The
  // computed column round does not fall as A grows (each factor (A - 1 -
  // i)/(N - i) and each rounded product and sum is monotone), so once it
  // reaches the best max no larger A is strictly better.
  std::optional<LigeroChoice> best;
  long double best_worst = 0;
  for (size_t A = a_lo; A <= a_hi; ++A) {
    if (best && !(tb.column(A, t) < best_worst)) break;
    if (!commit_ok(A)) continue;
    const LineCertificate c = *line(A);
    const long double commit = std::exp2l(
        (long double)tb.reps *
        ((long double)std::log2((double)c.count) - tb.log2_order));
    const long double worst = std::max(commit, tb.column(A, t));
    if (best && !(worst < best_worst)) continue;
    LigeroChoice r;
    r.N = N;
    r.k = k;
    r.t = t;
    r.masking = tb.masking;
    r.reps = tb.reps;
    r.A = A;
    r.a = tb.masking == LigeroMasking::kSplit ? 0 : tb.mask_x();
    r.l = tb.masking == LigeroMasking::kSplit ? 0 : l;
    r.cert = c;
    r.commit = double(tb.reps) * (tb.log2_order - std::log2((double)c.count));
    r.test = tb.log2_order - std::log2((double)std::max<uint64_t>(l, 1));
    r.column = -double(std::log2l(tb.column(A, t)));
    best = r;
    best_worst = worst;
  }
  return best;
}

}  // namespace ligero_choice_detail

// The per-round target of a domain: HALF, in half bits (per-round errors at
// most 2^-(half / 2)), and OWN_ROUND_FALLBACK, whether a domain one of
// whose own rounds besides Ligero's exceeds the target is planned at the
// largest of them (compiled_domain.h's choose_tableau); without it such a
// domain is a compile error. A parameter set names its target
// (params/param_sets.h's Targets, examples/shared/domain_profile.h). The
// classical parameters' is kClassical, 2^-113.5 (227) with the fallback,
// the post-quantum ones' kPostQuantum, 2^-236 (472) without.
// kClassicalFallback, 2^-108 (216), is the level of the parameter tables'
// classical rows.
//
// SET_NUM, when nonzero, is the last rung of the ladder in place of HALF
// (which is then 0): per-round errors at most SET_NUM / (M - 1), M the
// order of the smallest field among the system's domains, "SET_NUM over
// the challenge set" (RoundGoal; a round of SET_NUM bad challenges in the
// smallest field meets it whether its challenge is drawn from the field or
// from the field without one element). It has no fallback, and the domain
// takes the evaluation test. In a key or digest it is named beside the
// half bits.
struct LigeroTarget {
  uint16_t half = 0;
  bool own_round_fallback = false;
  uint16_t set_num = 0;
  friend constexpr bool operator==(const LigeroTarget &,
                                   const LigeroTarget &) = default;
  static const LigeroTarget kClassical, kPostQuantum, kClassicalFallback;
};
inline constexpr LigeroTarget LigeroTarget::kClassical{227, true};
inline constexpr LigeroTarget LigeroTarget::kPostQuantum{472, false};
inline constexpr LigeroTarget LigeroTarget::kClassicalFallback{216, false};
// The target's half bits, and its bits.
constexpr size_t target_half(LigeroTarget t) { return t.half; }
constexpr double target_bits(LigeroTarget t) { return double(t.half) / 2; }
// Whether a key or digest names T's fallback beside its half bits: the
// targets at 2^-113.5 have always had the fallback and no other target
// has, so their keys and digests (the ROM and QROM parameter sets') hold
// the half bits alone; a target that differs from that rule is named in
// full.
constexpr bool target_names_fallback(LigeroTarget t) {
  return t.own_round_fallback != (t.half == 227);
}

// What the tableau search (compiled_domain.h's choose_tableau_polynomial)
// spends the evaluation test's column-round grind on (LigeroMode::
// grind_bits; a profile's choice, params/param_sets.h):
//   kSmallerProof  the search as without a grind, at the column round's
//                  relaxed bound: fewer opened columns where the bytes
//                  allow, the smallest predicted proof (within the
//                  search's 1% margin, then the fewest cells);
//   kFasterProver  among the candidates whose predicted bytes are at most
//                  those of the choice without a grind, the fewest cells
//                  (then the fewest bytes): the grind's gain is spent on a
//                  smaller tableau at no larger proof.
enum class GrindGain { kSmallerProof, kFasterProver };

// The parameters of the tableau (N, k) over a field of order ORDER at the
// target, with or without subfield rows (the column round's s), at REPS
// low-degree repetitions, with split masks; none when they do not meet it.
// ONLY = untested takes untested masks instead (compiled_domain.h's size
// search weighs both). Memoized: the size search asks for each
// tableau once per domain and repetition count, and every domain over one
// field asks for the same ones.
// At the target 2^-(HALF/2) (HALF = 2 s; an odd HALF is a target of a whole
// number of bits and a half, e.g. 227 for 2^-113.5), or, when GOAL_NUM is
// nonzero, at the target GOAL_NUM/|K| (choose_ligero_at_num).
inline std::optional<LigeroChoice> choose_ligero_half(size_t N, size_t k,
                                                      const FieldOrder &order,
                                                      size_t half,
                                                      bool subfield_rows,
                                                      size_t reps = 1,
                                                      std::optional<LigeroMasking>
                                                          only = std::nullopt,
                                                      uint64_t goal_num = 0) {
  namespace d = ligero_choice_detail;
  const size_t s = half / 2;
  d::Tableau tb{N,
                k,
                s,
                goal_num != 0 ? ratio_budget(order, goal_num, reps)
                              : power_budget(order.minus_one(), half, reps),
                goal_num != 0 ? goal_num : power_budget(order, half, 1),
                subfield_rows,
                order.log2(),
                LigeroMasking::kSplit};
  tb.reps = reps;
  tb.half = half;
  tb.goal_num = goal_num;
  const bool untested = only && *only == LigeroMasking::kUntested;
  using Key = std::tuple<size_t, size_t, size_t, uint64_t, uint64_t, bool,
                         size_t, bool, uint64_t>;
  static std::mutex mu;
  static std::map<Key, std::optional<LigeroChoice>> cache;
  const Key key{N,    k,   half, tb.commit_budget, tb.test_budget,
                subfield_rows, reps, untested, goal_num};
  {
    std::lock_guard<std::mutex> g(mu);
    auto it = cache.find(key);
    if (it != cache.end()) return it->second;
  }
  if (untested) tb.masking = LigeroMasking::kUntested;
  const std::optional<LigeroChoice> r = d::solve(tb);
  std::lock_guard<std::mutex> g(mu);
  cache.emplace(key, r);
  return r;
}

inline std::optional<LigeroChoice> choose_ligero(size_t N, size_t k,
                                                 const FieldOrder &order,
                                                 LigeroTarget target,
                                                 bool subfield_rows,
                                                 size_t reps = 1) {
  return choose_ligero_half(N, k, order, target_half(target), subfield_rows,
                            reps);
}

// The parameters of the polynomial opening test (LigeroMasking::
// kPolynomial) of the tableau (N, k): N leaves, rows of dimension k.
//
// Its rounds, each a set of bad verifier messages of bounded density given
// the transcript before it, with q = |K|, the batching degree s, the
// overlap l = k + 2s - 1, an agreement cutoff a and rho repetitions:
//
//   batching    (mu + L_a / q)^rho     mu = C(N, k + 2s + 1) / q^(s + 1)
//                                      L_a = floor(N (a - l) / (a^2 - N l))
//   constraint  1 / q
//   column      (C(a - 1, t) + pf C(k - 1 + s, t)) / C(N, t)
//               pf = 1 when the tableau has subfield rows
//
// with a >= max(k + 2s + 1, 2k + s) and a^2 > N l. mu bounds the batching
// challenges under which a set of k + 2s + 1 columns is consistent beyond
// its rank; L_a bounds the systems of capacity at least a (sets assigned to
// different systems meet in at most l columns: the Johnson bound for set
// systems), each consistent with a batching challenge with probability at
// most 1 / q unless every row is a codeword on it; the constraint round is
// one affine equation in alphal and alphaq; a proof that is accepted
// otherwise opens t leaves inside a set of fewer than a columns, or inside
// the at most k - 1 + s where a subfield row's polynomial outside the
// subfield takes subfield values. The cutoff 2k + s is what the identity
// for Z needs (degree < 2k, s columns outside the system), with or without
// products.
//
// The rule, at the target eps (2^-(HALF/2), or GOAL_NUM/|K| when nonzero, or
// GOAL_NUM / GOAL_DEN when GOAL_DEN is given), every comparison exact:
//   1. s is the least s with (2 mu(s))^rho <= eps;
//   2. a is the least a >= max(k + 2s + 1, 2k + s, isqrt(N l) + 1) with
//      (mu + L_a / q)^rho <= eps; and 1 / q <= eps;
//   3. t is the least t with the column round at most eps, below the
//      operand rows' dimension (k + 1) / 2 when the tableau has products
//      and below k otherwise.
// None when a step has no solution (in particular when N < 2k + s).
//
// With the evaluation test (EVALUATION; LigeroMode::poly_evaluation, at
// one repetition and a tableau without products: the response Z of degree
// < 2k is replaced by a sumcheck over the kappa = k - t witness positions
// and one row combination E of degree < k, whose witness rows' coefficients
// gamma_i + rho MLE(c_i)(r) carry a challenge gamma of one element per
// witness row drawn with alphal after H) the rounds are, with
// nu = ceil(log2 kappa),
//
//   batching    mu = C(N, k + 2s + 1) / q^(s + 1)
//   test        2 / q      (gamma and alphal, one message)
//   rho         1 / q
//   round 1     2 / (q - 1) when kappa is no power of two (its challenge is
//               drawn from K without 1), 2 / q otherwise
//   rounds 2..  2 / q      each of the other nu - 1 rounds
//   column      (C(a - 1, t) + pf C(k - 1 + s, t)) / (C(N, t) 2^w)
//
// with a = k + 2s + 1: no bound on the systems and no Johnson condition; E
// has degree < k (two responses E agree on at most k - 1 columns, and s
// defect columns: fewer than a).
//
// These charges rest on an argument by cases that the commitment, the
// batching challenge and H fix before gamma is drawn: either the committed
// rows are near the code on H's agreement set, and the constraint, rho and
// sumcheck rounds are charged as listed (the evaluation argument), or they
// are not, and gamma, rho and each sumcheck round can each make one fixed
// nonzero polynomial in the challenges vanish (the proximity argument, a
// single hyperplane of numerator 1). Each round's error is the larger of
// the two cases', not their sum, which the list's entries bound. The case
// split is machine-checked in the Lean (C22). Without that argument the
// sumcheck rounds would be charged 3 / q. With a grind of GRIND_BITS = w
// bits at the column round (LigeroMode::grind_bits: the leaves' challenge
// point passes only when the first w bits of its stream are zero, and the
// leaves are read from the same stream after them), a fixed transcript up
// to the nonce passes and opens a bad set of leaves with probability at most
// the bound times 2^-w, the w bits and the leaves being independent parts of
// one uniform stream; w = 0 is no grind. The rule:
//   1. s is the least s with mu(s) <= eps;  2 / (q - 1) <= eps;
//   2. a = k + 2s + 1, at most N;
//   3. t the least t with the column round (at w) at most eps, at most k - 2, and
//      one more when k - t would be one more than a power of two (the
//      layout takes a cube that is a power of two or at least 2^(nu - 1) +
//      2; k - t - 1 is then a power of two, and a larger t only lowers the
//      column round).
// TEST is the largest of the rounds between the batching and the columns:
// round 1's.
namespace polynomial_choice_detail {

// The target eps as a predicate on a ratio X / Y: (X / Y)^POWER <= eps.
// GOAL_NUM / |K| when GOAL_NUM is nonzero, or GOAL_NUM / DEN when DEN is
// given (RoundGoal's rational rung), else 2^-(HALF / 2).
struct Goal {
  size_t half = 0;
  uint64_t goal_num = 0;
  const FieldOrder *order = nullptr;
  const FieldOrder *den = nullptr;
  bool meets(const FieldOrder &x, const FieldOrder &y, size_t power) const {
    if (goal_num != 0) {
      // X^POWER DEN <= GOAL_NUM Y^POWER, DEN = |K| unless given.
      return x.pow(power)
          .times(den != nullptr ? *den : *order)
          .le(y.pow(power).times(goal_num));
    }
    // X^(2 POWER) 2^HALF <= Y^(2 POWER).
    return x.pow(2 * power).shl(half).le(y.pow(2 * power));
  }
};

// C(n, r).
inline FieldOrder binomial(size_t n, size_t r) {
  FieldOrder c = FieldOrder::of_u64(1);
  if (r > n) return FieldOrder::of_u64(0);
  r = std::min(r, n - r);
  for (size_t i = 1; i <= r; ++i) c = c.times(n - r + i).div_small(i);
  return c;
}

// floor(N (a - l) / (a^2 - N l)) for a^2 > N l and a >= l.
inline uint64_t system_bound(size_t N, size_t a, size_t l) {
  const unsigned __int128 a2 = (unsigned __int128)a * a,
                          nl = (unsigned __int128)N * l;
  return uint64_t((unsigned __int128)N * (a - l) / (a2 - nl));
}

}  // namespace polynomial_choice_detail

inline std::optional<LigeroChoice> choose_polynomial(size_t N, size_t k,
                                                     const FieldOrder &order,
                                                     size_t half,
                                                     bool subfield_rows,
                                                     bool products,
                                                     size_t reps = 1,
                                                     uint64_t goal_num = 0,
                                                     bool evaluation = false,
                                                     const FieldOrder *goal_den =
                                                         nullptr,
                                                     unsigned grind_bits = 0) {
  namespace d = polynomial_choice_detail;
  using Key = std::tuple<size_t, size_t, std::vector<uint64_t>, size_t, bool,
                         bool, size_t, uint64_t, bool,
                         std::vector<uint64_t>, unsigned>;
  static std::mutex mu_cache;
  static std::map<Key, std::optional<LigeroChoice>> cache;
  const Key key{N, k, order.limbs, half, subfield_rows, products, reps,
                goal_num, evaluation,
                goal_den != nullptr ? goal_den->limbs
                                    : std::vector<uint64_t>{},
                grind_bits};
  {
    std::lock_guard<std::mutex> g(mu_cache);
    auto it = cache.find(key);
    if (it != cache.end()) return it->second;
  }
  auto solve = [&]() -> std::optional<LigeroChoice> {
    if (k < 2 || N < k || reps == 0) return std::nullopt;
    const d::Goal goal{half, goal_num, &order, goal_den};
    const FieldOrder one = FieldOrder::of_u64(1);
    // The evaluation test: one repetition, no products. A grind needs it.
    if (evaluation && (reps != 1 || products)) return std::nullopt;
    if (grind_bits != 0 && (!evaluation || grind_bits > kMaxGrindBits))
      return std::nullopt;
    // Its first round may be the restricted one, 2 / (q - 1).
    if (evaluation &&
        !goal.meets(FieldOrder::of_u64(2), order.minus_one(), 1))
      return std::nullopt;
    // The constraint round, or under the evaluation test the round of
    // gamma and alphal.
    const uint64_t test_num = evaluation ? 2 : 1;
    if (!goal.meets(FieldOrder::of_u64(test_num), order, 1))
      return std::nullopt;
    // 1. The batching degree: C = C(N, k + 2s + 1), QS = q^s.  Under the
    // evaluation test mu itself meets the target.
    size_t s = 0;
    FieldOrder c = d::binomial(N, k + 1);
    FieldOrder qs = one;
    while (true) {
      if (k + 2 * s + 1 > N) return std::nullopt;
      if (goal.meets(c.times(evaluation ? 1 : 2), qs.times(order), reps))
        break;
      // C(N, r + 2) from C(N, r), r = k + 2s + 1.
      const size_t r = k + 2 * s + 1;
      if (r + 2 > N) return std::nullopt;
      c = c.times(N - r).div_small(r + 1).times(N - r - 1).div_small(r + 2);
      qs = qs.times(order);
      ++s;
    }
    const FieldOrder qs1 = qs.times(order);
    size_t a = 0;
    uint64_t L = 0;
    if (evaluation) {
      // 2. The cutoff, with no bound on the systems.
      a = k + 2 * s + 1;
      if (a > N) return std::nullopt;
    } else {
    // 2. The cutoff. The batching round at a list bound L is
    // (C + L q^s) / q^(s + 1): the largest L that meets the target, then
    // the least a whose bound is at most it (the bound falls as a grows).
    auto batching_ok = [&](uint64_t L) {
      return goal.meets(c.plus(qs.times(L)), qs1, reps);
    };
    if (!batching_ok(1)) return std::nullopt;
    uint64_t l_lo = 1, l_hi = UINT64_MAX;
    if (!batching_ok(l_hi)) {
      while (l_hi - l_lo > 1) {
        const uint64_t mid = l_lo + (l_hi - l_lo) / 2;
        if (batching_ok(mid))
          l_lo = mid;
        else
          l_hi = mid;
      }
    } else {
      l_lo = l_hi;
    }
    const uint64_t l_max = l_lo;
    const size_t l = k + 2 * s - 1;
    size_t a_lo = std::max({k + 2 * s + 1, 2 * k + s,
                            ligero_choice_detail::isqrt(uint64_t(N) * l) + 1});
    if (a_lo > N) return std::nullopt;
    if (d::system_bound(N, N, l) > l_max) return std::nullopt;
    size_t a_hi = N;
    while (a_lo < a_hi) {
      const size_t mid = a_lo + (a_hi - a_lo) / 2;
      if (d::system_bound(N, mid, l) <= l_max)
        a_hi = mid;
      else
        a_lo = mid + 1;
    }
    a = a_lo;
    L = d::system_bound(N, a, l);
    }
    // 3. The opened columns.
    const size_t h = (k + 1) / 2;
    const size_t t_top =
        std::min(evaluation ? k - 2 : products ? h - 1 : k - 1, N);
    auto column_num = [&](size_t t) {
      FieldOrder x = d::binomial(a - 1, t);
      if (subfield_rows) x = x.plus(d::binomial(k - 1 + s, t));
      return x;
    };
    // C(N, t) 2^w: the grind's w bits divide the round's bound.
    auto column_den = [&](size_t t) {
      return d::binomial(N, t).shl(grind_bits);
    };
    auto column_ok = [&](size_t t) {
      return goal.meets(column_num(t), column_den(t), 1);
    };
    if (t_top < 1 || !column_ok(t_top)) return std::nullopt;
    size_t t_lo = 1, t_hi = t_top;
    while (t_lo < t_hi) {
      const size_t mid = (t_lo + t_hi) / 2;
      if (column_ok(mid))
        t_hi = mid;
      else
        t_lo = mid + 1;
    }
    size_t t = t_lo;
    // The evaluation test's cube of k - t positions: one more than a power
    // of two is not admitted; one more column makes it a power of two.
    size_t nk = 0;
    bool restricted = false;
    if (evaluation) {
      auto pow2 = [](size_t x) { return x != 0 && (x & (x - 1)) == 0; };
      if (k - t >= 3 && pow2(k - t - 1)) {
        if (t + 1 > t_top) return std::nullopt;
        ++t;
      }
      while ((size_t{1} << nk) < k - t) ++nk;
      restricted = !pow2(k - t);
    }
    LigeroChoice r;
    r.N = N;
    r.k = k;
    r.t = t;
    r.masking = LigeroMasking::kPolynomial;
    r.reps = reps;
    r.A = a;
    r.a = 0;
    r.l = size_t(L);
    r.s = s;
    r.half = half;
    r.evaluation = evaluation;
    r.eval_rounds = nk;
    r.eval_first_restricted = restricted;
    r.grind_bits = grind_bits;
    const double lq = order.log2();
    r.commit = double(reps) * (double(s + 1) * lq -
                               c.plus(qs.times(L)).log2_wide());
    r.test = restricted ? order.minus_one().log2() - 1
                        : lq - std::log2(double(test_num));
    r.column = column_den(t).log2_wide() - column_num(t).log2_wide();
    return r;
  };
  const std::optional<LigeroChoice> r = solve();
  std::lock_guard<std::mutex> g(mu_cache);
  cache.emplace(key, r);
  return r;
}

// The evaluation test's numbers as functions of the four the parameters
// module states, (N, K, S, T): the leaves, the block, the batching degree
// and the opened columns (Lean `EvalNums`). The first that the layout's or
// the choice's own number contradicts, by name, or "": the row length
// BLOCK_ENC = N + K; the cutoff A = K + 2 S + 1; the cube KAPPA = K - T; the
// blinding cells BLINDING = T; the rounds NU = ceil(log2 KAPPA); the first
// round RESTRICTED iff KAPPA is no power of two; and the relations 0 < T,
// T + 2 <= K, KAPPA = 2^NU or 2^(NU - 1) + 2 <= KAPPA, A <= N.
inline std::string eval_definition_error(size_t N, size_t k, size_t s, size_t t,
                                         size_t block_enc, size_t a,
                                         size_t kappa, size_t nu,
                                         bool restricted, size_t blinding) {
  auto num = [](size_t x) { return std::to_string(x); };
  auto differs = [&](const char *name, size_t derived, size_t own) {
    return std::string(name) + " is " + num(own) + ", not " + num(derived) +
           " as derived from (N, k, s, t) = (" + num(N) + ", " + num(k) + ", " +
           num(s) + ", " + num(t) + ")";
  };
  if (block_enc != N + k) return differs("blockEnc", N + k, block_enc);
  if (a != k + 2 * s + 1) return differs("a", k + 2 * s + 1, a);
  if (t > k || kappa != k - t) return differs("kappa", t > k ? 0 : k - t, kappa);
  if (blinding != t) return differs("blinding", t, blinding);
  size_t clog = 0;
  while ((size_t{1} << clog) < kappa) ++clog;
  if (nu != clog) return differs("nu", clog, nu);
  const bool power = kappa == (size_t{1} << nu);
  if (restricted != !power)
    return differs("first (1: outside [1])", power ? 0 : 1, restricted ? 1 : 0);
  if (t == 0) return "0 < t fails";
  if (t + 2 > k) return "t + 2 <= k fails at t = " + num(t) + ", k = " + num(k);
  if (!power && (nu == 0 || (size_t{1} << (nu - 1)) + 2 > kappa))
    return "kappa = 2^nu or 2^(nu - 1) + 2 <= kappa fails at kappa = " +
           num(kappa);
  if (a > N) return "a <= N fails at a = " + num(a) + ", N = " + num(N);
  return "";
}

// The column round's subfield term (choose_polynomial's SUBFIELD_ROWS,
// charged where the layout has prefix cells: compiled_domain.h's
// prefix_term) against the tableau's PREFIX_ROWS, the rows the subfield
// test reads. The proved bound has the term exactly when there are prefix
// rows, so either mismatch is refused, by name: the term missing over
// prefix rows, or charged over none. "" otherwise.
inline std::string subfield_term_error(bool subfield_rows, size_t prefix_rows) {
  if (subfield_rows == (prefix_rows != 0)) return "";
  if (!subfield_rows)
    return "the column round counts no subfield term over a tableau with " +
           std::to_string(prefix_rows) + " prefix rows";
  return "the column round counts the subfield term over a tableau with no "
         "prefix row";
}

// The order of the field F: p^d from its protocol field id, or the
// modulus of a prime field without one (F_p256, Fp128).
template <class F>
FieldOrder field_order(const F &f) {
  if constexpr (circuit_id_detail::HasFieldId<F>::value) {
    return FieldOrder::power(F::kProtocolFieldId[0], F::kProtocolFieldId[1]);
  } else {
    using limb_t = typename F::limb_t;
    constexpr size_t kLimbBits = 8 * sizeof(limb_t);
    FieldOrder r;
    r.limbs.assign((F::N::kLimbs * kLimbBits + 63) / 64, 0);
    for (size_t i = 0; i < F::N::kLimbs; ++i)
      r.limbs[i * kLimbBits / 64] |= uint64_t(f.m_.limb_[i])
                                     << (i * kLimbBits % 64);
    return r;
  }
}

// The block_enc values a domain's Reed-Solomon encoder admits, as the
// size search walks them.
enum class BlockGrid : uint8_t {
  // block_enc a power of two (F_p256's encoder).
  kPowerOfTwo,
  // block_enc = (rate + 2) 2^j - 1, whose block 2^j and rate + 2 cosets of
  // the 2^j subgroup are the encoders' of Goldilocks and Fp128 (a longer
  // codeword of the same block takes one more coset).
  kPowerOfTwoBlock,
  // The geometric grid e -> floor(9e/8) + 1 from 4 (the F_q^m encoders).
  kGeometric8,
  // The geometric grid e -> floor(17e/16) + 1 from 64, and the powers of
  // two (the GF(2^k) encoders, below the GF(2^16) subfield's 2^16 points).
  kGeometric16,
};

// The candidates of GRID at RATE, at most MAX_E (0: no cap beyond the
// grid's own).
inline std::vector<size_t> block_candidates(BlockGrid grid, size_t rate,
                                            size_t max_e) {
  const size_t cap = max_e != 0 ? max_e : (size_t{1} << 22);
  std::vector<size_t> out;
  switch (grid) {
    case BlockGrid::kPowerOfTwo:
      for (size_t e = 16; e <= cap; e *= 2) out.push_back(e);
      break;
    case BlockGrid::kPowerOfTwoBlock:
      for (size_t j = 4; j <= 20; ++j) {
        const size_t e = (2 + rate) * (size_t{1} << j) - 1;
        if (e <= cap) out.push_back(e);
      }
      break;
    case BlockGrid::kGeometric8:
      for (size_t e = 4; e <= cap; e = (e * 9) / 8 + 1) out.push_back(e);
      break;
    case BlockGrid::kGeometric16: {
      const size_t top = std::min(cap, (size_t{1} << 16) - 1);
      for (size_t e = 64; e <= top; e = (e * 17) / 16 + 1) out.push_back(e);
      for (size_t e = 64; e <= top; e *= 2) out.push_back(e);
      std::sort(out.begin(), out.end());
      out.erase(std::unique(out.begin(), out.end()), out.end());
      break;
    }
  }
  return out;
}

// The cells the encoder of GRID computes for a row of ROW positions: the
// row's, or for the convolution encoder of F_p256 (kPowerOfTwo) the length
// of its transform, the least power of two that is at least ROW
// (algebra/convolution.h's choose_padding).
inline size_t encoded_cells(BlockGrid grid, size_t row) {
  if (grid != BlockGrid::kPowerOfTwo) return row;
  size_t p = 1;
  while (p < row) p *= 2;
  return p;
}

// (N, k) of block_enc E at RATE (ligero_param.h): k = (E + 1)/(rate + 2),
// N = E - (2k - 1); none when E is too short for the rate.
inline std::optional<std::pair<size_t, size_t>> tableau_of(size_t e,
                                                          size_t rate) {
  const size_t k = (e + 1) / (rate + 2);
  if (k < 2 || e < 2 * k - 1) return std::nullopt;
  return std::make_pair(e - (2 * k - 1), k);
}

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_LIGERO_CHOICE_H_
