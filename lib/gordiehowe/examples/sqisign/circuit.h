// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: SQIsign verification as quadratic constraints modulo
// p = 3 2^324 - 1 (r1cs.h), on the host and free of the proof system's
// headers. A Circuit wraps a Builder with F_p and F_{p^2} values that carry
// their linear combination and, with a witness, their honest value, so
// that one straight-line program writes both the constraints and the
// assignment. The programs below are the reference's verification
// functions (sqisign_host.h names them) with each data-dependent step made
// oblivious or restricted to the branch an accepted signature takes:
//
//   - a product commits its result (one wire per F_p coordinate); sums are
//     free. An inverse is a committed value y with x y = 1, which also
//     states x != 0. A test "x == 0" that must fail is such an inverse; one
//     that must hold is a constraint; one whose outcome selects values
//     (the canonical 4-torsion points of the gluing) is a committed bit z
//     with x y = 1 - z and x z = 0.
//   - the greatest of the six Montgomery coefficients is selected by six
//     committed bits and compared through canonical representatives.
//
// Every assertion a program adds is one the reference makes on the
// accepting path, or is stronger; sqisign.h lists the stronger ones.
//
// The tape is the order in which a program creates wires and constraints,
// so a program never passes two wire-creating calls as arguments of one
// call (their order would be the compiler's choice); braced lists, whose
// order the language fixes, are used instead.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_CIRCUIT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_CIRCUIT_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <utility>
#include <vector>

#include "gordiehowe/examples/sqisign/r1cs.h"
#include "gordiehowe/examples/sqisign/sqisign_host.h"

namespace proofs::gordiehowe::examples::sqisign {

// An element of F_p: its combination and its honest value.
struct Fe {
  r1cs::Lc lc;
  Fp v;
};
struct Fe2 {
  Fe re, im;
};
// A bit, possibly a combination of committed bits that is 0 or 1 by
// construction.
struct Bt {
  r1cs::Lc lc;
  bool v = false;
};
struct CPoint {
  Fe2 x, z;
};
struct CTheta {
  Fe2 x, y, z, t;
};

class Circuit {
 public:
  using Lc = r1cs::Lc;
  explicit Circuit(r1cs::Builder &b) : b_(b) {}
  r1cs::Builder &builder() { return b_; }
  bool witness() const { return b_.witness(); }

  // ----------------------------------------------------------- values
  static Fe constant(int32_t c) {
    const Fp m = fp::small(uint64_t(c < 0 ? -int64_t(c) : c));
    return {Lc::constant(c), c < 0 ? fp::neg(m) : m};
  }
  static Fe2 constant2(int32_t re, int32_t im = 0) {
    return {constant(re), constant(im)};
  }
  Fe wire(const Fp &v) { return {b_.wire(v), v}; }
  Fe2 wire(const Fp2 &v) { return {wire(v.re), wire(v.im)}; }
  Fe pub(const Fp &v) { return {b_.pub(v), v}; }
  Fe2 pub(const Fp2 &v) { return {pub(v.re), pub(v.im)}; }
  Bt bit(bool v) { return {b_.bit(v), v}; }
  static Fp2 val(const Fe2 &x) { return {x.re.v, x.im.v}; }

  // ----------------------------------------------------------- linear
  // Sums commit nothing (a program commits a combination that has grown
  // too long for a group's bound itself, with commit).
  static Fe add(const Fe &a, const Fe &b) {
    return {a.lc + b.lc, fp::add(a.v, b.v)};
  }
  static Fe sub(const Fe &a, const Fe &b) {
    return {a.lc - b.lc, fp::sub(a.v, b.v)};
  }
  static Fe neg(const Fe &a) { return {-a.lc, fp::neg(a.v)}; }
  static Fe scale(const Fe &a, int32_t k) {
    const Fp m = fp::small(uint64_t(k < 0 ? -int64_t(k) : k));
    const Fp v = fp::mul(a.v, m);
    return {a.lc * k, k < 0 ? fp::neg(v) : v};
  }
  static Fe2 add(const Fe2 &a, const Fe2 &b) {
    return {add(a.re, b.re), add(a.im, b.im)};
  }
  static Fe2 sub(const Fe2 &a, const Fe2 &b) {
    return {sub(a.re, b.re), sub(a.im, b.im)};
  }
  static Fe2 neg(const Fe2 &a) { return {neg(a.re), neg(a.im)}; }
  static Fe2 scale(const Fe2 &a, int32_t k) {
    return {scale(a.re, k), scale(a.im, k)};
  }
  static Fe2 dbl(const Fe2 &a) { return add(a, a); }
  static Fe2 conj(const Fe2 &a) { return {a.re, neg(a.im)}; }
  // i a when CTL, -i a otherwise (fp2_mul_by_i with a fixed control).
  static Fe2 mul_i(const Fe2 &a, bool ctl) {
    return ctl ? Fe2{neg(a.im), a.re} : Fe2{a.im, neg(a.re)};
  }
  // A committed copy of a combination.
  Fe commit(const Fe &a) {
    const Fe w = wire(a.v);
    b_.assert_mod({}, a.lc - w.lc);
    return w;
  }
  Fe2 commit(const Fe2 &a) { return {commit(a.re), commit(a.im)}; }

  // --------------------------------------------------------- products
  // a b.
  Fe2 mul(const Fe2 &a, const Fe2 &b) {
    if (is_const(a)) return scaled(b, a);
    if (is_const(b)) return scaled(a, b);
    return mul_sum({{a, b}}, constant2(0));
  }
  Fe2 sqr(const Fe2 &a) { return mul(a, a); }
  // sum_t a_t b_t + ADDEND as one committed value.
  Fe2 mul_sum(const std::vector<std::pair<Fe2, Fe2>> &terms,
              const Fe2 &addend) {
    Fp2 v = val(addend);
    std::vector<r1cs::Prod> re, im;
    for (const auto &[a, b] : terms) {
      v = fp2_add(v, raw_mul(val(a), val(b)));
      push(re, a.re.lc, b.re.lc);
      push(re, -a.im.lc, b.im.lc);
      push(im, a.re.lc, b.im.lc);
      push(im, a.im.lc, b.re.lc);
    }
    const Fe2 r = wire(v);
    b_.assert_mod(std::move(re), r.re.lc - addend.re.lc);
    b_.assert_mod(std::move(im), r.im.lc - addend.im.lc);
    return r;
  }
  // sum_t a_t b_t = 0.
  void assert_sum_zero(const std::vector<std::pair<Fe2, Fe2>> &terms,
                       const Fe2 &addend) {
    std::vector<r1cs::Prod> re, im;
    for (const auto &[a, b] : terms) {
      push(re, a.re.lc, b.re.lc);
      push(re, -a.im.lc, b.im.lc);
      push(im, a.re.lc, b.im.lc);
      push(im, a.im.lc, b.re.lc);
    }
    b_.assert_mod(std::move(re), -addend.re.lc);
    b_.assert_mod(std::move(im), -addend.im.lc);
  }
  void assert_zero(const Fe2 &a) { assert_sum_zero({}, a); }
  // BASE + sum_k s_k (a_k - BASE), for bits s_k of which at most one is
  // set: a_k when s_k is, BASE when none is. One committed value.
  Fe2 mux(const Fe2 &base, const std::vector<std::pair<Bt, Fe2>> &alts) {
    Fp2 v = val(base);
    std::vector<r1cs::Prod> re, im;
    for (const auto &[s, a] : alts) {
      if (s.v) v = val(a);
      push(re, s.lc, a.re.lc - base.re.lc);
      push(im, s.lc, a.im.lc - base.im.lc);
    }
    const Fe2 r = wire(v);
    b_.assert_mod(std::move(re), r.re.lc - base.re.lc);
    b_.assert_mod(std::move(im), r.im.lc - base.im.lc);
    return r;
  }
  // Products and inverses in F_p.
  Fe fmul(const Fe &a, const Fe &b) {
    const Fe r = wire(fp::mul(a.v, b.v));
    b_.assert_mod(prods(a.lc, b.lc), r.lc);
    return r;
  }
  Fe finv(const Fe &a) {
    const Fe y = wire(fp::inv(a.v));
    b_.assert_mod(prods(a.lc, y.lc), Lc::constant(1));
    return y;
  }
  static Fe of_bit(const Bt &b) { return {b.lc, b.v ? fp::one() : Fp{}}; }
  // The inverse of a, which also states a != 0.
  Fe2 inv(const Fe2 &a) {
    const Fe2 y = wire(raw_inv(val(a)));
    assert_sum_zero({{a, y}}, constant2(-1));
    return y;
  }
  // None of XS is zero: their product has an inverse.
  void assert_nonzero(const std::vector<Fe2> &xs) {
    Fe2 acc = xs.at(0);
    for (size_t i = 1; i < xs.size(); ++i) acc = mul(acc, xs[i]);
    inv(acc);
  }

  // ------------------------------------------------------------- bits
  static Bt bnot(const Bt &a) { return {Lc::constant(1) - a.lc, !a.v}; }
  Bt band(const Bt &a, const Bt &b) {
    const Bt c = bit(a.v && b.v);
    b_.assert_mod({{a.lc, b.lc}}, c.lc);
    return c;
  }
  // a + b for bits that are never both set.
  static Bt bsum(const Bt &a, const Bt &b) { return {a.lc + b.lc, a.v || b.v}; }
  Bt bxor(const Bt &a, const Bt &b) {
    const Bt c = band(a, b);
    return {a.lc + b.lc - c.lc * 2, a.v != b.v};
  }
  // s a.
  Fe2 mul_bit(const Bt &s, const Fe2 &a) {
    const Fe2 r = wire(s.v ? val(a) : Fp2{});
    b_.assert_mod(prods(s.lc, a.re.lc), r.re.lc);
    b_.assert_mod(prods(s.lc, a.im.lc), r.im.lc);
    return r;
  }
  // a when s, b otherwise.
  Fe2 select(const Bt &s, const Fe2 &a, const Fe2 &b) {
    return add(b, mul_bit(s, sub(a, b)));
  }
  // (b, a) when s, (a, b) otherwise.
  void cswap(const Bt &s, Fe2 &a, Fe2 &b) {
    const Fe2 d = mul_bit(s, sub(b, a));
    a = add(a, d);
    b = sub(b, d);
  }
  // (2 s - 1) a: a when s, -a otherwise.
  Fe2 signed_by(const Bt &s, const Fe2 &a) {
    return sub(mul_bit(s, dbl(a)), a);
  }
  // The bit a == 0, with a committed inverse of a nonzero a.
  Bt is_zero(const Fe2 &a) {
    const bool zero = fp2_is_zero(val(a));
    const Bt z = bit(zero);
    const Fe2 y = wire(zero ? Fp2{} : raw_inv(val(a)));
    // a y = 1 - z.
    std::vector<r1cs::Prod> re, im;
    push(re, a.re.lc, y.re.lc);
    push(re, -a.im.lc, y.im.lc);
    push(im, a.re.lc, y.im.lc);
    push(im, a.im.lc, y.re.lc);
    b_.assert_mod(std::move(re), Lc::constant(1) - z.lc);
    b_.assert_mod(std::move(im), Lc());
    // a z = 0.
    b_.assert_mod(prods(z.lc, a.re.lc), Lc());
    b_.assert_mod(prods(z.lc, a.im.lc), Lc());
    return z;
  }

  // ------------------------------------------------- canonical values
  // A wire equal to A whose integer is below p: with a committed slack s
  // of nonnegative digits, x + s = p - 1 over Z.
  Fe canonical(const Fe &a) {
    const r1cs::Radix &rx = b_.radix();
    Fe x = a;
    if (!(a.lc.is_var() && a.lc.terms()[0].v.kind() == r1cs::Kind::kWire))
      x = commit(a);
    Limbs pm1 = kP, s{};
    pm1[0] -= 1;
    limbs::sub(s, pm1, fp::canonical(x.v));
    const Lc slack = b_.wire_raw(witness() ? s : Limbs{});
    b_.assert_int({}, x.lc + slack -
                          Lc(r1cs::Var(r1cs::Kind::kOne, 0),
                             int32_t(rx.p_top), uint32_t(rx.p_degree)) +
                          Lc::constant(2));
    return x;
  }
  Fe2 canonical(const Fe2 &a) { return {canonical(a.re), canonical(a.im)}; }
  // BIG >= X for canonical wires, in the order of fp2_less_than (the
  // imaginary part the more significant): with a borrow bit c and
  // committed slacks of nonnegative digits,
  //   big.re - x.re + c 2^(w L) = s_lo,  big.im - x.im - c = s_hi  over Z,
  // so (big.im - x.im) 2^(w L) + big.re - x.re = s_hi 2^(w L) + s_lo >= 0.
  void assert_ge(const Fe2 &big, const Fe2 &x) {
    const r1cs::Radix &rx = b_.radix();
    const Limbs br = fp::canonical(big.re.v), xr = fp::canonical(x.re.v);
    const Limbs bi = fp::canonical(big.im.v), xi = fp::canonical(x.im.v);
    const bool borrow = limbs::less(br, xr);
    Limbs lo{}, hi{};
    limbs::sub(lo, br, xr);  // wraps modulo 2^384 on a borrow
    if (borrow) {
      // lo + 2^(w L): clear the wrapped bits above w L.
      const size_t n = rx.bits();
      for (size_t i = n; i < 64 * kLimbs; ++i)
        lo[i / 64] &= ~(uint64_t{1} << (i % 64));
    }
    limbs::sub(hi, bi, xi);
    if (borrow) {
      Limbs one{};
      one[0] = 1;
      limbs::sub(hi, hi, one);
    }
    const bool ok = witness() && !limbs::less(bi, xi) &&
                    !(borrow && bi == xi);
    const Bt c = bit(borrow);
    const Lc s_lo = b_.wire_raw(ok ? lo : Limbs{});
    const Lc s_hi = b_.wire_raw(ok ? hi : Limbs{});
    b_.assert_int({}, big.re.lc - x.re.lc + c.lc.shifted(uint32_t(rx.L)) -
                          s_lo);
    b_.assert_int({}, big.im.lc - x.im.lc - c.lc - s_hi);
  }

 private:
  // The uncounted product and inverse of the honest values.
  static Fp2 raw_mul(const Fp2 &a, const Fp2 &b) {
    OpCount *saved = op_count();
    op_count() = nullptr;
    const Fp2 r = fp2_mul(a, b);
    op_count() = saved;
    return r;
  }
  static Fp2 raw_inv(const Fp2 &a) {
    OpCount *saved = op_count();
    op_count() = nullptr;
    const Fp2 r = fp2_inv(a);
    op_count() = saved;
    return r;
  }
  static bool is_const(const Fe &a) {
    return a.lc.empty() ||
           (a.lc.size() == 1 &&
            a.lc.terms()[0].v.kind() == r1cs::Kind::kOne &&
            a.lc.terms()[0].shift == 0);
  }
  static bool is_const(const Fe2 &a) { return is_const(a.re) && is_const(a.im); }
  static int32_t const_of(const Fe &a) {
    return a.lc.empty() ? 0 : a.lc.terms()[0].coeff;
  }
  // a c for the constant c = c0 + c1 i.
  Fe2 scaled(const Fe2 &a, const Fe2 &c) {
    const int32_t c0 = const_of(c.re), c1 = const_of(c.im);
    return {sub(scale(a.re, c0), scale(a.im, c1)),
            add(scale(a.im, c0), scale(a.re, c1))};
  }
  static void push(std::vector<r1cs::Prod> &out, const Lc &a, const Lc &b) {
    if (!a.empty() && !b.empty()) out.push_back({a, b});
  }
  static std::vector<r1cs::Prod> prods(const Lc &a, const Lc &b) {
    std::vector<r1cs::Prod> out;
    push(out, a, b);
    return out;
  }

  r1cs::Builder &b_;
};

// ------------------------------------------------------- Montgomery curves --

// ec_xDBL_A24 for A24 = (a24 : 1).
inline CPoint c_xdbl(Circuit &c, const CPoint &P, const Fe2 &a24) {
  Fe2 t0 = c.sqr(c.add(P.x, P.z));
  const Fe2 t1 = c.sqr(c.sub(P.x, P.z));
  const Fe2 t2 = c.sub(t0, t1);
  CPoint Q;
  Q.x = c.mul(t0, t1);
  t0 = c.add(c.mul(t2, a24), t1);
  Q.z = c.mul(t0, t2);
  return Q;
}
// ec_xDBL_A24 for a projective A24 (the reference's A24_normalized false).
inline CPoint c_xdbl_proj(Circuit &c, const CPoint &P, const CPoint &A24) {
  Fe2 t0 = c.sqr(c.add(P.x, P.z));
  Fe2 t1 = c.sqr(c.sub(P.x, P.z));
  const Fe2 t2 = c.sub(t0, t1);
  t1 = c.mul(t1, A24.z);
  CPoint Q;
  Q.x = c.mul(t0, t1);
  t0 = c.add(c.mul(t2, A24.x), t1);
  Q.z = c.mul(t0, t2);
  return Q;
}
inline CPoint c_xadd(Circuit &c, const CPoint &P, const CPoint &Q,
                     const CPoint &PQ) {
  const Fe2 t0 = c.mul(c.add(P.x, P.z), c.sub(Q.x, Q.z));
  const Fe2 t1 = c.mul(c.sub(P.x, P.z), c.add(Q.x, Q.z));
  const Fe2 t2 = c.sqr(c.add(t0, t1));
  const Fe2 t3 = c.sqr(c.sub(t0, t1));
  return {c.mul(PQ.z, t2), c.mul(PQ.x, t3)};
}

// ec_ladder3pt's X1 = P + [m]Q for the 128 bits BITS of m. The doublings
// of X0 = Q read no bit, so the pairs (x + z, x - z) of X0 = [2^i]Q are
// public (SUM[i], DIF[i]), as are P and P - Q. Per bit, the reference adds
// X0 to X1 (difference X2) when the bit is set and to X2 (difference X1)
// otherwise; with (Y, D) the pair (added to, difference), the next pair is
// (S, D) when the next bit equals this one and (D, S) otherwise, so one
// conditional swap per bit follows the reference's values exactly.
inline CPoint c_ladder3pt(Circuit &c, const std::vector<Bt> &bits,
                          const CPoint &P, const CPoint &PmQ,
                          const std::vector<Fe2> &sum,
                          const std::vector<Fe2> &dif) {
  const size_t n = bits.size();
  CPoint Y = PmQ, D = P;
  c.cswap(bits[0], Y.x, D.x);
  c.cswap(bits[0], Y.z, D.z);
  for (size_t i = 0; i < n; ++i) {
    Fe2 t0 = c.mul(sum[i], c.sub(Y.x, Y.z));
    Fe2 t1 = c.mul(dif[i], c.add(Y.x, Y.z));
    const Fe2 sz = c.mul(c.sqr(c.sub(t0, t1)), D.x);
    const Fe2 sx = c.mul(c.sqr(c.add(t0, t1)), D.z);
    Y = {sx, sz};
    if (i + 1 < n) {
      const Bt e = c.bxor(bits[i], bits[i + 1]);
      c.cswap(e, Y.x, D.x);
      c.cswap(e, Y.z, D.z);
      // The swap adds a term to each combination; D is not recomputed, so
      // it is committed every eighth bit to keep its combination short.
      if (i % 8 == 7) D = {c.commit(D.x), c.commit(D.z)};
    }
  }
  // X1 is the sum when the last bit is set and the difference otherwise.
  return {c.select(bits[n - 1], Y.x, D.x), c.select(bits[n - 1], Y.z, D.z)};
}

// ec_theta_to_montgomery without the matrix: the greatest of the six
// Montgomery coefficients of the theta null point TH, as canonical wires,
// and (A + 2)/4. States what the reference requires: the three
// denominators are not zero.
struct CCurve {
  Fe2 A, a24;
};
inline Fe2 c_montgomery_coefficient(Circuit &c, const Fe2 &x, const Fe2 &z,
                                    Fe2 &den) {
  const Fe2 xx = c.sqr(c.sqr(x)), zz = c.sqr(c.sqr(z));
  den = c.sub(xx, zz);
  return c.dbl(c.add(xx, zz));
}
inline CCurve c_theta_to_montgomery(Circuit &c, const CPoint &th) {
  const Fe2 ia = Circuit::mul_i(th.x, false), ib = Circuit::mul_i(th.z, false);
  Fe2 den[3], num[3];
  num[0] = c_montgomery_coefficient(c, th.x, th.z, den[0]);
  num[1] = c_montgomery_coefficient(c, c.add(th.x, th.z), c.sub(th.x, th.z),
                                    den[1]);
  num[2] = c_montgomery_coefficient(c, c.add(ia, th.z), c.add(th.x, ib),
                                    den[2]);
  // The candidates A_k and -A_k, canonical.
  std::array<Fe2, 6> cand;
  for (size_t k = 0; k < 3; ++k) {
    cand[k] = c.canonical(c.mul(num[k], c.inv(den[k])));
    const Fe2 n = c.wire(fp2_neg(Circuit::val(cand[k])));
    c.assert_zero(c.add(cand[k], n));
    cand[k + 3] = c.canonical(n);
  }
  // The greatest (the first of equal ones, as the reference; equal
  // candidates are the same value).
  size_t best = 0;
  for (size_t k = 1; k < 6; ++k)
    if (fp2_less_than(Circuit::val(cand[best]), Circuit::val(cand[k]))) best = k;
  std::array<Bt, 6> h;
  r1cs::Lc total;
  for (size_t k = 0; k < 6; ++k) {
    h[k] = c.bit(c.witness() && k == best);
    total = total + h[k].lc;
  }
  r1cs::Builder &b = c.builder();
  b.assert_int({}, total - r1cs::Lc::constant(1));
  CCurve E;
  E.A = c.wire(c.witness() ? Circuit::val(cand[best]) : Fp2{});
  {
    std::vector<r1cs::Prod> re, im;
    for (size_t k = 0; k < 6; ++k) {
      re.push_back({h[k].lc, cand[k].re.lc});
      im.push_back({h[k].lc, cand[k].im.lc});
    }
    b.assert_int(std::move(re), E.A.re.lc);
    b.assert_int(std::move(im), E.A.im.lc);
  }
  for (size_t k = 0; k < 6; ++k) c.assert_ge(E.A, cand[k]);
  // a24 = (A + 2)/4: 4 a24 = A + 2.
  E.a24 = c.wire(fp2_half(fp2_half(
      fp2_add_one(fp2_add_one(Circuit::val(E.A))))));
  c.assert_zero(c.sub(Circuit::scale(E.a24, 4),
                      c.add(E.A, Circuit::constant2(2))));
  return E;
}

// -------------------------------------------------- the 2^130-isogeny chain --

struct CKps4 {
  Fe2 K[3];
};
inline void c_xisog_4(Circuit &c, CKps4 &kps, CPoint &B, const CPoint &P) {
  const Fe2 t1 = c.sqr(P.x);
  Fe2 t2 = c.sqr(P.z);
  const Fe2 t3 = c.add(t2, t1), t4 = c.sub(t2, t1);
  B.x = c.mul(t3, t4);
  B.z = c.sqr(t2);
  kps.K[2] = c.add(P.x, P.z);
  kps.K[1] = c.sub(P.x, P.z);
  t2 = c.dbl(t2);
  kps.K[0] = c.dbl(t2);
}
inline CPoint c_xeval_4(Circuit &c, const CPoint &Q, const CKps4 &kps) {
  Fe2 t0 = c.add(Q.x, Q.z), t1 = c.sub(Q.x, Q.z);
  CPoint R;
  R.x = c.mul(t0, kps.K[1]);
  R.z = c.mul(t1, kps.K[2]);
  t0 = c.mul(t0, t1);
  t0 = c.mul(t0, kps.K[0]);
  t1 = c.add(R.x, R.z);
  R.z = c.sub(R.x, R.z);
  t1 = c.sqr(t1);
  R.z = c.sqr(R.z);
  R.x = c.add(t0, t1);
  t0 = c.sub(t0, R.z);
  R.x = c.mul(R.x, t1);
  R.z = c.mul(R.z, t0);
  return R;
}

// iso_isogeny_2chain from the curve of public coefficient A (A24 =
// (a24 : 1)) with the kernel KERNEL: the codomain in normal form. The
// first step's checks: [2] of the first point of order 4 is a point of
// order 2 other than (0, 0), stated as x z != 0 and x^2 + A x z + z^2 = 0.
inline CCurve c_isogeny_2chain(Circuit &c, const CPoint &kernel, const Fe2 &A,
                               const Fe2 &a24, int isog_len) {
  CPoint A24 = {a24, Circuit::constant2(1)};
  int space = 1;
  for (int i = 1; i < isog_len; i *= 2) ++space;
  std::vector<CPoint> splits(static_cast<size_t>(space));
  std::vector<unsigned> todo(static_cast<size_t>(space));
  splits[0] = kernel;
  todo[0] = unsigned(isog_len);
  int current = 0;
  for (int j = 0; j < isog_len / 2 - 1; ++j) {
    while (todo[size_t(current)] != 2) {
      ++current;
      const size_t cu = size_t(current);
      splits[cu] = splits[cu - 1];
      unsigned num_dbls = todo[cu - 1] / 4 * 2 + todo[cu - 1] % 2;
      todo[cu] = todo[cu - 1] - num_dbls;
      while (num_dbls--) splits[cu] = c_xdbl_proj(c, splits[cu], A24);
    }
    if (j == 0) {
      const CPoint T = c_xdbl_proj(c, splits[size_t(current)], A24);
      const Fe2 xz = c.mul(T.x, T.z);
      c.inv(xz);
      c.assert_sum_zero({{T.x, T.x}, {T.z, T.z}, {A, xz}},
                        Circuit::constant2(0));
    }
    CKps4 kps;
    c_xisog_4(c, kps, A24, splits[size_t(current)]);
    for (int i = 0; i < current; ++i) {
      splits[size_t(i)] = c_xeval_4(c, splits[size_t(i)], kps);
      todo[size_t(i)] -= 2;
    }
    --current;
  }
  return c_theta_to_montgomery(c, splits[size_t(current)]);
}

// -------------------------------------------------------- theta structures --

inline CTheta c_hadamard(Circuit &c, const CTheta &in) {
  const Fe2 t1 = c.add(in.x, in.y), t2 = c.sub(in.x, in.y);
  const Fe2 t3 = c.add(in.z, in.t), t4 = c.sub(in.z, in.t);
  return {c.add(t1, t3), c.add(t2, t4), c.sub(t1, t3), c.sub(t2, t4)};
}
inline CTheta c_invert_point(Circuit &c, const CTheta &in) {
  const Fe2 a = c.mul(in.x, in.y), d = c.mul(in.z, in.t);
  return {c.mul(in.y, d), c.mul(in.x, d), c.mul(in.t, a), c.mul(in.z, a)};
}
inline CTheta c_pointwise_square(Circuit &c, const CTheta &in) {
  return {c.sqr(in.x), c.sqr(in.y), c.sqr(in.z), c.sqr(in.t)};
}
inline CTheta c_pointwise_product(Circuit &c, const CTheta &P, const CTheta &Q) {
  return {c.mul(P.x, Q.x), c.mul(P.y, Q.y), c.mul(P.z, Q.z), c.mul(P.t, Q.t)};
}
inline CTheta c_to_squared_theta(Circuit &c, const CTheta &in) {
  return c_hadamard(c, c_pointwise_square(c, in));
}
struct CThetaStructure {
  CTheta inv_dual_null_point, dbl_data, inv_sqr_null_point;
  bool precomputation = false;
};
inline CTheta c_extract_dual_null_point(Circuit &c, const CThetaStructure &A) {
  CTheta d;
  d.t = A.inv_dual_null_point.z;
  d.z = A.inv_dual_null_point.t;
  const Fe2 tmp = c.mul(A.dbl_data.x, A.dbl_data.t);
  d.x = c.mul(tmp, A.dbl_data.y);
  d.y = c.mul(tmp, A.dbl_data.z);
  return d;
}
inline CTheta c_theta_dbl(Circuit &c, CThetaStructure &A, const CTheta &in) {
  if (!A.precomputation) {
    A.inv_sqr_null_point = c_invert_point(
        c, c_to_squared_theta(c, c_extract_dual_null_point(c, A)));
    A.precomputation = true;
  }
  CTheta out = c_pointwise_square(c, c_to_squared_theta(c, in));
  out = c_hadamard(c, c_pointwise_product(c, out, A.inv_sqr_null_point));
  return c_pointwise_product(c, out, A.inv_dual_null_point);
}

// ------------------------------------------------------------------ gluing --

struct CSymmetric {
  Fe2 s00, s01, s10;
};
struct CSymmetricBasis {
  Fe2 delta;
  CSymmetric g1, g2, g3;
};
struct CGluing {
  CTheta inv_imageK1_8, inv_imageK2_8;
  Fe2 m[4][4];
  CTheta inv_dual_theta_null, codomain;
};
struct CCouple {
  CPoint P1, P2;
};

// gluing_special_xDBLADD (PQ = (x : 1)).
inline void c_special_xdbladd(Circuit &c, CPoint &R, CPoint &S, const CPoint &P,
                              const CPoint &Q, const Fe2 &PQx, const Fe2 &a24) {
  Fe2 t0 = c.add(P.x, P.z);
  Fe2 t1 = c.sub(P.x, P.z);
  Fe2 rx = c.sqr(t0);
  Fe2 t2 = c.sub(Q.x, Q.z);
  Fe2 sx = c.add(Q.x, Q.z);
  t0 = c.mul(t0, t2);
  Fe2 rz = c.sqr(t1);
  t1 = c.mul(t1, sx);
  t2 = c.sub(rx, rz);
  rx = c.mul(rx, rz);
  sx = c.mul(a24, t2);
  Fe2 sz = c.sub(t0, t1);
  rz = c.add(rz, sx);
  sx = c.add(t0, t1);
  rz = c.mul(rz, t2);
  sz = c.sqr(sz);
  sx = c.sqr(sx);
  sz = c.mul(sz, PQx);
  R = {rx, rz};
  S = {sx, sz};
}
// A point of the curve (A : 1) is of order 2: z != 0 and x = 0 or
// x^2 + A x z + z^2 = 0 (ec_is_two_torsion on the accepting path).
inline void c_assert_two_torsion(Circuit &c, const CPoint &P, const Fe2 &A) {
  c.inv(P.z);
  const Fe2 q = c.mul_sum({{P.x, P.x}, {P.z, P.z}, {A, c.mul(P.x, P.z)}},
                          Circuit::constant2(0));
  c.assert_sum_zero({{P.x, q}}, Circuit::constant2(0));
}
// Two points with nonzero z are different: their cross products differ.
inline void c_assert_distinct(Circuit &c, const CPoint &P, const CPoint &Q) {
  c.inv(c.mul_sum({{P.x, Q.z}, {Circuit::neg(P.z), Q.x}},
                  Circuit::constant2(0)));
}
inline CTheta c_apply_change_coord(Circuit &c, const Fe2 m[4][4],
                                   const CTheta &P, bool Pt_not_zero) {
  Fe2 r[4];
  for (size_t i = 0; i < 4; ++i) {
    std::vector<std::pair<Fe2, Fe2>> terms = {
        {P.x, m[i][0]}, {P.y, m[i][1]}, {P.z, m[i][2]}};
    if (Pt_not_zero) terms.push_back({P.t, m[i][3]});
    r[i] = c.mul_sum(terms, Circuit::constant2(0));
  }
  return {r[0], r[1], r[2], r[3]};
}
inline CTheta c_couple_point_to_theta(Circuit &c, const Fe2 m[4][4],
                                      const CCouple &T) {
  CTheta n;
  n.x = c.mul(T.P1.x, T.P2.x);
  n.y = c.mul(T.P1.x, T.P2.z);
  n.z = c.mul(T.P2.x, T.P1.z);
  n.t = c.mul(T.P1.z, T.P2.z);
  return c_apply_change_coord(c, m, n, true);
}
// compute_symmetric_element with the position of a canonical 4-torsion
// point among (T1, T2, T1 + T2) as committed bits: the six zero tests of
// the reference, the last that holds deciding as there.
inline CSymmetricBasis c_symmetric_element(Circuit &c, const CPoint &T1,
                                           const CPoint &T2) {
  CSymmetricBasis basis;
  Fe2 r1 = c.add(T1.x, T1.z), s1 = c.sub(T1.x, T1.z);
  Fe2 r2 = c.add(T2.x, T2.z), s2 = c.sub(T2.x, T2.z);
  const Bt z0 = c.is_zero(s1), z1 = c.is_zero(r1);
  const Bt z2 = c.is_zero(s2), z3 = c.is_zero(r2);
  s2 = c.mul(r1, s2);
  r1 = Circuit::mul_i(s2, true);
  r2 = c.mul(r2, s1);
  s1 = c.add(r1, r2);
  s2 = c.sub(r1, r2);
  const Bt z4 = c.is_zero(s1), z5 = c.is_zero(s2);
  const Bt n0 = Circuit::bnot(z0), n1 = Circuit::bnot(z1);
  const Bt n2 = Circuit::bnot(z2), n3 = Circuit::bnot(z3);
  const Bt n4 = Circuit::bnot(z4), n5 = Circuit::bnot(z5);
  // pos is the last index k with z_k set, 255 when none is.
  const Bt g = c.band(n3, n2);            // pos not in {2, 3} by tests 2, 3
  const Bt m = c.band(n5, n4);            // tests 4, 5 fail
  const Bt none_late = c.band(g, m);      // tests 2..5 fail
  const Bt p0 = c.band(c.band(z0, n1), none_late);  // pos == 0
  const Bt p1 = c.band(z1, none_late);              // pos == 1
  const Bt p2 = c.band(c.band(z2, n3), m);          // pos == 2
  const Bt p3 = c.band(z3, m);                      // pos == 3
  const Bt p4 = c.band(z4, n5);                     // pos == 4
  const Bt p5 = z5;                                 // pos == 5
  const Bt first = Circuit::bsum(p0, p1);
  const Bt third = Circuit::bsum(p4, p5);
  // pos & 1: 1, 3, 5 and 255 (no test holds).
  const Bt none = c.band(c.band(n0, n1), none_late);
  const Bt odd = Circuit::bsum(Circuit::bsum(p1, p3), Circuit::bsum(p5, none));
  const Bt flg1 = Circuit::bsum(Circuit::bsum(p0, p3), p4);
  const Bt flg2 = Circuit::bsum(Circuit::bsum(p1, p2), p5);

  const Fe2 tmp1 = c.select(first, T2.x, T1.x);
  const Fe2 tmp2 = c.select(first, T2.z, T1.z);
  s1 = c.sqr(tmp1);
  s2 = c.sqr(tmp2);
  basis.delta = c.sub(s1, s2);
  r1 = c.add(s1, s2);
  r2 = c.dbl(c.mul(tmp1, tmp2));
  basis.g1.s00 = Circuit::neg(r1);
  basis.g1.s01 = r2;
  basis.g1.s10 = Circuit::neg(r2);
  basis.g2.s00 = Circuit::constant2(0);
  basis.g2.s01 = c.signed_by(odd, basis.delta);
  basis.g2.s10 = basis.g2.s01;
  c.cswap(first, basis.g1.s00, basis.g2.s00);
  c.cswap(first, basis.g1.s01, basis.g2.s01);
  c.cswap(first, basis.g1.s10, basis.g2.s10);
  basis.g3.s00 = c.signed_by(flg1, Circuit::mul_i(r2, true));
  basis.g3.s01 = c.signed_by(flg2, Circuit::mul_i(r1, true));
  basis.g3.s10 = c.signed_by(flg1, Circuit::mul_i(r1, true));
  c.cswap(third, basis.g2.s00, basis.g3.s00);
  c.cswap(third, basis.g2.s01, basis.g3.s01);
  c.cswap(third, basis.g2.s10, basis.g3.s10);
  return basis;
}
inline void c_gluing_basis_compute(Circuit &c, Fe2 m[4][4], const CCouple &K1_4,
                                   const CCouple &K2_4) {
  const CSymmetricBasis B1 = c_symmetric_element(c, K1_4.P1, K2_4.P1);
  const CSymmetricBasis B2 = c_symmetric_element(c, K1_4.P2, K2_4.P2);
  const Fe2 delta12 = c.mul(B1.delta, B2.delta);
  const Fe2 zero = Circuit::constant2(0);
  auto neg = [](const Fe2 &x) { return Circuit::neg(x); };
  m[0][0] = c.mul_sum({{B1.g1.s00, B2.g1.s00},
                       {B1.g2.s00, B2.g2.s00},
                       {neg(B1.g3.s00), B2.g3.s00}},
                      delta12);
  m[0][1] = c.mul_sum({{B1.g1.s00, B2.g1.s01},
                       {B1.g2.s00, B2.g2.s01},
                       {neg(B1.g3.s00), B2.g3.s01}},
                      zero);
  m[0][2] = c.mul_sum({{B1.g1.s01, B2.g1.s00},
                       {B1.g2.s01, B2.g2.s00},
                       {neg(B1.g3.s01), B2.g3.s00}},
                      zero);
  m[0][3] = c.mul_sum({{B1.g1.s01, B2.g1.s01},
                       {B1.g2.s01, B2.g2.s01},
                       {neg(B1.g3.s01), B2.g3.s01}},
                      zero);
  m[1][0] = c.mul_sum({{B2.g2.s00, m[0][0]}, {B2.g2.s10, m[0][1]}}, zero);
  m[1][1] = c.mul_sum({{B2.g2.s01, m[0][0]}, {neg(B2.g2.s00), m[0][1]}}, zero);
  m[1][2] = c.mul_sum({{B2.g2.s00, m[0][2]}, {B2.g2.s10, m[0][3]}}, zero);
  m[1][3] = c.mul_sum({{B2.g2.s01, m[0][2]}, {neg(B2.g2.s00), m[0][3]}}, zero);
  m[2][0] = c.mul_sum({{B1.g1.s00, m[0][0]}, {B1.g1.s10, m[0][2]}}, zero);
  m[2][1] = c.mul_sum({{B1.g1.s00, m[0][1]}, {B1.g1.s10, m[0][3]}}, zero);
  m[2][2] = c.mul_sum({{B1.g1.s01, m[0][0]}, {neg(B1.g1.s00), m[0][2]}}, zero);
  m[2][3] = c.mul_sum({{B1.g1.s01, m[0][1]}, {neg(B1.g1.s00), m[0][3]}}, zero);
  m[3][0] = c.mul_sum({{B1.g1.s00, m[1][0]}, {B1.g1.s10, m[1][2]}}, zero);
  m[3][1] = c.mul_sum({{B1.g1.s00, m[1][1]}, {B1.g1.s10, m[1][3]}}, zero);
  m[3][2] = c.mul_sum({{B1.g1.s01, m[1][0]}, {neg(B1.g1.s00), m[1][2]}}, zero);
  m[3][3] = c.mul_sum({{B1.g1.s01, m[1][1]}, {neg(B1.g1.s00), m[1][3]}}, zero);
  for (size_t i = 0; i < 4; ++i) {
    m[0][i] = c.mul(m[0][i], delta12);
    m[1][i] = c.mul(m[1][i], B1.delta);
    m[2][i] = c.mul(m[2][i], B2.delta);
  }
}
// gluing_compute (verification mode) for the curves (A1 : 1) and (A2 : 1)
// with normalized A24.
inline void c_gluing_compute(Circuit &c, CGluing &out, const CCurve &E1,
                             const CCurve &E2, const CCouple &K1_8,
                             const CCouple &K2_8) {
  const CCouple K1_4 = {c_xdbl(c, K1_8.P1, E1.a24), c_xdbl(c, K1_8.P2, E2.a24)};
  const CCouple K2_4 = {c_xdbl(c, K2_8.P1, E1.a24), c_xdbl(c, K2_8.P2, E2.a24)};
  const CCouple K1_2 = {c_xdbl(c, K1_4.P1, E1.a24), c_xdbl(c, K1_4.P2, E2.a24)};
  const CCouple K2_2 = {c_xdbl(c, K2_4.P1, E1.a24), c_xdbl(c, K2_4.P2, E2.a24)};
  // verify_two_torsion.
  c_assert_two_torsion(c, K1_2.P1, E1.A);
  c_assert_two_torsion(c, K1_2.P2, E2.A);
  c_assert_two_torsion(c, K2_2.P1, E1.A);
  c_assert_two_torsion(c, K2_2.P2, E2.A);
  c_assert_distinct(c, K1_2.P1, K2_2.P1);
  c_assert_distinct(c, K1_2.P2, K2_2.P2);
  c_gluing_basis_compute(c, out.m, K1_4, K2_4);
  const CTheta TT1 =
      c_to_squared_theta(c, c_couple_point_to_theta(c, out.m, K1_8));
  const CTheta TT2 =
      c_to_squared_theta(c, c_couple_point_to_theta(c, out.m, K2_8));
  c.assert_zero(TT1.t);
  c.assert_zero(TT2.t);
  c.assert_nonzero({TT1.x, TT2.x, TT1.y, TT2.z, TT1.z});
  const Fe2 zero = Circuit::constant2(0);
  out.codomain.x = c.mul(TT1.x, TT2.x);
  out.codomain.y = c.mul(TT1.y, TT2.x);
  out.codomain.z = c.mul(TT1.x, TT2.z);
  out.codomain.t = zero;
  out.inv_dual_theta_null.x = c.mul(TT1.y, TT2.z);
  out.inv_dual_theta_null.y = out.codomain.z;
  out.inv_dual_theta_null.z = out.codomain.y;
  out.inv_dual_theta_null.t = zero;
  out.inv_imageK1_8.x = c.mul(TT1.z, out.inv_dual_theta_null.z);
  out.inv_imageK1_8.z = c.mul(TT1.x, out.inv_dual_theta_null.x);
  out.inv_imageK1_8.y = out.inv_imageK1_8.x;
  out.inv_imageK1_8.t = out.inv_imageK1_8.z;
  out.inv_imageK2_8.x = c.mul(TT2.y, out.inv_dual_theta_null.y);
  out.inv_imageK2_8.y = c.mul(TT2.x, out.inv_dual_theta_null.x);
  out.inv_imageK2_8.z = out.inv_imageK2_8.x;
  out.inv_imageK2_8.t = out.inv_imageK2_8.y;
  out.codomain = c_hadamard(c, out.codomain);
}
struct CBary {
  Fe2 u, v, w;
};
inline CBary c_bary(Circuit &c, const CPoint &P, const CPoint &Q,
                    const CPoint &PmQ) {
  Fe2 t0 = c.add(P.x, P.z), t1 = c.sub(P.x, P.z);
  Fe2 t2 = c.add(Q.x, Q.z), t3 = c.sub(Q.x, Q.z);
  t0 = c.mul(t0, t3);
  t1 = c.mul(t1, t2);
  t2 = c.add(t1, t0);
  t3 = c.sub(t1, t0);
  t0 = c.sqr(c.mul(PmQ.z, t2));
  t1 = c.mul(t3, PmQ.x);
  t2 = c.mul(t3, PmQ.z);
  t3 = c.sqr(t1);
  CBary uvw;
  uvw.u = c.add(t3, t0);
  uvw.v = c.sub(t3, t0);
  uvw.w = c.dbl(c.mul(t1, t2));
  return uvw;
}
inline CTheta c_eval_point_bary(Circuit &c, const CBary &c1, const CBary &c2,
                                const CGluing &phi, const CTheta &aux_inv,
                                bool dual_codomain) {
  CTheta T1, T2;
  T1.x = c.mul(c1.u, c2.u);
  T2.t = c.mul(c1.v, c2.v);
  T1.x = c.add(T1.x, T2.t);
  T1.y = c.mul(c1.u, c2.w);
  T1.z = c.mul(c1.w, c2.u);
  T1.t = c.mul(c1.w, c2.w);
  T2.x = c.add(c1.u, c1.v);
  T2.y = c.add(c2.u, c2.v);
  T2.x = c.mul(T2.x, T2.y);
  T2.x = c.sub(T2.x, T1.x);
  T2.y = c.mul(c1.v, c2.w);
  T2.z = c.mul(c1.w, c2.v);
  T2.t = Circuit::constant2(0);
  T1 = c_pointwise_square(c, c_apply_change_coord(c, phi.m, T1, true));
  T2 = c_pointwise_square(c, c_apply_change_coord(c, phi.m, T2, false));
  T1 = {c.sub(T1.x, T2.x), c.sub(T1.y, T2.y), c.sub(T1.z, T2.z),
        c.sub(T1.t, T2.t)};
  T1 = c_hadamard(c, T1);
  CTheta image = c_pointwise_product(c, T1, aux_inv);
  if (!dual_codomain) image = c_hadamard(c, image);
  return image;
}

// ------------------------------------------------ the (2, 2)-isogeny chain --

inline void c_theta_isogeny_compute(Circuit &c, CThetaStructure &out,
                                    const CTheta &T1_8, const CTheta &T2_8,
                                    bool dual_domain, bool verify) {
  out.precomputation = false;
  CTheta TT1, TT2;
  if (dual_domain) {
    TT1 = c_to_squared_theta(c, c_hadamard(c, T1_8));
    TT2 = c_to_squared_theta(c, c_hadamard(c, T2_8));
  } else {
    TT1 = c_to_squared_theta(c, T1_8);
    TT2 = c_to_squared_theta(c, T2_8);
  }
  if (verify) c.assert_nonzero({TT2.x, TT2.y, TT2.z, TT2.t, TT1.x, TT1.y});
  const Fe2 t1 = c.mul(TT1.y, TT2.t);
  const Fe2 t2 = c.mul(TT1.x, TT2.z);
  out.inv_dual_null_point.x = c.mul(t1, TT2.z);
  out.inv_dual_null_point.z = c.mul(t1, TT2.x);
  out.inv_dual_null_point.y = c.mul(t2, TT2.t);
  out.inv_dual_null_point.t = c.mul(t2, TT2.y);
  out.dbl_data = {TT2.x, TT1.x, TT1.y, TT2.y};
  if (verify)
    c.assert_sum_zero({{TT1.z, out.inv_dual_null_point.z},
                       {Circuit::neg(TT1.t), out.inv_dual_null_point.t}},
                      Circuit::constant2(0));
}
inline CTheta c_theta_isogeny_eval(Circuit &c, const CThetaStructure &phi,
                                   const CTheta &P, bool dual_domain) {
  const CTheta out = dual_domain ? c_to_squared_theta(c, c_hadamard(c, P))
                                 : c_to_squared_theta(c, P);
  return c_pointwise_product(c, out, phi.inv_dual_null_point);
}

// theta_chain_compute_and_eval_verify: the first curve of the codomain of
// the (2^n, 2^n)-isogeny from E1 x E2 with the kernel ((T1.P1, T1.P2),
// (T2.P1, T2.P2)), with every check of the reference's verification mode.
// STEPS, when not zero, stops after the gluing and that many generic steps
// (for the measurements of parts) and returns an unconstrained curve.
inline CCurve c_theta_chain(Circuit &c, unsigned n, const CCurve &E1,
                            const CCurve &E2, const CCouple &kerT1,
                            const CCouple &kerT2, unsigned steps = 0) {
  size_t space = 1;
  for (unsigned i = 1; i < n; i *= 2) ++space;
  std::vector<unsigned> todo(space);
  todo[0] = n;
  std::vector<CTheta> thetaQ1(space), thetaQ2(space);
  CGluing first_step;
  int current = 0;
  // gluing_start_chain.
  {
    std::vector<CCouple> T[4];
    const CPoint pts[4] = {kerT1.P1, kerT1.P2, kerT2.P1, kerT2.P2};
    const Fe2 *a24[4] = {&E1.a24, &E2.a24, &E1.a24, &E2.a24};
    for (size_t i = 0; i < 4; ++i) {
      T[i].resize(space);
      // batch_ec_normalise_points: x / z, which requires z != 0.
      T[i][0] = {CPoint{c.mul(pts[i].x, c.inv(pts[i].z)), Circuit::constant2(1)},
                 CPoint{Circuit::constant2(1), Circuit::constant2(0)}};
    }
    while (todo[size_t(current)] != 1) {
      ++current;
      const size_t cu = size_t(current);
      const unsigned num_dbls =
          todo[cu - 1] >= 16 ? todo[cu - 1] / 2 : todo[cu - 1] - 1;
      for (size_t i = 0; i < 4; ++i) {
        CPoint R1 = T[i][cu - 1].P1, R0 = T[i][cu - 1].P2;
        for (unsigned k = 0; k < num_dbls; ++k)
          c_special_xdbladd(c, R1, R0, R1, R0, T[i][0].P1.x, *a24[i]);
        T[i][cu] = {R1, R0};
      }
      todo[cu] = todo[cu - 1] - num_dbls;
    }
    const size_t cu = size_t(current);
    const CCouple K1_8 = {T[0][cu].P1, T[1][cu].P1};
    const CCouple K2_8 = {T[2][cu].P1, T[3][cu].P1};
    c_gluing_compute(c, first_step, E1, E2, K1_8, K2_8);
    CBary a1 = c_bary(c, K1_8.P1, T[0][0].P1, T[0][cu].P2);
    CBary a2 = c_bary(c, K1_8.P2, T[1][0].P1, T[1][cu].P2);
    thetaQ1[0] = c_eval_point_bary(c, a1, a2, first_step,
                                   first_step.inv_imageK1_8, true);
    a1 = c_bary(c, K2_8.P1, T[2][0].P1, T[2][cu].P2);
    a2 = c_bary(c, K2_8.P2, T[3][0].P1, T[3][cu].P2);
    thetaQ2[0] = c_eval_point_bary(c, a1, a2, first_step,
                                   first_step.inv_imageK2_8, true);
    --todo[0];
    const CTheta inv_phiK1 = c_invert_point(c, thetaQ1[0]);
    const CTheta inv_phiK2 = c_invert_point(c, thetaQ2[0]);
    thetaQ1[0] = c_hadamard(c, thetaQ1[0]);
    thetaQ2[0] = c_hadamard(c, thetaQ2[0]);
    for (size_t j = 1; j < cu; ++j) {
      a1 = c_bary(c, T[0][j].P1, T[0][0].P1, T[0][j].P2);
      a2 = c_bary(c, T[1][j].P1, T[1][0].P1, T[1][j].P2);
      thetaQ1[j] = c_eval_point_bary(c, a1, a2, first_step, inv_phiK1, false);
      a1 = c_bary(c, T[2][j].P1, T[2][0].P1, T[2][j].P2);
      a2 = c_bary(c, T[3][j].P1, T[3][0].P1, T[3][j].P2);
      thetaQ2[j] = c_eval_point_bary(c, a1, a2, first_step, inv_phiK2, false);
      --todo[j];
    }
    --current;
  }
  CThetaStructure step;
  step.inv_dual_null_point = c_invert_point(c, first_step.codomain);
  step.inv_sqr_null_point =
      c_invert_point(c, c_to_squared_theta(c, first_step.codomain));
  step.precomputation = true;
  for (unsigned i = 1; current >= 0 && todo[size_t(current)]; ++i) {
    if (steps != 0 && i > steps) return CCurve{};
    const bool is_not_step2 = i != 1;
    while (todo[size_t(current)] != 1) {
      ++current;
      const size_t cu = size_t(current);
      const unsigned num_dbls = todo[cu - 1] / 2;
      thetaQ1[cu] = thetaQ1[cu - 1];
      thetaQ2[cu] = thetaQ2[cu - 1];
      for (unsigned k = 0; k < num_dbls; ++k)
        thetaQ1[cu] = c_theta_dbl(c, step, thetaQ1[cu]);
      for (unsigned k = 0; k < num_dbls; ++k)
        thetaQ2[cu] = c_theta_dbl(c, step, thetaQ2[cu]);
      todo[cu] = todo[cu - 1] - num_dbls;
    }
    const size_t cu = size_t(current);
    c_theta_isogeny_compute(c, step, thetaQ1[cu], thetaQ2[cu], is_not_step2,
                            i != n - 1);
    for (size_t j = 0; j < cu; ++j) {
      thetaQ1[j] = c_theta_isogeny_eval(c, step, thetaQ1[j], is_not_step2);
      thetaQ2[j] = c_theta_isogeny_eval(c, step, thetaQ2[j], is_not_step2);
      --todo[j];
    }
    --current;
  }
  // splitting_to_elliptic_product.
  const CTheta in = c_extract_dual_null_point(c, step);
  const CTheta d = {c.add(in.x, in.z), c.add(in.y, in.t), c.sub(in.y, in.t),
                    c.sub(in.x, in.z)};
  c.assert_nonzero({d.x, d.y, d.z, d.t});
  c.assert_sum_zero({{d.x, d.t}, {Circuit::neg(d.y), d.z}},
                    Circuit::constant2(0));
  // splitting_check_valid_theta_null_point of (x : y): x^4 != y^4.
  const Fe2 x4 = c.sqr(c.sqr(d.x));
  const Fe2 y4 = c.sqr(c.sqr(d.y));
  c.inv(c.sub(x4, y4));
  return c_theta_to_montgomery(c, CPoint{d.x, d.z});
}

// --------------------------------------------------- bases from the hints --

// ec_xDBLADD: R = 2P and S = P + Q for the difference PQ.
inline void c_xdbladd(Circuit &c, CPoint &R, CPoint &S, const CPoint &P,
                      const CPoint &Q, const CPoint &PQ, const Fe2 &a24) {
  Fe2 t0 = c.add(P.x, P.z);
  Fe2 t1 = c.sub(P.x, P.z);
  Fe2 rx = c.sqr(t0);
  Fe2 t2 = c.sub(Q.x, Q.z);
  Fe2 sx = c.add(Q.x, Q.z);
  t0 = c.mul(t0, t2);
  Fe2 rz = c.sqr(t1);
  t1 = c.mul(t1, sx);
  t2 = c.sub(rx, rz);
  rx = c.mul(rx, rz);
  sx = c.mul(a24, t2);
  Fe2 sz = c.sub(t0, t1);
  rz = c.add(rz, sx);
  sx = c.add(t0, t1);
  rz = c.mul(rz, t2);
  sz = c.sqr(sz);
  sx = c.sqr(sx);
  sz = c.mul(sz, PQ.x);
  sx = c.mul(sx, PQ.z);
  R = {rx, rz};
  S = {sx, sz};
}

// fp2_sqrt of A, for A a square with a nonzero imaginary part (OUTSIDE is
// set otherwise, and no assignment satisfies the constraints). The two
// roots +-r have the same norm N = r0^2 + r1^2, which is not 0. With
// delta the root of N(A) that is a square of F_p and s = 2 (delta + a0)
// (not 0, as a1 != 0), the reference returns (y / 2, a1 / y) for
// y = s^((p+1)/4) when s is a square, and (-a1 / y, -y / 2) for the same y
// (then y^2 = -s) otherwise; x^((p+1)/4) is a square of F_p for every x,
// since (p+1)/4 is even. The first root has norm delta and 2 r0 = y, the
// second norm -delta and -2 r1 = y. So the reference's root is the one
// with: N a square and 2 r0 a square, or N not a square and -2 r1 a
// square; r0 and r1 are not 0 (2 r0 r1 = a1), and of x and -x exactly one
// is a square (p = 3 mod 4), so exactly one of the two roots qualifies.
// The constraints: r^2 = A; a1 has an inverse; for a committed bit q,
// u^2 = N when q and -N otherwise (which fixes q: N is a square or not);
// v^2 = 2 r0 when q and -2 r1 otherwise.
inline Fe2 c_sqrt(Circuit &c, const Fe2 &a, bool &outside) {
  r1cs::Builder &bd = c.builder();
  const Fp2 av = Circuit::val(a);
  const Fp2 rv = fp2_sqrt(av);
  if (c.witness() && (fp::is_zero(av.im) || !(fp2_sqr(rv) == av)))
    outside = true;
  const Fe2 r = c.wire(rv);
  c.assert_sum_zero({{r, r}}, Circuit::neg(a));
  c.finv(a.im);
  const Fp nv = fp::add(fp::sqr(rv.re), fp::sqr(rv.im));
  const Fe N = c.wire(nv);
  bd.assert_mod({{r.re.lc, r.re.lc}, {r.im.lc, r.im.lc}}, N.lc);
  const bool qv = fp::is_square(nv);
  const Bt q = c.bit(qv);
  const Fe g = c.fmul(Circuit::of_bit(q), N);
  const Fe u = c.wire(fp::sqrt(qv ? nv : fp::neg(nv)));
  bd.assert_mod({{u.lc, u.lc}}, g.lc * 2 - N.lc);
  const Fe h = c.fmul(Circuit::of_bit(q), Circuit::add(r.re, r.im));
  const Fp two_r0 = fp::add(rv.re, rv.re);
  const Fp minus_two_r1 = fp::neg(fp::add(rv.im, rv.im));
  const Fe v = c.wire(fp::sqrt(qv ? two_r0 : minus_two_r1));
  bd.assert_mod({{v.lc, v.lc}}, h.lc * 2 - r.im.lc * 2);
  return r;
}

// difference_point for a curve (A : 1): P - Q in the reference's choice
// (the sum is not used by verification).
inline CPoint c_difference_point(Circuit &c, const CPoint &P, const CPoint &Q,
                                 const Fe2 &A, bool &outside) {
  Fe2 t0 = c.mul(P.x, Q.x);
  Fe2 t1 = c.mul(P.z, Q.z);
  Fe2 Bxx = c.sqr(c.sub(t0, t1));
  Fe2 Bxz = c.add(t0, t1);
  t0 = c.mul(P.x, Q.z);
  t1 = c.mul(P.z, Q.x);
  Fe2 Bzz = c.add(t0, t1);
  Bxz = c.mul(Bxz, Bzz);
  Bzz = c.sqr(c.sub(t0, t1));
  t0 = c.mul(t0, t1);
  t0 = c.mul(t0, A);
  Bxz = c.add(Bxz, c.dbl(t0));
  // The normalization by C C_bar^2 conj(Bzz), with C = 1.
  t0 = Circuit::conj(Bzz);
  Bxx = c.mul(Bxx, t0);
  Bxz = c.mul(Bxz, t0);
  Bzz = c.mul(Bzz, t0);
  const Fe2 sq = c.sqr(Bxz);
  const Fe2 pr = c.mul(Bxx, Bzz);
  t0 = c_sqrt(c, c.sub(sq, pr), outside);
  return {c.sub(Bxz, t0), Bzz};
}

// clear_cofactor_for_maximal_even_order: [3] by the reference's ladder
// (two xDBLADD from (P, O)), then 324 - f doublings.
inline CPoint c_clear_cofactor(Circuit &c, const CPoint &P, const Fe2 &a24,
                               int f) {
  CPoint R0 = P, R1 = {Circuit::constant2(1), Circuit::constant2(0)};
  c_xdbladd(c, R0, R1, R0, R1, P, a24);
  c_xdbladd(c, R0, R1, R0, R1, P, a24);
  CPoint X = R1;
  for (int i = 0; i < int(kTorsionEvenPower) - f; ++i) X = c_xdbl(c, X, a24);
  return X;
}

struct CBasis {
  CPoint P, Q, PmQ;
};
// ec_curve_to_basis_2f_from_hint for a curve with A != 0 and a hint with
// hint_P != 0 (OUTSIDE is set otherwise): HINT is the hint's eight bits,
// bit 0 the flag hint_A. P = (n A : 1) without the flag and
// (-A : 1 + i n) with it, for n = hint_P; Q = (-(A z_P + x_P) : z_P) in
// both cases (the reference's two formulas agree with this one).
inline CBasis c_basis_from_hint(Circuit &c, const CCurve &E,
                                const std::vector<Bt> &hint, int f,
                                bool &outside) {
  r1cs::Lc nl;
  unsigned nv = 0;
  for (unsigned k = 0; k < 7; ++k) {
    nl = nl + hint[k + 1].lc * int32_t(1u << k);
    nv |= unsigned(hint[k + 1].v) << k;
  }
  const Fe n = {nl, fp::small(nv)};
  if (c.witness() && (nv == 0 || fp2_is_zero(Circuit::val(E.A))))
    outside = true;
  c.finv(n);
  c.inv(E.A);
  const Fe m = c.fmul(Circuit::of_bit(hint[0]), n);
  CPoint P, Q;
  P.z = {Circuit::constant(1), m};
  const Fe2 nA = c.mul(E.A, Fe2{n, Circuit::constant(0)});
  P.x = c.select(hint[0], Circuit::neg(E.A), nA);
  const Fe2 az = c.mul(E.A, P.z);
  Q.x = Circuit::neg(c.add(az, P.x));
  Q.z = P.z;
  CBasis B;
  B.P = c_clear_cofactor(c, P, E.a24, f);
  B.PmQ = c_clear_cofactor(c, Q, E.a24, f);
  B.Q = c_difference_point(c, B.P, B.PmQ, E.A, outside);
  return B;
}

// ------------------------------------------------------------ the matrix --

// A nonnegative integer: its combination and its honest value.
struct Zn {
  r1cs::Lc lc;
  Scalar v;
};
inline Limbs limbs_of(const Scalar &s) {
  Limbs l{};
  for (size_t i = 0; i < 4; ++i) l[i] = s.w[i];
  return l;
}
inline Fp fp_of(const Scalar &s) { return fp::from_canonical(limbs_of(s)); }
// The bits B of an integer as a combination: sum_i 2^i b_i in the radix.
inline r1cs::Lc bits_lc(const r1cs::Radix &rx, const std::vector<Bt> &b) {
  r1cs::Lc sum;
  for (size_t i = 0; i < b.size(); ++i)
    sum = sum + (b[i].lc * int32_t(1u << (i % rx.w))).shifted(uint32_t(i / rx.w));
  return sum;
}

// The four entries of the signature's matrix, in the order 00, 01, 10, 11,
// each as 198 committed bits (so below 2^198), with
// check_canonical_basis_change_matrix: scanning in that order, until an
// entry other than 0 and 2^197 has been seen below 2^197, no entry is
// above 2^197. With t the top bit and z the bit "the low 197 bits are 0",
// an entry is above 2^197 when t (1 - z) and strictly between 0 and 2^197
// when (1 - t)(1 - z).
inline void c_matrix(Circuit &c, const Scalar entries[4], Zn out[4],
                     bool &outside) {
  r1cs::Builder &bd = c.builder();
  const r1cs::Radix &rx = bd.radix();
  const size_t top = kResponseTorsion - 1;
  Bt open = {r1cs::Lc::constant(1), true};  // no entry has normalized yet
  for (size_t k = 0; k < 4; ++k) {
    const Scalar &e = entries[k];
    if (c.witness() && !e.less(Scalar::pow2(kResponseTorsion))) outside = true;
    std::vector<Bt> low;
    Scalar lv;
    for (size_t i = 0; i < top; ++i) {
      low.push_back(c.bit(e.bit(i)));
      if (e.bit(i)) lv.w[i / 64] |= uint64_t{1} << (i % 64);
    }
    const Bt t = c.bit(e.bit(top));
    const Zn lw = {bd.scalar_wire(limbs_of(lv)), lv};
    bd.assert_int({}, lw.lc - bits_lc(rx, low));
    // z = (low == 0), with an inverse of a nonzero low part.
    const Bt z = c.bit(lv.is_zero());
    const Fe iv = c.wire(fp::inv(fp_of(lv)));
    bd.assert_mod({{lw.lc, iv.lc}}, r1cs::Lc::constant(1) - z.lc);
    bd.assert_mod({{lw.lc, z.lc}}, r1cs::Lc());
    const Bt tz = c.band(t, z);
    const r1cs::Lc above = t.lc - tz.lc;
    const Bt between = {r1cs::Lc::constant(1) - t.lc - z.lc + tz.lc,
                        !t.v && !z.v};
    bd.assert_mod({{open.lc, above}}, r1cs::Lc());
    open = c.band(open, Circuit::bnot(between));
    out[k].lc = lw.lc + (t.lc * int32_t(1u << (top % rx.w)))
                            .shifted(uint32_t(top / rx.w));
    out[k].v = e.less(Scalar::pow2(kResponseTorsion)) ? e : lv;
  }
}

// ----------------------------------------------------- the biscalar action --

// The rounds of the Euclidean chain and the bits of its last scalar that
// the relation covers (the header of sqisign.h: completeness).
inline constexpr size_t kBiscalarRounds = 352;
inline constexpr size_t kBiscalarTailBits = 64;

// ec_biscalar_mul_verif: [a]P + [b]Q on the curve of A24 = (a24 : 1) with
// A != 0, for the basis (P, Q, P - Q), as the reference computes it up to
// the projective factor of the result, with every rejection of the
// reference.
//
// The main loop is followed round by round on the scalars (integer
// constraints) and on the points. A round, with (s0, s1) and (x0, x1, xd):
//   done = (s0 == 0) (a committed bit with an inverse of a nonzero s0):
//     the loop has ended and the round changes nothing;
//   swap = (s1 < s0), by a committed slack: swap (s0 - s1 - 1) +
//     (1 - swap)(s1 - s0) = k1 >= 0; then (m, M) = (min, max) and the
//     points swapped accordingly;
//   m = 2 hm + pm and M = 2 hM + pM with committed halves and parity bits;
//   lt = (M < 4 m), by a slack as for swap;
//   the reference's four branches as bits: B1 = lt, B2 = not lt and
//     pm = pM, B3 = neither and pM = 0, B4 otherwise (each zero when done);
//   the new scalars: s0' = hm in B4 and m otherwise; s1' = M - m in B1,
//     hM - hm in B2 (= (M - m)/2), hM in B3, M otherwise;
//   the points: one differential addition of two of (x0, x1, xd) with the
//     third as difference (xd in B1 and B2, x0 in B3, x1 in B4; xADD is
//     symmetric in its first two arguments), and one doubling (of x1 in
//     B2 and B3, of x0 in B4), selected by the bits; the sum goes to x0
//     (B1, B2) or xd (B3, B4), the double to x1 (B2, B3) or x0 (B4), and
//     in B1 xd becomes the old x0;
//   the reference's rejections: the sum has no zero coordinate (every
//     branch), nor has the double (B2, B3, B4). The products x z of both
//     are multiplied into an accumulator, with 1 in place of a value that
//     the reference does not test, and the accumulator has an inverse.
// After kBiscalarRounds rounds s0 = 0 is stated: the loop has ended.
//
// The tail. The reference doubles x1 while s1 is even, multiplies by the
// odd rest with a 198-step ladder unless it is 1, and rejects a result
// with a zero coordinate. The relation computes [s1] x1 by one ladder over
// kBiscalarTailBits bits of s1 (stated to be below 2^kBiscalarTailBits)
// and states that the result has no zero coordinate. These agree: x1 has
// no zero coordinate (it was tested when it was made, or is Q), so the
// relation's ladder is exact projectively (a step from (O, x1) with the
// difference x1 returns (O, x1) projectively). If its result is not O or
// (0, 0), neither is [2^v] x1 for v the 2-adic valuation of s1 (an odd
// multiple of O or of (0, 0) is itself), so the reference's ladder runs on
// a point with nonzero coordinates and is exact as well, and its result
// is the same point, without a zero coordinate. The result is used only
// through x / z (the gluing normalizes the kernel points), which is why
// the projective factor is free.
//
// Completeness: a chain of more than kBiscalarRounds rounds, or whose last
// scalar has more than kBiscalarTailBits bits, sets OUTSIDE.
inline CPoint c_biscalar(Circuit &c, const CBasis &B, const Zn &a, const Zn &b,
                         const Fe2 &a24, bool &outside) {
  using Lc = r1cs::Lc;
  r1cs::Builder &bd = c.builder();
  const Lc one = Lc::constant(1);
  Scalar sone;
  sone.w[0] = 1;
  auto zwire = [&](const Scalar &v) {
    return Zn{bd.scalar_wire(limbs_of(v)), v};
  };
  auto point_mux = [&](const CPoint &base,
                       const std::vector<std::pair<Bt, CPoint>> &alts) {
    std::vector<std::pair<Bt, Fe2>> xs, zs;
    for (const auto &[s, p] : alts) {
      xs.push_back({s, p.x});
      zs.push_back({s, p.z});
    }
    const Fe2 x = c.mux(base.x, xs);
    const Fe2 z = c.mux(base.z, zs);
    return CPoint{x, z};
  };
  // The reference's first rejections: a zero coordinate in the basis, and
  // both scalars zero.
  c.assert_nonzero({B.P.x, B.P.z, B.Q.x, B.Q.z, B.PmQ.x, B.PmQ.z});
  c.finv(Fe{a.lc + b.lc, fp_of(a.v.add(b.v))});
  Zn s0 = a, s1 = b;
  CPoint x0 = B.P, x1 = B.Q, xd = B.PmQ;
  Fe2 acc = Circuit::constant2(1);
  for (size_t r = 0; r < kBiscalarRounds; ++r) {
    // The scalars.
    const Bt dz = c.bit(s0.v.is_zero());
    const Fe iv = c.wire(fp::inv(fp_of(s0.v)));
    bd.assert_mod({{s0.lc, iv.lc}}, one - dz.lc);
    bd.assert_mod({{s0.lc, dz.lc}}, Lc());
    const bool swv = s1.v.less(s0.v);
    const Bt sw = c.bit(swv);
    const Zn k1 = zwire(swv ? s0.v.sub(s1.v).sub(sone) : s1.v.sub(s0.v));
    bd.assert_int({{sw.lc, (s0.lc - s1.lc) * 2 - one}}, k1.lc - s1.lc + s0.lc);
    const Zn d = zwire(swv ? s0.v.sub(s1.v) : Scalar{});
    bd.assert_int({{sw.lc, s0.lc - s1.lc}}, d.lc);
    const Zn m = {s0.lc - d.lc, s0.v.sub(d.v)};
    const Zn M = {s1.lc + d.lc, s1.v.add(d.v)};
    const Zn hm = zwire(m.v.shr1());
    const Zn hM = zwire(M.v.shr1());
    const Bt pm = c.bit(m.v.is_odd());
    const Bt pM = c.bit(M.v.is_odd());
    bd.assert_int({}, m.lc - hm.lc * 2 - pm.lc);
    bd.assert_int({}, M.lc - hM.lc * 2 - pM.lc);
    const Scalar m4 = m.v.shl(2);
    const bool ltv = M.v.less(m4);
    const Bt lt = c.bit(ltv);
    const Zn k2 = zwire(ltv ? m4.sub(M.v).sub(sone) : M.v.sub(m4));
    bd.assert_int({{lt.lc, (m.lc * 4 - M.lc) * 2 - one}},
                  k2.lc - M.lc + m.lc * 4);
    const Bt nd = Circuit::bnot(dz);
    const Bt B1 = c.band(nd, lt);
    const Bt pp = c.band(pm, pM);
    const Bt eq = {one - pm.lc - pM.lc + pp.lc * 2, pm.v == pM.v};
    const Bt rest = {nd.lc - B1.lc, nd.v && !B1.v};
    const Bt B2 = c.band(rest, eq);
    const Bt rest2 = {rest.lc - B2.lc, rest.v && !B2.v};
    const Bt B3 = c.band(rest2, Circuit::bnot(pM));
    const Bt B4 = {rest2.lc - B3.lc, rest2.v && !B3.v};
    Scalar n0 = m.v, n1 = M.v;
    if (B1.v) {
      n1 = M.v.sub(m.v);
    } else if (B2.v) {
      n1 = hM.v.sub(hm.v);
    } else if (B3.v) {
      n1 = hM.v;
    } else if (B4.v) {
      n0 = hm.v;
    }
    const Zn t0 = zwire(n0);
    const Zn t1 = zwire(n1);
    bd.assert_int({{B4.lc, hm.lc - m.lc}}, t0.lc - m.lc);
    bd.assert_int({{B1.lc, -m.lc},
                   {B2.lc, hM.lc - hm.lc - M.lc},
                   {B3.lc, hM.lc - M.lc}},
                  t1.lc - M.lc);
    // The points.
    c.cswap(sw, x0.x, x1.x);
    c.cswap(sw, x0.z, x1.z);
    const Bt b12 = Circuit::bsum(B1, B2), b23 = Circuit::bsum(B2, B3);
    const Bt b34 = Circuit::bsum(B3, B4), b234 = Circuit::bsum(b23, B4);
    const CPoint U = point_mux(x1, {{B4, x0}});
    const CPoint V = point_mux(xd, {{b12, x0}});
    const CPoint W = point_mux(xd, {{B3, x0}, {B4, x1}});
    const CPoint sum = c_xadd(c, U, V, W);
    const CPoint dbl = c_xdbl(c, U, a24);
    const CPoint y0 = point_mux(x0, {{b12, sum}, {B4, dbl}});
    const CPoint y1 = point_mux(x1, {{b23, dbl}});
    const CPoint yd = point_mux(xd, {{B1, x0}, {b34, sum}});
    const Fe2 e1 = c.mul(sum.x, sum.z);
    const Fe2 g1 = c.mux(Circuit::constant2(1), {{nd, e1}});
    const Fe2 e2 = c.mul(dbl.x, dbl.z);
    const Fe2 g2 = c.mux(Circuit::constant2(1), {{b234, e2}});
    acc = c.mul(c.mul(acc, g1), g2);
    x0 = y0;
    x1 = y1;
    xd = yd;
    s0 = t0;
    s1 = t1;
  }
  if (c.witness() && (!s0.v.is_zero() || s1.v.w[1] != 0 || s1.v.w[2] != 0 ||
                      s1.v.w[3] != 0))
    outside = true;
  bd.assert_int({}, s0.lc);
  c.inv(acc);
  // The tail: [s1] x1 by a ladder over the bits of s1.
  std::vector<Bt> beta;
  for (size_t i = 0; i < kBiscalarTailBits; ++i)
    beta.push_back(c.bit(s1.v.bit(i)));
  bd.assert_int({}, s1.lc - bits_lc(bd.radix(), beta));
  CPoint R0 = {Circuit::constant2(1), Circuit::constant2(0)}, R1 = x1;
  for (size_t i = kBiscalarTailBits; i-- > 0;) {
    const Bt s = i + 1 == kBiscalarTailBits ? beta[i]
                                             : c.bxor(beta[i], beta[i + 1]);
    c.cswap(s, R0.x, R1.x);
    c.cswap(s, R0.z, R1.z);
    c_xdbladd(c, R0, R1, R0, R1, x1, a24);
  }
  c.cswap(beta[0], R0.x, R1.x);
  c.cswap(beta[0], R0.z, R1.z);
  c.assert_nonzero({R0.x, R0.z});
  return R0;
}

}  // namespace proofs::gordiehowe::examples::sqisign

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_CIRCUIT_H_
