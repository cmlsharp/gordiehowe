// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the host side of SQIsign verification (NIST additional
// signatures, round 3 package; parameter set p324_3, p = 3 2^324 - 1),
// free of the proof system's headers: F_p and F_{p^2} = F_p[i]/(i^2 + 1),
// x-only Montgomery arithmetic, the 2^130-isogeny of the challenge, the
// (2^196, 2^196)-isogeny between elliptic products in theta coordinates,
// and verify(), a port of the reference's protocols_verify
// (Reference_Implementation/src/verification/ref/lvlx/verify.c) that
// follows it function by function, each under the reference's name:
//
//   src/gf/ref/lvlx/fp2.c                fp2_*
//   src/ec/ref/lvlx/{ec,basis,isog,normalize}.c
//   src/hd/ref/lvlx/{gluing,theta_isogenies,theta_structure,splitting,hd}.c
//   src/verification/ref/lvlx/{verify,common,encode_public}.c
//
// Field elements are kept in Montgomery form (R = 2^384) with canonical
// representatives, so equality of elements is equality of the limbs; the
// values the reference computes are functions of field elements only, so
// the internal form is free.
//
// Three places where the port departs from the letter of the reference,
// none of which changes an accepted signature:
//   - gluing_start_chain returns the stack index `current`, and returns 0
//     when gluing_compute rejects, which its caller cannot tell from a
//     chain whose stack is empty; the caller then reads an uninitialized
//     theta structure. The port rejects there.
//   - the debug-only order tests (NDEBUG is defined in the reference's
//     release build) are absent.
//   - the secret-independent constant-time idioms (masks, cswap) are
//     plain branches.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_SQISIGN_HOST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_SQISIGN_HOST_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/examples/sigpop/host.h"

namespace proofs::gordiehowe::examples::sqisign {

using sigpop::ByteVec;

// ------------------------------------------------------------ parameters --

// p324_3 (src/precomp/ref/p324_3/include/{ec_params,encoded_sizes}.h).
constexpr size_t kTorsionEvenPower = 324;   // p + 1 = 3 2^324
constexpr size_t kCofactorBits = 2;         // the cofactor 3
constexpr size_t kChallengeBits = 128;
constexpr size_t kResponseBits = 196;
constexpr size_t kEcExtraTorsion = 2;
constexpr size_t kHdExtraTorsion = 2;
constexpr size_t kFpBytes = 41;
constexpr size_t kFp2Bytes = 2 * kFpBytes;
constexpr size_t kResponseBytes = 25;
constexpr size_t kChallengeBytes = 16;
constexpr size_t kPkBytes = kFp2Bytes + 1;
constexpr size_t kSigBytes = kFp2Bytes + 4 * kResponseBytes + kChallengeBytes + 2;
// The challenge isogeny's length and the order of the response bases.
constexpr size_t kChallengeLength = kChallengeBits + kEcExtraTorsion;  // 130
constexpr size_t kResponseTorsion = kResponseBits + kHdExtraTorsion;   // 198

// Operation counters of the port (F_{p^2} multiplications, squarings and
// inversions), for the comparison with the instrumented reference.
struct OpCount {
  uint64_t mul = 0, sqr = 0, inv = 0, sqrt = 0;
};
inline OpCount *&op_count() {
  static thread_local OpCount *c = nullptr;
  return c;
}

// -------------------------------------------------------------------- F_p --

constexpr size_t kLimbs = 6;
using Limbs = std::array<uint64_t, kLimbs>;
// p = 3 2^324 - 1.
constexpr Limbs kP = {~0ull, ~0ull, ~0ull, ~0ull, ~0ull, 0x2f};

namespace limbs {

inline bool less(const Limbs &a, const Limbs &b) {
  for (size_t i = kLimbs; i-- > 0;)
    if (a[i] != b[i]) return a[i] < b[i];
  return false;
}
// A + B, the carry out returned.
inline uint64_t add(Limbs &r, const Limbs &a, const Limbs &b) {
  unsigned __int128 c = 0;
  for (size_t i = 0; i < kLimbs; ++i) {
    c += (unsigned __int128)a[i] + b[i];
    r[i] = uint64_t(c);
    c >>= 64;
  }
  return uint64_t(c);
}
// A - B, the borrow out returned.
inline uint64_t sub(Limbs &r, const Limbs &a, const Limbs &b) {
  uint64_t borrow = 0;
  for (size_t i = 0; i < kLimbs; ++i) {
    const unsigned __int128 d =
        (unsigned __int128)a[i] - b[i] - borrow;
    r[i] = uint64_t(d);
    borrow = uint64_t(d >> 64) & 1;
  }
  return borrow;
}

}  // namespace limbs

struct Fp {
  Limbs v{};  // Montgomery form, below p
  bool operator==(const Fp &) const = default;
};

namespace fp {

// Montgomery product a b R^-1 mod p (CIOS). -p^-1 mod 2^64 = 1 since
// p = -1 mod 2^64.
inline Limbs mont_mul(const Limbs &a, const Limbs &b) {
  uint64_t t[kLimbs + 2] = {};
  for (size_t i = 0; i < kLimbs; ++i) {
    unsigned __int128 c = 0;
    for (size_t j = 0; j < kLimbs; ++j) {
      c += (unsigned __int128)a[j] * b[i] + t[j];
      t[j] = uint64_t(c);
      c >>= 64;
    }
    c += t[kLimbs];
    t[kLimbs] = uint64_t(c);
    t[kLimbs + 1] = uint64_t(c >> 64);
    const uint64_t m = t[0];
    c = (unsigned __int128)m * kP[0] + t[0];
    c >>= 64;
    for (size_t j = 1; j < kLimbs; ++j) {
      c += (unsigned __int128)m * kP[j] + t[j];
      t[j - 1] = uint64_t(c);
      c >>= 64;
    }
    c += t[kLimbs];
    t[kLimbs - 1] = uint64_t(c);
    t[kLimbs] = t[kLimbs + 1] + uint64_t(c >> 64);
  }
  Limbs r;
  for (size_t i = 0; i < kLimbs; ++i) r[i] = t[i];
  if (t[kLimbs] != 0 || !limbs::less(r, kP)) limbs::sub(r, r, kP);
  return r;
}

inline Fp add(const Fp &a, const Fp &b) {
  Fp r;
  limbs::add(r.v, a.v, b.v);  // below 2 p < 2^384
  if (!limbs::less(r.v, kP)) limbs::sub(r.v, r.v, kP);
  return r;
}
inline Fp sub(const Fp &a, const Fp &b) {
  Fp r;
  if (limbs::sub(r.v, a.v, b.v)) limbs::add(r.v, r.v, kP);
  return r;
}
inline bool is_zero(const Fp &a) { return a == Fp{}; }
inline Fp neg(const Fp &a) { return sub(Fp{}, a); }
inline Fp mul(const Fp &a, const Fp &b) { return Fp{mont_mul(a.v, b.v)}; }
inline Fp sqr(const Fp &a) { return mul(a, a); }

// R^2 mod p: 1 doubled 768 times.
inline const Fp &r2() {
  static const Fp v = [] {
    Fp x;
    x.v[0] = 1;
    for (size_t i = 0; i < 2 * 64 * kLimbs; ++i) x = add(x, x);
    return x;
  }();
  return v;
}
// The element of canonical representative X (below p).
inline Fp from_canonical(const Limbs &x) { return Fp{mont_mul(x, r2().v)}; }
inline Limbs canonical(const Fp &a) {
  Limbs one{};
  one[0] = 1;
  return mont_mul(a.v, one);
}
inline Fp small(uint64_t x) {
  Limbs l{};
  l[0] = x;
  return from_canonical(l);
}
inline const Fp &one() {
  static const Fp v = small(1);
  return v;
}

// a^E for a public exponent E.
inline Fp pow(const Fp &a, const Limbs &e) {
  Fp r = one();
  for (size_t i = 64 * kLimbs; i-- > 0;) {
    r = sqr(r);
    if ((e[i / 64] >> (i % 64)) & 1) r = mul(r, a);
  }
  return r;
}
// a^(p-2): the inverse, and 0 for 0 (the reference's modinv).
inline Fp inv(const Fp &a) {
  return pow(a, {~0ull - 2, ~0ull, ~0ull, ~0ull, ~0ull, 0x2f});
}
// a^((p-3)/4) (the reference's progenitor, fp_exp3div4).
inline Fp exp3div4(const Fp &a) {
  return pow(a, {~0ull, ~0ull, ~0ull, ~0ull, ~0ull, 0xb});
}
// a^((p+1)/4): the square root of a square that is itself a square.
inline Fp sqrt(const Fp &a) { return mul(exp3div4(a), a); }
// Whether a is a square (0 included): a^((p-1)/2) = 1 or a = 0.
inline bool is_square(const Fp &a) {
  const Fp h = exp3div4(a);
  return mul(sqr(h), a) == one() || is_zero(a);
}
inline Fp half(const Fp &a) {
  static const Fp two_inv = inv(small(2));
  return mul(a, two_inv);
}

// The canonical little-endian encoding (kFpBytes bytes).
inline void encode(uint8_t *out, const Fp &a) {
  const Limbs c = canonical(a);
  for (size_t i = 0; i < kFpBytes; ++i)
    out[i] = uint8_t(c[i / 8] >> (8 * (i % 8)));
}
// fp_decode: the element of a canonical encoding; 0, with false, for an
// encoding of an integer that is not below p.
inline bool decode(Fp &d, const uint8_t *in) {
  Limbs c{};
  for (size_t i = 0; i < kFpBytes; ++i)
    c[i / 8] |= uint64_t(in[i]) << (8 * (i % 8));
  if (!limbs::less(c, kP)) {
    d = Fp{};
    return false;
  }
  d = from_canonical(c);
  return true;
}

}  // namespace fp

// ---------------------------------------------------------------- F_{p^2} --

struct Fp2 {
  Fp re, im;
  bool operator==(const Fp2 &) const = default;
};

inline Fp2 fp2_zero() { return {}; }
inline Fp2 fp2_one() { return {fp::one(), Fp{}}; }
inline bool fp2_is_zero(const Fp2 &a) {
  return fp::is_zero(a.re) && fp::is_zero(a.im);
}
inline bool fp2_is_one(const Fp2 &a) {
  return a.re == fp::one() && fp::is_zero(a.im);
}
inline Fp2 fp2_add(const Fp2 &y, const Fp2 &z) {
  return {fp::add(y.re, z.re), fp::add(y.im, z.im)};
}
inline Fp2 fp2_add_one(const Fp2 &y) {
  return {fp::add(y.re, fp::one()), y.im};
}
inline Fp2 fp2_sub(const Fp2 &y, const Fp2 &z) {
  return {fp::sub(y.re, z.re), fp::sub(y.im, z.im)};
}
inline Fp2 fp2_neg(const Fp2 &y) { return {fp::neg(y.re), fp::neg(y.im)}; }
inline Fp2 fp2_mul(const Fp2 &y, const Fp2 &z) {
  if (op_count()) ++op_count()->mul;
  const Fp t0 = fp::mul(fp::add(y.re, y.im), fp::add(z.re, z.im));
  const Fp t1 = fp::mul(y.im, z.im);
  const Fp re = fp::mul(y.re, z.re);
  return {fp::sub(re, t1), fp::sub(fp::sub(t0, t1), re)};
}
inline Fp2 fp2_sqr(const Fp2 &y) {
  if (op_count()) ++op_count()->sqr;
  const Fp im = fp::mul(y.re, y.im);
  return {fp::mul(fp::add(y.re, y.im), fp::sub(y.re, y.im)), fp::add(im, im)};
}
inline Fp2 fp2_mul_small(const Fp2 &y, uint32_t n) {
  const Fp s = fp::small(n);
  return {fp::mul(y.re, s), fp::mul(y.im, s)};
}
// -i y when CTL is 0 and i y otherwise (the reference's control word).
inline Fp2 fp2_mul_by_i(const Fp2 &y, bool ctl) {
  return ctl ? Fp2{fp::neg(y.im), y.re} : Fp2{y.im, fp::neg(y.re)};
}
inline Fp2 fp2_frob(const Fp2 &y) { return {y.re, fp::neg(y.im)}; }
inline Fp2 fp2_inv(const Fp2 &x) {
  if (op_count()) ++op_count()->inv;
  const Fp t = fp::inv(fp::add(fp::sqr(x.re), fp::sqr(x.im)));
  return {fp::mul(x.re, t), fp::neg(fp::mul(x.im, t))};
}
inline bool fp2_is_square(const Fp2 &x) {
  return fp::is_square(fp::add(fp::sqr(x.re), fp::sqr(x.im)));
}
// fp2_sqrt (Aardal et al., ePrint 2024/1563): a square root of a square;
// which of the two roots is fixed by the algorithm.
inline Fp2 fp2_sqrt(const Fp2 &a) {
  if (op_count()) ++op_count()->sqrt;
  Fp x0 = fp::sqrt(fp::add(fp::sqr(a.re), fp::sqr(a.im)));
  if (fp::is_zero(a.im)) x0 = a.re;
  x0 = fp::add(x0, a.re);
  Fp t0 = fp::add(x0, x0);
  Fp x1 = fp::exp3div4(t0);
  x0 = fp::mul(x0, x1);
  x1 = fp::mul(x1, a.im);
  const Fp t1 = fp::sqr(fp::add(x0, x0));
  return t1 == t0 ? Fp2{x0, x1} : Fp2{x1, fp::neg(x0)};
}
inline Fp2 fp2_half(const Fp2 &y) { return {fp::half(y.re), fp::half(y.im)}; }
// fp2_batched_inv: the inverses of X, all 0 when one of them is 0.
inline void fp2_batched_inv(std::vector<Fp2> &x) {
  const size_t len = x.size();
  std::vector<Fp2> t1(len), t2(len);
  t1[0] = x[0];
  for (size_t i = 1; i < len; ++i) t1[i] = fp2_mul(t1[i - 1], x[i]);
  t2[0] = fp2_inv(t1[len - 1]);
  for (size_t i = 1; i < len; ++i) t2[i] = fp2_mul(t2[i - 1], x[len - i]);
  x[0] = t2[len - 1];
  for (size_t i = 1; i < len; ++i) x[i] = fp2_mul(t1[i - 1], t2[len - i - 1]);
}
inline void fp2_encode(uint8_t *out, const Fp2 &a) {
  fp::encode(out, a.re);
  fp::encode(out + kFpBytes, a.im);
}
inline bool fp2_decode(Fp2 &d, const uint8_t *in) {
  const bool re = fp::decode(d.re, in);
  const bool im = fp::decode(d.im, in + kFpBytes);
  return re && im;
}
// fp2_less_than: the order of the encodings read as little-endian
// integers (the imaginary part the more significant).
inline bool fp2_less_than(const Fp2 &x1, const Fp2 &x2) {
  const Limbs i1 = fp::canonical(x1.im), i2 = fp::canonical(x2.im);
  if (i1 != i2) return limbs::less(i1, i2);
  return limbs::less(fp::canonical(x1.re), fp::canonical(x2.re));
}

// ------------------------------------------------------- elliptic curves --

struct Point {
  Fp2 x, z;
};
struct Basis {
  Point P, Q, PmQ;
};
// A Montgomery curve (A : C) with A24 = (A + 2C : 4C); a24_normalized
// says that A24 holds ((A + 2C)/4C : 1).
struct Curve {
  Fp2 A, C;
  Point A24;
  bool a24_normalized = false;
};

inline Point ec_point_init() { return {fp2_one(), fp2_zero()}; }
inline Curve ec_curve_init() {
  return {fp2_zero(), fp2_one(), ec_point_init(), false};
}
inline bool ec_is_zero(const Point &P) { return fp2_is_zero(P.z); }
inline bool ec_has_zero_coordinate(const Point &P) {
  return fp2_is_zero(P.x) || fp2_is_zero(P.z);
}
// ec_is_equal, with the reference's precedence: (~l_zero & ~r_zero *
// lr_equal) is ~l_zero & (~r_zero * lr_equal), which for all-ones masks is
// "neither is zero and the cross products agree".
inline bool ec_is_equal(const Point &P, const Point &Q) {
  const bool l = ec_is_zero(P), r = ec_is_zero(Q);
  const bool eq = fp2_mul(P.x, Q.z) == fp2_mul(P.z, Q.x);
  return (l && r) || (!l && !r && eq);
}
inline void ec_normalize_point(Point &P) {
  P.z = fp2_inv(P.z);
  P.x = fp2_mul(P.x, P.z);
  P.z = fp2_one();
}
inline void ec_normalize_curve(Curve &E) {
  E.C = fp2_inv(E.C);
  E.A = fp2_mul(E.A, E.C);
  E.C = fp2_one();
}
inline void ec_curve_normalize_A24(Curve &E) {
  if (!E.a24_normalized) {
    E.A24.z = fp2_add(E.C, E.C);
    E.A24.x = fp2_add(E.A, E.A24.z);
    E.A24.z = fp2_add(E.A24.z, E.A24.z);
    ec_normalize_point(E.A24);
    E.a24_normalized = true;
  }
}
inline void ec_normalize_curve_and_A24(Curve &E) {
  if (!fp2_is_one(E.C)) ec_normalize_curve(E);
  if (!E.a24_normalized) {
    E.A24.x = fp2_half(fp2_half(fp2_add_one(fp2_add_one(E.A))));
    E.A24.z = fp2_one();
    E.a24_normalized = true;
  }
}
// Whether A is neither 2 nor -2.
inline bool ec_curve_verify_A(const Fp2 &A) {
  const Fp2 two = {fp::small(2), Fp{}};
  return !(A == two) && !(A == fp2_neg(two));
}

inline Point ec_xDBL_E0(const Point &P) {
  const Fp2 t0 = fp2_sqr(fp2_add(P.x, P.z));
  Fp2 t1 = fp2_sqr(fp2_sub(P.x, P.z));
  const Fp2 t2 = fp2_sub(t0, t1);
  t1 = fp2_add(t1, t1);
  return {fp2_mul(t0, t1), fp2_mul(fp2_add(t1, t2), t2)};
}
// ec_xDBL with (A : C) the curve's coefficients.
inline Point ec_xDBL(const Point &P, const Fp2 &A, const Fp2 &C) {
  Fp2 t0 = fp2_sqr(fp2_add(P.x, P.z));
  Fp2 t1 = fp2_sqr(fp2_sub(P.x, P.z));
  const Fp2 t2 = fp2_sub(t0, t1);
  const Fp2 t3 = fp2_add(C, C);
  t1 = fp2_mul(t1, t3);
  t1 = fp2_add(t1, t1);
  Point Q;
  Q.x = fp2_mul(t0, t1);
  t0 = fp2_mul(fp2_add(t3, A), t2);
  Q.z = fp2_mul(fp2_add(t0, t1), t2);
  return Q;
}
inline Point ec_xDBL_A24(const Point &P, const Point &A24, bool normalized) {
  Fp2 t0 = fp2_sqr(fp2_add(P.x, P.z));
  Fp2 t1 = fp2_sqr(fp2_sub(P.x, P.z));
  const Fp2 t2 = fp2_sub(t0, t1);
  if (!normalized) t1 = fp2_mul(t1, A24.z);
  Point Q;
  Q.x = fp2_mul(t0, t1);
  t0 = fp2_add(fp2_mul(t2, A24.x), t1);
  Q.z = fp2_mul(t0, t2);
  return Q;
}
// P + Q for the difference PQ = P - Q.
inline Point ec_xADD(const Point &P, const Point &Q, const Point &PQ) {
  const Fp2 t0 = fp2_mul(fp2_add(P.x, P.z), fp2_sub(Q.x, Q.z));
  const Fp2 t1 = fp2_mul(fp2_sub(P.x, P.z), fp2_add(Q.x, Q.z));
  const Fp2 t2 = fp2_sqr(fp2_add(t0, t1));
  const Fp2 t3 = fp2_sqr(fp2_sub(t0, t1));
  Point R;
  R.x = fp2_mul(PQ.z, t2);
  R.z = fp2_mul(PQ.x, t3);
  return R;
}
// R = 2P and S = P + Q for PQ = P - Q and A24 = ((A + 2)/4 : 1).
inline void ec_xDBLADD(Point &R, Point &S, const Point &P, const Point &Q,
                       const Point &PQ, const Point &A24) {
  Fp2 t0 = fp2_add(P.x, P.z);
  Fp2 t1 = fp2_sub(P.x, P.z);
  Fp2 rx = fp2_sqr(t0);
  Fp2 t2 = fp2_sub(Q.x, Q.z);
  Fp2 sx = fp2_add(Q.x, Q.z);
  t0 = fp2_mul(t0, t2);
  Fp2 rz = fp2_sqr(t1);
  t1 = fp2_mul(t1, sx);
  t2 = fp2_sub(rx, rz);
  rx = fp2_mul(rx, rz);
  sx = fp2_mul(A24.x, t2);
  Fp2 sz = fp2_sub(t0, t1);
  rz = fp2_add(rz, sx);
  sx = fp2_add(t0, t1);
  rz = fp2_mul(rz, t2);
  sz = fp2_sqr(sz);
  sx = fp2_sqr(sx);
  sz = fp2_mul(sz, PQ.x);
  sx = fp2_mul(sx, PQ.z);
  R = {rx, rz};
  S = {sx, sz};
}

inline bool ec_is_two_torsion(const Point &P, const Curve &E) {
  if (ec_is_zero(P)) return false;
  Fp2 t0 = fp2_sqr(fp2_add(P.x, P.z));
  Fp2 t1 = fp2_sqr(fp2_sub(P.x, P.z));
  Fp2 t2 = fp2_sub(t0, t1);
  t1 = fp2_add(t0, t1);
  t2 = fp2_mul(t2, E.A);
  t1 = fp2_mul(t1, E.C);
  t1 = fp2_add(t1, t1);
  t0 = fp2_add(t1, t2);
  return fp2_is_zero(P.x) || fp2_is_zero(t0);
}
inline bool ec_is_four_torsion(const Point &P, const Curve &E) {
  return ec_is_two_torsion(ec_xDBL_A24(P, E.A24, E.a24_normalized), E);
}

// A scalar of at most 256 bits (the reference's ibz_t in the ranges that
// verification uses), little-endian words.
struct Scalar {
  std::array<uint64_t, 4> w{};
  bool operator==(const Scalar &) const = default;
  bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
  bool is_odd() const { return w[0] & 1; }
  bool bit(size_t i) const { return (w[i / 64] >> (i % 64)) & 1; }
  bool less(const Scalar &o) const {
    for (size_t i = 4; i-- > 0;)
      if (w[i] != o.w[i]) return w[i] < o.w[i];
    return false;
  }
  Scalar add(const Scalar &o) const {
    Scalar r;
    unsigned __int128 c = 0;
    for (size_t i = 0; i < 4; ++i) {
      c += (unsigned __int128)w[i] + o.w[i];
      r.w[i] = uint64_t(c);
      c >>= 64;
    }
    return r;
  }
  Scalar sub(const Scalar &o) const {
    Scalar r;
    uint64_t borrow = 0;
    for (size_t i = 0; i < 4; ++i) {
      const unsigned __int128 d = (unsigned __int128)w[i] - o.w[i] - borrow;
      r.w[i] = uint64_t(d);
      borrow = uint64_t(d >> 64) & 1;
    }
    return r;
  }
  Scalar shl(unsigned k) const {
    Scalar r;
    for (size_t i = 4; i-- > 0;)
      r.w[i] = (w[i] << k) | (i > 0 && k > 0 ? w[i - 1] >> (64 - k) : 0);
    return r;
  }
  Scalar shr1() const {
    Scalar r;
    for (size_t i = 0; i < 4; ++i)
      r.w[i] = (w[i] >> 1) | (i + 1 < 4 ? w[i + 1] << 63 : 0);
    return r;
  }
  // The little-endian integer of N bytes (N at most 32).
  static Scalar from_bytes(const uint8_t *in, size_t n) {
    Scalar r;
    for (size_t i = 0; i < n; ++i) r.w[i / 8] |= uint64_t(in[i]) << (8 * (i % 8));
    return r;
  }
  static Scalar pow2(size_t e) {
    Scalar r;
    r.w[e / 64] = uint64_t(1) << (e % 64);
    return r;
  }
};

// xMUL: [k]P for the KBITS low bits of K (the Montgomery ladder).
inline Point xMUL(const Point &P, const Scalar &k, int kbits, const Curve &curve) {
  Point A24;
  if (!curve.a24_normalized) {
    A24.x = fp2_add(curve.C, curve.C);
    A24.z = fp2_add(A24.x, A24.x);
    A24.x = fp2_add(A24.x, curve.A);
  } else {
    A24 = curve.A24;
  }
  // The reference's ec_xDBLADD takes A24 normalized; ec_mul's callers in
  // verification pass a normalized curve.
  Point R0 = ec_point_init(), R1 = P;
  unsigned prevbit = 0;
  for (int i = kbits - 1; i >= 0; --i) {
    const unsigned bit = k.bit(size_t(i));
    if (bit ^ prevbit) std::swap(R0, R1);
    prevbit = bit;
    ec_xDBLADD(R0, R1, R0, R1, P, A24);
  }
  if (prevbit) std::swap(R0, R1);
  return R0;
}
inline Point ec_mul(const Scalar &k, int kbits, const Point &P, Curve &curve) {
  if (kbits > 50) ec_curve_normalize_A24(curve);
  return xMUL(P, k, kbits, curve);
}

// ec_ladder3pt: P + [m]Q over the 384 bits of the reference's scalar_t
// (NWORDS_ORDER words of 64 bits), m below 2^128 here.
inline bool ec_ladder3pt(Point &R, const Scalar &m, const Point &P,
                         const Point &Q, const Point &PQ, const Curve &E) {
  if (!fp2_is_one(E.A24.z)) return false;
  if (ec_has_zero_coordinate(PQ)) return false;
  Point X0 = Q, X1 = P, X2 = PQ;
  for (size_t i = 0; i < 384; ++i) {
    const bool bit = i < 256 && m.bit(i);
    if (!bit) std::swap(X1, X2);
    ec_xDBLADD(X0, X1, X0, X1, X2, E.A24);
    if (!bit) std::swap(X1, X2);
  }
  R = X1;
  return true;
}

inline Point ec_dbl(const Point &P, const Curve &curve) {
  if (curve.a24_normalized) return ec_xDBL_A24(P, curve.A24, true);
  return ec_xDBL(P, curve.A, curve.C);
}

// ec_biscalar_mul_verif: [a]P + [b]Q for the KBITS low bits of the
// scalars, by the Euclidean differential chain of Costello and Smith
// (ePrint 2017/212, Algorithm 9), rejecting whenever a point of the chain
// has a zero coordinate. STEPS, when given, receives the number of rounds
// of the main loop.
inline bool ec_biscalar_mul_verif(Point &res, const Scalar &a, const Scalar &b,
                                  int kbits, const Basis &PQ, Curve &curve,
                                  size_t *steps = nullptr) {
  if (ec_has_zero_coordinate(PQ.P) || ec_has_zero_coordinate(PQ.Q) ||
      ec_has_zero_coordinate(PQ.PmQ))
    return false;
  Scalar s0 = a, s1 = b;
  if (s0.is_zero() && s1.is_zero()) return false;
  Point x0 = PQ.P, x1 = PQ.Q, xdiff = PQ.PmQ;
  if (!fp2_is_zero(curve.A)) ec_curve_normalize_A24(curve);
  auto dbl = [&](const Point &X) {
    return ec_xDBL_A24(X, curve.A24, curve.a24_normalized);
  };
  while (!s0.is_zero()) {
    if (steps) ++*steps;
    if (s1.less(s0)) {
      std::swap(s0, s1);
      std::swap(x0, x1);
    }
    if (s1.less(s0.shl(2))) {
      s1 = s1.sub(s0);
      const Point xtmp = x0;
      x0 = ec_xADD(x1, x0, xdiff);
      xdiff = xtmp;
      if (ec_has_zero_coordinate(x0)) return false;
    } else if (s1.is_odd() == s0.is_odd()) {
      s1 = s1.sub(s0).shr1();
      x0 = ec_xADD(x1, x0, xdiff);
      x1 = dbl(x1);
      if (ec_has_zero_coordinate(x0) || ec_has_zero_coordinate(x1))
        return false;
    } else if (!s1.is_odd()) {
      s1 = s1.shr1();
      xdiff = ec_xADD(x1, xdiff, x0);
      x1 = dbl(x1);
      if (ec_has_zero_coordinate(xdiff) || ec_has_zero_coordinate(x1))
        return false;
    } else {
      s0 = s0.shr1();
      xdiff = ec_xADD(x0, xdiff, x1);
      x0 = dbl(x0);
      if (ec_has_zero_coordinate(xdiff) || ec_has_zero_coordinate(x0))
        return false;
    }
  }
  while (!s1.is_odd()) {
    s1 = s1.shr1();
    x1 = dbl(x1);
  }
  Scalar one;
  one.w[0] = 1;
  if (!(s1 == one)) x1 = ec_mul(s1, kbits, x1, curve);
  if (ec_has_zero_coordinate(x1)) return false;
  res = x1;
  return true;
}

// ----------------------------------------------------------------- bases --

// The x-coordinates of the precomputed basis of E0[2^324]
// (src/precomp/ref/p324_3/e0_basis.c), as canonical integers.
inline Fp fp_from_hex(const char *hex) {
  Limbs c{};
  const size_t n = std::strlen(hex);
  for (size_t i = 0; i < n; ++i) {
    const char ch = hex[n - 1 - i];
    const uint64_t d = ch <= '9' ? uint64_t(ch - '0') : uint64_t(ch - 'a' + 10);
    c[i / 16] |= d << (4 * (i % 16));
  }
  return fp::from_canonical(c);
}
inline const Fp2 &basis_e0_px() {
  static const Fp2 v = {
      fp_from_hex("2f5794ac8c12fd0aa9eecce1ef59c845e644efb1d83bfe12d9d1144badb"
                  "77c74f532d79d7af17bc4d3"),
      fp_from_hex("1f5213ad2a961e68b62dd1e7a52f8a3773a68fca0fd2de384700119ccad"
                  "18f95397269898753ba602e")};
  return v;
}
inline const Fp2 &basis_e0_qx() {
  static const Fp2 v = {
      fp_from_hex("17ff26f770aaa7aa48966aedb5ef8c28b0849e0672ca488a3484a008019"
                  "f4bf11279512257b1a6385b"),
      fp_from_hex("1da20dc6de567fd2bf17e29fa4a4c8a42bef024ed5030c5fac90d216a62"
                  "228926fcbee6d95945b36bb")};
  return v;
}

// difference_point: the two points P + Q and P - Q in a fixed order
// (Proposition 3 of ePrint 2017/518), by one square root.
inline void difference_point(Point &PQ, Point &PmQ, const Point &P,
                             const Point &Q, const Curve &curve) {
  Fp2 t0 = fp2_mul(P.x, Q.x);
  Fp2 t1 = fp2_mul(P.z, Q.z);
  Fp2 Bxx = fp2_sqr(fp2_sub(t0, t1));
  Bxx = fp2_mul(Bxx, curve.C);
  Fp2 Bxz = fp2_add(t0, t1);
  t0 = fp2_mul(P.x, Q.z);
  t1 = fp2_mul(P.z, Q.x);
  Fp2 Bzz = fp2_add(t0, t1);
  Bxz = fp2_mul(Bxz, Bzz);
  Bzz = fp2_sqr(fp2_sub(t0, t1));
  Bzz = fp2_mul(Bzz, curve.C);
  Bxz = fp2_mul(Bxz, curve.C);
  t0 = fp2_mul(t0, t1);
  t0 = fp2_mul(t0, curve.A);
  t0 = fp2_add(t0, t0);
  Bxz = fp2_add(Bxz, t0);
  // The normalization by C C_bar^2 (P.x Q.z - P.z Q.x)_bar^2.
  t0 = fp2_mul(fp2_frob(curve.C), curve.C);
  t0 = fp2_mul(t0, fp2_frob(Bzz));
  Bxx = fp2_mul(Bxx, t0);
  Bxz = fp2_mul(Bxz, t0);
  Bzz = fp2_mul(Bzz, t0);
  t0 = fp2_sub(fp2_sqr(Bxz), fp2_mul(Bxx, Bzz));
  t0 = fp2_sqrt(t0);
  PQ = {fp2_add(Bxz, t0), Bzz};
  PmQ = {fp2_sub(Bxz, t0), Bzz};
}

// Whether x is the abscissa of a point of the curve y^2 = x^3 + A x^2 + x
// over F_{p^2} (C = 1).
inline bool is_on_curve(const Fp2 &x, const Curve &curve) {
  Fp2 t0 = fp2_mul(fp2_add(x, curve.A), x);
  t0 = fp2_mul(fp2_add_one(t0), x);
  return fp2_is_square(t0);
}

inline void clear_cofactor_for_maximal_even_order(Point &P, Curve &curve, int f) {
  Scalar three;
  three.w[0] = 3;
  P = ec_mul(three, int(kCofactorBits), P, curve);
  for (int i = 0; i < int(kTorsionEvenPower) - f; ++i)
    P = ec_xDBL_A24(P, curve.A24, curve.a24_normalized);
}

// find_nqr_factor from START: P = (-A : 1 + i b) for the least b = n - 1
// at or above START with 1 + b^2 a non-residue of F_p and the point on
// the curve; the hint (0 past 127).
inline uint8_t find_nqr_factor(Point &P, const Curve &curve, uint8_t start) {
  uint16_t n = start;
  bool qr_b = true;
  Fp2 z;
  for (;;) {
    while (qr_b) {
      qr_b = fp::is_square(fp::small(uint32_t(n) * n + 1));
      ++n;
    }
    const Fp b = fp::small(uint32_t(n) - 1);
    Fp2 t0 = {Fp{}, b};
    z = {fp::one(), b};
    t0 = fp2_sub(fp2_mul(t0, fp2_sqr(curve.A)), fp2_sqr(z));
    qr_b = true;
    if (!fp2_is_square(t0)) break;
  }
  P = {fp2_neg(curve.A), z};
  return n <= 128 ? uint8_t(n - 1) : 0;
}
inline void PQ_from_nqr(Point &P, Point &Q, const Curve &curve, uint8_t start) {
  find_nqr_factor(P, curve, start);
  Q = {fp2_neg(fp2_add(fp2_mul(curve.A, P.z), P.x)), P.z};
}
// find_nA_x_coord from START: x = n A for the least n at or above START
// with x on the curve. The counter is the reference's uint8_t.
inline void find_nA_x_coord(Fp2 &x, const Curve &curve, uint8_t start) {
  uint8_t n = start;
  x = n == 1 ? curve.A : fp2_mul_small(curve.A, n);
  while (!is_on_curve(x, curve)) {
    x = fp2_add(x, curve.A);
    ++n;
  }
}
inline void PQ_from_qr(Point &P, Point &Q, const Curve &curve, uint8_t start) {
  find_nA_x_coord(P.x, curve, start);
  P.z = fp2_one();
  Q = {fp2_neg(fp2_add(curve.A, P.x)), fp2_one()};
}
inline void ec_basis_E0_2f(Basis &PQ2, const Curve &curve, int f) {
  Point P = {basis_e0_px(), fp2_one()}, Q = {basis_e0_qx(), fp2_one()};
  for (int i = 0; i < int(kTorsionEvenPower) - f; ++i) {
    P = ec_xDBL_E0(P);
    Q = ec_xDBL_E0(Q);
  }
  PQ2.P = P;
  PQ2.Q = Q;
  Point sum;
  difference_point(sum, PQ2.PmQ, PQ2.P, PQ2.Q, curve);
}

// ec_curve_to_basis_2f_from_hint: the basis (P, Q, P - Q) of E[2^f] that
// the hint names. The release build never fails here.
inline bool ec_curve_to_basis_2f_from_hint(Basis &PQ2, Curve &curve, int f,
                                           uint8_t hint) {
  ec_normalize_curve_and_A24(curve);
  if (fp2_is_zero(curve.A)) {
    ec_basis_E0_2f(PQ2, curve, f);
    return true;
  }
  const bool hint_A = hint & 1;
  const uint8_t hint_P = hint >> 1;
  Point P, Q;
  if (!hint_P) {
    if (!hint_A) {
      PQ_from_qr(P, Q, curve, 128);
    } else {
      PQ_from_nqr(P, Q, curve, 128);
    }
  } else if (!hint_A) {
    P = {fp2_mul_small(curve.A, hint_P), fp2_one()};
    Q = {fp2_neg(fp2_add(curve.A, P.x)), fp2_one()};
  } else {
    P.z = {fp::one(), fp::small(hint_P)};
    P.x = fp2_neg(curve.A);
    Q = {fp2_neg(fp2_add(fp2_mul(curve.A, P.z), P.x)), P.z};
  }
  clear_cofactor_for_maximal_even_order(P, curve, f);
  clear_cofactor_for_maximal_even_order(Q, curve, f);
  PQ2.P = P;
  PQ2.PmQ = Q;
  Point sum;
  difference_point(sum, PQ2.Q, PQ2.P, PQ2.PmQ, curve);
  return true;
}

// ------------------------------------------- the Montgomery normal form --

struct ChangeCoordMatrix {
  Fp2 a, b, c, d;
};

inline Point ec_compute_montgomery_coefficient(const Point &th) {
  Fp2 xx = fp2_sqr(fp2_sqr(th.x)), zz = fp2_sqr(fp2_sqr(th.z));
  Point mont;
  mont.x = fp2_add(xx, zz);
  mont.z = fp2_sub(xx, zz);
  mont.x = fp2_add(mont.x, mont.x);
  return mont;
}
// The index of the greatest entry of LIST (fp2_less_than), the first of
// equal ones, and the entry.
inline uint8_t ec_find_max_coefficient_in_list(Fp2 &max,
                                               const std::array<Fp2, 6> &list) {
  uint8_t idx = 0;
  max = list[0];
  for (uint8_t i = 1; i < 6; ++i)
    if (fp2_less_than(max, list[i])) {
      max = list[i];
      idx = i;
    }
  return idx;
}
// ec_theta_to_montgomery: the Montgomery curve of the level-2 theta null
// point TH = (a : b), normalized to the greatest of its six Montgomery
// coefficients, and the matrix of the isomorphism. False when one of the
// three denominators vanishes.
inline bool ec_theta_to_montgomery(Curve &E, ChangeCoordMatrix *M,
                                   const Point &th) {
  const Fp2 ma = fp2_neg(th.x), mb = fp2_neg(th.z);
  const Fp2 ia = fp2_mul_by_i(th.x, false), ib = fp2_mul_by_i(th.z, false);
  E = ec_curve_init();
  const Point mont1 = ec_compute_montgomery_coefficient(th);
  const Point th2 = {fp2_add(th.x, th.z), fp2_sub(th.x, th.z)};
  const Point mont2 = ec_compute_montgomery_coefficient(th2);
  const Point th3 = {fp2_add(ia, th.z), fp2_add(th.x, ib)};
  const Point mont3 = ec_compute_montgomery_coefficient(th3);
  std::vector<Fp2> inv = {mont1.z, mont2.z, mont3.z};
  fp2_batched_inv(inv);
  if (fp2_is_zero(inv[0])) return false;
  std::array<Fp2, 6> coefs;
  coefs[0] = fp2_mul(mont1.x, inv[0]);
  coefs[1] = fp2_mul(mont2.x, inv[1]);
  coefs[2] = fp2_mul(mont3.x, inv[2]);
  coefs[3] = fp2_neg(coefs[0]);
  coefs[4] = fp2_neg(coefs[1]);
  coefs[5] = fp2_neg(coefs[2]);
  const uint8_t max = ec_find_max_coefficient_in_list(E.A, coefs);
  ec_normalize_curve_and_A24(E);
  if (M != nullptr) {
    M->a = (max == 1 || max == 4) ? ma : th.z;
    if (max == 2 || max == 5) M->a = ia;
    M->b = (max == 1 || max == 4) ? th.z : th.x;
    if (max == 2 || max == 5) M->b = ib;
    M->c = (max == 2 || max == 3 || max == 4) ? mb : th.z;
    M->d = (max == 0 || max == 1 || max == 5) ? ma : th.x;
  }
  return true;
}

// ------------------------------------------------- the 2^n-isogeny chain --

struct Kps4 {
  Fp2 K[3];
};
// iso_xisog_4: the 4-isogeny of kernel <P>, [2]P != (0, 0); B receives the
// codomain's A24 = (A + 2C : 4C).
inline void iso_xisog_4(Kps4 &kps, Point &B, const Point &P) {
  const Fp2 t1 = fp2_sqr(P.x);
  Fp2 t2 = fp2_sqr(P.z);
  const Fp2 t3 = fp2_add(t2, t1), t4 = fp2_sub(t2, t1);
  B.x = fp2_mul(t3, t4);
  B.z = fp2_sqr(t2);
  kps.K[2] = fp2_add(P.x, P.z);
  kps.K[1] = fp2_sub(P.x, P.z);
  t2 = fp2_add(t2, t2);
  kps.K[0] = fp2_add(t2, t2);
}
inline Point iso_xeval_4(const Point &Q, const Kps4 &kps) {
  Fp2 t0 = fp2_add(Q.x, Q.z), t1 = fp2_sub(Q.x, Q.z);
  Point R;
  R.x = fp2_mul(t0, kps.K[1]);
  R.z = fp2_mul(t1, kps.K[2]);
  t0 = fp2_mul(t0, t1);
  t0 = fp2_mul(t0, kps.K[0]);
  t1 = fp2_add(R.x, R.z);
  R.z = fp2_sub(R.x, R.z);
  t1 = fp2_sqr(t1);
  R.z = fp2_sqr(R.z);
  R.x = fp2_add(t0, t1);
  t0 = fp2_sub(t0, R.z);
  R.x = fp2_mul(R.x, t1);
  R.z = fp2_mul(R.z, t0);
  return R;
}

// The balanced strategy of iso_isogeny_2chain_with_strategy as data: the
// kernel point of order 2^ISOG_LEN is doubled down to order 4 through a
// stack of intermediate points, and each 4-isogeny maps the stack.
// iso_isogeny_2chain: the codomain of the 2^LENGTH-isogeny (LENGTH even)
// of kernel <KERNEL> from CURVE, in the normal form of
// ec_theta_to_montgomery. False for the kernels the reference rejects.
inline bool iso_isogeny_2chain(Curve &curve, const Point &kernel, int isog_len) {
  ec_curve_normalize_A24(curve);
  Point A24 = curve.A24;
  int space = 1;
  for (int i = 1; i < isog_len; i *= 2) ++space;
  std::vector<Point> splits(static_cast<size_t>(space));
  std::vector<unsigned> todo(static_cast<size_t>(space));
  splits[0] = kernel;
  todo[0] = unsigned(isog_len);
  int current = 0;
  for (int j = 0; j < isog_len / 2 - 1; ++j) {
    while (todo[size_t(current)] != 2) {
      ++current;
      splits[size_t(current)] = splits[size_t(current) - 1];
      unsigned num_dbls =
          todo[size_t(current) - 1] / 4 * 2 + todo[size_t(current) - 1] % 2;
      todo[size_t(current)] = todo[size_t(current) - 1] - num_dbls;
      while (num_dbls--)
        splits[size_t(current)] =
            ec_xDBL_A24(splits[size_t(current)], A24, false);
    }
    if (j == 0) {
      if (!ec_is_four_torsion(splits[size_t(current)], curve)) return false;
      const Point T = ec_xDBL_A24(splits[size_t(current)], A24, false);
      if (fp2_is_zero(T.x)) return false;
    }
    Kps4 kps4;
    iso_xisog_4(kps4, A24, splits[size_t(current)]);
    for (int i = 0; i < current; ++i) {
      splits[size_t(i)] = iso_xeval_4(splits[size_t(i)], kps4);
      todo[size_t(i)] -= 2;
    }
    --current;
  }
  return ec_theta_to_montgomery(curve, nullptr, splits[size_t(current)]);
}

// ------------------------------------------------------ theta structures --

struct ThetaPoint {
  Fp2 x, y, z, t;
};
struct CouplePoint {
  Point P1, P2;
};
struct ThetaStructure {
  ThetaPoint inv_dual_null_point, dbl_data, inv_sqr_null_point;
  bool precomputation = false;
};

inline ThetaPoint theta_hadamard(const ThetaPoint &in) {
  const Fp2 t1 = fp2_add(in.x, in.y), t2 = fp2_sub(in.x, in.y);
  const Fp2 t3 = fp2_add(in.z, in.t), t4 = fp2_sub(in.z, in.t);
  return {fp2_add(t1, t3), fp2_add(t2, t4), fp2_sub(t1, t3), fp2_sub(t2, t4)};
}
// (y z t, x z t, x y t, x y z).
inline ThetaPoint theta_invert_point(const ThetaPoint &in) {
  const Fp2 a = fp2_mul(in.x, in.y), d = fp2_mul(in.z, in.t);
  return {fp2_mul(in.y, d), fp2_mul(in.x, d), fp2_mul(in.t, a),
          fp2_mul(in.z, a)};
}
inline ThetaPoint pointwise_square(const ThetaPoint &in) {
  return {fp2_sqr(in.x), fp2_sqr(in.y), fp2_sqr(in.z), fp2_sqr(in.t)};
}
inline ThetaPoint pointwise_product(const ThetaPoint &P, const ThetaPoint &Q) {
  return {fp2_mul(P.x, Q.x), fp2_mul(P.y, Q.y), fp2_mul(P.z, Q.z),
          fp2_mul(P.t, Q.t)};
}
inline ThetaPoint to_squared_theta(const ThetaPoint &in) {
  return theta_hadamard(pointwise_square(in));
}
inline ThetaPoint theta_extract_dual_null_point(const ThetaStructure &A) {
  ThetaPoint d;
  d.t = A.inv_dual_null_point.z;
  d.z = A.inv_dual_null_point.t;
  const Fp2 tmp = fp2_mul(A.dbl_data.x, A.dbl_data.t);
  d.x = fp2_mul(tmp, A.dbl_data.y);
  d.y = fp2_mul(tmp, A.dbl_data.z);
  return d;
}
inline void theta_precomputation(ThetaStructure &A) {
  if (A.precomputation) return;
  A.inv_sqr_null_point =
      theta_invert_point(to_squared_theta(theta_extract_dual_null_point(A)));
  A.precomputation = true;
}
inline ThetaPoint theta_DBL(ThetaStructure &A, const ThetaPoint &in) {
  theta_precomputation(A);
  ThetaPoint out = pointwise_square(to_squared_theta(in));
  out = theta_hadamard(pointwise_product(out, A.inv_sqr_null_point));
  return pointwise_product(out, A.inv_dual_null_point);
}
inline ThetaPoint theta_DBL_iter(ThetaStructure &A, const ThetaPoint &in,
                                 unsigned exp) {
  ThetaPoint out = in;
  for (unsigned i = 0; i < exp; ++i) out = theta_DBL(A, out);
  return out;
}
inline bool theta_is_product_theta_point(const ThetaPoint &P) {
  return fp2_mul(P.x, P.t) == fp2_mul(P.y, P.z);
}

// ---------------------------------------------------------------- gluing --

struct GluingMatrix {
  Fp2 m[4][4];
};
struct ThetaGluing {
  ThetaPoint inv_imageK1_8, inv_imageK2_8;
  GluingMatrix M;
  ThetaPoint inv_dual_theta_null, codomain;
};
struct SymmetricElement {
  Fp2 s00, s01, s10;
};
struct SymmetricElementBasis {
  Fp2 delta;
  SymmetricElement g1, g2, g3;
};
struct BaryCoordinates {
  Fp2 u, v, w;
};

inline bool verify_two_torsion(const CouplePoint &K1_2, const CouplePoint &K2_2,
                               const Curve &E1, const Curve &E2) {
  if (!ec_is_two_torsion(K1_2.P1, E1) || !ec_is_two_torsion(K1_2.P2, E2) ||
      !ec_is_two_torsion(K2_2.P1, E1) || !ec_is_two_torsion(K2_2.P2, E2))
    return false;
  if (ec_is_equal(K1_2.P1, K2_2.P1) || ec_is_equal(K1_2.P2, K2_2.P2))
    return false;
  return true;
}
// gluing_special_xDBLADD: ec_xDBLADD for PQ = (x : 1).
inline void gluing_special_xDBLADD(Point &R, Point &S, const Point &P,
                                   const Point &Q, const Point &PQ,
                                   const Point &A24) {
  Fp2 t0 = fp2_add(P.x, P.z);
  Fp2 t1 = fp2_sub(P.x, P.z);
  Fp2 rx = fp2_sqr(t0);
  Fp2 t2 = fp2_sub(Q.x, Q.z);
  Fp2 sx = fp2_add(Q.x, Q.z);
  t0 = fp2_mul(t0, t2);
  Fp2 rz = fp2_sqr(t1);
  t1 = fp2_mul(t1, sx);
  t2 = fp2_sub(rx, rz);
  rx = fp2_mul(rx, rz);
  sx = fp2_mul(A24.x, t2);
  Fp2 sz = fp2_sub(t0, t1);
  rz = fp2_add(rz, sx);
  sx = fp2_add(t0, t1);
  rz = fp2_mul(rz, t2);
  sz = fp2_sqr(sz);
  sx = fp2_sqr(sx);
  sz = fp2_mul(sz, PQ.x);
  R = {rx, rz};
  S = {sx, sz};
}
// gluing_ladder: ([2^pow2]P, [2^pow2]P - (P - Q)) from (P, Q) of
// difference PmQ = (x : 1); with Q = P - PmQ it keeps the pair
// ([2^k]P, [2^k - 1]P).
inline CouplePoint gluing_double_kernel_couple_points(const CouplePoint &in,
                                                      const Point &diff,
                                                      int pow2, const Curve &E) {
  Point R1 = in.P1, R0 = in.P2;
  for (int i = pow2; i > 0; --i)
    gluing_special_xDBLADD(R1, R0, R1, R0, diff, E.A24);
  return {R1, R0};
}
inline ThetaPoint gluing_apply_change_coord(const GluingMatrix &M,
                                            const ThetaPoint &P,
                                            bool Pt_not_zero) {
  Fp2 r[4];
  for (size_t i = 0; i < 4; ++i) {
    r[i] = fp2_mul(P.x, M.m[i][0]);
    r[i] = fp2_add(r[i], fp2_mul(P.y, M.m[i][1]));
    r[i] = fp2_add(r[i], fp2_mul(P.z, M.m[i][2]));
  }
  if (Pt_not_zero)
    for (size_t i = 0; i < 4; ++i) r[i] = fp2_add(r[i], fp2_mul(P.t, M.m[i][3]));
  return {r[0], r[1], r[2], r[3]};
}
inline ThetaPoint gluing_couple_point_to_theta(const GluingMatrix &M,
                                               const CouplePoint &T) {
  ThetaPoint n;
  n.x = fp2_mul(T.P1.x, T.P2.x);
  n.y = fp2_mul(T.P1.x, T.P2.z);
  n.z = fp2_mul(T.P2.x, T.P1.z);
  n.t = fp2_mul(T.P1.z, T.P2.z);
  return gluing_apply_change_coord(M, n, true);
}
// compute_symmetric_element: the symmetric elements above T1, T2 and
// T1 + T2 of a basis (T1, T2) of E[4], with the canonical 4-torsion
// points (1 : 1), (-1 : 1) and those of abscissa +-i told apart (POS).
inline SymmetricElementBasis compute_symmetric_element(const Point &T1_4,
                                                       const Point &T2_4) {
  SymmetricElementBasis basis;
  unsigned pos = 255;
  Fp2 r1 = fp2_add(T1_4.x, T1_4.z), s1 = fp2_sub(T1_4.x, T1_4.z);
  Fp2 r2 = fp2_add(T2_4.x, T2_4.z), s2 = fp2_sub(T2_4.x, T2_4.z);
  if (fp2_is_zero(s1)) pos = 0;
  if (fp2_is_zero(r1)) pos = 1;
  if (fp2_is_zero(s2)) pos = 2;
  if (fp2_is_zero(r2)) pos = 3;
  s2 = fp2_mul(r1, s2);
  r1 = fp2_mul_by_i(s2, true);
  r2 = fp2_mul(r2, s1);
  s1 = fp2_add(r1, r2);
  s2 = fp2_sub(r1, r2);
  if (fp2_is_zero(s1)) pos = 4;
  if (fp2_is_zero(s2)) pos = 5;
  const bool first = (pos >> 1) == 0;
  const Fp2 tmp1 = first ? T2_4.x : T1_4.x, tmp2 = first ? T2_4.z : T1_4.z;
  s1 = fp2_sqr(tmp1);
  s2 = fp2_sqr(tmp2);
  basis.delta = fp2_sub(s1, s2);
  r1 = fp2_add(s1, s2);
  r2 = fp2_mul(tmp1, tmp2);
  r2 = fp2_add(r2, r2);
  basis.g1.s00 = fp2_neg(r1);
  basis.g1.s01 = r2;
  basis.g1.s10 = fp2_neg(r2);
  basis.g2.s00 = fp2_zero();
  basis.g2.s01 = (pos & 1) ? basis.delta : fp2_neg(basis.delta);
  basis.g2.s10 = basis.g2.s01;
  if (first) std::swap(basis.g1, basis.g2);
  const bool flg1 = pos == 0 || pos == 3 || pos == 4;
  const bool flg2 = pos == 1 || pos == 2 || pos == 5;
  basis.g3.s00 = fp2_mul_by_i(r2, flg1);
  basis.g3.s01 = fp2_mul_by_i(r1, flg2);
  basis.g3.s10 = fp2_mul_by_i(r1, flg1);
  if ((pos >> 1) == 2) std::swap(basis.g2, basis.g3);
  return basis;
}
inline GluingMatrix gluing_basis_compute(const CouplePoint &K1_4,
                                         const CouplePoint &K2_4) {
  GluingMatrix M;
  const SymmetricElementBasis B1 = compute_symmetric_element(K1_4.P1, K2_4.P1);
  const SymmetricElementBasis B2 = compute_symmetric_element(K1_4.P2, K2_4.P2);
  const Fp2 delta12 = fp2_mul(B1.delta, B2.delta);
  auto &m = M.m;
  m[0][0] = fp2_add(delta12, fp2_mul(B1.g1.s00, B2.g1.s00));
  m[0][0] = fp2_add(m[0][0], fp2_mul(B1.g2.s00, B2.g2.s00));
  m[0][0] = fp2_sub(m[0][0], fp2_mul(B1.g3.s00, B2.g3.s00));
  m[0][1] = fp2_mul(B1.g1.s00, B2.g1.s01);
  m[0][1] = fp2_add(m[0][1], fp2_mul(B1.g2.s00, B2.g2.s01));
  m[0][1] = fp2_sub(m[0][1], fp2_mul(B1.g3.s00, B2.g3.s01));
  m[0][2] = fp2_mul(B1.g1.s01, B2.g1.s00);
  m[0][2] = fp2_add(m[0][2], fp2_mul(B1.g2.s01, B2.g2.s00));
  m[0][2] = fp2_sub(m[0][2], fp2_mul(B1.g3.s01, B2.g3.s00));
  m[0][3] = fp2_mul(B1.g1.s01, B2.g1.s01);
  m[0][3] = fp2_add(m[0][3], fp2_mul(B1.g2.s01, B2.g2.s01));
  m[0][3] = fp2_sub(m[0][3], fp2_mul(B1.g3.s01, B2.g3.s01));

  m[1][0] = fp2_add(fp2_mul(B2.g2.s00, m[0][0]), fp2_mul(B2.g2.s10, m[0][1]));
  m[1][1] = fp2_sub(fp2_mul(B2.g2.s01, m[0][0]), fp2_mul(B2.g2.s00, m[0][1]));
  m[1][2] = fp2_add(fp2_mul(B2.g2.s00, m[0][2]), fp2_mul(B2.g2.s10, m[0][3]));
  m[1][3] = fp2_sub(fp2_mul(B2.g2.s01, m[0][2]), fp2_mul(B2.g2.s00, m[0][3]));

  m[2][0] = fp2_add(fp2_mul(B1.g1.s00, m[0][0]), fp2_mul(B1.g1.s10, m[0][2]));
  m[2][1] = fp2_add(fp2_mul(B1.g1.s00, m[0][1]), fp2_mul(B1.g1.s10, m[0][3]));
  m[2][2] = fp2_sub(fp2_mul(B1.g1.s01, m[0][0]), fp2_mul(B1.g1.s00, m[0][2]));
  m[2][3] = fp2_sub(fp2_mul(B1.g1.s01, m[0][1]), fp2_mul(B1.g1.s00, m[0][3]));

  m[3][0] = fp2_add(fp2_mul(B1.g1.s00, m[1][0]), fp2_mul(B1.g1.s10, m[1][2]));
  m[3][1] = fp2_add(fp2_mul(B1.g1.s00, m[1][1]), fp2_mul(B1.g1.s10, m[1][3]));
  m[3][2] = fp2_sub(fp2_mul(B1.g1.s01, m[1][0]), fp2_mul(B1.g1.s00, m[1][2]));
  m[3][3] = fp2_sub(fp2_mul(B1.g1.s01, m[1][1]), fp2_mul(B1.g1.s00, m[1][3]));

  for (size_t i = 0; i < 4; ++i) {
    m[0][i] = fp2_mul(m[0][i], delta12);
    m[1][i] = fp2_mul(m[1][i], B1.delta);
    m[2][i] = fp2_mul(m[2][i], B2.delta);
  }
  return M;
}

// gluing_compute with dual_codomain_bool = 0 and verify set: the gluing
// isogeny E1 x E2 -> A of kernel [4](K1_8, K2_8). False for a kernel of the
// wrong order or shape.
inline bool gluing_compute(ThetaGluing &out, const Curve &E1, const Curve &E2,
                           const CouplePoint &K1_8, const CouplePoint &K2_8) {
  const CouplePoint K1_4 = {ec_dbl(K1_8.P1, E1), ec_dbl(K1_8.P2, E2)};
  const CouplePoint K2_4 = {ec_dbl(K2_8.P1, E1), ec_dbl(K2_8.P2, E2)};
  const CouplePoint K1_2 = {ec_dbl(K1_4.P1, E1), ec_dbl(K1_4.P2, E2)};
  const CouplePoint K2_2 = {ec_dbl(K2_4.P1, E1), ec_dbl(K2_4.P2, E2)};
  if (!verify_two_torsion(K1_2, K2_2, E1, E2)) return false;
  out.M = gluing_basis_compute(K1_4, K2_4);
  const ThetaPoint TT1 = to_squared_theta(gluing_couple_point_to_theta(out.M, K1_8));
  const ThetaPoint TT2 = to_squared_theta(gluing_couple_point_to_theta(out.M, K2_8));
  if (!(fp2_is_zero(TT1.t) && fp2_is_zero(TT2.t))) return false;
  if (fp2_is_zero(TT1.x) || fp2_is_zero(TT2.x) || fp2_is_zero(TT1.y) ||
      fp2_is_zero(TT2.z) || fp2_is_zero(TT1.z))
    return false;
  out.codomain.x = fp2_mul(TT1.x, TT2.x);
  out.codomain.y = fp2_mul(TT1.y, TT2.x);
  out.codomain.z = fp2_mul(TT1.x, TT2.z);
  out.codomain.t = fp2_zero();
  out.inv_dual_theta_null.x = fp2_mul(TT1.y, TT2.z);
  out.inv_dual_theta_null.y = out.codomain.z;
  out.inv_dual_theta_null.z = out.codomain.y;
  out.inv_dual_theta_null.t = fp2_zero();
  out.inv_imageK1_8.x = fp2_mul(TT1.z, out.inv_dual_theta_null.z);
  out.inv_imageK1_8.z = fp2_mul(TT1.x, out.inv_dual_theta_null.x);
  out.inv_imageK1_8.y = out.inv_imageK1_8.x;
  out.inv_imageK1_8.t = out.inv_imageK1_8.z;
  out.inv_imageK2_8.x = fp2_mul(TT2.y, out.inv_dual_theta_null.y);
  out.inv_imageK2_8.y = fp2_mul(TT2.x, out.inv_dual_theta_null.x);
  out.inv_imageK2_8.z = out.inv_imageK2_8.x;
  out.inv_imageK2_8.t = out.inv_imageK2_8.y;
  out.codomain = theta_hadamard(out.codomain);
  return true;
}

// ec_points_to_bary_coordinates: (u, v, w) with P + Q = (u - v : w) and
// P - Q = (u + v : w) projectively, from P, Q and PmQ.
inline BaryCoordinates ec_points_to_bary_coordinates(const Point &P,
                                                     const Point &Q,
                                                     const Point &PmQ) {
  Fp2 t0 = fp2_add(P.x, P.z), t1 = fp2_sub(P.x, P.z);
  Fp2 t2 = fp2_add(Q.x, Q.z), t3 = fp2_sub(Q.x, Q.z);
  t0 = fp2_mul(t0, t3);
  t1 = fp2_mul(t1, t2);
  t2 = fp2_add(t1, t0);
  t3 = fp2_sub(t1, t0);
  t0 = fp2_sqr(fp2_mul(PmQ.z, t2));
  t1 = fp2_mul(t3, PmQ.x);
  t2 = fp2_mul(t3, PmQ.z);
  t3 = fp2_sqr(t1);
  BaryCoordinates uvw;
  uvw.u = fp2_add(t3, t0);
  uvw.v = fp2_sub(t3, t0);
  uvw.w = fp2_mul(t1, t2);
  uvw.w = fp2_add(uvw.w, uvw.w);
  return uvw;
}
inline ThetaPoint gluing_eval_point_bary(const BaryCoordinates &c1,
                                         const BaryCoordinates &c2,
                                         const ThetaGluing &phi,
                                         const ThetaPoint &aux_point_inv,
                                         bool dual_codomain_bool) {
  ThetaPoint T1, T2;
  T1.x = fp2_mul(c1.u, c2.u);
  T2.t = fp2_mul(c1.v, c2.v);
  T1.x = fp2_add(T1.x, T2.t);
  T1.y = fp2_mul(c1.u, c2.w);
  T1.z = fp2_mul(c1.w, c2.u);
  T1.t = fp2_mul(c1.w, c2.w);
  T2.x = fp2_add(c1.u, c1.v);
  T2.y = fp2_add(c2.u, c2.v);
  T2.x = fp2_mul(T2.x, T2.y);
  T2.x = fp2_sub(T2.x, T1.x);
  T2.y = fp2_mul(c1.v, c2.w);
  T2.z = fp2_mul(c1.w, c2.v);
  T2.t = fp2_zero();
  T1 = pointwise_square(gluing_apply_change_coord(phi.M, T1, true));
  T2 = pointwise_square(gluing_apply_change_coord(phi.M, T2, false));
  T1 = {fp2_sub(T1.x, T2.x), fp2_sub(T1.y, T2.y), fp2_sub(T1.z, T2.z),
        fp2_sub(T1.t, T2.t)};
  T1 = theta_hadamard(T1);
  ThetaPoint image = pointwise_product(T1, aux_point_inv);
  if (!dual_codomain_bool) image = theta_hadamard(image);
  return image;
}

// gluing_start_chain in verification mode (no points to evaluate): the
// gluing isogeny and the images of the kernel points on the stack. The
// returned stack index, or -2 when gluing_compute rejects (the header
// comment's first note).
inline int gluing_start_chain(ThetaGluing &first_step,
                              std::vector<ThetaPoint> &thetaQ1,
                              std::vector<ThetaPoint> &thetaQ2,
                              std::vector<unsigned> &todo, size_t space,
                              const Curve &E1, const Curve &E2,
                              const CouplePoint &kerT1,
                              const CouplePoint &kerT2) {
  int current = 0;
  // T_ab[k] = ([2^k'] T, [2^k' - 1] T) for the kernel point T of T_a on
  // curve b.
  std::vector<CouplePoint> T_11(space), T_12(space), T_21(space), T_22(space);
  {
    std::vector<Fp2> mem = {kerT1.P1.z, kerT1.P2.z, kerT2.P1.z, kerT2.P2.z};
    fp2_batched_inv(mem);
    const Point pts[4] = {kerT1.P1, kerT1.P2, kerT2.P1, kerT2.P2};
    std::vector<CouplePoint> *T[4] = {&T_11, &T_12, &T_21, &T_22};
    for (size_t i = 0; i < 4; ++i)
      (*T[i])[0] = {Point{fp2_mul(pts[i].x, mem[i]), fp2_one()}, ec_point_init()};
  }
  while (todo[size_t(current)] != 1) {
    ++current;
    const size_t c = size_t(current);
    const unsigned num_dbls =
        todo[c - 1] >= 16 ? todo[c - 1] / 2 : todo[c - 1] - 1;
    T_11[c] = gluing_double_kernel_couple_points(T_11[c - 1], T_11[0].P1, int(num_dbls), E1);
    T_12[c] = gluing_double_kernel_couple_points(T_12[c - 1], T_12[0].P1, int(num_dbls), E2);
    T_21[c] = gluing_double_kernel_couple_points(T_21[c - 1], T_21[0].P1, int(num_dbls), E1);
    T_22[c] = gluing_double_kernel_couple_points(T_22[c - 1], T_22[0].P1, int(num_dbls), E2);
    todo[c] = todo[c - 1] - num_dbls;
  }
  const size_t c = size_t(current);
  const CouplePoint K1_8 = {T_11[c].P1, T_12[c].P1};
  const CouplePoint K2_8 = {T_21[c].P1, T_22[c].P1};
  if (!gluing_compute(first_step, E1, E2, K1_8, K2_8)) return -2;

  BaryCoordinates a1 = ec_points_to_bary_coordinates(K1_8.P1, T_11[0].P1, T_11[c].P2);
  BaryCoordinates a2 = ec_points_to_bary_coordinates(K1_8.P2, T_12[0].P1, T_12[c].P2);
  thetaQ1[0] = gluing_eval_point_bary(a1, a2, first_step, first_step.inv_imageK1_8, true);
  a1 = ec_points_to_bary_coordinates(K2_8.P1, T_21[0].P1, T_21[c].P2);
  a2 = ec_points_to_bary_coordinates(K2_8.P2, T_22[0].P1, T_22[c].P2);
  thetaQ2[0] = gluing_eval_point_bary(a1, a2, first_step, first_step.inv_imageK2_8, true);
  --todo[0];
  const ThetaPoint inv_phiK1 = theta_invert_point(thetaQ1[0]);
  const ThetaPoint inv_phiK2 = theta_invert_point(thetaQ2[0]);
  thetaQ1[0] = theta_hadamard(thetaQ1[0]);
  thetaQ2[0] = theta_hadamard(thetaQ2[0]);
  for (size_t j = 1; j < c; ++j) {
    a1 = ec_points_to_bary_coordinates(T_11[j].P1, T_11[0].P1, T_11[j].P2);
    a2 = ec_points_to_bary_coordinates(T_12[j].P1, T_12[0].P1, T_12[j].P2);
    thetaQ1[j] = gluing_eval_point_bary(a1, a2, first_step, inv_phiK1, false);
    a1 = ec_points_to_bary_coordinates(T_21[j].P1, T_21[0].P1, T_21[j].P2);
    a2 = ec_points_to_bary_coordinates(T_22[j].P1, T_22[0].P1, T_22[j].P2);
    thetaQ2[j] = gluing_eval_point_bary(a1, a2, first_step, inv_phiK2, false);
    --todo[j];
  }
  return current - 1;
}

// ------------------------------------------------ the (2, 2)-isogeny chain --

// theta_isogeny_compute: the (2, 2)-isogeny of kernel [4](T1_8, T2_8) as
// its codomain's theta structure. With VERIFY, false when a projective
// factor vanishes or the 4-torsion below is not isotropic.
inline bool theta_isogeny_compute(ThetaStructure &out, const ThetaPoint &T1_8,
                                  const ThetaPoint &T2_8, bool dual_domain,
                                  bool verify) {
  out.precomputation = false;
  ThetaPoint TT1, TT2;
  if (dual_domain) {
    TT1 = to_squared_theta(theta_hadamard(T1_8));
    TT2 = to_squared_theta(theta_hadamard(T2_8));
  } else {
    TT1 = to_squared_theta(T1_8);
    TT2 = to_squared_theta(T2_8);
  }
  if (verify && (fp2_is_zero(TT2.x) || fp2_is_zero(TT2.y) || fp2_is_zero(TT2.z) ||
                 fp2_is_zero(TT2.t) || fp2_is_zero(TT1.x) || fp2_is_zero(TT1.y)))
    return false;
  Fp2 t1 = fp2_mul(TT1.y, TT2.t);
  Fp2 t2 = fp2_mul(TT1.x, TT2.z);
  out.inv_dual_null_point.x = fp2_mul(t1, TT2.z);
  out.inv_dual_null_point.z = fp2_mul(t1, TT2.x);
  out.inv_dual_null_point.y = fp2_mul(t2, TT2.t);
  out.inv_dual_null_point.t = fp2_mul(t2, TT2.y);
  out.dbl_data = {TT2.x, TT1.x, TT1.y, TT2.y};
  if (verify) {
    t1 = fp2_mul(TT1.z, out.inv_dual_null_point.z);
    t2 = fp2_mul(TT1.t, out.inv_dual_null_point.t);
    if (!(t1 == t2)) return false;
  }
  return true;
}
inline ThetaPoint theta_isogeny_eval(const ThetaStructure &phi,
                                     const ThetaPoint &P, bool dual_domain) {
  const ThetaPoint out =
      dual_domain ? to_squared_theta(theta_hadamard(P)) : to_squared_theta(P);
  return pointwise_product(out, phi.inv_dual_null_point);
}

inline bool splitting_check_valid_theta_null_point(const Point &th) {
  const Fp2 xx = fp2_sqr(fp2_sqr(th.x)), zz = fp2_sqr(fp2_sqr(th.z));
  return !fp2_is_zero(th.x) && !fp2_is_zero(th.z) && !(xx == zz);
}
// splitting_to_elliptic_product in verification mode: the first curve of
// the product that the dual theta null point splits into.
inline bool splitting_to_elliptic_product(Curve &E1, ThetaPoint dual_null_point) {
  const ThetaPoint in = dual_null_point;
  dual_null_point = {fp2_add(in.x, in.z), fp2_add(in.y, in.t),
                     fp2_sub(in.y, in.t), fp2_sub(in.x, in.z)};
  if (fp2_is_zero(dual_null_point.x) || fp2_is_zero(dual_null_point.y) ||
      fp2_is_zero(dual_null_point.z) || fp2_is_zero(dual_null_point.t))
    return false;
  if (!theta_is_product_theta_point(dual_null_point)) return false;
  const Point th1 = {dual_null_point.x, dual_null_point.z};
  const Point th2 = {dual_null_point.x, dual_null_point.y};
  if (!splitting_check_valid_theta_null_point(th2)) return false;
  ChangeCoordMatrix M;
  return ec_theta_to_montgomery(E1, &M, th1);
}

// theta_chain_compute_and_eval_verify: the first curve of the codomain of
// the (2^n, 2^n)-isogeny from E1 x E2 of kernel <T1, T2> (points of order
// 2^(n+2)); false when the chain does not end in an elliptic product or a
// check fails.
inline bool theta_chain_compute_and_eval_verify(unsigned n, Curve &E1, Curve &E2,
                                                const CouplePoint &kerT1,
                                                const CouplePoint &kerT2,
                                                Curve &codomain_E1) {
  ec_curve_normalize_A24(E1);
  ec_curve_normalize_A24(E2);
  size_t space = 1;
  for (unsigned i = 1; i < n; i *= 2) ++space;
  std::vector<unsigned> todo(space);
  todo[0] = n;
  std::vector<ThetaPoint> thetaQ1(space), thetaQ2(space);
  ThetaGluing first_step;
  int current = gluing_start_chain(first_step, thetaQ1, thetaQ2, todo, space,
                                   E1, E2, kerT1, kerT2);
  if (current == -2) return false;

  ThetaStructure step;
  step.inv_dual_null_point = theta_invert_point(first_step.codomain);
  step.inv_sqr_null_point =
      theta_invert_point(to_squared_theta(first_step.codomain));
  step.precomputation = true;
  for (unsigned i = 1; current >= 0 && todo[size_t(current)]; ++i) {
    const bool is_not_step2 = i != 1;
    while (todo[size_t(current)] != 1) {
      ++current;
      const size_t c = size_t(current);
      const unsigned num_dbls = todo[c - 1] / 2;
      thetaQ1[c] = theta_DBL_iter(step, thetaQ1[c - 1], num_dbls);
      thetaQ2[c] = theta_DBL_iter(step, thetaQ2[c - 1], num_dbls);
      todo[c] = todo[c - 1] - num_dbls;
    }
    const size_t c = size_t(current);
    if (!theta_isogeny_compute(step, thetaQ1[c], thetaQ2[c], is_not_step2,
                               i != n - 1))
      return false;
    for (size_t j = 0; j < c; ++j) {
      thetaQ1[j] = theta_isogeny_eval(step, thetaQ1[j], is_not_step2);
      thetaQ2[j] = theta_isogeny_eval(step, thetaQ2[j], is_not_step2);
      --todo[j];
    }
    --current;
  }
  return splitting_to_elliptic_product(codomain_E1,
                                       theta_extract_dual_null_point(step));
}

// ----------------------------------------------------------- verification --

struct Signature {
  Fp2 E_aux_A;
  Scalar mat[2][2];  // mat_Bchall_can_to_B_chall
  Scalar chall_coeff;
  uint8_t hint_aux = 0, hint_chall = 0;
};
struct PublicKey {
  Curve curve;
  uint8_t hint_pk = 0;
};

// signature_from_bytes; the flag of fp2_decode is dropped as in the
// reference, so an encoding of an integer that is not below p reads as 0.
inline Signature signature_from_bytes(const uint8_t *enc) {
  Signature sig;
  fp2_decode(sig.E_aux_A, enc);
  enc += kFp2Bytes;
  for (size_t i = 0; i < 2; ++i)
    for (size_t j = 0; j < 2; ++j) {
      sig.mat[i][j] = Scalar::from_bytes(enc, kResponseBytes);
      enc += kResponseBytes;
    }
  sig.chall_coeff = Scalar::from_bytes(enc, kChallengeBytes);
  enc += kChallengeBytes;
  sig.hint_aux = *enc++;
  sig.hint_chall = *enc++;
  return sig;
}
inline PublicKey public_key_from_bytes(const uint8_t *enc) {
  PublicKey pk;
  pk.curve = Curve{};
  fp2_decode(pk.curve.A, enc);
  pk.curve.C = fp2_one();
  pk.hint_pk = enc[kFp2Bytes];
  return pk;
}
// public_key_to_bytes: the canonical encoding of A / C and the hint.
inline ByteVec public_key_to_bytes(const PublicKey &pk) {
  ByteVec out(kPkBytes);
  fp2_encode(out.data(), fp2_mul(pk.curve.A, fp2_inv(pk.curve.C)));
  out[kFp2Bytes] = pk.hint_pk;
  return out;
}

// check_canonical_basis_change_matrix: every entry below 2^198, and the
// first entry (in the order 00, 01, 10, 11) that is neither 0 nor 2^197
// below 2^197, the entries before it at most 2^197.
inline bool check_canonical_basis_change_matrix(const Signature &sig) {
  const Scalar mid = Scalar::pow2(kResponseTorsion - 1);
  const Scalar bound = Scalar::pow2(kResponseTorsion);
  bool normal = false;
  for (size_t i = 0; i < 2; ++i)
    for (size_t j = 0; j < 2; ++j) {
      const Scalar &t = sig.mat[i][j];
      if (!t.less(bound)) return false;
      if (normal) continue;
      if (mid.less(t)) return false;
      normal = t.less(mid) && !t.is_zero();
    }
  return true;
}

// hash_to_challenge: SHAKE256("SQI" || pk || A(E_com) || message) to
// kChallengeBytes bytes.
inline ByteVec hash_to_challenge(const PublicKey &pk, const Curve &com_curve,
                                 const ByteVec &msg) {
  ByteVec in = {'S', 'Q', 'I'};
  const ByteVec pkb = public_key_to_bytes(pk);
  in.insert(in.end(), pkb.begin(), pkb.end());
  in.resize(in.size() + kFp2Bytes);
  fp2_encode(in.data() + in.size() - kFp2Bytes, com_curve.A);
  in.insert(in.end(), msg.begin(), msg.end());
  return sigpop::shake256(in, kChallengeBytes);
}

// The intermediate values of an accepted verification that the proof
// system's witness and the tests read.
struct Transcript {
  Basis basis_pk;                 // of E_pk[2^130], from hint_pk
  Point kernel;                   // P + [chall] Q
  Curve E_chall, E_aux, E_com;
  Basis B_chall_can, B_aux_can;   // of E_chall[2^198] and E_aux[2^198]
  Point R, S;                     // the images of the matrix on B_chall_can
  size_t biscalar_steps[2] = {0, 0};
  int stage = 0;                  // the last stage that passed
};

// protocols_verify on the decoded signature and key.
inline bool protocols_verify(const Signature &sig, const PublicKey &pk,
                             const ByteVec &msg, Transcript *tr = nullptr) {
  Transcript local;
  Transcript &t = tr ? *tr : local;
  t = Transcript{};
  if (!check_canonical_basis_change_matrix(sig)) return false;
  if (!ec_curve_verify_A(pk.curve.A)) return false;
  t.E_aux = ec_curve_init();
  t.E_aux.A = sig.E_aux_A;
  if (!ec_curve_verify_A(sig.E_aux_A)) return false;
  t.stage = 1;

  // compute_challenge_verify.
  Curve Epk = pk.curve;
  if (!ec_curve_to_basis_2f_from_hint(t.basis_pk, Epk, int(kChallengeLength),
                                      pk.hint_pk))
    return false;
  if (!ec_ladder3pt(t.kernel, sig.chall_coeff, t.basis_pk.P, t.basis_pk.Q,
                    t.basis_pk.PmQ, Epk))
    return false;
  t.stage = 2;
  t.E_chall = Epk;
  if (!iso_isogeny_2chain(t.E_chall, t.kernel, int(kChallengeLength)))
    return false;
  t.stage = 3;

  // challenge_and_aux_basis_verify.
  if (!ec_curve_to_basis_2f_from_hint(t.B_chall_can, t.E_chall,
                                      int(kResponseTorsion), sig.hint_chall))
    return false;
  if (!ec_curve_to_basis_2f_from_hint(t.B_aux_can, t.E_aux,
                                      int(kResponseTorsion), sig.hint_aux))
    return false;
  t.stage = 4;
  if (!ec_biscalar_mul_verif(t.R, sig.mat[0][0], sig.mat[1][0],
                             int(kResponseTorsion), t.B_chall_can, t.E_chall,
                             &t.biscalar_steps[0]))
    return false;
  if (!ec_biscalar_mul_verif(t.S, sig.mat[0][1], sig.mat[1][1],
                             int(kResponseTorsion), t.B_chall_can, t.E_chall,
                             &t.biscalar_steps[1]))
    return false;
  t.stage = 5;

  // compute_commitment_curve_verify: the kernel is ((R, P_aux), (S, Q_aux)).
  Curve E1 = t.E_chall, E2 = t.E_aux;
  const CouplePoint T1 = {t.R, t.B_aux_can.P}, T2 = {t.S, t.B_aux_can.Q};
  if (!theta_chain_compute_and_eval_verify(unsigned(kResponseBits), E1, E2, T1,
                                           T2, t.E_com))
    return false;
  t.stage = 6;

  const ByteVec chk = hash_to_challenge(pk, t.E_com, msg);
  ByteVec chall(32);
  for (size_t i = 0; i < 32; ++i)
    chall[i] = uint8_t(sig.chall_coeff.w[i / 8] >> (8 * (i % 8)));
  for (size_t i = 0; i < 32; ++i)
    if (chall[i] != (i < kChallengeBytes ? chk[i] : 0)) return false;
  t.stage = 7;
  return true;
}

// crypto_sign_verify: whether SIG (detached) is a signature of MSG under PK.
inline bool verify(const ByteVec &pk, const ByteVec &msg, const ByteVec &sig,
                   Transcript *tr = nullptr) {
  if (pk.size() != kPkBytes || sig.size() != kSigBytes) return false;
  return protocols_verify(signature_from_bytes(sig.data()),
                          public_key_from_bytes(pk.data()), msg, tr);
}

}  // namespace proofs::gordiehowe::examples::sqisign

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_SQISIGN_HOST_H_
