// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_ALGEBRA_LANE_PRODUCTS_H_
#define PRIVACY_PROOFS_ZK_LIB_ALGEBRA_LANE_PRODUCTS_H_

#include <stddef.h>

#include <cstdint>

#if defined(__AVX512F__) && defined(__AVX512IFMA__)
#include <immintrin.h>
#endif

namespace proofs {

// Eight products at once in an extension of degree D of the prime field of
// modulus M below 2^32, one product per 64-bit lane: the kernel of the
// batch hooks (algebra/mul_batch.h) of the extensions whose elements are D
// coefficients of 32 bits (NativeWide, Fp14_N). The modulus is X^D -
// kLinear X - kBeta (flat) or the 4 x 5 tower of NativeWide (kTower: u^4 =
// 11, v^5 = u + 2, coefficient 4 j + i of u^i v^j). A batch's coefficients
// move into lane order (coefficient j of the eight elements in vector j),
// are convolved in lanes in the basis's positions (position), folded by
// the modulus as the scalar kernels fold, and reduced in lanes
// (reduce_lanes). The same operations on every lane, whatever its value.
template <size_t D, uint32_t M, uint32_t kBeta, uint32_t kLinear, bool kTower>
struct LaneProducts {
  static constexpr size_t kConvolutionSize = kTower ? 63 : 2 * D - 1;
  // The position of the product of coefficients I and J in a convolution:
  // I + J in the flat basis; in the tower, block I/4 + J/4 of seven
  // entries, offset I%4 + J%4.
  static constexpr size_t position(size_t i, size_t j) {
    return kTower ? 7 * (i / 4 + j / 4) + i % 4 + j % 4 : i + j;
  }
  // A bound on a coefficient after folding one product's convolution: a
  // coefficient sums at most D products of (M - 1)^2; the flat fold adds
  // kBeta + kLinear times another, the tower's u fold eleven times another
  // and its v fold thirteen times a u-folded one. The lanes reduce below
  // 2^52 only (reduce_lanes), so a field batches when this bound fits.
  static constexpr __uint128_t kFoldBound =
      __uint128_t(D) * (M - 1) * (M - 1) *
      (kTower ? 12 * 14 : 1 + kBeta + kLinear);
  static constexpr bool kFits = kFoldBound < (__uint128_t(1) << 52);

#if defined(__AVX512F__) && defined(__AVX512IFMA__)
  // V * C for a public constant C, as a sum of shifts.
  template <uint64_t C>
  static __m512i mul_const(__m512i v) {
    __m512i r = _mm512_setzero_si512();
    for (size_t b = 0; b < 64; ++b)
      if ((C >> b) & 1) r = _mm512_add_epi64(r, _mm512_slli_epi64(v, int(b)));
    return r;
  }
  // Coefficient j of P[k] into lane k of X[j], and back.
  template <class Elt>
  static void load(__m512i x[D], const Elt* p) {
    static_assert(sizeof(Elt) == D * sizeof(uint32_t),
                  "an element is D 32-bit coefficients");
    alignas(32) uint32_t t[D][8];
    for (size_t k = 0; k < 8; ++k)
      for (size_t j = 0; j < D; ++j) t[j][k] = p[k].e[j].n;
    for (size_t j = 0; j < D; ++j)
      x[j] = _mm512_cvtepu32_epi64(
          _mm256_load_si256(reinterpret_cast<const __m256i*>(t[j])));
  }
  template <class Elt>
  static void store(Elt* p, const __m512i x[D]) {
    alignas(32) uint32_t t[D][8];
    for (size_t j = 0; j < D; ++j)
      _mm256_store_si256(reinterpret_cast<__m256i*>(t[j]),
                         _mm512_cvtepi64_epi32(x[j]));
    for (size_t k = 0; k < 8; ++k)
      for (size_t j = 0; j < D; ++j) p[k].e[j].n = t[j][k];
  }
  // Each of the eight elements' coefficients set to Y's.
  template <class Elt>
  static void broadcast(__m512i z[D], const Elt& y) {
    for (size_t j = 0; j < D; ++j)
      z[j] = _mm512_set1_epi64(static_cast<int64_t>(y.e[j].n));
  }
  static void zero(__m512i t[kConvolutionSize]) {
    for (size_t k = 0; k < kConvolutionSize; ++k)
      t[k] = _mm512_setzero_si512();
  }
  // T += the convolution of U and V, lane by lane.
  static void convolve(__m512i t[kConvolutionSize], const __m512i u[D],
                       const __m512i v[D]) {
    for (size_t i = 0; i < D; ++i)
      for (size_t j = 0; j < D; ++j) {
        const size_t p = position(i, j);
        t[p] = _mm512_add_epi64(t[p], _mm512_mul_epu32(u[i], v[j]));
      }
  }
  // X <- X Z lane by lane: the convolution, the fold, and reduce_lanes on
  // each coefficient.
  static void product(__m512i x[D], const __m512i z[D]) {
    static_assert(kFits, "a folded coefficient fits the 52-bit multiplier");
    __m512i t[kConvolutionSize];
    zero(t);
    convolve(t, x, z);
    if constexpr (kTower) {
      __m512i d[9][4];
      for (size_t j = 0; j < 9; ++j) {
        for (size_t i = 0; i < 4; ++i) d[j][i] = t[7 * j + i];
        for (size_t i = 4; i < 7; ++i)
          d[j][i - 4] =
              _mm512_add_epi64(d[j][i - 4], mul_const<11>(t[7 * j + i]));
      }
      for (size_t j = 5; j < 9; ++j)
        for (size_t i = 0; i < 4; ++i) {
          d[j - 5][i] = _mm512_add_epi64(d[j - 5][i], mul_const<2>(d[j][i]));
          d[j - 5][(i + 1) % 4] = _mm512_add_epi64(
              d[j - 5][(i + 1) % 4],
              i == 3 ? mul_const<11>(d[j][i]) : d[j][i]);
        }
      for (size_t j = 0; j < 5; ++j)
        for (size_t i = 0; i < 4; ++i) x[4 * j + i] = reduce_lanes(d[j][i]);
    } else {
      for (size_t i = 2 * D - 1; i-- > D;) {
        t[i - D] = _mm512_add_epi64(t[i - D], mul_const<kBeta>(t[i]));
        if constexpr (kLinear != 0)
          t[i - D + 1] = _mm512_add_epi64(t[i - D + 1], mul_const<kLinear>(t[i]));
      }
      for (size_t i = 0; i < D; ++i) x[i] = reduce_lanes(t[i]);
    }
  }
  // A[i] *= Y[i] for i < N, whole batches only; returns the count done.
  template <class Elt>
  static size_t mul(Elt* a, const Elt* y, size_t n) {
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
      __m512i x[D], z[D];
      load(x, a + i);
      load(z, y + i);
      product(x, z);
      store(a + i, x);
    }
    return i;
  }
  template <class Elt>
  static size_t scale(Elt* a, const Elt& y, size_t n) {
    __m512i z[D];
    broadcast(z, y);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
      __m512i x[D];
      load(x, a + i);
      product(x, z);
      store(a + i, x);
    }
    return i;
  }
  // C[k] += the sum over the N / 8 whole batches of X and Y of their
  // products' convolution coefficient K (unfolded); returns the count done.
  // A lane gathers N / 8 convolutions, so N must keep them below 2^64.
  template <class Elt>
  static size_t convolution_sum(uint64_t c[kConvolutionSize], const Elt* x,
                                const Elt* y, size_t n) {
    __m512i t[kConvolutionSize];
    zero(t);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
      __m512i u[D], v[D];
      load(u, x + i);
      load(v, y + i);
      convolve(t, u, v);
    }
    for (size_t k = 0; k < kConvolutionSize; ++k)
      c[k] += static_cast<uint64_t>(_mm512_reduce_add_epi64(t[k]));
    return i;
  }
  // Every 64-bit lane x < 2^52 mod M, by Barrett reduction on the 52-bit
  // multiplier: q = floor(x mu / 2^52) with mu = floor(2^52 / M) satisfies
  // x / M - 2 < q <= x / M, so x - q M (q M < 2^52, the low half of the
  // 52-bit product) lies in [0, 2M) and one subtraction of M, kept where
  // it does not wrap (the unsigned minimum), ends in [0, M).
  static constexpr uint64_t kBarrettMu = (uint64_t{1} << 52) / M;
  static __m512i reduce_lanes(__m512i x) {
    const __m512i m = _mm512_set1_epi64(M);
    const __m512i q = _mm512_madd52hi_epu64(
        _mm512_setzero_si512(), x,
        _mm512_set1_epi64(static_cast<int64_t>(kBarrettMu)));
    const __m512i r = _mm512_sub_epi64(
        x, _mm512_madd52lo_epu64(_mm512_setzero_si512(), q, m));
    return _mm512_min_epu64(r, _mm512_sub_epi64(r, m));
  }
#endif
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_ALGEBRA_LANE_PRODUCTS_H_
