// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GF(2^128) arithmetic on four elements at once, one per 128-bit lane of a
// 512-bit register (AVX-512 with VPCLMULQDQ): products reduced modulo
// x^128 + x^7 + x^2 + x + 1, and unreduced sums of products in
// gf2k/sysdep.h's three parts. Each lane holds what GF2_128's mulf and mac
// (gf2k/gf2_128.h) give for its elements; only the instructions differ.
// Empty without those instructions (GF2_128_X4).

#ifndef PRIVACY_PROOFS_ZK_LIB_GF2K_GF2_128_X4_H_
#define PRIVACY_PROOFS_ZK_LIB_GF2K_GF2_128_X4_H_

#if defined(__x86_64__) && defined(__AVX512F__) && defined(__VPCLMULQDQ__)
#define GF2_128_X4 1
#include <immintrin.h>

#include "gf2k/gf2_128.h"

namespace proofs {

// Four GF(2^128) products: gf2_128_mul's schoolbook product and reduction
// (gf2k/sysdep.h) per lane.
inline __m512i gf2_128_mul_x4(__m512i x, __m512i y) {
  const __m512i poly = _mm512_set1_epi64(0x87);
  const __m512i t0 = _mm512_clmulepi64_epi128(x, y, 0x00);
  __m512i t1 = _mm512_xor_si512(_mm512_clmulepi64_epi128(x, y, 0x01),
                                _mm512_clmulepi64_epi128(x, y, 0x10));
  const __m512i t2 = _mm512_clmulepi64_epi128(x, y, 0x11);
  // t1 + x^64 t2, then t0 + x^64 t1, each reduced.
  t1 = _mm512_ternarylogic_epi64(t1, _mm512_bslli_epi128(t2, 8),
                                 _mm512_clmulepi64_epi128(t2, poly, 0x01),
                                 0x96);
  return _mm512_ternarylogic_epi64(t0, _mm512_bslli_epi128(t1, 8),
                                   _mm512_clmulepi64_epi128(t1, poly, 0x01),
                                   0x96);
}

// Unreduced sums of products, four lanes: gf2_128_accum_t's parts per lane.
struct Gf2_128AccumX4 {
  __m512i t0 = _mm512_setzero_si512(), t1 = _mm512_setzero_si512(),
          t2 = _mm512_setzero_si512();

  // Lane k += x_k y_k, unreduced (gf2_128_mac per lane).
  void mac(__m512i x, __m512i y) {
    t0 = _mm512_xor_si512(t0, _mm512_clmulepi64_epi128(x, y, 0x00));
    t1 = _mm512_ternarylogic_epi64(t1, _mm512_clmulepi64_epi128(x, y, 0x01),
                                   _mm512_clmulepi64_epi128(x, y, 0x10),
                                   0x96);
    t2 = _mm512_xor_si512(t2, _mm512_clmulepi64_epi128(x, y, 0x11));
  }

  // ACC += the four lanes' sums, part for part. Reduction is linear, so
  // ACC then reduces to what macs of the same products, one at a time,
  // give.
  void add_into(gf2_128_accum_t &acc) const {
    acc[0] = _mm_xor_si128(acc[0], lanes(t0));
    acc[1] = _mm_xor_si128(acc[1], lanes(t1));
    acc[2] = _mm_xor_si128(acc[2], lanes(t2));
  }

 private:
  static __m128i lanes(__m512i v) {
    const __m256i h = _mm256_xor_si256(_mm512_castsi512_si256(v),
                                       _mm512_extracti64x4_epi64(v, 1));
    return _mm_xor_si128(_mm256_castsi256_si128(h),
                         _mm256_extracti128_si256(h, 1));
  }
};

// The rows 2i and 2i + 1 of four pairs i .. i + 3 at X: the even rows
// and the odd rows, a lane per pair.
inline void gf2_128_pairs_x4(const void *x, __m512i &even, __m512i &odd) {
  const __m512i p = _mm512_loadu_si512(x);
  const __m512i q = _mm512_loadu_si512(static_cast<const char *>(x) + 64);
  even = _mm512_shuffle_i64x2(p, q, 0x88);
  odd = _mm512_shuffle_i64x2(p, q, 0xDD);
}

}  // namespace proofs

#endif
#endif  // PRIVACY_PROOFS_ZK_LIB_GF2K_GF2_128_X4_H_
