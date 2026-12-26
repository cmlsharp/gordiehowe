// Copyright 2026 Google LLC.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
// Modified 2026 by Chad Sharp and Paul Grubbs: compile-time beta = 7, kDegree, protocol field id, max_rs_domain, an AVX-512 lane multiplication with a Barrett reduction in lanes, and batches of eight products in lanes (mul_batch)

#ifndef PRIVACY_PROOFS_ZK_LIB_ALGEBRA_FP24_6_H_
#define PRIVACY_PROOFS_ZK_LIB_ALGEBRA_FP24_6_H_

#include <stddef.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iterator>
#include <optional>
#include <utility>

#include "algebra/fp24.h"
#include "util/panic.h"

#if defined(__AVX512F__) && defined(__AVX512IFMA__)
#include <immintrin.h>
#endif

namespace proofs {
// Sextic extensions of Fp24(m), represented as P(x) mod (x^6 - beta),
// where (x^6 - beta) is assumed to be irreducible.
class Fp24_6 {
 public:
  using BaseField = Fp24;
  using Scalar = BaseField::Elt;
  using TypeTag = BaseField::TypeTag;
  using CElt = BaseField::CElt;

  static constexpr size_t kDegree = 6;

  // size of the serialization into bytes
  static constexpr size_t kBytes = 6 * BaseField::kBytes;
  static constexpr size_t kBits = 6 * BaseField::kBits;
  static constexpr size_t kSubFieldBytes = BaseField::kBytes;
  static constexpr size_t kSubFieldBits = BaseField::kBits;
  static constexpr bool kCharacteristicTwo = false;
  static constexpr size_t kNPolyEvaluationPoints =
      BaseField::kNPolyEvaluationPoints;

  struct Elt {
    std::array<Scalar, 6> e;
    bool operator==(const Elt& y) const { return e == y.e; }
    bool operator!=(const Elt& y) const { return !operator==(y); }
  };

  // beta is compile-time for the same reason the modulus is: the fold below is
  // `m[i] += m[i + 6] * beta_`, and a constant lets it strength-reduce.
  // x^6 - 7 is irreducible over F_8380417 (ord(7) = 761856, which carries the
  // full 2- and 3-parts of q-1 = 2^13 * 3 * 11 * 31).
  static constexpr uint32_t beta_ = 7;
  static constexpr std::array<uint64_t, 4> kProtocolFieldId{BaseField::m_, 6,
                                                            beta_, 0};

  explicit Fp24_6(const BaseField& F, const uint32_t beta) : f_(F) {
    check(beta == beta_, "Fp24_6 is specialised to beta = 7");
    // We need to compute length-6 sums of a[i] * b[j] * beta.
    // A and B are 24 bit.  Beta is 12 bits.  Total is 63 bits.
    check(beta <= 0xfff, "beta exceeds 12 bits");

    for (uint64_t i = 0; i < std::size(k_); ++i) {
      k_[i] = of_scalar(i);
    }
    khalf_ = of_scalar(f_.half());
    kmone_ = of_scalar(f_.mone());
  }

  // Fp24_6 is not copyable or assignable because it holds a reference to a
  // Field and precomputes constants based on that field.
  Fp24_6(const Fp24_6&) = delete;
  Fp24_6& operator=(const Fp24_6&) = delete;

  const BaseField& base_field() const { return f_; }

  // Largest Reed-Solomon evaluation domain this field admits.
  //
  // The RS encoder in algebra/reed_solomon.h evaluates at the points
  // of_scalar(0), of_scalar(1), ..., of_scalar(m-1) and inverts their
  // pairwise differences, so those images must be distinct and nonzero
  // apart.  That is a property of the field, NOT of its serialization
  // width: see the note in ligero/ligero_param.h.
  // The extension encoder (algebra/reed_solomon_extension*.h) evaluates in
  // the BASE field and encodes componentwise -- which is exactly what keeps a
  // subfield-valued row subfield-valued after encoding.
  size_t max_rs_domain() const { return f_.max_rs_domain(); }

  void add(Elt& a, const Elt& y) const {
    for (size_t i = 0; i < 6; ++i) {
      f_.add(a.e[i], y.e[i]);
    }
  }
  void sub(Elt& a, const Elt& y) const {
    for (size_t i = 0; i < 6; ++i) {
      f_.sub(a.e[i], y.e[i]);
    }
  }
  void mul(Elt& a, const Elt& y) const {
#if defined(__AVX512F__) && defined(__AVX512IFMA__)
    mul_lanes(a, y);
#else
    std::array<uint64_t, 11> m{};
    convolve(m, a, y);
    a = fold(m);
#endif
  }
#if defined(__AVX512F__) && defined(__AVX512IFMA__)
  // Products in batches of kMulBatch, one product per 64-bit lane
  // (algebra/mul_batch.h): a[i] *= y[i], or a[i] *= y, for i < n. A and Y
  // may be the same array.
  static constexpr size_t kMulBatch = 8;
  // The circuit evaluation keeps one product at a time (measured: staging
  // its scattered operands costs more than the batch saves over mul's
  // lanes).
  static constexpr bool kBatchEvaluation = false;
  void mul_batch(Elt* a, const Elt* y, size_t n) const {
    size_t i = 0;
    for (; i + kMulBatch <= n; i += kMulBatch) {
      __m512i x[6], z[6];
      load_batch(x, a + i);
      load_batch(z, y + i);
      product_batch(x, z);
      store_batch(a + i, x);
    }
    for (; i < n; ++i) mul_lanes(a[i], y[i]);
  }
  void mul_batch(Elt* a, const Elt& y, size_t n) const {
    __m512i z[6];
    for (size_t j = 0; j < 6; ++j) {
      z[j] = _mm512_set1_epi64(static_cast<int64_t>(y.e[j].n));
    }
    size_t i = 0;
    for (; i + kMulBatch <= n; i += kMulBatch) {
      __m512i x[6];
      load_batch(x, a + i);
      product_batch(x, z);
      store_batch(a + i, x);
    }
    for (; i < n; ++i) mul_lanes(a[i], y);
  }
#endif
  void mul(Elt& a, const Scalar& y) const {
    for (size_t i = 0; i < 6; ++i) {
      f_.mul(a.e[i], y);
    }
  }
  void neg(Elt& x) const {
    for (size_t i = 0; i < 6; ++i) {
      f_.neg(x.e[i]);
    }
  }
  void invert(Elt& x) const {
    if (in_subfield(x)) {
      f_.invert(x.e[0]);
    } else {
      gaussian_elimination_invert(x);
    }
  }

  // functional interface
  Elt addf(Elt a, const Elt& y) const {
    add(a, y);
    return a;
  }
  Elt subf(Elt a, const Elt& y) const {
    sub(a, y);
    return a;
  }
  Elt mulf(Elt a, const Elt& y) const {
    mul(a, y);
    return a;
  }
  Elt mulf(Elt a, const Scalar& y) const {
    mul(a, y);
    return a;
  }
  Elt negf(Elt a) const {
    neg(a);
    return a;
  }
  Elt invertf(Elt a) const {
    invert(a);
    return a;
  }

  // A sum of products, kept as the unreduced coefficients of their
  // convolutions and folded and reduced once (reduce). A product adds at
  // most 6 (m - 1)^2 < 6 * 2^46 to a coefficient. Every kLazy products the
  // coefficients reduce mod m, so they stay below m + kLazy * 6 * 2^46, and
  // the fold, a coefficient plus beta times another, below 2^64. The
  // reductions follow the count of products, not their values.
  static constexpr uint32_t kLazy = 4096;
  static_assert((uint64_t{1} + beta_) *
                        (BaseField::m_ + uint64_t{kLazy} * 6 *
                                             (uint64_t{BaseField::m_} - 1) *
                                             (uint64_t{BaseField::m_} - 1)) <=
                    ~uint64_t{0},
                "a lazy sum's fold fits 64 bits");
  struct Accum {
    std::array<uint64_t, 11> m{};
    uint32_t n = 0;
  };

  Elt reduce(const Accum& a) const { return fold(a.m); }

  void mac(Accum& a, const Elt& x, const Elt& y) const {
    if (a.n == kLazy) {
      for (auto& c : a.m) c %= BaseField::m_;
      a.n = 0;
    }
    convolve(a.m, x, y);
    ++a.n;
  }
#if defined(__AVX512F__) && defined(__AVX512IFMA__)
  // Whole batches go in segments of at most kLazy products, each summed
  // in lanes (a lane gathers at most kLazy / 8 convolutions, below 2^58)
  // and then across lanes into A, which keeps Accum's bound: at most
  // kLazy products since the last reduction. The rest goes by mac.
  void mac_batch(Accum& a, const Elt* x, const Elt* y, size_t n) const {
    size_t i = 0;
    while (n - i >= kMulBatch) {
      const size_t seg =
          std::min<size_t>(n - i, kLazy) / kMulBatch * kMulBatch;
      if (a.n + seg > kLazy) {
        for (auto& c : a.m) c %= BaseField::m_;
        a.n = 0;
      }
      __m512i t[11];
      for (size_t k = 0; k < 11; ++k) t[k] = _mm512_setzero_si512();
      for (const size_t e = i + seg; i < e; i += kMulBatch) {
        __m512i u[6], v[6];
        load_batch(u, x + i);
        load_batch(v, y + i);
        for (size_t r = 0; r < 6; ++r) {
          for (size_t s = 0; s < 6; ++s) {
            t[r + s] = _mm512_add_epi64(t[r + s], _mm512_mul_epu32(u[r], v[s]));
          }
        }
      }
      for (size_t k = 0; k < 11; ++k) {
        a.m[k] += static_cast<uint64_t>(_mm512_reduce_add_epi64(t[k]));
      }
      a.n += uint32_t(seg);
    }
    for (; i < n; ++i) mac(a, x[i], y[i]);
  }
#endif

  bool fits(uint64_t a) const { return f_.fits(a); }

  Elt of_scalar(uint64_t a) const { return of_scalar_field(a); }
  Elt of_scalar(const Scalar& e) const { return of_scalar_field(e); }

  Elt of_scalar_field(const Scalar& e) const { return Elt{e}; }
  Elt of_scalar_field(uint64_t a) const { return Elt{f_.of_scalar(a)}; }
  Elt of_scalar_field(const std::array<uint64_t, 6>& a) const {
    Elt e;
    for (size_t i = 0; i < 6; ++i) {
      e.e[i] = f_.of_scalar_field(a[i]);
    }
    return e;
  }

  template <size_t N>
  Elt of_string(const char (&s)[N]) const {
    return of_scalar(f_.of_string(s));
  }

  std::optional<Elt> of_bytes_field(const uint8_t ab[/* kBytes */]) const {
    Elt e;
    for (size_t i = 0; i < 6; ++i) {
      auto scalar_opt = f_.of_bytes_field(ab + i * BaseField::kBytes);
      if (!scalar_opt.has_value()) {
        return std::nullopt;
      }
      e.e[i] = scalar_opt.value();
    }
    return e;
  }

  Elt sample(
      const std::function<void(size_t n, uint8_t buf[])>& fill_bytes) const {
    Elt e;
    for (size_t i = 0; i < 6; ++i) {
      e.e[i] = f_.sample(fill_bytes);
    }
    return e;
  }

  Elt sample_subfield(
      const std::function<void(size_t n, uint8_t buf[])>& fill_bytes) const {
    auto re = f_.sample(fill_bytes);
    return of_scalar_field(re);
  }

  void to_bytes_field(uint8_t ab[/* kBytes */], const Elt& x) const {
    for (size_t i = 0; i < 6; ++i) {
      f_.to_bytes_field(ab + i * BaseField::kBytes, x.e[i]);
    }
  }

  bool in_subfield(const Elt& e) const {
    for (size_t i = 1; i < 6; ++i) {
      if (e.e[i] != f_.zero()) return false;
    }
    return true;
  }

  std::optional<Elt> of_bytes_subfield(
      const uint8_t ab[/* kSubFieldBytes */]) const {
    if (auto re = f_.of_bytes_subfield(ab)) {
      return of_scalar(re.value());
    }
    return std::nullopt;
  }

  void to_bytes_subfield(uint8_t ab[/* kSubFieldBytes */], const Elt& x) const {
    check(in_subfield(x), "x not in subfield");
    f_.to_bytes_subfield(ab, x.e[0]);
  }

  const Elt& zero() const { return k_[0]; }
  const Elt& one() const { return k_[1]; }
  const Elt& two() const { return k_[2]; }
  const Elt& half() const { return khalf_; }
  const Elt& mone() const { return kmone_; }

  Elt beta(size_t i) const { return of_scalar(f_.beta(i)); }

  Elt poly_evaluation_point(size_t i) const {
    return of_scalar(f_.poly_evaluation_point(i));
  }
  Elt newton_denominator(size_t k, size_t i) const {
    return of_scalar(f_.newton_denominator(k, i));
  }

  // Optimized implementation of from_montgomery_reference(), exploiting
  // the fact that the multiplicand is Elt{N(1)}.
  BaseField::N from_montgomery(const Elt& x) const {
    for (size_t i = 1; i < 6; ++i) {
      check(x.e[i] == f_.zero(), "x not in subfield");
    }
    return f_.from_montgomery(x.e[0]);
  }

 private:
#if defined(__AVX512F__) && defined(__AVX512IFMA__)
  // The product in 64-bit lanes, one lane per coefficient: lane k of the
  // sum over i of x_i times y rotated up by i lanes, the lanes that wrap
  // past x^6 taken from beta y (y_j beta < 2^26 stays a 32-bit
  // multiplicand), is the folded coefficient k, at most 6 beta (m - 1)^2 <
  // 2^52; reduce_lanes then reduces every lane mod m. The same products and
  // fold as convolve and fold, so the same result; the trip counts and
  // permutations are fixed.
  //
  // The loads and stores keep store-to-load forwarding: Y is read as a
  // 16-byte and an 8-byte load (the halves a copy of an Elt is stored as),
  // each x_i as a 4-byte broadcast, and the result is written as a 16-byte
  // and an 8-byte store. A 24-byte masked load of a fresh copy of an Elt
  // spans two stores, cannot forward, and stalls.
  //
  // Rotation i takes lane k from lane k - i mod 6 of Y (index below 8) or,
  // for k < i, of beta Y (index 8 and up).
  static constexpr std::array<std::array<uint64_t, 8>, 6> lane_rotations() {
    std::array<std::array<uint64_t, 8>, 6> r{};
    for (size_t i = 0; i < 6; ++i) {
      for (size_t k = 0; k < 6; ++k) {
        r[i][k] = (k + 6 - i) % 6 + (k < i ? 8 : 0);
      }
    }
    return r;
  }
  static_assert(uint64_t{6} * beta_ * (uint64_t{BaseField::m_} - 1) *
                        (uint64_t{BaseField::m_} - 1) <
                    (uint64_t{1} << 52),
                "a folded lane fits the 52-bit multiplier of reduce_lanes");
  void mul_lanes(Elt& a, const Elt& y) const {
    static constexpr std::array<std::array<uint64_t, 8>, 6> kRot =
        lane_rotations();
    const __m128i lo = _mm_loadu_si128(
        reinterpret_cast<const __m128i*>(y.e.data()));
    const __m128i hi = _mm_loadl_epi64(
        reinterpret_cast<const __m128i*>(y.e.data() + 4));
    const __m512i yv = _mm512_cvtepu32_epi64(
        _mm256_inserti128_si256(_mm256_castsi128_si256(lo), hi, 1));
    const __m512i yb = _mm512_mul_epu32(yv, _mm512_set1_epi64(beta_));
    __m512i acc = _mm512_setzero_si512();
    for (size_t i = 0; i < 6; ++i) {
      const __m512i yr = _mm512_permutex2var_epi64(
          yv, _mm512_loadu_si512(kRot[i].data()), yb);
      const __m512i ai = _mm512_set1_epi32(static_cast<int32_t>(a.e[i].n));
      acc = _mm512_add_epi64(acc, _mm512_mul_epu32(ai, yr));
    }
    const __m256i r = _mm512_cvtepi64_epi32(reduce_lanes(acc));
    _mm_storeu_si128(reinterpret_cast<__m128i*>(a.e.data()),
                     _mm256_castsi256_si128(r));
    _mm_storel_epi64(reinterpret_cast<__m128i*>(a.e.data() + 4),
                     _mm256_extracti128_si256(r, 1));
  }

  // A batch of eight elements, coefficient j of element k in lane k of
  // vector j: the 48 coefficients are three 64-byte loads, and the 32-bit
  // lanes 6k + j, k < 8, of a coefficient come from the first two by a
  // two-source permute and, where 6k + j >= 32, from the third by a
  // masked permute (which reads the index mod 16).
  static_assert(sizeof(Elt) == 6 * sizeof(uint32_t),
                "an Elt is six 32-bit coefficients");
  struct BatchIndex {
    uint32_t idx[6][16];
    uint16_t high[6];
  };
  static constexpr BatchIndex load_index() {
    BatchIndex b{};
    for (size_t j = 0; j < 6; ++j) {
      for (size_t k = 0; k < 8; ++k) {
        b.idx[j][k] = uint32_t(6 * k + j);
        if (6 * k + j >= 32) b.high[j] = uint16_t(b.high[j] | (1u << k));
      }
    }
    return b;
  }
  // Store: 32-bit lane 16 o + l of the output is coefficient j = (16 o +
  // l) mod 6 of element k = (16 o + l) / 6; the narrowed coefficients sit
  // in three vectors, coefficients 2s and 2s + 1 in vector s (lanes 0-7
  // and 8-15), so the source lane is 16 (j / 2) + 8 (j mod 2) + k.
  static constexpr BatchIndex store_index() {
    BatchIndex b{};
    for (size_t o = 0; o < 3; ++o) {
      for (size_t l = 0; l < 16; ++l) {
        const size_t w = 16 * o + l, j = w % 6, k = w / 6;
        const size_t src = 16 * (j / 2) + 8 * (j % 2) + k;
        b.idx[o][l] = uint32_t(src);
        if (src >= 32) b.high[o] = uint16_t(b.high[o] | (1u << l));
      }
    }
    return b;
  }
  static void load_batch(__m512i x[6], const Elt* p) {
    static constexpr BatchIndex kIx = load_index();
    const uint32_t* d = &p[0].e[0].n;
    const __m512i v0 = _mm512_loadu_si512(d);
    const __m512i v1 = _mm512_loadu_si512(d + 16);
    const __m512i v2 = _mm512_loadu_si512(d + 32);
    for (size_t j = 0; j < 6; ++j) {
      const __m512i ix = _mm512_loadu_si512(kIx.idx[j]);
      __m512i c = _mm512_permutex2var_epi32(v0, ix, v1);
      c = _mm512_mask_permutexvar_epi32(c, kIx.high[j], ix, v2);
      x[j] = _mm512_cvtepu32_epi64(_mm512_castsi512_si256(c));
    }
  }
  static void store_batch(Elt* p, const __m512i x[6]) {
    static constexpr BatchIndex kIx = store_index();
    __m512i pk[3];
    for (size_t s = 0; s < 3; ++s) {
      pk[s] = _mm512_inserti64x4(
          _mm512_castsi256_si512(_mm512_cvtepi64_epi32(x[2 * s])),
          _mm512_cvtepi64_epi32(x[2 * s + 1]), 1);
    }
    uint32_t* d = &p[0].e[0].n;
    for (size_t o = 0; o < 3; ++o) {
      const __m512i ix = _mm512_loadu_si512(kIx.idx[o]);
      __m512i r = _mm512_permutex2var_epi32(pk[0], ix, pk[1]);
      r = _mm512_mask_permutexvar_epi32(r, kIx.high[o], ix, pk[2]);
      _mm512_storeu_si512(d + 16 * o, r);
    }
  }
  // X <- X Z lane by lane: the convolution's 11 coefficients, the top
  // five folded into the bottom five (beta = 7 as 8 c - c), then
  // reduce_lanes. Coefficient k < 6 sums at most k + 1 products and
  // beta times 5 - k, so it stays below 6 beta (m - 1)^2, the bound
  // reduce_lanes requires.
  static_assert(beta_ == 7, "the fold multiplies by 7 as a shift and a subtraction");
  static void product_batch(__m512i x[6], const __m512i z[6]) {
    __m512i t[11];
    for (size_t k = 0; k < 11; ++k) t[k] = _mm512_setzero_si512();
    for (size_t i = 0; i < 6; ++i) {
      for (size_t j = 0; j < 6; ++j) {
        t[i + j] = _mm512_add_epi64(t[i + j], _mm512_mul_epu32(x[i], z[j]));
      }
    }
    for (size_t k = 0; k < 5; ++k) {
      t[k] = _mm512_add_epi64(
          t[k], _mm512_sub_epi64(_mm512_slli_epi64(t[k + 6], 3), t[k + 6]));
    }
    for (size_t k = 0; k < 6; ++k) x[k] = reduce_lanes(t[k]);
  }

  // Every 64-bit lane x < 2^52 mod m, by Barrett reduction on the 52-bit
  // multiplier: q = floor(x mu / 2^52) with mu = floor(2^52 / m) satisfies
  // x / m - 1 < q <= x / m, so x - q m lies in [0, 2m) and one subtraction
  // of m, kept where it does not wrap (the unsigned minimum), ends in
  // [0, m). The same operations on every lane, whatever its value.
  static constexpr uint64_t kBarrettMu = (uint64_t{1} << 52) / BaseField::m_;
  static_assert(kBarrettMu < (uint64_t{1} << 32),
                "a quotient is a 32-bit multiplicand");
  static __m512i reduce_lanes(__m512i x) {
    const __m512i m = _mm512_set1_epi64(BaseField::m_);
    const __m512i q = _mm512_madd52hi_epu64(
        _mm512_setzero_si512(), x,
        _mm512_set1_epi64(static_cast<int64_t>(kBarrettMu)));
    const __m512i r = _mm512_sub_epi64(x, _mm512_mul_epu32(q, m));
    return _mm512_min_epu64(r, _mm512_sub_epi64(r, m));
  }
#endif

  // M[i + j] += x_i y_j: the convolution of X and Y's coefficients, added
  // (each product below 2^46).
  static void convolve(std::array<uint64_t, 11>& m, const Elt& x,
                       const Elt& y) {
    // break the BaseField abstraction
    for (size_t i = 0; i < 6; ++i) {
      for (size_t j = 0; j < 6; ++j) {
        m[i + j] +=
            static_cast<uint64_t>(x.e[i].n) * static_cast<uint64_t>(y.e[j].n);
      }
    }
  }
  // The element of convolution coefficients M: x^6 = beta folds the top
  // five into the bottom five, then each reduces mod m.
  Elt fold(std::array<uint64_t, 11> m) const {
    for (size_t i = 0; i < 5; ++i) {
      m[i] += m[i + 6] * beta_;
    }
    Elt a;
    for (size_t i = 0; i < 6; ++i) {
      a.e[i] = f_.reduce(m[i]);
    }
    return a;
  }
  const BaseField& f_;
  Elt k_[3];  // small constants
  Elt khalf_;
  Elt kmone_;

  // Invert via gaussian elimination with partial pivoting
  //
  // Viewing the element X to be inverted as a polynomial
  // A(x), we want to find B(x) such that A(x) * B(x) = 1
  // mod (x^6 - beta).  View this as a system of linear
  // equations in the coefficients of B.
  void gaussian_elimination_invert(Elt& x) const {
    constexpr size_t n = 6;
    std::array<std::array<Scalar, n>, n> A;

    // Set up the beta-circulant matrix representing the Elt
    // to be inverted
    for (size_t i = 0; i < n; ++i) {
      for (size_t j = 0; j < n; ++j) {
        A[i][j] = (i >= j) ? x.e[i - j] : f_.mulf(x.e[i - j + n], beta_);
      }
    }

    // initialize the right-hand side B, stored in-place as X
    x = one();

    // gaussian elimination
    for (size_t i = 0; i < n; ++i) {
      for (size_t r = i; r < n; ++r) {
        if (A[r][i] != f_.zero()) {
          if (i != r) {
            std::swap(A[i], A[r]);
            std::swap(x.e[i], x.e[r]);
          }
          goto have_pivot;
        }
      }
      check(false, "element is not invertible");

    have_pivot:
      Scalar scal = f_.invertf(A[i][i]);
      for (size_t j = i; j < n; ++j) {
        f_.mul(A[i][j], scal);
      }
      f_.mul(x.e[i], scal);

      // eliminate all other rows k
      for (size_t k = 0; k < n; ++k) {
        if (k != i) {
          Scalar a = A[k][i];
          for (size_t j = i; j < n; ++j) {
            f_.sub(A[k][j], f_.mulf(a, A[i][j]));
          }
          f_.sub(x.e[k], f_.mulf(a, x.e[i]));
        }
      }
    }
  }
};
}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_ALGEBRA_FP24_6_H_
