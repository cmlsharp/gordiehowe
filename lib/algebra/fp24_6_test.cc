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
// Modified 2026 by Chad Sharp and Paul Grubbs: test modulus changed from 16777213 to 8380417, and products against a schoolbook reference at reduction boundaries

#include "algebra/fp24_6.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <random>

#include "algebra/fp24.h"
#include "algebra/nat.h"
#include "benchmark/benchmark.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {
constexpr uint64_t kP = 8380417;
constexpr uint32_t kBeta = 7;
const Fp24 base(kP);
using Field = Fp24_6;
const Field ext(base, kBeta);
using Elt = Field::Elt;
using Scalar = Field::Scalar;

void test_addsub(const std::array<uint64_t, 6>& a,
                 const std::array<uint64_t, 6>& b) {
  std::array<uint64_t, 6> c;
  std::array<uint64_t, 6> d;
  for (size_t i = 0; i < 6; ++i) {
    c[i] = a[i] + b[i];
    d[i] = a[i] >= b[i] ? (a[i] - b[i]) : ((kP + a[i]) - b[i]);
  }
  Elt aa = ext.of_scalar_field(a);
  Elt bb = ext.of_scalar_field(b);
  Elt cc = ext.of_scalar_field(c);
  Elt dd = ext.of_scalar_field(d);
  EXPECT_EQ(cc, ext.addf(aa, bb));
  EXPECT_EQ(dd, ext.subf(aa, bb));
}

void test_mul(const std::array<uint64_t, 6>& a,
              const std::array<uint64_t, 6>& b) {
  std::array<uint64_t, 6> c = {};
  for (size_t i = 0; i < 6; ++i) {
    for (size_t j = 0; j < 6; ++j) {
      uint64_t z = a[i] * b[j];
      if (i + j < 6) {
        c[i + j] += z;
      } else {
        c[i + j - 6] += kBeta * z;
      }
    }
  }
  Elt aa = ext.of_scalar_field(a);
  Elt bb = ext.of_scalar_field(b);
  Elt cc = ext.of_scalar_field(c);
  EXPECT_EQ(cc, ext.mulf(aa, bb));
  EXPECT_EQ(ext.negf(cc), ext.mulf(ext.negf(aa), bb));
  EXPECT_EQ(ext.negf(cc), ext.mulf(ext.negf(bb), aa));
}

void test_invert(const std::array<uint64_t, 6>& a) {
  Elt aa = ext.of_scalar_field(a);
  if (aa != ext.zero()) {
    Elt aa1 = ext.invertf(aa);
    EXPECT_EQ(ext.mulf(aa, aa1), ext.one());
  }
}

TEST(Fp24_6, Mul) {
  // (1+2*x+7*x^2+8*x^3+13*x^4+22*x^5) *
  // (33+3*x+7*x^2+2*x^3+9*x^4+11*x^5) =
  //   864*x^5 + 2209*x^4 + 2688*x^3 + 1987*x^2 + 2372*x + 1839
  //    (mod x^6 - 7)
  const std::array<uint64_t, 6> a = {1, 2, 7, 8, 13, 22};
  const std::array<uint64_t, 6> b = {33, 3, 7, 2, 9, 11};
  const std::array<uint64_t, 6> c = {1839, 2372, 1987, 2688, 2209, 864};
  Elt aa = ext.of_scalar_field(a);
  Elt bb = ext.of_scalar_field(b);
  Elt cc = ext.of_scalar_field(c);
  EXPECT_EQ(cc, ext.mulf(aa, bb));
  EXPECT_EQ(cc, ext.mulf(bb, aa));
}

/*
 In pari/gp:
? p=8380417
? e=Mod(1,p)
? 1/Mod((1+2*x+7*x^2+8*x^3+13*x^4+22*x^5),x^6*e-7*e)

%94 = Mod(Mod(7307072, 8380417)*x^5 + Mod(2339325, 8380417)*x^4 + Mod(7220786,
8380417)*x^3 + Mod(3345369, 8380417)*x^2 + Mod(8279824, 8380417)*x +
Mod(3238248, 8380417), Mod(1, 8380417)*x^6 + Mod(8380410, 8380417))

*/
TEST(Fp24_6, Inverse) {
  const std::array<uint64_t, 6> a = {1, 2, 7, 8, 13, 22};
  const std::array<uint64_t, 6> inva = {3238248, 8279824, 3345369,
                                        7220786, 2339325, 7307072};
  Elt aa = ext.of_scalar_field(a);
  Elt invaa = ext.of_scalar_field(inva);
  EXPECT_EQ(invaa, ext.invertf(aa));
}

TEST(Fp24_6, Exhaustive) {
  std::array<uint64_t, 6> a;
  std::array<uint64_t, 6> b;
  uint64_t ub = 3;
  for (a[0] = 0; a[0] < ub; ++a[0]) {
    for (a[1] = 0; a[1] < ub; ++a[1]) {
      for (a[2] = 0; a[2] < ub; ++a[2]) {
        for (a[3] = 0; a[3] < ub; ++a[3]) {
          for (a[4] = 0; a[4] < ub; ++a[4]) {
            for (a[5] = 0; a[5] < ub; ++a[5]) {
              test_invert(a);
              for (b[0] = 0; b[0] < ub; ++b[0]) {
                for (b[1] = 0; b[1] < ub; ++b[1]) {
                  for (b[2] = 0; b[2] < ub; ++b[2]) {
                    for (b[3] = 0; b[3] < ub; ++b[3]) {
                      for (b[4] = 0; b[4] < ub; ++b[4]) {
                        for (b[5] = 0; b[5] < ub; ++b[5]) {
                          test_addsub(a, b);
                          test_mul(a, b);
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }
}

// The product at large coefficients (random, and m - 1, where every folded
// coefficient is largest) equals the convolution folded and reduced in
// 128-bit arithmetic.
TEST(Fp24_6, MulLargeCoefficients) {
  std::mt19937_64 g(11);
  for (size_t t = 0; t < 4096; ++t) {
    std::array<uint64_t, 6> a, b;
    for (size_t i = 0; i < 6; ++i) {
      a[i] = t % 4 == 0 ? kP - 1 : g() % kP;
      b[i] = t % 8 == 0 ? kP - 1 : g() % kP;
    }
    std::array<unsigned __int128, 6> c{};
    for (size_t i = 0; i < 6; ++i)
      for (size_t j = 0; j < 6; ++j) {
        const unsigned __int128 z = (unsigned __int128)a[i] * b[j];
        if (i + j < 6) {
          c[i + j] += z;
        } else {
          c[i + j - 6] += kBeta * z;
        }
      }
    std::array<uint64_t, 6> r;
    for (size_t i = 0; i < 6; ++i) r[i] = uint64_t(c[i] % kP);
    ASSERT_EQ(ext.of_scalar_field(r),
              ext.mulf(ext.of_scalar_field(a), ext.of_scalar_field(b)))
        << t;
  }
}

// The schoolbook product of coefficient vectors, folded by x^6 = beta and
// reduced in 128-bit arithmetic: the reference for the tests below.
std::array<uint64_t, 6> schoolbook(const std::array<uint64_t, 6>& a,
                                   const std::array<uint64_t, 6>& b) {
  std::array<unsigned __int128, 6> c{};
  for (size_t i = 0; i < 6; ++i)
    for (size_t j = 0; j < 6; ++j) {
      const unsigned __int128 z = (unsigned __int128)a[i] * b[j];
      c[(i + j) % 6] += i + j < 6 ? z : kBeta * z;
    }
  std::array<uint64_t, 6> r;
  for (size_t i = 0; i < 6; ++i) r[i] = uint64_t(c[i] % kP);
  return r;
}

// Products whose folded coefficients are large multiples of m, or one off
// them, where the reduction's quotient estimate is closest to wrong.
// Coefficient k of A Y, with A's coefficients all a, is a times
// S_k = sum_{j <= k} y_j + beta sum_{j > k} y_j; Y's other coefficients are
// m - 1 and y_k is set so that S_k = D mod m.
TEST(Fp24_6, MulAtReductionBoundaries) {
  std::mt19937_64 g(13);
  for (uint64_t a : {kP - 1, kP - 2, kP / 2, uint64_t{1}, uint64_t{2}}) {
    for (size_t k = 0; k < 6; ++k) {
      for (uint64_t d : {uint64_t{0}, uint64_t{1}, kP - 1}) {
        for (size_t t = 0; t < 64; ++t) {
          std::array<uint64_t, 6> y;
          for (size_t j = 0; j < 6; ++j) y[j] = t == 0 ? kP - 1 : g() % kP;
          uint64_t s = 0;
          for (size_t j = 0; j < 6; ++j)
            if (j != k) s = (s + (j < k ? 1 : kBeta) * y[j]) % kP;
          y[k] = (d + kP - s) % kP;
          const std::array<uint64_t, 6> x{a, a, a, a, a, a};
          const Elt got =
              ext.mulf(ext.of_scalar_field(x), ext.of_scalar_field(y));
          ASSERT_EQ(ext.of_scalar_field(schoolbook(x, y)), got)
              << a << " " << k << " " << d << " " << t;
          ASSERT_EQ(got.e[k], base.of_scalar((a % kP) * d % kP))
              << a << " " << k << " " << d << " " << t;
        }
      }
    }
  }
}

// x^i x^j is x^(i + j), times beta past x^5; a product in place of either
// factor (mul(a, a) included) equals the schoolbook product.
TEST(Fp24_6, MulMonomialsAndInPlace) {
  for (size_t i = 0; i < 6; ++i)
    for (size_t j = 0; j < 6; ++j) {
      std::array<uint64_t, 6> xi{}, xj{}, want{};
      xi[i] = 1;
      xj[j] = 1;
      want[(i + j) % 6] = i + j < 6 ? 1 : kBeta;
      EXPECT_EQ(ext.of_scalar_field(want),
                ext.mulf(ext.of_scalar_field(xi), ext.of_scalar_field(xj)))
          << i << " " << j;
    }
  std::mt19937_64 g(17);
  for (size_t t = 0; t < 1024; ++t) {
    std::array<uint64_t, 6> a, b;
    for (size_t i = 0; i < 6; ++i) {
      a[i] = t % 2 == 0 ? kP - 1 - (g() % 3) : g() % kP;
      b[i] = g() % kP;
    }
    Elt x = ext.of_scalar_field(a);
    ext.mul(x, x);
    ASSERT_EQ(ext.of_scalar_field(schoolbook(a, a)), x) << t;
    Elt y = ext.of_scalar_field(b);
    Elt z = ext.of_scalar_field(a);
    ext.mul(y, z);
    ASSERT_EQ(ext.of_scalar_field(schoolbook(b, a)), y) << t;
    ext.mul(z, ext.of_scalar_field(b));
    ASSERT_EQ(y, z) << t;
  }
}

// A lazy sum of products (Accum) equals the sum of the reduced products,
// at the largest coefficients (m - 1, which make every convolution
// coefficient largest) and past several of its reductions.
TEST(Fp24_6, MacMatchesMulAdd) {
  const uint64_t top = kP - 1;
  const Elt big = ext.of_scalar_field(
      std::array<uint64_t, 6>{top, top, top, top, top, top});
  const Elt small = ext.of_scalar_field(
      std::array<uint64_t, 6>{3, top, 5, 0, top - 7, 11});
  for (size_t n : {size_t(1), size_t(Fp24_6::kLazy),
                   size_t(Fp24_6::kLazy) + 1, 3 * size_t(Fp24_6::kLazy) + 5}) {
    Fp24_6::Accum acc{};
    Elt want = ext.zero();
    Elt x = big;
    for (size_t i = 0; i < n; ++i) {
      const Elt &y = i % 3 == 2 ? small : big;
      ext.mac(acc, x, y);
      ext.add(want, ext.mulf(x, y));
      if (i % 5 == 4) x = ext.addf(x, small);
    }
    EXPECT_EQ(ext.reduce(acc), want) << n;
  }
}

TEST(Fp24_6, OfScalar) {
  // check the identity
  //   of_scalar(sum_i b[i] 2^i) = sum_i b[i] beta(i)

  // small integers k = sum_i b[i] 2^i
  for (uint64_t k = 0; k < 1000; ++k) {
    auto sum = ext.zero();
    for (size_t i = 0; i < 64; ++i) {
      uint64_t bit = (k >> i) & 1;
      if (bit) {
        ext.add(sum, ext.beta(i));
      }
    }
    EXPECT_EQ(ext.of_scalar(k), sum);
  }

  // powers of two
  for (size_t i = 0; i < 64; ++i) {
    uint64_t k = static_cast<uint64_t>(1) << i;
    if (ext.fits(k)) {
      EXPECT_EQ(ext.of_scalar(k), ext.beta(i));
    }
  }
}

TEST(Fp24, OfStringHex) {
  Fp24 F(8380417);
  EXPECT_EQ(F.of_string("0X123"), F.of_scalar(0x123));
}

TEST(Fp24, Unimplemented) {
#if GTEST_HAS_DEATH_TEST
  Fp24 F(8380417);
  EXPECT_DEATH(F.prescale_for_dot(F.one()), "prescale_for_dot\\(\\)");
  EXPECT_DEATH(F.dot(0, nullptr, nullptr), "dot\\(\\)");
  Nat<2> n2(1);
  EXPECT_DEATH(F.reduce(n2), "reduce\\(\\)");
#endif
}

void BM_Fp24_6_add(benchmark::State& state) {
  const std::array<uint64_t, 6> a = {1, 2, 7, 8, 13, 22};
  const std::array<uint64_t, 6> b = {99, 98, 88, 86, 12, 17};
  Elt aa = ext.of_scalar_field(a);
  Elt bb = ext.of_scalar_field(b);
  for (auto _ : state) {
    ext.add(aa, bb);
    benchmark::DoNotOptimize(aa);
  }
}
BENCHMARK(BM_Fp24_6_add);

void BM_Fp24_6_mul(benchmark::State& state) {
  const std::array<uint64_t, 6> a = {1, 2, 7, 8, 13, 22};
  const std::array<uint64_t, 6> b = {99, 98, 88, 86, 12, 17};
  Elt aa = ext.of_scalar_field(a);
  Elt bb = ext.of_scalar_field(b);
  for (auto _ : state) {
    ext.mul(aa, bb);
    benchmark::DoNotOptimize(aa);
  }
}
BENCHMARK(BM_Fp24_6_mul);
}  // namespace
}  // namespace proofs
