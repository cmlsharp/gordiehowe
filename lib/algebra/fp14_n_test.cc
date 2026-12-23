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
// Modified 2026 by Chad Sharp and Paul Grubbs: tests for Fp14_N's multiplications, and products against a schoolbook reference at reduction boundaries

#include "algebra/fp14_n.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <random>

#include "algebra/fp14.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {
constexpr uint32_t kP = 12289;
const Fp14 base(kP);

// mul (the lane product where the degree and beta admit it), the
// Kronecker product and the schoolbook product agree on random elements
// and on the largest coefficients, where the folded sums are largest.
template <class Field>
void expect_products_agree(const Field& f) {
  using Elt = typename Field::Elt;
  std::mt19937 g(7);
  auto random_elt = [&]() {
    Elt x;
    for (auto& c : x.e) c.n = static_cast<uint32_t>(g() % kP);
    return x;
  };
  Elt top;
  for (auto& c : top.e) c.n = kP - 1;
  for (size_t t = 0; t < 4096; ++t) {
    Elt a = t % 4 == 0 ? top : random_elt();
    Elt y = t % 8 == 0 ? top : random_elt();
    Elt kron = a, school = a;
    f.mul_kronecker(kron, y);
    f.mul_schoolbook(school, y);
    ASSERT_EQ(f.mulf(a, y), kron) << t;
    ASSERT_EQ(kron, school) << t;
  }
}

// The schoolbook product of coefficient vectors, folded by x^K = beta and
// reduced mod p, written here as the reference.
template <size_t K>
std::array<uint32_t, K> schoolbook(const std::array<uint32_t, K>& a,
                                   const std::array<uint32_t, K>& b,
                                   uint64_t beta) {
  std::array<uint64_t, K> c{};
  for (size_t i = 0; i < K; ++i)
    for (size_t j = 0; j < K; ++j) {
      const uint64_t z = uint64_t{a[i]} * b[j];
      c[(i + j) % K] += i + j < K ? z : beta * z;
    }
  std::array<uint32_t, K> r;
  for (size_t i = 0; i < K; ++i) r[i] = uint32_t(c[i] % kP);
  return r;
}

// Products whose folded coefficients are large multiples of p, or one off
// them; and products in place (mul(a, a)). Coefficient k of A Y, with A's
// coefficients all a, is a times S_k = sum_{j <= k} y_j +
// beta sum_{j > k} y_j; y_k is set so that S_k = D mod p.
TEST(Fp14N, NonicProductsAtReductionBoundaries) {
  constexpr size_t K = 9;
  constexpr uint64_t kB = 2;
  const Fp14_N<K, kB> f(base, kB);
  using Elt = Fp14_N<K, kB>::Elt;
  auto elt = [](const std::array<uint32_t, K>& c) {
    Elt x;
    for (size_t i = 0; i < K; ++i) x.e[i].n = c[i];
    return x;
  };
  std::mt19937 g(13);
  for (uint32_t a : {kP - 1, kP - 2, kP / 2, 1u, 2u}) {
    for (size_t k = 0; k < K; ++k) {
      for (uint64_t d : {uint64_t{0}, uint64_t{1}, uint64_t{kP - 1}}) {
        for (size_t t = 0; t < 64; ++t) {
          std::array<uint32_t, K> y;
          for (size_t j = 0; j < K; ++j) y[j] = t == 0 ? kP - 1 : g() % kP;
          uint64_t s = 0;
          for (size_t j = 0; j < K; ++j)
            if (j != k) s = (s + (j < k ? 1 : kB) * y[j]) % kP;
          y[k] = uint32_t((d + kP - s) % kP);
          std::array<uint32_t, K> x;
          x.fill(a);
          const Elt got = f.mulf(elt(x), elt(y));
          ASSERT_EQ(elt(schoolbook<K>(x, y, kB)), got)
              << a << " " << k << " " << d << " " << t;
          ASSERT_EQ(got.e[k].n, uint64_t{a} * d % kP)
              << a << " " << k << " " << d << " " << t;
        }
      }
    }
  }
  for (size_t t = 0; t < 1024; ++t) {
    std::array<uint32_t, K> x;
    for (auto& c : x) c = t % 2 == 0 ? kP - 1 - g() % 3 : g() % kP;
    Elt z = elt(x);
    f.mul(z, z);
    ASSERT_EQ(elt(schoolbook<K>(x, x, kB)), z) << t;
  }
}

TEST(Fp14N, NonicProductsAgree) {
  const Fp14_N<9, 2> f(base, 2);
#if defined(__AVX512F__)
  static_assert(Fp14_N<9, 2>::kLaneConv);
#endif
  expect_products_agree(f);
}

TEST(Fp14N, OcticProductsAgree) {
  // 8 * 11 * (m-1)^2 exceeds 32 bits, so mul stays the Kronecker product.
  const Fp14_N<8, 11> f(base, 11);
#if defined(__AVX512F__)
  static_assert(!Fp14_N<8, 11>::kLaneConv);
#endif
  expect_products_agree(f);
}

}  // namespace
}  // namespace proofs
