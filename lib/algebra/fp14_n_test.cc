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
// Modified 2026 by Chad Sharp and Paul Grubbs: tests for Fp14_N's multiplications

#include "algebra/fp14_n.h"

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
