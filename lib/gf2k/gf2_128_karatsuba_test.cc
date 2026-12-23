// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GF2_128's products and sums of products (gf2_128.h: by Karatsuba on x86)
// against the schoolbook kernels of gf2k/sysdep.h, element for element and
// part for part of the unreduced sums.

#include <array>
#include <cstdint>
#include <random>
#include <vector>

#include "gf2k/gf2_128.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {

using F = GF2_128<>;
using Elt = F::Elt;

// Random elements, then the edge values: zero, one, all ones, and one bit
// in each half.
std::vector<Elt> samples(const F &f) {
  std::mt19937_64 rng(7);
  std::vector<Elt> out;
  for (size_t i = 0; i < 300; ++i)
    out.push_back(f.of_scalar_field(std::array<uint64_t, 2>{rng(), rng()}));
  for (const std::array<uint64_t, 2> &v :
       {std::array<uint64_t, 2>{0, 0}, std::array<uint64_t, 2>{1, 0},
        std::array<uint64_t, 2>{~uint64_t{0}, ~uint64_t{0}},
        std::array<uint64_t, 2>{uint64_t{1} << 63, 0},
        std::array<uint64_t, 2>{0, uint64_t{1} << 63}})
    out.push_back(f.of_scalar_field(v));
  return out;
}

TEST(GF2_128Karatsuba, ProductsMatchSchoolbook) {
  const F f;
  const std::vector<Elt> xs = samples(f);
  for (const Elt &x : xs)
    for (size_t j = 0; j < xs.size(); j += 7) {
      const Elt &y = xs[j];
      EXPECT_EQ(f.mulf(x, y), Elt(gf2_128_mul(x.n, y.n)));
    }
}

TEST(GF2_128Karatsuba, SumsOfProductsMatchSchoolbook) {
  const F f;
  const std::vector<Elt> xs = samples(f);
  F::Accum acc{};
  gf2_128_accum_t ref{};
  for (size_t i = 0; i < xs.size(); ++i) {
    const Elt &x = xs[i], &y = xs[(5 * i + 3) % xs.size()];
    f.mac(acc, x, y);
    gf2_128_mac(ref, x.n, y.n);
    for (size_t k = 0; k < ref.size(); ++k) {
      const auto a = uint64x2_of_gf2_128(acc.acc[k]);
      const auto b = uint64x2_of_gf2_128(ref[k]);
      EXPECT_EQ(a, b) << "part " << k << " after " << i;
    }
  }
  EXPECT_EQ(f.reduce(acc), Elt(gf2_128_accum_reduce(ref)));
}

}  // namespace
}  // namespace proofs
