// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the pad products of the masked zerocheck's product
// terminal (compiler/field_skip.h's MaskedFieldSkip::products), over random
// relations and over check_r's range relation (16 operands, one monomial
// with all of them). The products are, by their definition, the multisets
// of at least two operands that divide a monomial:
//   - strictly increasing by size, then lexicographically: sorted, and each
//     once;
//   - each divides a monomial;
//   - every choice of at least two of a monomial's factors is one of them;
//   - one monomial's number is the product over its operands of (power + 1),
//     less the empty multiset and the single operands;
// and each product's quadratic constraint multiplies it from the pads of a
// smaller product, or of an operand, and of one more operand.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <random>
#include <utility>
#include <vector>

#include "algebra/fp.h"
#include "gordiehowe/compiler/field_skip.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe {
namespace {

using F = Fp<1>;
using Skip = compiler::MaskedFieldSkip<F>;
using Ops = std::vector<unsigned>;

void expect_products(const F &f, unsigned operands,
                     const std::vector<Ops> &monomials) {
  compiler::FieldRelation<F> rel;
  rel.operands = operands;
  for (const Ops &m : monomials) rel.monomials.push_back({f.one(), m});
  const Skip sk(f, rel, /*instances=*/4, /*width=*/2);
  const std::vector<Ops> &p = sk.products;

  auto key = [](const Ops &m) { return std::make_pair(m.size(), m); };
  for (size_t i = 1; i < p.size(); ++i)
    ASSERT_LT(key(p[i - 1]), key(p[i])) << i;

  std::vector<Ops> sorted = monomials;
  for (Ops &m : sorted) std::sort(m.begin(), m.end());
  for (const Ops &m : p) {
    ASSERT_GE(m.size(), 2u);
    ASSERT_TRUE(std::is_sorted(m.begin(), m.end()));
    ASSERT_TRUE(std::any_of(sorted.begin(), sorted.end(), [&](const Ops &s) {
      return std::includes(s.begin(), s.end(), m.begin(), m.end());
    }));
  }

  for (const Ops &s : sorted)
    for (uint32_t chosen = 0; chosen < (uint32_t(1) << s.size()); ++chosen) {
      Ops m;
      for (size_t t = 0; t < s.size(); ++t)
        if ((chosen >> t) & 1) m.push_back(s[t]);
      if (m.size() < 2) continue;
      ASSERT_TRUE(std::binary_search(
          p.begin(), p.end(), m,
          [&](const Ops &a, const Ops &b) { return key(a) < key(b); }));
    }

  if (sorted.size() == 1) {
    std::map<unsigned, size_t> power;
    for (unsigned j : sorted[0]) ++power[j];
    size_t divisors = 1;
    for (const auto &[j, e] : power) divisors *= e + 1;
    EXPECT_EQ(p.size(), divisors - 1 - power.size());
  }

  EXPECT_EQ(sk.layout.count, sk.layout.product + p.size());
  ASSERT_EQ(sk.pad_quadratic.size(), p.size());
  for (size_t i = 0; i < p.size(); ++i) {
    const auto &q = sk.pad_quadratic[i];
    ASSERT_EQ(q.z, sk.layout.product + i);
    ASSERT_GE(q.x, sk.layout.terminal);
    ASSERT_LT(q.x, q.z);
    ASSERT_GE(q.y, sk.layout.terminal);
    ASSERT_LT(q.y, sk.layout.product);
    Ops m = q.x < sk.layout.product ? Ops{unsigned(q.x - sk.layout.terminal)}
                                    : p[q.x - sk.layout.product];
    m.push_back(unsigned(q.y - sk.layout.terminal));
    std::sort(m.begin(), m.end());
    ASSERT_EQ(m, p[i]);
  }
}

TEST(SkipProducts, RandomRelations) {
  const F f("12289");
  std::mt19937_64 g(5);
  for (int trial = 0; trial < 200; ++trial) {
    const unsigned operands = 1 + g() % 8;
    std::vector<Ops> monomials(1 + g() % 5);
    for (Ops &m : monomials) {
      m.resize(1 + g() % 9);
      for (unsigned &j : m) j = g() % operands;
      std::sort(m.begin(), m.end());
    }
    expect_products(f, operands, monomials);
    if (::testing::Test::HasFatalFailure()) FAIL() << "trial " << trial;
  }
}

TEST(SkipProducts, SixteenOperands) {
  const F f("12289");
  Ops all(16);
  for (unsigned j = 0; j < 16; ++j) all[j] = j;
  expect_products(f, 16, {all});
}

}  // namespace
}  // namespace proofs::gordiehowe
