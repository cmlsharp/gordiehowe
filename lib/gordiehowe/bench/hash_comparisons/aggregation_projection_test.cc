// SPDX-License-Identifier: Apache-2.0
// Check the study's batched interpolation identity using the actual GH encoder.

#include <vector>

#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"
#include "gf2k/lch14_reed_solomon.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {

template <class Field>
void check_projection() {
  using Elt = typename Field::Elt;
  Field f;
  // Partial final coset, as in the selected payment tableaux.
  constexpr size_t k = 13, n = 71;
  LCH14ReedSolomon<Field> rs(k, n, f);
  std::vector<Elt> x(n), y(n);
  for (size_t j = 0; j < k; ++j) {
    x[j] = f.of_scalar(11 * j + 3);
    y[j] = f.of_scalar(7 * j + 1);
  }
  // A non-Boolean evaluation of the multilinear lane selector.
  const auto rho = f.of_scalar(5);
  auto project = [&](const Elt &a, const Elt &b) {
    return f.addf(a, f.mulf(rho, f.addf(a, b)));
  };
  std::vector<Elt> combined(n);
  for (size_t j = 0; j < k; ++j) combined[j] = project(x[j], y[j]);
  rs.interpolate(combined.data());
  rs.interpolate(x.data());
  rs.interpolate(y.data());
  for (size_t j = 0; j < n; ++j) EXPECT_EQ(project(x[j], y[j]), combined[j]);

  // Equal errors in both lanes cancel under a plain sum in characteristic two.
  const size_t opened = n - 1;
  const auto before = f.addf(x[opened], y[opened]);
  x[opened] = f.addf(x[opened], f.one());
  y[opened] = f.addf(y[opened], f.one());
  EXPECT_EQ(f.addf(x[opened], y[opened]), before);
  EXPECT_NE(project(x[opened], y[opened]), combined[opened]);
}

TEST(AggregationProjection, Binary128) { check_projection<GF2_128<>>(); }
TEST(AggregationProjection, Binary256) { check_projection<GF2_256<>>(); }

}  // namespace
}  // namespace proofs
