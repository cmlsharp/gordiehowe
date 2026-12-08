// SPDX-License-Identifier: Apache-2.0
// Check the study's batched interpolation identity using the actual GH encoder.

#include <vector>

#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"
#include "gf2k/lch14_reed_solomon.h"
#include "gordiehowe/folding/public_interpolation.h"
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

template <class F, class Hash>
void check_public_site() {
  using Elt = typename F::Elt;
  using Lane = gordiehowe::folding::InterpolationEndpoints<F>;
  constexpr size_t k = 7, n = 23;
  F field;
  BasicDigest<Hash> block{};
  LCH14ReedSolomon<F> rs(k, n, field);
  std::vector<std::vector<Elt>> inputs(3, std::vector<Elt>(k));
  std::vector<std::vector<Elt>> outputs(3, std::vector<Elt>(n));
  std::vector<Lane> lanes;
  for (size_t i = 0; i < inputs.size(); ++i) {
    for (size_t j = 0; j < k; ++j)
      outputs[i][j] = inputs[i][j] = field.of_scalar(1 + 17 * i + 3 * j);
    rs.interpolate(outputs[i].data());
    lanes.push_back({inputs[i], outputs[i]});
  }
  auto verify = [&](std::span<const Lane> batch) {
    return gordiehowe::folding::verify_public_interpolation(field, block, 12, k, n, batch);
  };
  EXPECT_TRUE(verify(lanes));
  EXPECT_TRUE(verify(std::span(lanes).first(1)));
  EXPECT_FALSE(verify({}));
  field.add(outputs[0][n-1], field.one());
  field.add(outputs[1][n-1], field.one());  // A plain sum would cancel these.
  EXPECT_FALSE(verify(lanes));
  EXPECT_FALSE(verify(std::span(lanes).first(1)));
  field.add(outputs[0][n-1], field.one());
  field.add(outputs[1][n-1], field.one());
  std::swap(lanes[0].output, lanes[2].output);
  EXPECT_FALSE(verify(lanes));
  lanes[0].input = std::span(inputs[0]).first(k-1);
  EXPECT_FALSE(verify(lanes));
}

TEST(AggregationProjection, PublicSHA256) { check_public_site<GF2_128<>, SHA256>(); }
TEST(AggregationProjection, PublicSHA384) { check_public_site<GF2_256<>, SHA384>(); }

}  // namespace
}  // namespace proofs
