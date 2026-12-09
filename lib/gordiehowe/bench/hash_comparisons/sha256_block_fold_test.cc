// SPDX-License-Identifier: Apache-2.0
#include "gordiehowe/bench/hash_comparisons/sha256_block_fold_fixture.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::folding::sha256_step {
namespace {
using F = param_sets::ROMParams::HashField;

TEST(Sha256BlockFold, CompleteStepAndCore) {
  auto m = fixture(4);
  F f;
  BlockFold<F, SHA256> fold(f);
  for (const auto &step : m.steps) {
    const auto gates = operands(step);
    ASSERT_EQ(gates.size(), 728u);
    for (const auto &[a, b, c] : gates) ASSERT_EQ(a & b, c);
  }
  auto proof = fold.prove(m.steps, m.bytes, m.digest);
  ASSERT_EQ(proof.size(), 2u);
  ASSERT_TRUE(fold.verify(m.steps, m.bytes, m.digest, proof));
  for (size_t i = 0; i < proof.size(); ++i)
    for (size_t j = 0; j < 3; ++j) {
      auto bad = proof;
      f.add(bad[i][j], f.one());
      EXPECT_FALSE(fold.verify(m.steps, m.bytes, m.digest, bad));
    }
  for (auto family : {sha::Family::kCh, sha::Family::kWp, sha::Family::kA,
                      sha::Family::kT1p}) {
    auto bad = m.steps;
    bad[1].trace.fam[size_t(family)][2] ^= 4;
    auto dishonest = fold.prove(bad, m.bytes, m.digest);
    EXPECT_FALSE(fold.verify(bad, m.bytes, m.digest, dishonest));
  }
  auto bad = m.steps;
  bad[1].in[4] ^= 1;
  EXPECT_FALSE(binding(bad, m.bytes, m.digest));
  bad = m.steps;
  bad.back().block[55] = 0;
  EXPECT_FALSE(binding(bad, m.bytes, m.digest));
  bad = m.steps;
  bad[2].trace.fam[size_t(sha::Family::kT2)].pop_back();
  EXPECT_FALSE(fold.verify(bad, m.bytes, m.digest, proof));
  m.digest[0] ^= 1;
  EXPECT_FALSE(fold.verify(m.steps, m.bytes, m.digest, proof));
}
TEST(Sha256BlockFold, SingleBlock) {
  const auto m = fixture(1);
  F f;
  BlockFold<F, SHA256> fold(f);
  const auto proof = fold.prove(m.steps, m.bytes, m.digest);
  EXPECT_TRUE(proof.empty());
  EXPECT_TRUE(fold.verify(m.steps, m.bytes, m.digest, proof));
}
}  // namespace
}  // namespace proofs::gordiehowe::folding::sha256_step
