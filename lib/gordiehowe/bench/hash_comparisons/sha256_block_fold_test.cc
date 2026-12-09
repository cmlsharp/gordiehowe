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
  ASSERT_TRUE(fold.verify_streaming(m.steps, m.bytes, m.digest, proof));
  const auto joint = fold.prove_joint(m.steps, m.bytes, m.digest);
  ASSERT_EQ(joint.block.size(), 2u);
  ASSERT_EQ(joint.gate.size(), 15u);
  ASSERT_EQ(disclose_steps(m.steps).size(), 4u * 3008u);
  ASSERT_EQ(joint.bytes(f).size(), (2u + 15u + 1u) * 3u * F::kBytes);
  ASSERT_TRUE(fold.verify_joint_dense(m.steps, m.bytes, m.digest, joint));
  {
    auto bad = joint;
    f.add(bad.block[0][0], f.one());
    EXPECT_FALSE(fold.verify_joint_dense(m.steps, m.bytes, m.digest, bad));
  }
  {
    auto bad = joint;
    f.add(bad.gate[2][1], f.one());
    EXPECT_FALSE(fold.verify_joint_dense(m.steps, m.bytes, m.digest, bad));
  }
  {
    auto bad = joint;
    f.add(bad.opening[0], f.one());
    EXPECT_FALSE(fold.verify_joint_dense(m.steps, m.bytes, m.digest, bad));
  }
  for (size_t i = 0; i < proof.size(); ++i)
    for (size_t j = 0; j < 3; ++j) {
      auto bad = proof;
      f.add(bad[i][j], f.one());
      EXPECT_FALSE(fold.verify(m.steps, m.bytes, m.digest, bad));
      EXPECT_FALSE(fold.verify_streaming(m.steps, m.bytes, m.digest, bad));
    }
  for (auto family : {sha::Family::kCh, sha::Family::kWp, sha::Family::kA,
                      sha::Family::kT1p}) {
    auto bad = m.steps;
    bad[1].trace.fam[size_t(family)][2] ^= 4;
    auto dishonest = fold.prove(bad, m.bytes, m.digest);
    EXPECT_FALSE(fold.verify(bad, m.bytes, m.digest, dishonest));
    EXPECT_FALSE(fold.verify_streaming(bad, m.bytes, m.digest, dishonest));
  }
  auto bad = m.steps;
  bad[1].in[4] ^= 1;
  EXPECT_FALSE(binding(bad, m.bytes, m.digest));
  EXPECT_FALSE(fold.verify_joint_dense(bad, m.bytes, m.digest, joint));
  bad = m.steps;
  bad.back().block[55] = 0;
  EXPECT_FALSE(binding(bad, m.bytes, m.digest));
  EXPECT_FALSE(fold.verify_joint_dense(bad, m.bytes, m.digest, joint));
  bad = m.steps;
  bad[2].trace.fam[size_t(sha::Family::kT2)].pop_back();
  EXPECT_FALSE(fold.verify(bad, m.bytes, m.digest, proof));
  m.digest[0] ^= 1;
  EXPECT_FALSE(fold.verify(m.steps, m.bytes, m.digest, proof));
  EXPECT_FALSE(fold.verify_streaming(m.steps, m.bytes, m.digest, proof));
}
TEST(Sha256BlockFold, SingleBlock) {
  const auto m = fixture(1);
  F f;
  BlockFold<F, SHA256> fold(f);
  const auto proof = fold.prove(m.steps, m.bytes, m.digest);
  EXPECT_TRUE(proof.empty());
  EXPECT_TRUE(fold.verify(m.steps, m.bytes, m.digest, proof));
  EXPECT_TRUE(fold.verify_streaming(m.steps, m.bytes, m.digest, proof));
  const auto joint = fold.prove_joint(m.steps, m.bytes, m.digest);
  EXPECT_TRUE(joint.block.empty());
  EXPECT_EQ(joint.gate.size(), 15u);
  EXPECT_EQ(disclose_steps(m.steps).size(), 3008u);
  EXPECT_EQ(joint.bytes(f).size(), (15u + 1u) * 3u * F::kBytes);
  EXPECT_TRUE(fold.verify_joint_dense(m.steps, m.bytes, m.digest, joint));
}

TEST(Sha256BlockFold, StandaloneJointWire) {
  F f;
  BlockFold<F, SHA256> fold(f);
  for (size_t blocks : {1u, 4u, 32u}) {
    const auto m = fixture(blocks);
    auto wire = disclose_steps(m.steps);
    const auto encoded = fold.prove_joint(m.steps, m.bytes, m.digest).bytes(f);
    wire.insert(wire.end(), encoded.begin(), encoded.end());
    if (blocks == 32) ASSERT_EQ(wire.size(), 97264u);
    ASSERT_TRUE(fold.verify_joint_wire(m.bytes, m.digest, wire));
    EXPECT_FALSE(fold.verify_joint_wire(m.bytes - 1, m.digest, wire));
    wire[64] ^= 1;
    EXPECT_FALSE(fold.verify_joint_wire(m.bytes, m.digest, wire));
    wire[64] ^= 1;
    wire.back() ^= 1;
    EXPECT_FALSE(fold.verify_joint_wire(m.bytes, m.digest, wire));
    wire.back() ^= 1;
    wire.push_back(0);
    EXPECT_FALSE(fold.verify_joint_wire(m.bytes, m.digest, wire));
    wire.resize(wire.size() - 2);
    EXPECT_FALSE(fold.verify_joint_wire(m.bytes, m.digest, wire));
  }
}

TEST(Sha256BlockFold, RequiresCompleteChainingOutput) {
  auto m = fixture(2);
  m.steps.back().trace.fam[size_t(sha::Family::kH)].clear();
  EXPECT_FALSE(binding(m.steps, m.bytes, m.digest));
}
}  // namespace
}  // namespace proofs::gordiehowe::folding::sha256_step
