// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#include "gordiehowe/bench/hash_comparisons/sha256_block_fold_fixture.h"
#include "gordiehowe/folding/sha256_packed_evaluation.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::folding::sha256_step {
TEST(Sha256PackedFold, CompleteCodedWire) {
  const PackedBlockFold::Field f;
  const PackedBlockFold fold(f);
  auto message = fixture(2);
  auto proof = fold.prove(message.steps, message.bytes, message.digest);
  ASSERT_TRUE(proof);
  ASSERT_TRUE(fold.verify(message.bytes, message.digest, *proof));
  auto wrong = message.digest;
  wrong[1] ^= 1;
  EXPECT_FALSE(fold.verify(message.bytes, wrong, *proof));
  EXPECT_FALSE(fold.verify(message.bytes-1, message.digest, *proof));
  auto forged = *proof;
  for (size_t i : {size_t{0}, size_t{32}, size_t{32+17*96}, size_t{32+18*96},
                   forged.size()/2, forged.size()-1}) {
    forged.at(i) ^= 1;
    EXPECT_FALSE(fold.verify(message.bytes, message.digest, forged)) << i;
    forged[i] ^= 1;
  }
  forged.push_back(0);
  EXPECT_FALSE(fold.verify(message.bytes, message.digest, forged));
  forged.resize(proof->size()-1);
  EXPECT_FALSE(fold.verify(message.bytes, message.digest, forged));
  // This witness retains its correct digest, chaining values and padding.
  // The code commitment and honest sumcheck are regenerated from its bad carry.
  message.steps[1].trace.fam[size_t(sha::Family::kT1p)][7] ^= 4;
  EXPECT_FALSE(fold.prove(message.steps, message.bytes, message.digest));
}

TEST(Sha256PackedFold, AffineBindingAndPaddingBoundaries) {
  const PackedBlockFold::Field f;
  const PackedBlockFold fold(f);
  for (auto length : {0u, 55u, 56u, 63u, 64u}) {
    const auto m = fixture_bytes(length);
    const auto proof = fold.prove(m.steps, length, m.digest);
    ASSERT_TRUE(proof) << length;
    EXPECT_TRUE(fold.verify(length, m.digest, *proof));
  }
  const auto m = fixture_bytes(56);
  for (int change = 0; change < 4; ++change) {
    auto steps = m.steps;
    State h = iv();
    if (change == 0) h[0] ^= 1;
    if (change == 1) steps[0].block[56] ^= 0x80;
    for (size_t i = 0; i < steps.size(); ++i) {
      if (change == 2 && i == 1) h[1] ^= 2;
      auto &step = steps[i];
      step.in = h;
      step.trace = {};
      sha::host_block(h.data(), step.block.data(), step.trace);
    }
    if (change == 3) h[7] ^= 4;
    // Every local compression is valid. Only the public IV, padding,
    // cross-block boundary or final digest equality is false.
    EXPECT_FALSE(fold.prove(steps, m.bytes, h)) << change;
  }
  auto broken = m.steps;
  broken.back().trace.fam[size_t(sha::Family::kH)].clear();
  EXPECT_FALSE(fold.prove(broken, m.bytes, m.digest));
}
TEST(Sha256PackedFold, NativeV2EvaluationOpening) {
  const PackedEvaluation::F f;
  const auto m = fixture_bytes(56);
  const PackedEvaluation fold(f, m.bytes);
  const auto proof = fold.prove(m.steps, m.digest);
  ASSERT_TRUE(proof);
  ASSERT_TRUE(fold.verify(m.digest, *proof));
  auto digest = m.digest;
  digest[0] ^= 1;
  EXPECT_FALSE(fold.verify(digest, *proof));
  EXPECT_FALSE(fold.prove(m.steps, digest));
  auto invalid = m.steps;
  invalid[0].trace.fam[size_t(sha::Family::kT1p)][7] ^= 4;
  EXPECT_FALSE(fold.prove(invalid, m.digest));
  const PackedEvaluation other(f, 57);
  EXPECT_FALSE(other.verify(m.digest, *proof));
  auto wire = *proof;
  for (size_t i : {size_t{0}, size_t{32}, size_t{32+16*48}, size_t{32+17*48},
                   wire.size()/2, wire.size()-1}) {
    wire.at(i) ^= 1;
    EXPECT_FALSE(fold.verify(m.digest, wire)) << i;
    wire[i] ^= 1;
  }
  wire.push_back(0);
  EXPECT_FALSE(fold.verify(m.digest, wire));
  wire.resize(proof->size()-1);
  EXPECT_FALSE(fold.verify(m.digest, wire));
}
}  // namespace proofs::gordiehowe::folding::sha256_step
