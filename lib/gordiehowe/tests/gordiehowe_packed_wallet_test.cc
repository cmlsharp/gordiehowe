// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include <random>

#include "gordiehowe/folding/packed_wallet_block.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::folding {
namespace {

TEST(PackedWallet, ResponseTranscriptBoundaries) {
  std::mt19937 rng(123);
  std::array<uint8_t, 257> message, zeros{};
  for (auto& byte : message) byte = rng();
  for (size_t before = 0; before < 64; ++before) {
    for (size_t size = 64; size < 128; ++size) {
      SHA256_CTX native;
      SHA256_Init(&native);
      SHA256_Update(&native, message.data(), before);
      auto captured = native, replayed = native, malformed = native;
      SHA256_Update(&native, message.data(), size);
      SHA256Segment seg;
      ASSERT_TRUE(seg.absorb(captured, std::span(message).first(size)));
      EXPECT_EQ(seg.lead, before);
      EXPECT_EQ(seg.tail, (before + size) % 64);
      EXPECT_TRUE(std::equal(seg.prefix.begin(), seg.prefix.begin() + before, message.begin()));
      SHA256Segment copy;
      copy.replay = true;
      copy.end = seg.end;
      copy.suffix = seg.suffix;
      auto bad = copy;
      bad.suffix[seg.tail] = 1;
      ASSERT_FALSE(bad.absorb(malformed, std::span(zeros).first(size)));
      ASSERT_TRUE(copy.absorb(replayed, std::span(zeros).first(size)));
      EXPECT_EQ(copy.start, seg.start);
      EXPECT_EQ(copy.prefix, seg.prefix);
      auto finish = [&](SHA256_CTX ctx) {
        SHA256_Update(&ctx, message.data(), message.size());
        SHA256Segment::State digest;
        SHA256_Final(digest.data(), &ctx);
        return digest;
      };
      EXPECT_EQ(finish(native), finish(captured));
      EXPECT_EQ(finish(native), finish(replayed));
    }
  }
}

TEST(PackedWallet, GoldLinearOpening) {
  using Gold = PackedGoldOpening;
  Gold::F f;
  std::mt19937_64 rng(42);
  for (size_t n : {512, 65536}) {
    std::vector<Gold::B> words(n);
    SwitchClaim<Gold::F> claim{Gold::Vec(n), f.zero()};
    for (size_t i = 0; i < n; ++i) {
      words[i] = f.base_field().of_scalar(rng());
      for (auto& e : claim.weights[i].e) e = f.base_field().of_scalar(rng());
      f.add(claim.target, f.mulf(claim.weights[i], words[i]));
    }
    Gold tree(words);
    auto root = tree.root();
    ByteVector wire;
    auto run = [&](bool prove) {
      AggregateTranscript tr(root.data, 65536);
      auto io = prove ? AggregateIO(wire, tr, TerminalEncoding::kOmitCoordinate)
                      : AggregateIO(std::span<const uint8_t>(wire), tr,
                                    TerminalEncoding::kOmitCoordinate);
      return Gold::run(io, root, prove ? std::span(words) : std::span<Gold::B>(),
                       prove ? &tree : nullptr, claim) &&
             io.finished();
    };
    ASSERT_TRUE(run(true));
    EXPECT_TRUE(run(false));
    // Two Frobenius measurements, five rounds and a child root.
    constexpr size_t first_column = (2 + 5 * 2 + 1) * 32;
    for (size_t i : {size_t{0}, size_t{32}, size_t{64}, first_column, wire.size() - 1}) {
      wire[i] ^= 1;
      EXPECT_FALSE(run(false));
      wire[i] ^= 1;
    }
    const auto good = wire;
    std::fill_n(wire.data() + first_column, 8, 0xff);
    EXPECT_FALSE(run(false));
    wire = good;
    root.data[0] ^= 1;
    EXPECT_FALSE(run(false));
    root = tree.root();
    f.add(claim.target, f.one());
    EXPECT_FALSE(run(false));
  }
}

TEST(PackedWallet, FoldedCompressionConnections) {
  using Sha = PackedShaRows;
  const GF2_256<> f;
  std::vector<Sha::Block> blocks(5);
  for (size_t i = 0; i < blocks.size(); ++i) {
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    auto start = SHA256Segment::state(ctx);
    auto& b = blocks[i];
    std::copy(start.begin(), start.end(), b.begin());
    b[32] = i;
    SHA256_Transform(&ctx, b.data() + 32);
    auto end = SHA256Segment::state(ctx);
    std::copy(end.begin(), end.end(), b.begin() + 96);
  }
  const auto tape = Sha::encode(blocks);
  const auto root = StreamedWordCommitment::scan(tape).root;
  ByteVector wire;
  auto target = f.one();
  auto run = [&](bool prove) {
    AggregateTranscript tr(root.data, 65536);
    auto io =
        prove ? AggregateIO(wire, tr, TerminalEncoding::kOmitCoordinate)
              : AggregateIO(std::span<const uint8_t>(wire), tr, TerminalEncoding::kOmitCoordinate);
    auto linear = [&](Sha::Linear& out) {
      out.add(f, Sha::kPorts + 256, f.one());
      out.target = target;
      return true;
    };
    return Sha().run(io, root, prove ? std::span(tape) : std::span<const uint32_t>(), blocks.size(),
                     linear) &&
           io.finished();
  };
  ASSERT_TRUE(run(true));
  ASSERT_TRUE(run(false));
  target = f.zero();
  EXPECT_FALSE(run(false));
  target = f.one();
  wire.back() ^= 1;
  EXPECT_FALSE(run(false));
  // A dishonest SHA result fails the terminal wire reduction, even
  // when the public form checks only an unaffected message bit.
  blocks[2][96] ^= 1;
  auto bad = Sha::encode(blocks);
  auto altered = StreamedWordCommitment::scan(bad).root;
  ByteVector fake;
  AggregateTranscript tr(altered.data, 65536);
  AggregateIO io(fake, tr, TerminalEncoding::kOmitCoordinate);
  EXPECT_FALSE(Sha().run(io, altered, bad, blocks.size(), [&](Sha::Linear& out) {
    out.add(f, Sha::kPorts + 256, f.one());
    out.target = f.one();
    return true;
  }));
}

TEST(PackedWallet, XofChallengeAndWriteBack) {
  using Rows = PackedTranscriptRows;
  const GF2_256<> f;
  std::array<Rows::Block, 7> sha{};
  std::array<Rows::Xof, 3> xofs{};
  std::mt19937 rng(83);
  for (auto& b : sha) {
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    const auto start = SHA256Segment::state(ctx);
    std::copy(start.begin(), start.end(), b.begin());
    for (size_t i = 32; i < 96; ++i) b[i] = rng();
    SHA256_Transform(&ctx, b.data() + 32);
    auto end = SHA256Segment::state(ctx);
    std::copy(end.begin(), end.end(), b.begin() + 96);
  }
  for (auto& x : xofs) {
    for (size_t j = 0; j < 64; ++j) x[j] = rng();
    FSXOF stream(x.data(), 32, x.data() + 32, 32, 32);
    stream.bytes(x.data() + 64, 32);
  }
  // Include a public linear equation across both port layouts.
  const auto bit = (sha[3][0] ^ xofs[2][65]) & 1;
  auto test = [&](bool valid) {
    const auto tape = Rows::encode(sha, xofs);
    const auto root = StreamedWordCommitment::scan(tape).root;
    ByteVector wire;
    auto run = [&](bool prove) {
      AggregateTranscript tr(root.data, 65536);
      auto io = prove ? AggregateIO(wire, tr, TerminalEncoding::kOmitCoordinate)
                      : AggregateIO(std::span<const uint8_t>(wire), tr,
                                    TerminalEncoding::kOmitCoordinate);
      auto generate = [&](Rows::Linear& out) {
        out.add(f, 3 * 1024, f.one());
        out.add(f, 8 * (Rows::kXofBase + 2 * 96 + 65), f.one());
        out.target = bit ? f.one() : f.zero();
        return true;
      };
      return Rows().run(io, root, prove ? std::span(tape) : std::span<const uint32_t>(),
                        Rows::count(sha.size()), generate) &&
             io.finished();
    };
    ASSERT_EQ(run(true), valid);
    if (valid) EXPECT_TRUE(run(false));
  };
  test(true);
  // The second half of the first output block is part of the SHA
  // write-back even though the challenge itself uses only 16 bytes.
  xofs[1][95] ^= 0x80;
  test(false);
}

TEST(PackedWallet, AdmissionBeforeAllocation) {
  EXPECT_EQ(PackedWalletPlan::kLaneBytes, 15696u);
  EXPECT_EQ(PackedWalletEquations::words(256), size_t{1} << 27);
  EXPECT_EQ(PackedRoundBlock::kRetained, 11984u);
  EXPECT_EQ(PackedWalletBlock::projected_bytes(256), 67'902'863'360ull);
  EXPECT_EQ(PackedRoundBlock::projected_bytes(256), 118'185'359'360ull);
  EXPECT_TRUE(PackedWalletBlock::fits(256));
  EXPECT_TRUE(PackedRoundBlock::fits(256));
  EXPECT_FALSE(PackedRoundBlock::fits(600));
  EXPECT_FALSE(PackedRoundBlock::fits(SIZE_MAX));
  EXPECT_FALSE(PackedWalletBlock::fits(0));
  EXPECT_FALSE(PackedWalletBlock::fits(1024));
  EXPECT_FALSE(PackedWalletBlock::fits(SIZE_MAX));
}

}  // namespace
}  // namespace proofs::gordiehowe::folding
