// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#include <fstream>
#include <iterator>

#include "gordiehowe/folding/signed_wallet_controls.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::folding {
namespace {

ByteVector fixture() {
  std::ifstream input(GH_SIGNED_V2_FIXTURE, std::ios::binary);
  return {std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
}

bool binary_equations_hold(const SignedWalletControlBlock& block, const AggregateAssignment& witness) {
  const GF2_256<> h;
  std::vector<GF2_256<>::Elt> sums(block.program.binary.equations, h.zero());
  auto value = [&](size_t slot) { return slot ? witness.binary[slot-1] : h.one(); };
  for (const auto& c : block.program.binary.corners)
    h.add(sums[c.equation], h.mulf(c.coefficient, h.mulf(value(c.left), value(c.right))));
  return std::all_of(sums.begin(), sums.end(), [&](auto x) { return x == h.zero(); });
}

TEST(SignedWalletLayout, NativeControlOffsetsAndBounds) {
  auto packet = fixture();
  ASSERT_EQ(packet.size(), 126828);
  const auto layout = SignedWalletLayout::from_packet(packet);
  ASSERT_TRUE(layout);
  const std::vector<SignedWalletLayout::Control> controls{
    {27936, 49}, {28724, 49}, {29120, 1372}, {51076, 251},
    {89784, 34}, {90332, 34}, {90404, 1768}, {118696, 253}};
  EXPECT_EQ(layout->controls(), controls);
  EXPECT_EQ(layout->sections()[0], (SignedWalletLayout::Section{1328,59112}));
  EXPECT_EQ(layout->sections()[1], (SignedWalletLayout::Section{59112,126796}));
  EXPECT_EQ(layout->sibling_offset(0, 0), 51080);
  EXPECT_EQ(layout->sibling_offset(1, 252), 126764);
  EXPECT_FALSE(layout->sibling_offset(1, 253));
  EXPECT_FALSE(layout->sibling_offset(2, 0));
  auto header = layout->header();
  ASSERT_EQ(header.size(), 32);
  const auto decoded = SignedWalletLayout::from_header(header, packet.size());
  ASSERT_TRUE(decoded);
  EXPECT_TRUE(decoded->matches_controls(packet));
  for (const auto& c : controls) {
    packet[c.offset] ^= 1;
    EXPECT_FALSE(decoded->matches_controls(packet));
    packet[c.offset] ^= 1;
  }
  EXPECT_FALSE(SignedWalletLayout::from_header(header, packet.size()-1));
  EXPECT_FALSE(SignedWalletLayout::from_header(std::span(header).first(25), packet.size()));
  header.push_back(0);
  EXPECT_FALSE(SignedWalletLayout::from_header(header, packet.size()));
  header.pop_back();
  u32_to_le(header.data()+4, 0);  // Only the first run may be empty at this profile.
  EXPECT_FALSE(SignedWalletLayout::from_header(header, packet.size()));
  header = layout->header();
  u32_to_le(header.data()+12, 48);
  EXPECT_FALSE(SignedWalletLayout::from_header(header, packet.size()));
  u32_to_le(packet.data()+controls.front().offset, UINT32_MAX);
  EXPECT_FALSE(SignedWalletLayout::from_packet(packet));
}

TEST(SignedWalletLayout, PutsLengthsAndControlsOnTheFramedTape) {
  const auto packet = fixture();
  auto layout = SignedWalletLayout::from_packet(packet);
  ASSERT_TRUE(layout);
  std::vector<ByteVector> statements(1, ByteVector(1344, 0x61));
  std::vector<ByteVector> headers{layout->header()}, packets{packet};
  std::vector<uint64_t> lengths{packet.size()};
  auto part = SignedWalletControlBlock::make({}, statements, headers, lengths, 4096);
  ASSERT_TRUE(part);
  ASSERT_EQ(part->block.capacity, 126848);
  EXPECT_EQ(part->program.binary.equations, 64 + 256 + 12*8);
  auto witness = part->assignment(packets);
  ASSERT_TRUE(witness);
  const GF2_256<> h;
  EXPECT_TRUE(binary_equations_hold(*part, *witness));
  for (const auto bit : {size_t{0}, 8*(8 + layout->controls().front().offset), size_t{126848*8-1}}) {
    h.add(witness->binary[bit], h.one());
    EXPECT_FALSE(binary_equations_hold(*part, *witness));
    h.add(witness->binary[bit], h.one());
  }
  packets[0][layout->controls().back().offset] ^= 1;
  EXPECT_FALSE(part->assignment(packets));
}

TEST(SignedWalletLayout, HashReadsTheSiblingFromTheOriginalPacket) {
  std::vector<ByteVector> packets{fixture()};
  const auto layout = SignedWalletLayout::from_packet(packets[0]);
  ASSERT_TRUE(layout);
  const std::vector<ByteVector> headers{layout->header()}, statements(1, ByteVector(1344, 0));
  const std::vector<uint64_t> lengths{packets[0].size()};
  const auto off = layout->sibling_offset(1, 19);
  ASSERT_TRUE(off);
  AggregateDigest leaf{}, sibling{};
  leaf.data[0] = 0x8d;
  std::copy_n(packets[0].data() + *off, AggregateDigest::kLength, sibling.data);
  const auto top = AggregateDigest::hash2(sibling, leaf);
  SignedWalletPath path{0, 1, 16385, leaf, top, {19}};
  auto make = [&] { return SignedWalletControlBlock::make({}, statements, headers, lengths,
                                                         4096, std::span(&path, 1)); };
  const auto part = make();
  ASSERT_TRUE(part);
  auto witness = part->assignment(packets);
  ASSERT_TRUE(witness);
  EXPECT_TRUE(binary_equations_hold(*part, *witness));
  const GF2_256<> h;
  h.add(witness->binary[8*(8 + *off)], h.one());
  EXPECT_FALSE(binary_equations_hold(*part, *witness));
  packets[0][*off] ^= 1;
  witness = part->assignment(packets);
  ASSERT_TRUE(witness);
  EXPECT_FALSE(binary_equations_hold(*part, *witness));
  path.slots = {253};
  EXPECT_FALSE(make());
}

}  // namespace
}  // namespace proofs::gordiehowe::folding
