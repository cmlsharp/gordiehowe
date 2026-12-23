// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <string>

#include "gordiehowe/bench/hash_comparisons/signed_payment.h"
#include "gordiehowe/folding/signed_wallet_controls.h"
#include "gtest/gtest.h"
#include "zk/zk_proof.h"

namespace proofs::gordiehowe::folding {
namespace {

ByteVector fixture() {
  std::ifstream input(GH_SIGNED_V2_FIXTURE, std::ios::binary);
  return {std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
}

// The signed wallet system's proof layout at the V2 ROM parameters and the
// per-round target of 2^-123 (GH_ROUND_TARGET=246, the fixture's system),
// compiled once.
const ProofLayout& wallet() {
  static const ProofLayout layout = [] {
    namespace pay = examples::signed_payment_bench;
    const char* prior = std::getenv("GH_ROUND_TARGET");
    const std::string saved = prior ? prior : "";
    ::setenv("GH_ROUND_TARGET", "246", 1);
    using P = param_sets::V2Params;
    pay::emu::Env<P> env;
    const auto relation = pay::compile_payment<P>(env, pay::make_payment(0));
    ProofLayout out = relation.typed<pay::emu::Env<P>::Sys>().compiled().proof_layout();
    if (prior) {
      ::setenv("GH_ROUND_TARGET", saved.c_str(), 1);
    } else {
      ::unsetenv("GH_ROUND_TARGET");
    }
    return out;
  }();
  return layout;
}

TEST(SignedWalletLayout, FitsTheCompiledWalletOnly) {
  EXPECT_TRUE(SignedWalletLayout::fits(wallet()));
  auto other = wallet();
  other.domains[1].zk.opened += 1;
  EXPECT_FALSE(SignedWalletLayout::fits(other));
  other = wallet();
  other.domains[0].zk.fixed.y_dot += 16;
  EXPECT_FALSE(SignedWalletLayout::fits(other));
  other = wallet();
  other.coding = ColumnCoding::kPublished;
  EXPECT_FALSE(SignedWalletLayout::fits(other));
  EXPECT_FALSE(SignedWalletLayout::from_packet(other, fixture()));
}

template <class F>
bool equations_hold(const F& f, const AggregateFieldProgram<F>& program,
                    const std::vector<typename F::Elt>& witness) {
  std::vector<typename F::Elt> sums(program.equations, f.zero());
  auto value = [&](size_t slot) { return slot ? witness[slot-1] : f.one(); };
  for (const auto& c : program.corners)
    f.add(sums[c.equation], f.mulf(program.coefficient(c), f.mulf(value(c.left), value(c.right))));
  return std::all_of(sums.begin(), sums.end(), [&](auto x) { return x == f.zero(); });
}

bool binary_equations_hold(const SignedWalletControlBlock& block, const AggregateAssignment& witness) {
  return equations_hold(GF2_256<>{}, block.program->binary, witness.binary);
}

TEST(SignedWalletLayout, NativeControlOffsetsAndBounds) {
  auto packet = fixture();
  ASSERT_EQ(packet.size(), 126828);
  const auto layout = SignedWalletLayout::from_packet(wallet(), packet);
  ASSERT_TRUE(layout);
  const std::vector<SignedWalletLayout::Control> controls{
    {27936, 49}, {28724, 49}, {29120, 1372}, {51076, 251},
    {89784, 34}, {90332, 34}, {90404, 1768}, {118696, 253}};
  EXPECT_EQ(layout->controls(), controls);
  EXPECT_EQ(layout->sections()[0], (SignedWalletLayout::Section{1328,59112}));
  EXPECT_EQ(layout->sections()[1], (SignedWalletLayout::Section{59112,126796}));
  // The fixed components where the fixture has them.
  EXPECT_EQ(layout->root_at(0), 1328 + 464);
  EXPECT_EQ(layout->root_at(1), 59112 + 1008);
  EXPECT_EQ(layout->y_ldt_at(0), 1328 + 6512);
  EXPECT_EQ(layout->y_ldt_at(1), 59112 + 6800);
  EXPECT_EQ(layout->y_dot_at(0), 1328 + 6512 + 8464);
  EXPECT_EQ(layout->y_dot_at(1), 59112 + 6800 + 10912);
  EXPECT_EQ(layout->tree_size(0), 3072);
  EXPECT_EQ(layout->tree_size(1), 9142);
  EXPECT_EQ(layout->sibling_offset(0, 0), 51080);
  EXPECT_EQ(layout->sibling_offset(1, 252), 126764);
  EXPECT_FALSE(layout->sibling_offset(1, 253));
  EXPECT_FALSE(layout->sibling_offset(2, 0));
  auto header = layout->header();
  ASSERT_EQ(header.size(), 32);
  const auto decoded = SignedWalletLayout::from_header(wallet(), header, packet.size());
  ASSERT_TRUE(decoded);
  EXPECT_TRUE(decoded->matches_controls(packet));
  for (const auto& c : controls) {
    packet[c.offset] ^= 1;
    EXPECT_FALSE(decoded->matches_controls(packet));
    packet[c.offset] ^= 1;
  }
  EXPECT_FALSE(SignedWalletLayout::from_header(wallet(), header, packet.size()-1));
  EXPECT_FALSE(SignedWalletLayout::from_header(wallet(), std::span(header).first(25), packet.size()));
  header.push_back(0);
  EXPECT_FALSE(SignedWalletLayout::from_header(wallet(), header, packet.size()));
  header.pop_back();
  u32_to_le(header.data()+4, 0);  // Only the first run may be empty at this profile.
  EXPECT_FALSE(SignedWalletLayout::from_header(wallet(), header, packet.size()));
  header = layout->header();
  u32_to_le(header.data()+12, 48);
  EXPECT_FALSE(SignedWalletLayout::from_header(wallet(), header, packet.size()));
  u32_to_le(packet.data()+controls.front().offset, UINT32_MAX);
  EXPECT_FALSE(SignedWalletLayout::from_packet(wallet(), packet));
}

TEST(SignedWalletLayout, PutsLengthsAndControlsOnTheFramedTape) {
  const auto packet = fixture();
  auto layout = SignedWalletLayout::from_packet(wallet(), packet);
  ASSERT_TRUE(layout);
  std::vector<ByteVector> statements(1, ByteVector(1344, 0x61));
  std::vector<ByteVector> headers{layout->header()}, packets{packet};
  std::vector<uint64_t> lengths{packet.size()};
  auto part = SignedWalletControlBlock::make(wallet(), {}, statements, headers, lengths, 4096);
  ASSERT_TRUE(part);
  ASSERT_EQ(part->block.capacity, 126848);
  EXPECT_EQ(part->program->binary.equations, 64 + 256 + 12*8);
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
  const auto layout = SignedWalletLayout::from_packet(wallet(), packets[0]);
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
  auto make = [&] { return SignedWalletControlBlock::make(wallet(), {}, statements, headers, lengths,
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

TEST(SignedWalletLayout, NativeResponseCodewordsReadCanonicalPacketElements) {
  std::vector<ByteVector> packets{fixture()};
  const auto layout = SignedWalletLayout::from_packet(wallet(), packets[0]);
  ASSERT_TRUE(layout);
  const std::vector<ByteVector> statements(1, ByteVector(1344, 0)), headers{layout->header()};
  const std::vector<uint64_t> lengths{packets[0].size()};
  const auto part = SignedWalletControlBlock::make(wallet(), {}, statements, headers, lengths, 4096, {}, {.responses=true});
  ASSERT_TRUE(part);
  ASSERT_EQ(part->program->odd.codewords.size(), 2);
  ASSERT_EQ(part->program->binary.codewords.size(), 2);
  const Fp64G4 a;
  const GF2_256<> h;
  const size_t e = SignedWalletResponses::response_offset(*layout, false, 0);
  const size_t v = SignedWalletResponses::response_offset(*layout, true, 1);
  EXPECT_EQ(e, 16608);
  EXPECT_EQ(v, 65912);
  // p-1 has all high bits set and its low word is zero.
  u64_to_le(packets[0].data() + e, 0xffffffff00000000ULL);
  auto witness = part->assignment(packets);
  ASSERT_TRUE(witness);
  EXPECT_TRUE(equations_hold(a, part->program->odd, witness->odd));
  EXPECT_TRUE(equations_hold(h, part->program->binary, witness->binary));
  const size_t first = part->program->odd.codewords[0].lane_offsets[0];
  const size_t low_bit = 8*(8 + e);
  witness->odd[low_bit] = a.one();
  a.add(witness->odd[first], a.one());
  // The modular packing equation still holds at p; the canonicality row fails.
  EXPECT_FALSE(equations_hold(a, part->program->odd, witness->odd));
  packets[0][e] = 1;
  EXPECT_FALSE(part->assignment(packets));
  h.add(witness->binary[8*(8 + v)], h.one());
  EXPECT_FALSE(equations_hold(h, part->program->binary, witness->binary));
}

TEST(SignedWalletLayout, ColumnValuesAndFullRunMembershipMatchTheNativeReader) {
  std::vector<ByteVector> packets{fixture()};
  const auto layout = SignedWalletLayout::from_packet(wallet(), packets[0]);
  ASSERT_TRUE(layout);
  const std::vector<ByteVector> statements(1, ByteVector(1344, 0)), headers{layout->header()};
  const std::vector<uint64_t> lengths{packets[0].size()};
  const auto part = SignedWalletControlBlock::make(wallet(), {}, statements, headers, lengths, 4096, {}, {.columns=true});
  ASSERT_TRUE(part);
  const auto witness = part->assignment(packets);
  ASSERT_TRUE(witness);
  auto compare = [&](const auto& inner, const auto& f, const auto& w, const auto& p, size_t n) {
    using I = std::decay_t<decltype(inner)>;
    constexpr size_t d = I::kCharacteristicTwo;
    const auto& runs = layout->column_runs()[d];
    const size_t off = runs.front().offset - 4;
    ReadBuffer reader(packets[0].data() + off, packets[0].size() - off);
    std::vector<typename I::Elt> native(n);
    ASSERT_TRUE(ColumnRuns<I>::read(native.data(), n, inner, reader, (1u<<25)-1, ColumnCoding::kCanonical));
    for (size_t j = 0; j < n; ++j) {
      const auto pos = part->columns().cell(d, 0, j);
      ASSERT_TRUE(pos);
      ASSERT_EQ(w[*pos], wallet_lift(f, native[j]));
    }
    EXPECT_FALSE(part->columns().cell(d, 0, n));
    EXPECT_TRUE(equations_hold(f, p, w));
    // The full-field zero fits the wire width but must use a short run.
    auto wrong = packets;
    std::fill_n(wrong[0].begin() + runs.front().offset, 16, 0);
    EXPECT_FALSE(part->assignment(wrong));
    auto bad = w;
    for (size_t j = 0; j < 128; ++j) bad[8*(8 + runs.front().offset) + j] = f.zero();
    bad[*part->columns().cell(d, 0, 0)] = f.zero();
    EXPECT_FALSE(equations_hold(f, p, bad));
  };
  compare(Fp64G2{}, Fp64G4{}, witness->odd, part->program->odd, 1470);
  compare(GF2_128<>{}, GF2_256<>{}, witness->binary, part->program->binary, 1836);
  auto misplaced = headers;
  u32_to_le(misplaced[0].data(), 50);
  u32_to_le(misplaced[0].data() + 8, 1371);
  EXPECT_TRUE(SignedWalletLayout::from_header(wallet(), misplaced[0], packets[0].size()));
  EXPECT_FALSE(SignedWalletControlBlock::make(wallet(), {}, statements, misplaced, lengths, 4096, {}, {.columns=true}));
}

TEST(SignedWalletLayout, FixedMessageAndScalarEncodingBoundaries) {
  std::vector<ByteVector> packets{fixture()};
  const auto layout = SignedWalletLayout::from_packet(wallet(), packets[0]);
  ASSERT_TRUE(layout);
  const std::vector<ByteVector> statements(1, ByteVector(1344, 0)), headers{layout->header()};
  const std::vector<uint64_t> lengths{packets[0].size()};
  const auto part = SignedWalletControlBlock::make(wallet(), {}, statements, headers, lengths, 4096, {},
                                                   {.columns=true, .fixed_fields=true});
  ASSERT_TRUE(part);
  packets[0][48] = 0x30;
  packets[0][49] = 0x33;  // 13,104, the largest valid phase quotient.
  auto witness = part->assignment(packets);
  ASSERT_TRUE(witness);
  const Fp64G4 a;
  EXPECT_TRUE(equations_hold(a, part->program->odd, witness->odd));
  witness->odd[8*(8+48)] = a.one();  // 13,105 with the old slack.
  EXPECT_FALSE(equations_hold(a, part->program->odd, witness->odd));
  ++packets[0][48];
  EXPECT_FALSE(part->assignment(packets));
  --packets[0][48];
  for (const size_t offset : {size_t{304}, size_t{1328}, size_t{1824}, size_t{7840}}) {
    auto wrong = packets;
    u64_to_le(wrong[0].data()+offset, 0xffffffff00000001ULL);
    EXPECT_FALSE(part->assignment(wrong));
  }
  // Opaque root bytes are unrestricted at the wire-decoding stage.
  std::fill_n(packets[0].data() + 1328 + 29*16, 32, 0xff);
  EXPECT_TRUE(part->assignment(packets));
}

TEST(SignedWalletLayout, OpeningSumchecksBindSigmaAndBothChallengeStreams) {
  std::vector<ByteVector> packets{fixture()};
  const auto layout = SignedWalletLayout::from_packet(wallet(), packets[0]);
  ASSERT_TRUE(layout);
  const std::vector<ByteVector> headers{layout->header()}, statements(1, ByteVector(1344, 0));
  const std::vector<uint64_t> lengths{packets[0].size()};
  std::array<SignedWalletEvaluationInputs,1> inputs;
  std::array<size_t,2> sigma{};
  // A local algebraic fixture with zero sigma, round messages, E and targets.
  // Nonzero challenge coordinates make a change to sigma propagate to the end.
  for (size_t d = 0; d < 2; ++d) {
    const size_t n = d ? 10 : 9, k = d ? 653 : 512, l = d ? 11 : 3;
    auto& ch = inputs[0][d];
    ch.rho.resize(16);
    ch.rho[0] = 1;
    ch.coefficients.resize(16*l);
    ch.coefficients[0] = 1;
    ch.targets.resize(16*l);
    ch.point.resize(16*n);
    for (size_t j = 0; j < n; ++j) ch.point[16*j] = 2;
    const size_t e = SignedWalletResponses::response_offset(*layout, d, 0);
    sigma[d] = e - 16*(1+2*n);
    std::fill(packets[0].begin()+sigma[d], packets[0].begin()+e+16*k, 0);
  }
  auto make = [&] { return SignedWalletControlBlock::make(wallet(), {}, statements, headers, lengths,
                                                        4096, {}, {}, inputs); };
  const auto part = make();
  ASSERT_TRUE(part);
  const auto w = part->assignment(packets);
  ASSERT_TRUE(w);
  EXPECT_TRUE(equations_hold(Fp64G4{}, part->program->odd, w->odd));
  EXPECT_TRUE(equations_hold(GF2_256<>{}, part->program->binary, w->binary));
  for (size_t d = 0; d < 2; ++d) {
    packets[0][sigma[d]] = 1;
    EXPECT_FALSE(part->assignment(packets));
    packets[0][sigma[d]] = 0;
    inputs[0][d].targets[0] = 1;
    const auto changed = make();
    ASSERT_TRUE(changed);
    EXPECT_NE(changed->block.outer_pin, part->block.outer_pin);
    EXPECT_FALSE(changed->assignment(packets));
    inputs[0][d].targets[0] = 0;
  }
  inputs[0][1].point.pop_back();
  EXPECT_FALSE(make());
}

TEST(SignedWalletLayout, ReconstructsOmittedRowsAtUpperAndOtherQueryNodes) {
  std::vector<ByteVector> packets{fixture()};
  const auto layout = SignedWalletLayout::from_packet(wallet(), packets[0]);
  ASSERT_TRUE(layout);
  const std::vector<ByteVector> headers{layout->header()}, statements(1, ByteVector(1344, 0));
  const std::vector<uint64_t> lengths{packets[0].size()};
  std::array<SignedWalletEvaluationInputs,1> inputs;
  for (size_t d = 0; d < 2; ++d) {
    const size_t n = d ? 10 : 9, k = d ? 653 : 512, l = d ? 11 : 3;
    const size_t g = d ? 53 : 29, s = d ? 29 : 17, q = d ? 34 : 49;
    auto& ch = inputs[0][d];
    ch.rho.resize(16);
    ch.coefficients.resize(16*l);
    ch.targets.resize(16*l);
    ch.point.resize(16*n);
    auto& c = ch.columns.emplace();
    c.row_coefficients.resize(16*g);
    c.batch.resize(16*(2+g)*(1+s));
    c.r.resize(16*q);
    c.fstar.resize(16*q);
    c.positions.resize(q);
    std::iota(c.positions.begin(), c.positions.end(), 0);
    const size_t h = SignedWalletResponses::response_offset(*layout, d, 1);
    const size_t e = SignedWalletResponses::response_offset(*layout, d, 0);
    // With zero batch coefficients and E=0,H=1, R=0 and fstar=1 everywhere.
    std::fill(packets[0].begin()+h, packets[0].begin()+e+16*k, 0);
    for (size_t i = 0; i < k+s; ++i) packets[0][h+16*i] = 1;
    for (size_t j = 0; j < q; ++j) c.fstar[16*j] = 1;
  }
  auto make = [&] { return SignedWalletControlBlock::make(wallet(), {}, statements, headers, lengths,
                                                         4096, {}, {}, inputs); };
  const auto part = make();
  ASSERT_TRUE(part);
  const auto w = part->assignment(packets);
  ASSERT_TRUE(w);
  EXPECT_TRUE(equations_hold(Fp64G4{}, part->program->odd, w->odd));
  EXPECT_TRUE(equations_hold(GF2_256<>{}, part->program->binary, w->binary));
  for (size_t d = 0; d < 2; ++d) {
    auto& c = *inputs[0][d].columns;
    const size_t upper = SignedWalletResponses::response_offset(*layout, d, 1) + 16*(d ? 653 : 512);
    packets[0][upper] = 2;
    EXPECT_FALSE(part->assignment(packets));
    packets[0][upper] = 1;
    for (auto* claim : {&c.r, &c.fstar}) {
      claim->front() ^= 1;
      const auto bad = make();
      ASSERT_TRUE(bad);
      EXPECT_NE(bad->block.outer_pin, part->block.outer_pin);
      EXPECT_FALSE(bad->assignment(packets));
      claim->front() ^= 1;
    }
    c.positions[1] = c.positions[0];
    EXPECT_FALSE(make());
    c.positions[1] = 1;
  }
}

TEST(SignedWalletLayout, PublicPaddingRestoresTheFullSHA256Length) {
  std::array<uint8_t,128> prefix{}, zeros{};
  for (size_t i = 0; i < prefix.size(); ++i) prefix[i] = i;
  for (const size_t used : {0, 1, 63, 64, 65}) {
    for (const size_t count : {0, 1, 55, 56, 63, 64, 128}) {
      SHA256 h;
      h.Update(prefix.data(), used);
      const auto run = h.zero_run(count);
      if (count < (64 - used%64)%64) {
        EXPECT_FALSE(run);
        continue;
      }
      ASSERT_TRUE(run);
      h.Update(zeros.data(), count);
      SHA256ZeroRun::State digest;
      h.DigestData(digest.data());
      EXPECT_EQ(run->challenge_digest(), digest);
      const auto resumed = SHA256ZeroRun::at(run->advance(), run->aligned_bytes()+64*run->blocks(),
                                            0, run->tail());
      ASSERT_TRUE(resumed);
      EXPECT_EQ(resumed->challenge_digest(), digest);
    }
  }
  EXPECT_FALSE(SHA256ZeroRun::at({}, 1, 0, 0));
  EXPECT_FALSE(SHA256ZeroRun::at({}, 64, SIZE_MAX, 0));
  EXPECT_FALSE(SHA256ZeroRun::at({}, 64, 0, 64));
}

TEST(SignedWalletLayout, PackedPublicBytesIncludePartialChunksAndUseMappedCells) {
  AggregateFieldProgram<GF2_256<>> p{};
  const GF2_256<> f;
  std::array<uint8_t,35> bytes;
  for (size_t i = 0; i < bytes.size(); ++i) bytes[i] = 11+37*i;
  constexpr size_t offset = 5, size = offset+8*bytes.size()+1;
  for (size_t i = 0; i < size; ++i) p.bit_cells.push_back(size-1-i);
  std::vector<GF2_256<>::Elt> w(size, f.zero());
  for (size_t j = 0; j < 8*bytes.size(); ++j)
    w[p.bit_cells[offset+j]] = (bytes[j/8] >> (j%8)) & 1 ? f.one() : f.zero();
  ASSERT_TRUE(SignedWalletBatchDisclosure::pin_bytes(p, offset, bytes));
  ASSERT_EQ(p.equations, 2);
  EXPECT_TRUE(equations_hold(f, p, w));
  w[p.bit_cells[offset+8*bytes.size()]] = f.one();
  EXPECT_TRUE(equations_hold(f, p, w));
  for (size_t j : {size_t{0}, size_t{255}, 8*bytes.size()-1}) {
    auto& x = w[p.bit_cells[offset+j]];
    f.add(x, f.one());
    EXPECT_FALSE(equations_hold(f, p, w));
    f.add(x, f.one());
  }
  EXPECT_FALSE(SignedWalletBatchDisclosure::pin_bytes(p, offset+2, bytes));
  const std::array<uint8_t,1> zero{};
  ASSERT_TRUE(SignedWalletBatchDisclosure::pin_bytes(p, 0, zero));
  for (const auto& c : p.corners) EXPECT_NE(p.coefficient(c), f.zero());
}

}  // namespace
}  // namespace proofs::gordiehowe::folding
