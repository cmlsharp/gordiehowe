// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include "gordiehowe/folding/recursive_switch.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::folding {
namespace {

template <class F>
void polynomial_grid(const F& f) {
  for (size_t k : {1, 2, 3, 4, 7, 10, 16, 19}) {
    const SwitchDomainSize size{k, 32};
    SwitchDomain<F> grid(f, size);
    auto value = [&](size_t q, size_t row) {
      auto z = grid.point(q), acc = f.zero();
      for (size_t i = k; i-- > 0;) {
        auto coefficient = f.of_scalar_field((row+1)*(i+1));
        if constexpr (std::is_same_v<F, Fp64G4>) {
          for (size_t limb = 1; limb <= row % 4; ++limb)
            coefficient.e[limb] = f.base_field().of_scalar((row+1)*(i+1)+limb);
        }
        acc = f.addf(f.mulf(z, acc), coefficient);
      }
      return acc;
    };
    std::vector<typename F::Elt> message(16*k);
    for (size_t i = 0; i < message.size(); ++i) message[i] = value(i/16, i%16);
    auto wire = grid.encode(message);
    for (size_t q = 0; q < size.n; ++q) {
      auto weights = grid.weights(q);
      for (size_t j = 0; j < 16; ++j) {
        auto sum = f.zero();
        for (size_t i = 0; i < k; ++i) f.add(sum, f.mulf(weights[i], message[16*i+j]));
        ASSERT_TRUE(value(q,j) == wire[16*q+j]) << "encoding at " << k << "," << q;
        ASSERT_TRUE(value(q,j) == sum) << "basis at " << k << "," << q;
      }
    }
  }
}

TEST(RecursiveSwitch, OddGridMatchesDensePolynomial) { polynomial_grid(Fp64G4{}); }
TEST(RecursiveSwitch, BinaryGridMatchesDensePolynomial) { polynomial_grid(GF2_256<>{}); }

template <class F>
void recursive_case(const F& f) {
  using E = typename F::Elt;
  SwitchSchedule schedule{{31, 512}, {2, 32}, {1, 16}};
  SwitchDomain<F> source(f, schedule.front());
  std::vector<E> message(16 * schedule[0].k);
  SwitchClaim<F> claim{{}, f.zero()};
  for (size_t i = 0; i < message.size(); ++i) {
    message[i] = f.of_scalar_field(7*i + 21);
    claim.weights.push_back(f.of_scalar_field(5*i + 2));
    f.add(claim.target, f.mulf(claim.weights.back(), message[i]));
  }
  auto table = std::make_unique<SwitchCommitment<F>>(f, schedule[0], message, source);
  auto root = table->root();
  ByteVector label{0, 7, 6, 5}, wire;
  AggregateTranscript tr(label, 16384);
  tr.root(root);
  AggregateIO out(wire, tr);
  ASSERT_TRUE(recursive_switch(f, out, schedule, root, {claim}, message, std::move(table)));
  ASSERT_TRUE(out.finished());
  auto verify = [&](std::span<const uint8_t> data, const auto& c, const auto& digest) {
    AggregateTranscript transcript(label, 16384);
    transcript.root(digest);
    AggregateIO in(data, transcript);
    return recursive_switch(f, in, schedule, digest, {c}) && in.finished();
  };
  ASSERT_TRUE(verify(wire, claim, root));
  auto bad_claim = claim;
  f.add(bad_claim.target, f.one());
  EXPECT_FALSE(verify(wire, bad_claim, root));
  auto bad_root = root;
  bad_root.data[1] ^= 1;
  EXPECT_FALSE(verify(wire, claim, bad_root));
  for (auto index : {size_t{0}, size_t{256}, size_t{288}, wire.size()/2, wire.size()-1}) {
    wire[index] ^= 1;
    EXPECT_FALSE(verify(wire, claim, root)) << index;
    wire[index] ^= 1;
  }
  EXPECT_FALSE(verify(std::span(wire).first(wire.size()-1), claim, root));
  wire.push_back(0);
  EXPECT_FALSE(verify(wire, claim, root));
}

TEST(RecursiveSwitch, OddTwoStageProofAndTampering) { recursive_case(Fp64G4{}); }
TEST(RecursiveSwitch, BinaryTwoStageProofAndTampering) { recursive_case(GF2_256<>{}); }

TEST(RecursiveSwitch, SharedSiblingsMatchNativeMerkleWire) {
  const GF2_256<> f;
  const SwitchDomainSize size{4, 32};
  SwitchDomain<GF2_256<>> domain(f, size);
  std::vector<GF2_256<>::Elt> message(16 * size.k);
  for (size_t j = 0; j < message.size(); ++j) message[j] = f.of_scalar_field(7 * j);
  SwitchCommitment<GF2_256<>> commitment(f, size, message, domain);
  BasicMerkleTree<SHA256> reference(size.n);
  for (size_t j = 0; j < size.n; ++j)
    reference.set_leaf(j, commitment.leaf(f, commitment.column(j)));
  ASSERT_TRUE(reference.build_tree() == commitment.root());
  const std::vector<size_t> positions{0, 1, 2, 17, 30, 31};
  std::vector<AggregateDigest> siblings;
  reference.generate_compressed_proof(siblings, positions.data(), positions.size());
  ByteVector label, wire;
  AggregateTranscript transcript(label, 64);
  AggregateIO out(wire, transcript);
  std::array<GF2_256<>::Elt, 4> point{};
  std::vector<GF2_256<>::Elt> targets;
  ASSERT_TRUE(switch_open(f, out, size.n, commitment.root(), &commitment, positions, point, targets));
  size_t offset = 16 * f.kBytes * positions.size();
  ASSERT_EQ(wire.size(), offset + 32 * siblings.size());
  for (const auto& digest : siblings) {
    EXPECT_TRUE(std::equal(std::begin(digest.data), std::end(digest.data), wire.begin() + offset));
    offset += 32;
  }
  EXPECT_FALSE(switch_open(f, out, size.n, commitment.root(), &commitment, {}, point, targets));
  EXPECT_FALSE(switch_open(f, out, size.n, commitment.root(), &commitment, {2, 2}, point, targets));
  EXPECT_FALSE(switch_open(f, out, size.n, commitment.root(), &commitment, {7, 4}, point, targets));
}

// Independent exact binomial thresholds, including a proposed 256-wallet grid.
TEST(RecursiveSwitch, DistinctQueryBudget) {
  EXPECT_EQ(switch_radius_queries(2, 16), 10u);
  EXPECT_EQ(switch_radius_queries(12, 32), 23u);
  EXPECT_EQ(switch_radius_queries(127, 1024), 143u);
  EXPECT_EQ(switch_radius_queries(512, 8192), 143u);
  EXPECT_EQ(switch_radius_queries(15898637504ULL, uint64_t{1} << 37), 156u);
  EXPECT_EQ(switch_radius_queries(73942560, uint64_t{1} << 30), 146u);
  EXPECT_FALSE(switch_radius_queries(0, 16));
  EXPECT_FALSE(switch_radius_queries(9, 16));
}

TEST(RecursiveSwitch, SparseChoiceMatchesNativeShuffle) {
  AggregateDigest key{};
  AggregatePoint sparse(key, 10000), dense(key, 10000);
  for (const size_t n : {1, 32, 256, 513, 70001}) {
    const size_t k = std::min(n, kSwitchQueries);
    auto got = sparse.subset(n, k);
    std::vector<size_t> expected(k);
    dense.choose(expected.data(), n, k);
    std::sort(expected.begin(), expected.end());
    EXPECT_EQ(got, expected);
  }
  EXPECT_FALSE(sparse.failed());
  EXPECT_FALSE(dense.failed());
}

TEST(RecursiveSwitch, ExhaustedDrawAndPublicHeader) {
  AggregationBlock block{2, {}, {}, 32, {{0xaa}, {0xbb}}, {}, {}};
  const auto original = block.label();
  ASSERT_TRUE(original);
  block.lengths = std::vector<uint64_t>{1};
  EXPECT_FALSE(block.label());
  block.lengths->push_back(1);
  EXPECT_NE(block.label(), original);
  block.lengths.reset();
  std::swap(block.statements[0], block.statements[1]);
  EXPECT_NE(block.label(), original);
  AggregateTranscript tr(*original, 32);
  tr.draw([](AggregatePoint& p) {
    std::array<uint8_t, 33> bytes;
    p.bytes(bytes.data(), bytes.size());
    return 0;
  });
  EXPECT_FALSE(tr.valid());
}

TEST(RecursiveSwitch, MatchesLeanHeaderAndConsecutiveChallenges) {
  AggregationBlock block{2, {}, {}, 32, {{0xaa}, {0xbb}}, {}, {}};
  AggregateTranscript transcript(*block.label(), 64);
  AggregateDigest a{}, h{};
  for (size_t j = 0; j < 32; ++j) {
    a.data[j] = j;
    h.data[j] = 31 - j;
  }
  ByteVector wire;
  AggregateIO io(wire, transcript);
  ASSERT_TRUE(io.root(a));
  ASSERT_TRUE(io.root(h));
  auto draw_hex = [&] {
    auto raw = transcript.draw([](AggregatePoint& p) {
      std::array<uint8_t, 32> bytes;
      p.bytes(bytes.data(), bytes.size());
      return bytes;
    });
    std::array<char, 65> hex{};
    hex_to_str(hex.data(), raw.data(), raw.size());
    return std::string(hex.data());
  };
  EXPECT_EQ(draw_hex(), "c99da328c66ebbc941a47d03f96b3711c085cb9b3dcbc8b1542cff4acbc14b31");
  std::array<uint8_t, 2> response{0xde, 0xad};
  ASSERT_TRUE(io.string(response));
  EXPECT_EQ(draw_hex(), "008d601c80d1453c19d1ae93a95f210ce5afb02b69a17415fdc9e4861f448f4d");
}

}  // namespace
}  // namespace proofs::gordiehowe::folding
