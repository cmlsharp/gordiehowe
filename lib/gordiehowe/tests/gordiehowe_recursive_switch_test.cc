// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include "gordiehowe/folding/recursive_switch.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::folding {
namespace {

template <class F>
void polynomial_grid(const F& f) {
  for (size_t k : {1, 2, 3, 4, 7, 10, 16, 19, 31, 32}) {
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
void check_query_batch(const F& f) {
  for (size_t k : {1, 2, 3, 7, 8, 15, 17, 53, 128, 257}) {
    const SwitchDomain<F> grid(f, {k, 512});
    std::vector<size_t> positions;
    std::vector<typename F::Elt> scales;
    // Include the systematic boundary, partial and complete cosets, and
    // gaps in the query set. Start with a nonzero endpoint contribution.
    std::vector<typename F::Elt> got(k+3, f.of_scalar_field(23));
    auto expected = got;
    for (size_t i = 0; i < 512; ++i) {
      if (i % 7 && i != k-1 && i != k && i != 511) continue;
      positions.push_back(i);
      auto scale = f.invertf(f.of_scalar_field(7*i+3));
      if constexpr (std::is_same_v<F, Fp64G4>) {
        for (size_t limb = 1; limb < 4; ++limb)
          scale.e[limb] = f.base_field().of_scalar(i*limb+5);
      }
      scales.push_back(scale);
      const auto row = grid.weights(i);
      for (size_t j = 0; j < k; ++j) f.add(expected[j], f.mulf(scale, row[j]));
    }
    grid.add_query_weights(positions, scales, got);
    EXPECT_EQ(got, expected) << "k = " << k;
  }
}

TEST(RecursiveSwitch, BatchedQueriesMatchIndividualLagrangeRows) {
  check_query_batch(GF2_256<>{});
  check_query_batch(Fp64G4{});
}

template <class F>
void check_parallel_commitment(const F& f) {
  // Below the automatic pool threshold, use the calling thread's runner.
  const SwitchDomainSize size{173, 2048};
  const SwitchDomain<F> grid(f, size);
  std::vector<typename F::Elt> message(kSwitchRows * size.k);
  for (size_t i = 0; i < message.size(); ++i) {
    message[i] = f.of_scalar_field(i*i+17);
    if constexpr (std::is_same_v<F, Fp64G4>)
      message[i].e[i%4] = f.base_field().of_scalar(3*i+1);
  }
  const SwitchCommitment<F> serial(f, size, message, grid);
  internal::TaskPool pool(2);
  parallel::Scope scope(&pool);
  const SwitchCommitment<F> threaded(f, size, message, grid);
  EXPECT_EQ(serial.root(), threaded.root());
  for (size_t q = 0; q < size.n; ++q)
    ASSERT_TRUE(std::ranges::equal(serial.column(q), threaded.column(q))) << q;
}

TEST(RecursiveSwitch, ParallelRowsMatchSerialCommitments) {
  check_parallel_commitment(GF2_256<>{});
  check_parallel_commitment(Fp64G4{});
}

// Evaluate a dense polynomial on the public grid, independently of the
// FFT, and compare to the encoding of the row-major source tape.
template <class F>
void check_packed_grid(const F& f, SwitchDomainSize size) {
  const SwitchDomain<F> grid(f, size);
  auto value = [&](size_t row, size_t pos) {
    auto x = grid.point(pos), acc = f.zero();
    for (size_t j = size.k; j-- > 0;)
      acc = f.addf(f.mulf(x, acc), f.of_scalar_field(13*row + 9*j + 7));
    return acc;
  };
  std::vector<typename F::Elt> tape(size.cells());
  for (size_t row = 0; row < size.rows; ++row)
    for (size_t j = 0; j < size.k; ++j) tape[row*size.k+j] = value(row,j);
  const auto table = grid.encode(tape);
  const std::vector<size_t> positions{0, size.k-1, size.k, size.n/2, size.n-1};
  std::vector<typename F::Elt> batch(positions.size(), f.one()), weights(size.k, f.zero());
  grid.add_query_weights(positions, batch, weights);
  for (size_t row = 0; row < size.rows; ++row) {
    auto target = f.zero(), got = f.zero();
    for (size_t pos : positions) {
      const auto expected = value(row,pos);
      ASSERT_TRUE(table[pos*size.rows+row] == expected) << row << "," << pos;
      f.add(target, expected);
    }
    for (size_t j = 0; j < size.k; ++j) f.add(got, f.mulf(weights[j], tape[row*size.k+j]));
    EXPECT_TRUE(got == target);
  }
}

TEST(RecursiveSwitch, TransposedGridsMatchDensePolynomials) {
  check_packed_grid(Fp64G4{}, {17, 128, 32, true});
  check_packed_grid(GF2_256<>{}, {17, 128, 128, true});
  check_packed_grid(GF2_256<>{}, {7, 131072, 4, true});
}

template <class F>
void packed_column_case(const F& f, size_t n, typename F::Elt narrow,
                        typename F::Elt half, typename F::Elt wide) {
  using E = typename F::Elt;
  std::array<E,4> input{f.zero(), narrow, half, wide};
  ByteVector wire;
  AggregateTranscript tr({}, 64);
  AggregateIO writer(wire, tr);
  ASSERT_TRUE(switch_packed_column(f, writer, n, input, input.size()));
  ASSERT_EQ(wire[0], 0xe4);  // zero, narrow, half, full
  const size_t width = F::kCharacteristicTwo && n > 65536 ? 4 : F::kSubFieldBytes;
  ASSERT_EQ(wire.size(), 1+width+16+32);
  auto read = [&](size_t omitted = 4) {
    std::array<E,4> output{};
    AggregateTranscript replay({}, 64);
    AggregateIO reader(std::span<const uint8_t>(wire), replay);
    return switch_packed_column(f, reader, n, output, omitted) && reader.finished() && output == input;
  };
  EXPECT_TRUE(read());
  EXPECT_FALSE(read(2));  // The omitted row requires tag zero.
  wire.pop_back();
  EXPECT_FALSE(read());
  wire = {1};
  wire.resize(1+width, 0);
  EXPECT_FALSE(read());  // Noncanonical long spelling of zero.
  std::array<E,4> zeros{};
  AggregateTranscript replay({}, 64);
  AggregateIO reader(std::span<const uint8_t>(wire), replay);
  EXPECT_FALSE(switch_packed_column(f, reader, n, zeros, 4));
}

TEST(RecursiveSwitch, PackedColumnsHaveUniqueEncodings) {
  const Fp64G4 a;
  const GF2_256<> h;
  const GF2_128<> inner;
  auto wide = a.one();
  wide.e[1] = a.base_field().one();
  auto half = a.one();
  half.e[2] = a.base_field().one();
  packed_column_case(a, 256, a.one(), half, wide);
  const auto x = wallet_lift(h, inner.of_scalar_field(2));
  packed_column_case(h, 65536, h.of_scalar(42), x, h.of_scalar_field(2));
  packed_column_case(h, 131072, switch_binary_point(h, {7,131072,4,true}, 65537),
                     x, h.of_scalar_field(2));
  ByteVector bad(9, 0xff);
  bad[0] = 1;
  std::array<Fp64G4::Elt,4> values{};
  AggregateTranscript replay({}, 64);
  AggregateIO reader(std::span<const uint8_t>(bad), replay);
  EXPECT_FALSE(switch_packed_column(a, reader, 256, values, 4));
}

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
  EXPECT_EQ(switch_radius_queries(6129, 65536, kPackedSwitchQueries), 158u);
  EXPECT_EQ(switch_radius_queries(12258, 65536, kPackedSwitchQueries), 182u);
  EXPECT_EQ(switch_radius_queries(313441, 4194304, kPackedSwitchQueries), 153u);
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
