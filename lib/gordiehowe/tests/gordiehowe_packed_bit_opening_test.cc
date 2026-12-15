// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include <random>

#include "gordiehowe/folding/packed_wallet_h_proof.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::folding {
namespace {

using Words = StreamedWordCommitment;

TEST(StreamedWords, EmbeddedArithmetic) {
  const SwitchWordField small;
  const auto& big = switch_binary32();
  std::mt19937 rng(41);
  for (size_t i = 0; i < 2048; ++i) {
    const uint32_t x = rng(), y = rng();
    ASSERT_TRUE(big.of_scalar(small.mulf(x, y)) == big.mulf(big.of_scalar(x), big.of_scalar(y)));
    if (x) ASSERT_EQ(small.mulf(x, small.invertf(x)), 1u);
  }
}

TEST(StreamedWords, MatchesDenseMerkleAndPolynomial) {
  constexpr size_t k = 32, n = k * Words::kRate;
  std::mt19937 rng(42);
  std::vector<uint32_t> words(k * Words::kRows);
  for (auto& word : words) word = rng();
  const std::vector<size_t> pos{0, 1, k - 1, k, k + 1, 3 * k + 7, n - 1};
  const auto opened = Words::scan(words, pos);
  ASSERT_TRUE(Words::scan(words).root == opened.root);
  ASSERT_EQ(opened.columns.size(), pos.size());

  // Independent full-width Lagrange interpolation, including the coset boundaries.
  GF2_256<> f;
  SwitchDomain<GF2_256<>> grid(f, {k, 131072, Words::kRows, true});
  const auto& big = switch_binary32();
  BasicMerkleTree<SHA256> tree(n);
  for (size_t i = 0; i < n; ++i) {
    Words::Column column;
    const auto w = grid.weights(i);
    for (size_t j = 0; j < Words::kRows; ++j) {
      auto y = big.zero();
      for (size_t t = 0; t < k; ++t)
        big.add(y, big.mulf(big.of_scalar(words[j * k + t]), GF2_256<5>::Elt(w[t].n)));
      big.to_bytes_subfield(column.data() + 4 * j, y);
    }
    tree.set_leaf(i, Words::leaf(column));
    const auto it = std::lower_bound(pos.begin(), pos.end(), i);
    if (it != pos.end() && *it == i) EXPECT_EQ(column, opened.columns[it - pos.begin()]);
  }
  ASSERT_TRUE(tree.build_tree() == opened.root);
  std::vector<AggregateDigest> path;
  tree.generate_compressed_proof(path, pos.data(), pos.size());
  ASSERT_EQ(opened.siblings.size(), path.size());
  size_t j = 0;
  for (auto it = opened.siblings.rbegin(); it != opened.siblings.rend(); ++it)
    EXPECT_TRUE(it->second == path[j++]);
}

TEST(PackedBitOpening, BindsRootPointBitsAndProof) {
  using P = PackedBitOpening;
  P::F f;
  std::mt19937_64 rng(43);
  std::vector<uint32_t> words(4096);
  for (auto& v : words) v = rng();
  P::Claim claim{Words::scan(words).root, {}, f.zero()};
  for (size_t i = 0; i < 17; ++i)
    claim.point.push_back(f.of_scalar_field({rng(), rng(), rng(), rng()}));
  const auto eq = aggregate_eq(f, claim.point);
  for (size_t i = 0; i < eq.size(); ++i)
    if ((words[i / 32] >> (i % 32)) & 1) f.add(claim.target, eq[i]);
  auto proof = P::prove(claim, words);
  ASSERT_TRUE(proof);
  ASSERT_TRUE(P::verify(claim, *proof));
  {
    internal::TaskPool pool(3);
    parallel::Scope scope(&pool);
    EXPECT_TRUE(Words::scan(words).root == claim.root);
    EXPECT_EQ(P::prove(claim, words), proof);
  }
  for (size_t pos : {size_t{0}, size_t{32 * 32}, size_t{34 * 32}, size_t{1600}, proof->size() / 2,
                     proof->size() - 1}) {
    (*proof)[pos] ^= 1;
    EXPECT_FALSE(P::verify(claim, *proof)) << pos;
    (*proof)[pos] ^= 1;
  }
  f.add(claim.target, f.one());
  EXPECT_FALSE(P::verify(claim, *proof));
  EXPECT_FALSE(P::prove(claim, words));
  f.add(claim.target, f.one());
  claim.root.data[0] ^= 1;
  EXPECT_FALSE(P::verify(claim, *proof));
  EXPECT_FALSE(P::prove(claim, words));
  claim.root.data[0] ^= 1;
  f.add(claim.point[7], f.one());
  EXPECT_FALSE(P::verify(claim, *proof));
  f.add(claim.point[7], f.one());
  proof->push_back(0);
  EXPECT_FALSE(P::verify(claim, *proof));
  proof->resize(proof->size() - 2);
  EXPECT_FALSE(P::verify(claim, *proof));
  words.back() ^= 1;
  EXPECT_FALSE(P::prove(claim, words));
}

TEST(PackedWalletH, HashEquationsAndSubfieldShareOneTape) {
  using C = SignedWalletHCircuit;
  PackedWalletHProof backend(C::kQueries);
  std::vector<C::Column> columns(C::kQueries);
  std::vector<C::Opening> data(C::kQueries);
  C::F h;
  SecureRandomEngine rng;
  C::Digest context{};
  auto hash = [&](size_t j) {
    SHA256 sha;
    sha.Update(&kMerkleLeafTag, 1);
    sha.Update(columns[j].data(), columns[j].size());
    sha.DigestData(data[j].digest.data);
  };
  for (size_t j = 0; j < C::kQueries; ++j) {
    columns[j][0] = j;
    hash(j);
  }
  auto proof = backend.prove(context, data, columns, rng);
  ASSERT_FALSE(proof.empty());
  ASSERT_TRUE(backend.verify(context, data, proof));
  // Root, lane sumcheck, left and right wire reductions, line and opening.
  for (size_t off : {0u, 32u, 608u, 1984u, 3408u, 4032u}) {
    proof[off] ^= 1;
    EXPECT_FALSE(backend.verify(context, data, proof)) << off;
    proof[off] ^= 1;
  }
  context.data[0] ^= 1;
  EXPECT_FALSE(backend.verify(context, data, proof));
  context.data[0] ^= 1;
  auto rejects = [&] {
    const auto bad = backend.prove(context, data, columns, rng);
    EXPECT_TRUE(bad.empty() || !backend.verify(context, data, bad));
  };
  data.back().r_target = h.one();
  rejects();
  data.back().r_target = h.zero();
  data[7].f_target = h.one();
  rejects();
  data[7].f_target = h.zero();
  columns[13][1] ^= 1;
  rejects();
  // Restore the correct hash on a column whose two affine equations
  // are still satisfied. Only the subfield check detects the error.
  h.to_bytes_field(columns[13].data() + C::kNonce + 3 * 16, h.of_scalar_field(2));
  hash(13);
  rejects();
}

TEST(PackedBitOpening, AdmissionBeforeAllocation) {
  EXPECT_TRUE(PackedWalletHBlock::fits(256, 256));
  EXPECT_FALSE(PackedWalletHBlock::fits(UINT32_MAX, UINT32_MAX));
  EXPECT_FALSE(PackedWalletHBlock::fits(256, 0));
  EXPECT_EQ(PackedBitOpening::projected_bytes(Words::kMaxWords), 215030845440ULL);
  EXPECT_LE(PackedBitOpening::projected_bytes(Words::kMaxWords), 256'000'000'000ULL);
  for (size_t n : {size_t{0}, size_t{2047}, size_t{2049}, Words::kMaxWords * 2, SIZE_MAX})
    EXPECT_EQ(PackedBitOpening::projected_bytes(n), UINT64_MAX);
}

}  // namespace
}  // namespace proofs::gordiehowe::folding
