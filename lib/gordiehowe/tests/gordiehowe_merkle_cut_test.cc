// SPDX-License-Identifier: Apache-2.0
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/folding/merkle_path_circuit.h"
#include "gordiehowe/instances.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::folding {
namespace {

using Word = BasicDigest<SHA256>;

PendingMerkleOpening<SHA256> opening(size_t n, std::vector<size_t> positions) {
  BasicMerkleTree<SHA256> tree(n);
  for (size_t i = 0; i < n; ++i) {
    Word leaf{};
    leaf.data[0] = i + 1;
    tree.set_leaf(i, leaf);
  }
  PendingMerkleOpening<SHA256> claim(MerklePathEncoding::kComplete);
  claim.root = tree.build_tree();
  claim.tree_size = n;
  claim.positions = std::move(positions);
  for (size_t i : claim.positions) claim.leaves.push_back(tree.layers_[n + i]);
  claim.sibling_count = tree.generate_compressed_proof(
      claim.siblings, claim.positions.data(), claim.positions.size());
  return claim;
}

TEST(GordieHoweMerkleCut, RoundTripWithMixedDepthAndSharedAncestors) {
  auto claim = opening(23, {10, 17, 18});
  for (size_t depth : {2, 3, 6}) {
    auto cut = plan_merkle_cut(claim, depth);
    ASSERT_TRUE(cut);
    std::vector<Word> literal;
    auto path = split_merkle_path(claim, *cut, depth, literal);
    ASSERT_EQ(literal.size(), cut->top ? claim.sibling_count - depth + 1
                                      : claim.sibling_count);
    auto derived = check_merkle_remainder<SHA256>(claim, *cut, depth, literal);
    ASSERT_TRUE(derived);
    EXPECT_EQ(derived->leaf, path.leaf);
    EXPECT_EQ(derived->start, path.start);
    EXPECT_EQ(derived->top, path.top);
    auto acc = path.leaf;
    for (size_t j = 0; j < depth; ++j)
      acc = (path.start >> j & 1) ? Word::hash2(path.siblings[j], acc)
                                  : Word::hash2(acc, path.siblings[j]);
    EXPECT_EQ(acc, derived->top);
    for (Word &word : literal) {
      word.data[0] ^= 1;
      EXPECT_FALSE(check_merkle_remainder<SHA256>(claim, *cut, depth, literal));
      word.data[0] ^= 1;
    }
    literal.pop_back();
    EXPECT_FALSE(check_merkle_remainder<SHA256>(claim, *cut, depth, literal));
  }
}

TEST(GordieHoweMerkleCut, UsesCanonicalTranscriptPositionsAndCount) {
  auto claim = opening(31, {2, 13});
  auto cut = plan_merkle_cut(claim, 3);
  ASSERT_TRUE(cut);
  EXPECT_NE(cut->top, 0u);
  EXPECT_FALSE(plan_merkle_cut(claim, 0));
  ++claim.sibling_count;
  EXPECT_FALSE(plan_merkle_cut(claim, 3));
  --claim.sibling_count;
  claim.positions[1] = claim.positions[0];
  EXPECT_FALSE(plan_merkle_cut(claim, 3));
  claim.positions[1] = claim.tree_size;
  EXPECT_FALSE(plan_merkle_cut(claim, 3));
}

TEST(GordieHoweMerkleCut, JointHashProofRejectsWrongPrivateEdge) {
  using P = param_sets::V2Params;
  using System = ConstraintSystem<SHA256, P::HashField>;
  examples::HashEnv<P> env;
  System sys("issued-path-test");
  auto &h = sys.domain(examples::domain_profile<P>(env.hf, env.rsh), "H");
  constexpr size_t depth = 3;
  MerklePathCircuit<P::HashField> circuit(h, 2, depth);
  auto compiled = compile(sys, examples::mac_profile<P>("issued-path-test"));
  std::vector<MerkleSubpath<SHA256>> paths;
  for (std::vector<size_t> positions : {std::vector<size_t>{0, 14},
                                        std::vector<size_t>{9, 25}}) {
    auto claim = opening(31, std::move(positions));
    auto cut = plan_merkle_cut(claim, depth);
    ASSERT_TRUE(cut && cut->top);
    std::vector<Word> literal;
    paths.push_back(split_merkle_path(claim, *cut, depth, literal));
  }
  System::Assignment st;
  circuit.set_statement(st, Word{}, paths);
  const auto prepared = compiled->prepare(st);
  SecureRandomEngine rng;
  for (bool valid : {true, false}) {
    if (!valid) paths[1].siblings[1].data[0] ^= 1;
    System::Assignment wit;
    circuit.set_witness(wit, paths);
    System::ProveOptions opt;
    opt.require_satisfied = valid;
    EXPECT_EQ(prepared.verify(prepared.prove(wit, rng, opt)), valid);
  }
}

}  // namespace
}  // namespace proofs::gordiehowe::folding
