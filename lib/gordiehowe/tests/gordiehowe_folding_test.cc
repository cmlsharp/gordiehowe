// SPDX-License-Identifier: Apache-2.0

#include <algorithm>
#include <cstdint>
#include <span>
#include <vector>

#include "gordiehowe/examples/sha256/sha256_preimage.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/folding/disclosed_child.h"
#include "gordiehowe/folding/lane_batch.h"
#include "gordiehowe/folding/shared_map.h"
#include "gordiehowe/instances.h"
#include "gordiehowe/tests/gordiehowe_sha256_test.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe {
namespace {

template <class P>
void check_folded_witnesses() {
  using F = typename P::HashField;
  using System = ConstraintSystem<typename P::ProtocolHash, F>;
  examples::HashEnv<P> env;
  System system{"folded-witness-test"};
  auto &domain =
      system.domain(examples::domain_profile<P>(env.hf, env.rsh), "H");
  auto declare = [&](const Scope &scope) {
    return examples::sha256_preimage::sha256_preimage(
        scope, domain, 3, lib::sha256::Sha256Mode::kBatched);
  };
  EXPECT_THROW(folding::fold_instances(system, "empty", 0, declare),
               CompileError);
  auto lanes = folding::fold_instances(system, "batch", 3, declare);
  const auto circuit =
      compile(system, examples::mac_profile<P>("folded-witness-test"));
  auto bits = [&](const std::vector<uint8_t> &bytes) {
    std::vector<typename F::Elt> result;
    for (uint8_t b : bytes)
      for (unsigned i = 0; i < 8; ++i)
        result.push_back((b >> i) & 1 ? env.hf.one() : env.hf.zero());
    return result;
  };
  typename System::Assignment statement, reversed, witness;
  for (size_t i = 0; i < lanes.size(); ++i) {
    const std::vector<uint8_t> msg = {static_cast<uint8_t>(i), 42, 99};
    const auto digest = bits(openssl_sha256(msg));
    witness.set(lanes[i].witness.message, bits(msg));
    statement.set(lanes[i].statement.digest, digest);
    reversed.set(lanes[lanes.size() - 1 - i].statement.digest, digest);
  }
  SecureRandomEngine rng;
  auto prepared = circuit->prepare(statement);
  auto proof = prepared.prove(witness, rng);
  EXPECT_TRUE(prepared.verify(proof));
  EXPECT_FALSE(circuit->prepare(reversed).verify(proof));
  proof.back() ^= 1;
  EXPECT_FALSE(prepared.verify(proof));
}

TEST(GordieHoweFolding, V1FreshWitnesses) {
  check_folded_witnesses<param_sets::ROMParams>();
}
TEST(GordieHoweFolding, V2FreshWitnesses) {
  check_folded_witnesses<param_sets::V2Params>();
}

template <class P>
void check_committed_site(size_t lanes) {
  using F = typename P::HashField;
  using Elt = typename F::Elt;
  using System = ConstraintSystem<typename P::ProtocolHash, F>;
  examples::HashEnv<P> env;
  System system{"shared-rs-test"};
  auto &domain =
      system.domain(examples::domain_profile<P>(env.hf, env.rsh), "H");
  constexpr size_t k = 3, n = 7;
  auto x = domain.priv(Field{}, "map-input", lanes * k);
  auto y = domain.priv(Field{}, "map-output", lanes * n);
  auto public_y = domain.pub(Field{}, "bound-output", lanes * n);
  assert_equal(y, public_y, "use-output");
  LCH14ReedSolomon<F> rs(k, n, env.hf);
  std::vector<Elt> matrix(k * n);
  for (size_t j = 0; j < k; ++j) {
    std::vector<Elt> basis(n, env.hf.zero());
    basis[j] = env.hf.one();
    rs.interpolate(basis.data());
    for (size_t i = 0; i < n; ++i) matrix[i * k + j] = basis[i];
  }
  folding::assert_shared_map(system, domain, "site", lanes, x, y, matrix);
  auto circuit = compile(system, examples::mac_profile<P>("shared-rs-test"));
  std::vector<Elt> in, out;
  for (size_t a = 0; a < lanes; ++a) {
    std::vector<Elt> row(n);
    for (size_t j = 0; j < k; ++j) row[j] = env.hf.of_scalar(11 * a + j + 3);
    in.insert(in.end(), row.begin(), row.begin() + k);
    rs.interpolate(row.data());
    out.insert(out.end(), row.begin(), row.end());
  }
  SecureRandomEngine rng;
  for (bool valid : {true, false}) {
    if (!valid) env.hf.add(out.back(), env.hf.one());
    typename System::Assignment statement, witness;
    statement.set(public_y, out);
    witness.set(x, in).set(y, out);
    auto prepared = circuit->prepare(statement);
    typename System::ProveOptions options;
    options.require_satisfied = valid;
    EXPECT_EQ(valid, prepared.verify(prepared.prove(witness, rng, options)));
  }
}

TEST(GordieHoweFolding, V1CommittedMap) {
  check_committed_site<param_sets::ROMParams>(3);
}
TEST(GordieHoweFolding, V2CommittedMap) {
  check_committed_site<param_sets::V2Params>(3);
}
TEST(GordieHoweFolding, SingleCommittedMap) {
  check_committed_site<param_sets::V2Params>(1);
}

template <class F, class Hash>
void check_row_switch() {
  using Elt = typename F::Elt;
  using Prover = folding::PublicRowCommitment<F, Hash>;
  F field;
  BasicDigest<Hash> block{};
  constexpr folding::RowShape shape{3, 5, 17, 6};
  std::vector<std::vector<Elt>> messages(shape.rows,
                                         std::vector<Elt>(shape.message));
  for (size_t i = 0; i < shape.rows; ++i)
    for (size_t j = 0; j < shape.message; ++j)
      messages[i][j] = field.of_scalar(3 + 11 * i + j * j);
  auto parent = Prover::commit(field, shape, messages);
  ASSERT_TRUE(parent);
  auto opening = parent->open(field, block, 13);
  ASSERT_TRUE(opening);
  auto wire = opening->bytes(field);
  auto verify = [&](std::span<const uint8_t> bytes) {
    return folding::verify_disclosed_child_bytes(field, shape, block, 13,
                                                 parent->root(), bytes);
  };
  EXPECT_TRUE(verify(wire));
  EXPECT_FALSE(folding::verify_disclosed_child_bytes(field, shape, block, 14,
                                                     parent->root(), wire));
  auto wrong_root = parent->root();
  wrong_root.data[0] ^= 1;
  EXPECT_FALSE(folding::verify_disclosed_child_bytes(field, shape, block, 13,
                                                     wrong_root, wire));
  auto wrong_block = block;
  wrong_block.data[0] ^= 1;
  EXPECT_FALSE(folding::verify_disclosed_child_bytes(field, shape, wrong_block,
                                                     13, parent->root(), wire));
  for (size_t pos : {size_t{0}, shape.message * F::kBytes, wire.size() - 1}) {
    wire[pos] ^= 1;
    EXPECT_FALSE(verify(wire));
    wire[pos] ^= 1;
  }
  EXPECT_FALSE(verify(std::span(wire).first(wire.size() - 1)));
  wire.insert(wire.end(), Hash::kDigestSize, 0);
  EXPECT_FALSE(verify(wire));
  std::swap(opening->columns[0], opening->columns[1]);
  EXPECT_FALSE(folding::verify_disclosed_child(field, shape, block, 13,
                                               parent->root(), *opening));
  EXPECT_FALSE(Prover::commit(field, {3, 5, 17, 18}, messages));
  EXPECT_FALSE(Prover::commit(field, {3, 5, 65537, 1}, messages));
  EXPECT_FALSE(Prover::commit(field, {3, 6, 17, 1}, messages));

  const folding::RowShape all{3, 5, 17, 17};
  auto full = Prover::commit(field, all, messages);
  ASSERT_TRUE(full);
  auto all_columns = full->open(field, block, 13);
  ASSERT_TRUE(all_columns);
  EXPECT_TRUE(all_columns->siblings.empty());
  EXPECT_TRUE(folding::verify_disclosed_child_bytes(
      field, all, block, 13, full->root(), all_columns->bytes(field)));

  // The base case with one row and one column has no siblings or lane
  // challenge.
  std::vector<std::vector<Elt>> one{{field.one()}};
  constexpr folding::RowShape base{1, 1, 1, 1};
  auto single = Prover::commit(field, base, one);
  ASSERT_TRUE(single);
  auto leaf = single->open(field, block, 3);
  ASSERT_TRUE(leaf);
  EXPECT_EQ(leaf->child, one[0]);
  EXPECT_TRUE(leaf->siblings.empty());
  EXPECT_TRUE(folding::verify_disclosed_child_bytes(
      field, base, block, 3, single->root(), leaf->bytes(field)));
}

TEST(GordieHoweFolding, DisclosedChildSHA256) {
  check_row_switch<GF2_128<>, SHA256>();
}
TEST(GordieHoweFolding, DisclosedChildSHA384) {
  check_row_switch<GF2_256<>, SHA384>();
}

}  // namespace
}  // namespace proofs::gordiehowe
