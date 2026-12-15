// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include <array>
#include <cstdint>
#include <vector>

#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/folding/issued_wallet_h_block.h"
#include "gordiehowe/instances.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe {
namespace {

using Circuit = folding::SignedWalletHCircuit;
using Block = folding::IssuedWalletHBlock;

TEST(SignedWalletH, ProverMemory) {
  EXPECT_TRUE(Block::fits(256, 16));
  EXPECT_FALSE(Block::fits(256, 256));
  EXPECT_FALSE(Block::fits(1, 2));
  EXPECT_FALSE(Block::fits(1, 0));
  EXPECT_EQ(Block::projected_bytes(SIZE_MAX, SIZE_MAX), UINT64_MAX);
}

TEST(SignedWalletH, RebuildCanonicalColumns) {
  Circuit::F field;
  std::array<Circuit::Column, Circuit::kQueries> columns{};
  std::vector<Circuit::E> expected(Circuit::kQueries * Circuit::kSent);
  for (size_t i = 0; i < expected.size(); ++i) {
    const size_t j = i % Circuit::kQueries, row = i / Circuit::kQueries;
    columns[j][0] = j + 1;
    const auto x = row == 1 || i % 3 == 0 ? field.of_scalar(i) : field.of_scalar_field(2);
    field.to_bytes_field(columns[j].data() + Circuit::kNonce + 16 * (row + 2), x);
    expected[i] = x;
  }
  folding::WalletBytes wire;
  Block::append_columns(wire, columns);
  ReadBuffer in(wire);
  for (size_t i = 0; i < columns.size(); ++i) {
    ASSERT_TRUE(in.have(Circuit::kNonce));
    EXPECT_EQ(in.next(Circuit::kNonce)[0], i + 1);
  }
  std::vector<Circuit::E> decoded(expected.size());
  ASSERT_TRUE(ColumnRuns<Circuit::F>::read(decoded.data(), decoded.size(), field, in,
                                           ZkProof<Circuit::F, SHA256>::kMaxRun,
                                           ColumnCoding::kCanonical));
  EXPECT_EQ(in.remaining(), 0u);
  EXPECT_EQ(decoded, expected);
}

TEST(SignedWalletH, ChecksSolvedRowsSubfieldAndHashes) {
  using P = param_sets::V2Params;
  using System = ConstraintSystem<SHA256, Circuit::F>;
  examples::HashEnv<P> env;
  const auto& h = env.hf;
  System system("H-column-test");
  auto& domain = system.domain(examples::domain_profile<P>(env.hf, env.rsh), "H");
  Circuit circuit(domain, 2);
  const auto compiled = compile(system, examples::mac_profile<P>("H-column-test"));
  std::array<Circuit::Column, 2> columns{};
  std::array<Circuit::Opening, 2> openings{};
  auto digest = [&](size_t i) {
    SHA256 hash;
    hash.Update(&kMerkleLeafTag, 1);
    hash.Update(columns[i].data(), columns[i].size());
    hash.DigestData(openings[i].digest.data);
  };
  for (size_t i = 0; i < columns.size(); ++i) {
    columns[i][1] = i + 1;
    auto* words = columns[i].data() + Circuit::kNonce;
    const auto f = h.of_scalar_field(3 + i), r = h.of_scalar_field(5 + i), u = h.of_scalar(9 + i);
    h.to_bytes_field(words, f);
    h.to_bytes_field(words + 16, r);
    h.to_bytes_field(words + 32, u);
    h.to_bytes_field(words + 48, h.of_scalar(123));
    auto& x = openings[i];
    x.coeff[0] = h.of_scalar(42);
    x.beta[0] = h.of_scalar(23);
    x.beta[1] = h.of_scalar(7);
    x.r_target = h.addf(r, h.mulf(u, x.coeff[0]));
    x.f_target = h.addf(f, h.addf(h.mulf(r, x.beta[0]), h.mulf(u, x.beta[1])));
    digest(i);
  }
  Circuit::Digest ctx{};
  ctx.data[2] = 1;
  SecureRandomEngine rng;
  auto prep = [&] { return compiled->prepare(circuit.statement(ctx, openings)); };
  const auto proof = prep().prove(circuit.witness(columns), rng);
  ASSERT_TRUE(prep().verify(proof));
  ctx.data[3] ^= 1;
  EXPECT_FALSE(prep().verify(proof));
  ctx.data[3] ^= 1;

  // A verifier must reject even when a prover deliberately bypasses
  // its local satisfaction check and commits to the modified columns.
  auto rejects = [&] {
    System::ProveOptions options;
    options.require_satisfied = false;
    auto current = prep();
    auto bad = current.prove(circuit.witness(columns), rng, options);
    EXPECT_FALSE(current.verify(bad));
  };
  h.add(openings[0].r_target, h.one());
  rejects();
  h.add(openings[0].r_target, h.one());
  h.add(openings[1].f_target, h.one());
  rejects();
  h.add(openings[1].f_target, h.one());
  columns[1][17] ^= 1;
  rejects();
  // Satisfy both affine rows and the new hash. Only the subfield
  // predicate can reject the second sent word in this example.
  ASSERT_FALSE(h.in_subfield(h.of_scalar_field(2)));
  h.to_bytes_field(columns[1].data() + Circuit::kNonce + 48, h.of_scalar_field(2));
  digest(1);
  rejects();
}

}  // namespace
}  // namespace proofs::gordiehowe
