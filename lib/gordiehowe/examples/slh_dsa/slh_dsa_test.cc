// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include "gordiehowe/examples/slh_dsa/chain_testing.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples::slh_dsa::test {
namespace {

TEST(SlhDsa, PureVerificationAgainstOpenSSL) {
  const Instance ex = signed_example(Bytes(32, 0x29), {0, 3, 255});
  size_t permutations;
  EXPECT_TRUE(verifies(ex, &permutations));
  EXPECT_EQ(permutations, 3959u);
  for (size_t offset : {size_t(0), kN, 2 * kN, (1 + kK * (1 + kA)) * kN, kSigBytes - 1}) {
    auto bad = ex;
    bad.sig[offset] ^= 0x42;
    EXPECT_FALSE(verifies(bad)) << offset;
  }
  auto bad = ex;
  bad.msg[0] ^= 1;
  EXPECT_FALSE(verifies(bad));
  bad = ex;
  bad.ctx[1] ^= 1;
  EXPECT_FALSE(verifies(bad));
  bad = ex;
  bad.pk[0] ^= 1;
  EXPECT_FALSE(verifies(bad));
  bad = ex;
  bad.pk.back() ^= 1;
  EXPECT_FALSE(verifies(bad));
}

TEST(SlhDsa, EmptyMessageAndLongContext) {
  auto in = signed_example({}, {});
  EXPECT_TRUE(verifies(in));
  in = signed_example(Bytes(83, 0x3c), Bytes(255, 0x95));
  size_t n;
  EXPECT_TRUE(verifies(in, &n));
  EXPECT_EQ(n, 3961u);
  in.ctx.push_back(0);
  EXPECT_THROW(verifies(in), std::invalid_argument);
}

TEST(SlhDsa, PrivateDigitWotsProof) {
  ChainExample<param_sets::V2Params> t;
  auto c = compile(t.system);
  SecureRandomEngine rng;
  for (unsigned d : {0, 6, 15}) {
    t.start = d;
    auto st = t.statement();
    auto prep = c->prepare(st);
    auto proof = prep.prove(t.witness(), rng);
    EXPECT_TRUE(prep.verify(proof)) << d;
    auto wrong = chain_end(t.addr, t.signature, d);
    wrong.back() ^= 1;
    st.set(t.endpoint, input_bits(t.field, wrong));
    EXPECT_FALSE(c->prepare(st).verify(proof));
    proof.back() ^= 1;
    EXPECT_FALSE(prep.verify(proof));
  }
}

// A full system currently peaks around 10 GiB during setup. Run this
// explicit integration test on its own to avoid competing with parallel CTest jobs.
TEST(SlhDsa, DISABLED_FullSignatureProof) {
  const auto in = signed_example(Bytes(32, 0x29), {7, 0});
  Possession<param_sets::V2Params> t(in.msg.size(), in.ctx.size(), true);
  EXPECT_EQ(t.permutations, 3959u);
  auto cs = compile(t.system);
  auto prep = cs->prepare(t.statement(in.pk, in.ctx, in.msg));
  SecureRandomEngine rng;
  auto proof = prep.prove(t.witness(in.sig), rng);
  ASSERT_TRUE(prep.verify(proof));
  auto wrong = in;
  wrong.pk.back() ^= 1;
  EXPECT_FALSE(cs->prepare(t.statement(wrong.pk, in.ctx, in.msg)).verify(proof));
  wrong.ctx[0] ^= 1;
  EXPECT_FALSE(cs->prepare(t.statement(in.pk, wrong.ctx, in.msg)).verify(proof));
  wrong.msg[0] ^= 1;
  EXPECT_FALSE(cs->prepare(t.statement(in.pk, in.ctx, wrong.msg)).verify(proof));
  proof.back() ^= 1;
  EXPECT_FALSE(prep.verify(proof));
  wrong.sig.back() ^= 1;
  EXPECT_FALSE(prep.verify(prep.prove(t.witness(wrong.sig), rng)));
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::slh_dsa::test
