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
  for (size_t offset : {size_t(0), kShake128s.n, 2 * kShake128s.n, kShake128s.front_bytes(),
                        kShake128s.sig_bytes() - 1}) {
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

TEST(SlhDsa, AllFipsParameterSetsAgainstOpenSSL) {
  const size_t expected_sizes[] = {7856, 17088, 16224, 35664, 29792, 49856};
  for (size_t i = 0; i < kSizes.size(); ++i) {
    for (bool sha2 : {false, true}) {
      auto p = kSizes[i];
      p.sha2 = sha2;
      SCOPED_TRACE(p.name());
      EXPECT_EQ(parameters(p.name()).sig_bytes(), expected_sizes[i]);
      auto ex = signed_example(Bytes(32, 0x39), {0, 255}, p);
      const size_t shake_counts[] = {3959, 11963, 5748, 17421, 8577, 17802};
      const size_t sha2_counts[] = {3999, 12082, 5752, 17425, 8590, 17825};
      size_t blocks;
      ASSERT_TRUE(verifies(ex, &blocks, p));
      EXPECT_EQ(blocks, sha2 ? sha2_counts[i] : shake_counts[i]);
      auto other_family = p;
      other_family.sha2 = !p.sha2;
      EXPECT_FALSE(verifies(ex, nullptr, other_family));
      for (size_t off : {size_t(0), p.n, p.front_bytes(), p.front_bytes() + p.chains() * p.n,
                         p.sig_bytes() - 1}) {
        ex.sig[off] ^= 1;
        EXPECT_FALSE(verifies(ex, nullptr, p)) << off;
        ex.sig[off] ^= 1;
      }
      ex.pk[0] ^= 1;
      EXPECT_FALSE(verifies(ex, nullptr, p));
      ex.pk[0] ^= 1;
      ex.msg[0] ^= 1;
      EXPECT_FALSE(verifies(ex, nullptr, p));
      ex.msg[0] ^= 1;
      ex.ctx[0] ^= 1;
      EXPECT_FALSE(verifies(ex, nullptr, p));
    }
  }
}

TEST(SlhDsa, ConstrainedSha2BlocksAgainstEVP) {
  using P = param_sets::V2Params;
  using F = P::HashField;
  using Sys = ConstraintSystem<P::ProtocolHash, F>;
  using Bits = Expr<F, Bit>;
  F field;
  LCH14ReedSolomonFactory<F> rs(field);
  Sys system("slh-sha2-check");
  auto &h = system.domain(domain_profile<P>(field, rs), "H");
  Circuit<F> op(h);
  Bytes m(132), seed(128);
  for (size_t i = 0; i < m.size(); ++i) m[i] = uint8_t(17 * i + 91);
  for (size_t i = 0; i < seed.size(); ++i) seed[i] = uint8_t(3 * i + 33);
  const auto message = h.priv(Bit{}, "message", 8 * m.size());
  const auto prefix = h.pub(Bit{}, "prefix", 8 * seed.size());
  Sys::Assignment statement, witness;
  statement.set(prefix, input_bits(field, seed));
  witness.set(message, input_bits(field, m));
  std::vector<Ref<F, Bit, Public>> expected;
  std::vector<Bytes> digests;
  Host host;
  for (bool wide : {false, true}) {
    const size_t block = wide ? 128 : 64;
    const auto prefix_bits = Bits(prefix).slice(0, 8 * block);
    const auto state = op.seed_block(prefix_bits, wide);
    const auto host_prefix = host.bytes(Bytes(seed.begin(), seed.begin() + block));
    for (bool use_prefix : {false, true}) {
      const std::string name = std::string(wide ? "512" : "256") + (use_prefix ? "-seed" : "");
      const auto out = op.sha2(message, wide, use_prefix ? &state : nullptr);
      expected.push_back(h.pub(Bit{}, "digest-" + name, wide ? 512 : 256));
      assert_equal(out, expected.back(), "check-" + name);
      digests.push_back(
          host.sha2(host.bytes(m), wide, use_prefix ? &host_prefix : nullptr).packed());
      statement.set(expected.back(), input_bits(field, digests.back()));
    }
  }
  const auto common = op.seed_block(Bits(prefix).slice(0, 512), false);
  const auto reference_seed = host.bytes(Bytes(seed.begin(), seed.begin() + 64));
  const std::vector<Bits> suffixes{Bits(message).slice(0, 304), Bits(message).slice(8, 312),
                                   Bits(message).slice(752, 1056)};
  const auto batch = op.short_hashes(suffixes, common, 16);
  const size_t offsets[] = {0, 1, 94};
  for (size_t i = 0; i < batch.size(); ++i) {
    const auto off = offsets[i];
    const auto inp = host.bytes(Bytes(m.begin() + off, m.begin() + off + 38));
    auto digest = host.sha2(inp, false, &reference_seed).packed();
    digest.resize(16);
    digests.push_back(std::move(digest));
    expected.push_back(h.pub(Bit{}, "wots-digest-" + std::to_string(i), 128));
    assert_equal(batch[i], expected.back(), "wots-check-" + std::to_string(i));
    statement.set(expected.back(), input_bits(field, digests.back()));
  }
  const auto compiled = compile(system);
  const auto prep = compiled->prepare(statement);
  SecureRandomEngine rng;
  const auto proof = prep.prove(witness, rng);
  ASSERT_TRUE(prep.verify(proof));
  for (size_t i = 0; i < expected.size(); ++i) {
    auto wrong = statement;
    digests[i][0] ^= 1;
    wrong.set(expected[i], input_bits(field, digests[i]));
    EXPECT_FALSE(compiled->prepare(wrong).verify(proof)) << i;
  }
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
void full_signature(Parameters p, size_t compressions) {
  const auto in = signed_example(Bytes(32, 0x29), {7, 0}, p);
  Possession<param_sets::V2Params> t(in.msg.size(), in.ctx.size(), true, p);
  EXPECT_EQ(t.permutations, compressions);
  EXPECT_THROW(t.statement(Bytes(p.key_bytes() - 1), in.ctx, in.msg), std::invalid_argument);
  EXPECT_THROW(t.statement(in.pk, {}, in.msg), std::invalid_argument);
  EXPECT_THROW(t.witness(Bytes(p.sig_bytes() - 1)), std::invalid_argument);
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

TEST(SlhDsa, DISABLED_FullSignatureProof) { full_signature(kShake128s, 3959); }

TEST(SlhDsa, DISABLED_FullSha2SignatureProof) {
  full_signature(parameters("SLH-DSA-SHA2-128s"), 3999);
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::slh_dsa::test
