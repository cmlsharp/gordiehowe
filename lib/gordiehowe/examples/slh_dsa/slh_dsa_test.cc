// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include "gordiehowe/examples/slh_dsa/chain_testing.h"
#include "gordiehowe/examples/slh_dsa/layer_testing.h"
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

TEST(SlhDsa, BoundedSuitesAgainstOpenSSL) {
  const size_t f_per_layer[] = {393, 543, 693};
  for (auto p : kSizes) {
    size_t calls = 0;
    for (size_t j = 0; j < 15; ++j) calls += wots_capacity(p, j);
    ASSERT_EQ(calls, f_per_layer[(p.n - 16) / 8]);
    for (bool sha2 : {false, true}) {
      p.sha2 = sha2;
      SCOPED_TRACE(p.name());
      for (size_t trial = 1;; ++trial) {
        auto ex = signed_example(Bytes(32, 0x17), {0, 255}, p);
        size_t full_count, fast_count;
        ASSERT_TRUE(verifies(ex, &full_count, p));
        bool eligible;
        const bool accepted = verifies(ex, &fast_count, p, WotsSchedule::Bounded, &eligible);
        ASSERT_EQ(accepted, eligible);
        EXPECT_EQ(full_count - fast_count, p.d * (15 * p.chains() - calls));
        if (eligible) {
          ex.sig.back() ^= 1;
          EXPECT_FALSE(verifies(ex, nullptr, p, WotsSchedule::Bounded));
          break;
        }
        ASSERT_LT(trial, 10u) << "no eligible signature in ten independent trials";
      }
    }
  }
}

TEST(SlhDsa, BoundedWotsPreservesChainAddressesAndOrder) {
  for (const size_t suite : {0u, 2u, 4u}) {
    const auto p = kSizes[suite];
    for (bool overflow : {false, true}) {
      Host host;
      std::vector<BitString> digits, blocks, expected;
      const auto step = [&](size_t j, const auto &label, const auto &input) {
        return host.shake(label.concat(host.bytes({uint8_t(j)})).concat(input), p.n);
      };
      for (size_t i = 0; i < p.chains(); ++i) {
        const size_t d = overflow ? 0 : (11 * i + 15) % 16;
        digits.push_back(host.bytes({uint8_t(d)}).slice(0, 4));
        blocks.push_back(host.bytes(Bytes(p.n, uint8_t(43 * i + 87))));
        auto next = blocks.back();
        for (size_t j = d; j < 15; ++j) next = step(j, host.bytes({uint8_t(i)}), next);
        expected.push_back(next);
      }
      const auto out = BoundedWots<Host>(host, p).run(digits, blocks,
          [&](size_t j, const auto &labels, const auto &inputs) {
            std::vector<BitString> values;
            for (size_t i = 0; i < inputs.size(); ++i)
              values.push_back(step(j, labels[i], inputs[i]));
            return values;
          });
      EXPECT_EQ(host.eligible, !overflow);
      if (!overflow)
        for (size_t i = 0; i < out.size(); ++i) EXPECT_EQ(out[i].v, expected[i].v);
    }
  }
}

// Compile an actual V2 SHAKE XMSS layer. With a zero starting root the
// 32 message digits all start at zero. Even the exact output of the truncated
// computation must be rejected because its first public capacity is 13.
TEST(SlhDsa, DISABLED_BoundedPrivateLayerRejectsOverflow) {
  using P = param_sets::V2Params;
  using Sys = ConstraintSystem<P::ProtocolHash, P::HashField>;
  constexpr auto p = kShake128s;
  constexpr auto bounded = WotsSchedule::Bounded;
  const auto in = benchmark_instance(p, Bytes(32, 0x25), bounded, true);
  LayerExample<P> layer(p, in, bounded, true);
  const auto compiled = compile(layer.system);
  const auto prep = compiled->prepare(layer.statement);
  SecureRandomEngine rng;
  const auto proof = prep.prove(layer.witness, rng);
  ASSERT_TRUE(prep.verify(proof));
  auto damaged = proof;
  damaged.back() ^= 1;
  EXPECT_FALSE(prep.verify(damaged));
  Host host;
  Verification<Host> ref(host, p, true, bounded);
  const auto pk = host.bytes(in.pk), sig = host.bytes(in.sig), msg = host.bytes(in.msg);
  auto first = ref.front(pk, sig.slice(0, 8 * p.front_bytes()), &msg, nullptr);
  const auto zeros = Bytes(p.n, 0);
  first.node = host.bytes(zeros);
  const auto output = ref.xmss(pk, host.bytes({0, 0, 0, 0}), first,
                               sig.slice(8 * p.front_bytes(), 8 * (p.front_bytes() + p.layer_bytes())));
  ASSERT_FALSE(host.eligible);
  layer.statement.set(layer.endpoint, input_bits(layer.field, output.node.packed()));
  layer.witness.set(layer.hidden_node, input_bits(layer.field, zeros));
  const auto bad = compiled->prepare(layer.statement);
  Sys::ProveOptions opts;
  opts.require_satisfied = false;
  const auto truncated = bad.prove(layer.witness, rng, opts);
  EXPECT_FALSE(bad.verify(truncated));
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

void check_private_wots(ShakePairs pairs) {
  ChainExample<param_sets::V2Params> t(kShake128s, true, pairs);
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

TEST(SlhDsa, PrivateDigitWotsProof) { check_private_wots({}); }

TEST(SlhDsa, QuarticPrivateDigitWotsProof) {
  check_private_wots(lib::keccak::PairMode::kParity);
  check_private_wots(lib::keccak::PairMode::kFull);
}

TEST(SlhDsa, QuarticShakeMultipleAbsorbsAndSqueezes) {
  using P = param_sets::V2Params;
  using F = P::HashField;
  using Sys = ConstraintSystem<P::ProtocolHash, F>;
  F field;
  LCH14ReedSolomonFactory<F> rs(field);
  const Bytes msg(137, 0xb6);
  Host reference;
  auto expected = reference.shake(reference.bytes(msg), 148).packed();
  for (auto mode : {lib::keccak::PairMode::kParity, lib::keccak::PairMode::kFull}) {
    Sys sys{"slh-quartic-shake"};
    auto &h = sys.domain(slh_domain_profile<P>(field, rs, mode), "H");
    const auto in = h.priv(Bit{}, "input", 8 * msg.size());
    const auto out = h.pub(Bit{}, "digest", 8 * expected.size());
    Circuit<F> op(h, "slh", mode);
    assert_equal(op.shake(in, expected.size()), out, "matches");
    ASSERT_EQ(op.permutations, 3u);
    Sys::Assignment statement, witness;
    statement.set(out, input_bits(field, expected));
    witness.set(in, input_bits(field, msg));
    auto compiled = compile(sys);
    auto prep = compiled->prepare(statement);
    SecureRandomEngine rng;
    auto proof = prep.prove(witness, rng);
    EXPECT_TRUE(prep.verify(proof));
    auto bad = expected;
    bad.back() ^= 1;
    statement.set(out, input_bits(field, bad));
    EXPECT_FALSE(compiled->prepare(statement).verify(proof));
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
