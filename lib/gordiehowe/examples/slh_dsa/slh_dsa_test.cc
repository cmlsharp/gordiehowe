// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The SLH-DSA proof of possession (slh_dsa.h): the verification program
// against OpenSSL's signatures, the constrained SHA-256 against OpenSSL's,
// the WOTS+ chains at every kind of digit, and the whole proof.

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/slh_dsa/slh_dsa.h"
#include "gordiehowe/examples/slh_dsa/slh_dsa_testing.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples::slh_dsa::support {
namespace {

using V2 = param_sets::V2Params;

// Offsets of the signature's parts: the randomizer, the first FORS secret
// and its path, the first WOTS+ block, the first layer's authentication
// path and the last layer's last byte.
std::vector<size_t> signature_offsets(const Parameters &p) {
  return {0,
          p.n,
          2 * p.n,
          p.front_bytes(),
          p.front_bytes() + p.chains() * p.n,
          p.sig_bytes() - 1};
}

// The compressions or permutations of a 32-byte message under a short
// context.
size_t expected_blocks(const Parameters &p) { return p.sha2() ? 3999 : 3959; }

class SLHDSA : public ::testing::TestWithParam<Parameters> {};
INSTANTIATE_TEST_SUITE_P(Sets, SLHDSA, ::testing::ValuesIn(kParameterSets),
                         [](const auto &i) {
                           return std::string(i.param.sha2() ? "Sha2_128s"
                                                             : "Shake_128s");
                         });

TEST_P(SLHDSA, ProgramAgainstOpenSSL) {
  const Parameters &p = GetParam();
  const Instance ex = signed_example(p, counting_bytes(32), {0, 3, 255});
  size_t blocks = 0;
  EXPECT_TRUE(verifies(p, ex, &blocks));
  EXPECT_EQ(blocks, expected_blocks(p));
  // The other family's hashes reject it.
  EXPECT_FALSE(verifies(p.sha2() ? kShake_128s : kSha2_128s, ex));
  for (const size_t at : signature_offsets(p)) {
    Instance bad = ex;
    bad.sig[at] ^= 0x42;
    EXPECT_FALSE(verifies(p, bad)) << at;
  }
  Instance bad = ex;
  bad.msg[0] ^= 1;
  EXPECT_FALSE(verifies(p, bad));
  bad = ex;
  bad.ctx[1] ^= 1;
  EXPECT_FALSE(verifies(p, bad));
  for (const size_t at : {size_t{0}, ex.pk.size() - 1}) {
    bad = ex;
    bad.pk[at] ^= 1;
    EXPECT_FALSE(verifies(p, bad)) << at;
  }
}

TEST_P(SLHDSA, ProgramAtOtherLengths) {
  const Parameters &p = GetParam();
  EXPECT_TRUE(verifies(p, signed_example(p, {}, {})));
  Instance in = signed_example(p, Bytes(83, 0x3c), Bytes(255, 0x95));
  EXPECT_TRUE(verifies(p, in));
  in.ctx.push_back(0);
  EXPECT_THROW(verifies(p, in), std::invalid_argument);
}

TEST(SLHDSAParameters, ByName) {
  for (const Parameters &p : kParameterSets) EXPECT_EQ(parameters(p.name).tag, p.tag);
  EXPECT_THROW(parameters("SLH-DSA-SHA2-128f"), std::invalid_argument);
}

// A digest from the IV, one continued from a public first block, and three
// one-block digests continued from it, each equal to a public value.
TEST(SLHDSASha256, ConstrainedAgainstOpenSSL) {
  const Env<V2> env;
  const auto &field = env.hf;
  using F = V2::HashField;
  using Sys = Env<V2>::Sys;
  using Bits = Expr<F, Bit>;
  const Parameters &p = kSha2_128s;
  Sys system("slh-dsa-sha256");
  auto &h = Possession<V2>::declare_domain(system, env);
  Circuit<F> op(h, "slh", Hash::kSha2);
  Bytes m(132), first(64);
  for (size_t i = 0; i < m.size(); ++i) m[i] = uint8_t(17 * i + 91);
  for (size_t i = 0; i < first.size(); ++i) first[i] = uint8_t(3 * i + 33);
  const auto message = h.priv(Bit{}, "message", 8 * m.size());
  const auto prefix = h.pub(Bit{}, "prefix", 8 * first.size());
  Sys::Assignment statement, witness;
  statement.set(prefix, input_bits(field, first));
  witness.set(message, input_bits(field, m));
  std::vector<Ref<F, Bit, Public>> expected;
  std::vector<Bytes> digests;
  Host host;
  const BitString host_prefix = host.bytes(first);
  auto expect_digest = [&](const Bits &out, Bytes digest) {
    const std::string i = std::to_string(expected.size());
    expected.push_back(h.pub(Bit{}, "digest." + i, 8 * digest.size()));
    assert_equal(out, expected.back(), "check." + i);
    statement.set(expected.back(), input_bits(field, digest));
    digests.push_back(std::move(digest));
  };
  expect_digest(op.sha256(message, nullptr),
                host.sha256(host.bytes(m), nullptr).packed());
  const Bits state = op.seed_block(Bits(prefix));
  expect_digest(op.sha256(message, &state),
                host.sha256(host.bytes(m), &host_prefix).packed());
  std::vector<Bits> suffixes;
  std::vector<BitString> host_suffixes;
  for (const size_t at : {0, 1, 94}) {
    suffixes.push_back(Bits(message).slice(8 * at, 8 * (at + 38)));
    host_suffixes.push_back(host.bytes(m).slice(8 * at, 8 * (at + 38)));
  }
  const auto batch = op.short_hashes(suffixes, state, 16);
  const auto host_batch = host.short_hashes(host_suffixes, host_prefix, 16);
  for (size_t i = 0; i < batch.size(); ++i)
    expect_digest(batch[i], host_batch[i].packed());

  const auto compiled = compile(system, compile_profile<V2>(p));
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

// Chains at the digits 0 (all 15 steps), 6 and 15 (none), with their ends
// public, against the program on plain bits.
TEST_P(SLHDSA, ChainsAtPrivateDigits) {
  const Parameters &p = GetParam();
  const Env<V2> env;
  const auto &field = env.hf;
  using F = V2::HashField;
  using Sys = Env<V2>::Sys;
  using Bits = Expr<F, Bit>;
  const size_t n = p.n;
  const std::vector<uint8_t> values = {0, 6, 15};
  // PK.seed and the chain address without its last two words.
  const Bytes address(n + 24, 0x19);

  Sys system("slh-dsa-wots-chains");
  auto &h = Possession<V2>::declare_domain(system, env);
  const auto addr = h.pub(Bit{}, "seed-and-address", 8 * address.size());
  Circuit<F> op(h, "slh", p.hash);
  Verification<Circuit<F>> program(op, p);
  Host host;
  Verification<Host> host_program(host, p);
  Sys::Assignment statement, witness;
  statement.set(addr, input_bits(field, address));
  std::vector<Bits> blocks, digits;
  std::vector<BitString> host_blocks, host_digits;
  for (size_t i = 0; i < values.size(); ++i) {
    const std::string nm = std::to_string(i);
    const auto block = h.priv(Bit{}, "block." + nm, 8 * n);
    const auto digit = h.priv(Bit{}, "digit." + nm, 4);
    const Bytes value(n, uint8_t(0x53 + i));
    auto digit_bits = input_bits(field, Bytes{values[i]});
    digit_bits.resize(4);
    witness.set(block, input_bits(field, value));
    witness.set(digit, std::move(digit_bits));
    blocks.push_back(Bits(block));
    digits.push_back(Bits(digit));
    host_blocks.push_back(host.bytes(value));
    host_digits.push_back(host.bytes({values[i]}).slice(0, 4));
  }
  program.start_seed(Bits(addr).slice(0, 8 * n));
  host_program.start_seed(host.bytes(address).slice(0, 8 * n));
  const auto ends = program.chains(Bits(addr), blocks, digits);
  const auto host_ends =
      host_program.chains(host.bytes(address), host_blocks, host_digits);
  // Digit 15's end is its block, and digit 0's is 15 hashes away.
  EXPECT_EQ(host_ends[2].v, host_blocks[2].v);
  EXPECT_NE(host_ends[0].v, host_blocks[0].v);
  std::vector<Ref<F, Bit, Public>> expected;
  for (size_t i = 0; i < ends.size(); ++i) {
    expected.push_back(h.pub(Bit{}, "end." + std::to_string(i), 8 * n));
    assert_equal(ends[i], expected[i], "check." + std::to_string(i));
    statement.set(expected[i], input_bits(field, host_ends[i].packed()));
  }

  const auto compiled = compile(system, compile_profile<V2>(p));
  const auto prep = compiled->prepare(statement);
  SecureRandomEngine rng;
  auto proof = prep.prove(witness, rng);
  ASSERT_TRUE(prep.verify(proof));
  for (size_t i = 0; i < expected.size(); ++i) {
    auto wrong = statement;
    Bytes end = host_ends[i].packed();
    end.back() ^= 1;
    wrong.set(expected[i], input_bits(field, end));
    EXPECT_FALSE(compiled->prepare(wrong).verify(proof)) << i;
  }
}

// The whole proof: a valid signature is accepted; a proof is rejected under
// another key or context, with a changed byte and truncated, and so is the
// proof of a prover whose signature or message is wrong.
TEST_P(SLHDSA, ProofOfPossession) {
  const Parameters &p = GetParam();
  const Instance in = signed_example(p, counting_bytes(32), {7, 0});
  const Env<V2> env;
  Possession<V2> t(env, in.msg.size(), in.ctx.size(), p);
  EXPECT_EQ(t.blocks, expected_blocks(p));
  EXPECT_THROW(t.statement(Bytes(p.key_bytes() - 1), in.ctx), std::invalid_argument);
  EXPECT_THROW(t.statement(in.pk, {}), std::invalid_argument);
  EXPECT_THROW(t.witness(Bytes(p.sig_bytes() - 1), in.msg), std::invalid_argument);
  EXPECT_THROW(t.witness(in.sig, Bytes(31)), std::invalid_argument);

  const auto compiled = compile(t.system, compile_profile<V2>(p));
  const auto prep = compiled->prepare(t.statement(in.pk, in.ctx));
  SecureRandomEngine rng;
  const auto proof = prep.prove(t.witness(in.sig, in.msg), rng);
  ASSERT_TRUE(prep.verify(proof));

  for (const size_t at : {size_t{0}, p.n, 2 * p.n - 1}) {
    Bytes pk = in.pk;
    pk[at] ^= 1;
    EXPECT_FALSE(compiled->prepare(t.statement(pk, in.ctx)).verify(proof)) << at;
  }
  EXPECT_FALSE(compiled->prepare(t.statement(in.pk, Bytes{7, 1})).verify(proof));
  for (const size_t at :
       {size_t{0}, proof.size() / 3, proof.size() / 2, proof.size() - 1}) {
    auto bad = proof;
    bad[at] ^= 1;
    EXPECT_FALSE(prep.verify(bad)) << at;
  }
  auto truncated = proof;
  truncated.pop_back();
  EXPECT_FALSE(prep.verify(truncated));

  for (const size_t at : signature_offsets(p)) {
    Bytes sig = in.sig;
    sig[at] ^= 1;
    EXPECT_FALSE(prep.verify(prep.prove(t.witness(sig, in.msg), rng))) << at;
  }
  Bytes msg = in.msg;
  msg[0] ^= 1;
  EXPECT_FALSE(prep.verify(prep.prove(t.witness(in.sig, msg), rng)));
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::slh_dsa::support
