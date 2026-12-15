// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include "gordiehowe/examples/sqisign/native.h"

#include <cstdint>
#include <memory>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/shared/setup.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples::sqisign {
namespace {

TEST(SqisignNative, HostMontgomery) {
  const Fp326 f;
  std::mt19937_64 rng(324);
  for (size_t i = 0; i < 500; ++i) {
    Limbs a{}, b{};
    for (auto &x : a) x = rng();
    for (auto &x : b) x = rng();
    a.back() %= 48;
    b.back() %= 48;
    const auto x = f.to_montgomery(Fp326::N(a));
    const auto y = f.to_montgomery(Fp326::N(b));
    ASSERT_EQ(x.n, Fp326::N(fp::from_canonical(a).v));
    ASSERT_EQ(
        f.mulf(x, y).n,
        Fp326::N(fp::mul(fp::from_canonical(a), fp::from_canonical(b)).v));
  }
}

TEST(SqisignNative, IntegerEqualityRejectsOtherRepresentative) {
  using P = param_sets::V2Params;
  using Env = HashArithEnv<P, Fp326>;
  using Sys = Env::Sys;
  Env env;
  Sys sys("sqisign-integer-test");
  auto &a = sys.domain(domain_profile<P>(env.af, env.rsa.factory()), "A");
  const auto rx = r1cs::Radix::of(Native::kWidth);
  const auto pub = a.pub(Subfield{}, "public", Shape{1, rx.L});
  r1cs::Builder b(true, rx);
  const auto x = b.wire_raw({});
  const auto y = b.pub(fp::small(Native::kBase));
  const auto bit = b.bit(false);
  b.assert_int({{y, bit}}, x);
  Native n(a, std::make_shared<const r1cs::Tape>(b.take_tape()), pub);
  const auto compiled = compile(sys, mac_profile<P>("sqisign-integer-test"));
  Sys::Assignment statement;
  std::vector<Fp326::Elt> digits(rx.L, env.af.zero());
  digits[1] = env.af.one();
  statement.set(pub, digits);
  auto prep = compiled->prepare(statement);
  SecureRandomEngine rng;
  Sys::ProveOptions opts;
  opts.multithreaded = false;
  auto prove = [&](const r1cs::Values &v) {
    Sys::Assignment w;
    n.assign(w, env.af, v);
    return prep.prove(w, rng, opts);
  };
  auto proof = prove(b.values());
  EXPECT_TRUE(prep.verify(proof));
  proof[proof.size() / 2] ^= 1;
  EXPECT_FALSE(prep.verify(proof));

  // Replacing 0 with p passes the field equation and the digit range
  // checks. It must fail the low-digit equation even with a fresh carry.
  auto bad = b.values();
  for (size_t j = 0; j < rx.L; ++j)
    bad.digits[j] = r1cs::digit_of_limbs(rx, kP, j);
  opts.require_satisfied = false;
  const auto forged = prove(bad);
  EXPECT_FALSE(prep.verify(forged));

  // A valid nonzero integer with an invalid digit decomposition. All
  // equations hold, including the low-digit one. Only the digit range
  // distinguishes [base, 0] from [0, 1].
  auto noncanonical = b.values();
  noncanonical.bits[0] = 1;
  noncanonical.digits[1] = 1;
  EXPECT_TRUE(prep.verify(prove(noncanonical)));
  noncanonical.digits[0] = Native::kBase;
  noncanonical.digits[1] = 0;
  EXPECT_FALSE(prep.verify(prove(noncanonical)));

  // A field-valued carry can cancel p's low digits but lies outside
  // the carry range. The witness generator can refuse to convert
  // this large field element to a bounded integer before proving.
  const auto &f = env.af;
  const auto inv = f.invertf(f.of_scalar(Native::kB));
  const auto unrestricted = f.addf(f.of_scalar(Native::kOffset - 1), inv);
  Sys::Assignment unbounded;
  n.assign(unbounded, f, bad);
  unbounded.set(n.carries, std::vector<Fp326::Elt>{unrestricted});
  opts.tamper_unchecked = true;
  std::vector<uint8_t> forged_carry;
  try {
    forged_carry = prep.prove(unbounded, rng, opts);
  } catch (const std::runtime_error &e) {
    EXPECT_NE(std::string(e.what()).find("r1cs.carry.range"), std::string::npos);
    return;
  }
  EXPECT_FALSE(prep.verify(forged_carry));
}

TEST(SqisignEmulated, MultiplierEncoding) {
  for (unsigned w = 8; w <= 20; ++w) {
    for (size_t words : {3, 4}) {
      const r1cs::Multiplier m(r1cs::Radix::of(w), words);
      EXPECT_LE(m.digits() * w, 324);
      unsigned bit = 0;
      std::vector<bool> used(m.per_word * w);
      for (const auto &p : m.parts) {
        EXPECT_EQ(p.bit, bit);
        ASSERT_LE(p.shift + p.width, w);
        ASSERT_LT(p.digit, m.per_word);
        for (unsigned i = 0; i < p.width; ++i) {
          const size_t idx = p.digit * w + p.shift + i;
          EXPECT_FALSE(used[idx]);
          used[idx] = true;
        }
        EXPECT_LE(p.bit % 32 + p.width, 32);
        bit += p.width;
      }
      EXPECT_EQ(bit, 64);
    }
  }
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::sqisign
