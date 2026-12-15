// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include "algebra/fp326.h"

#include <array>
#include <cstdint>
#include <memory>
#include <random>

#include <openssl/bn.h>

#include "algebra/reed_solomon_fp326.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {

TEST(Fp326, CanonicalEncodingAndProducts) {
  const Fp326 f;
  using Bytes = std::array<uint8_t, Fp326::kBytes>;
  static_assert(Fp326::kBytes == 41 && Fp326::kSubFieldBytes == 41);
  Bytes p;
  p.fill(255);
  p.back() = 47;
  EXPECT_EQ(f.exact_bits_, 326);
  EXPECT_FALSE(f.of_bytes_field(p.data()));
  EXPECT_FALSE(f.of_bytes_subfield(p.data()));
  for (unsigned high : {48, 64, 128, 255}) {
    Bytes too_big{};
    too_big.back() = high;
    EXPECT_FALSE(f.of_bytes_field(too_big.data()));
    EXPECT_FALSE(f.of_bytes_subfield(too_big.data()));
  }
  Bytes last = p;
  --last[0];
  EXPECT_EQ(f.of_bytes_field(last.data()), f.mone());
  EXPECT_EQ(f.of_bytes_subfield(last.data()), f.mone());
  std::array<uint8_t, Fp326::N::kBytes> buf;
  for (bool sub : {false, true}) {
    buf.fill(0xa5);
    if (sub)
      f.to_bytes_subfield(buf.data(), f.mone());
    else
      f.to_bytes_field(buf.data(), f.mone());
    for (size_t i = 0; i < buf.size(); ++i)
      EXPECT_EQ(buf[i], i < last.size() ? last[i] : 0xa5);
  }
  EXPECT_EQ(f.mulf(f.mone(), f.mone()), f.one());

  std::unique_ptr<BN_CTX, decltype(&BN_CTX_free)> ctx(BN_CTX_new(),
                                                      BN_CTX_free);
  using Bn = std::unique_ptr<BIGNUM, decltype(&BN_free)>;
  Bn mod(BN_lebin2bn(p.data(), p.size(), nullptr), BN_free);
  Bn x(BN_new(), BN_free), y(BN_new(), BN_free), z(BN_new(), BN_free);
  std::mt19937_64 rng(326);
  auto draw = [&]() {
    Bytes a{};
    for (size_t i = 0; i < 40; ++i) a[i] = uint8_t(rng());
    a[40] = rng() % 48;
    return a;
  };
  auto acc = f.zero();
  Fp326::Accum dot{};
  for (size_t i = 0; i < 2048; ++i) {
    Bytes a = draw(), b = draw();
    if (i < 2) {
      a = p;
      --a[0];
      if (i == 0) b = a;
    }
    if (i == 2) b = {};
    ASSERT_TRUE(BN_lebin2bn(a.data(), a.size(), x.get()));
    ASSERT_TRUE(BN_lebin2bn(b.data(), b.size(), y.get()));
    ASSERT_TRUE(BN_mod_mul(z.get(), x.get(), y.get(), mod.get(), ctx.get()));
    Bytes want{}, got{};
    ASSERT_EQ(BN_bn2lebinpad(z.get(), want.data(), want.size()), want.size());
    auto u = f.of_bytes_field(a.data()).value();
    const auto v = f.of_bytes_field(b.data()).value();
    const auto prod = f.mulf(u, v);
    f.to_bytes_field(got.data(), prod);
    ASSERT_EQ(got, want);
    f.add(acc, prod);
    f.mac(dot, u, v);
    const auto square = f.mulf(u, u);
    f.mul(u, u);
    ASSERT_EQ(u, square);
  }
  EXPECT_EQ(f.reduce(dot), acc);
}

TEST(Fp326, ExtensionRootOrder) {
  const Fp326 f;
  const Fp326ReedSolomon::F2 ext(f);
  auto x = Fp326ReedSolomon::root(ext);
  for (unsigned i = 0; i < 30; ++i) ext.mul(x, x);
  EXPECT_EQ(x, ext.mone());
  ext.mul(x, x);
  EXPECT_EQ(x, ext.one());
}

}  // namespace
}  // namespace proofs
