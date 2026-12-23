// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the power bases of the binary subfields (subfield.h).
//
//   Degree    for GF(2^128) and GF(2^256) and every proper divisor d of n,
//             g_d = x^((2^n - 1)/(2^d - 1)) (SubfieldInfo::generator) has
//             degree exactly d: x^(2^d) fixes it and x^(2^e) does not, for
//             each proper divisor e of d (the least fixing power divides d)
//   Decoder   for d <= 64, SubfieldInfo builds (its decoder finds the power
//             basis independent), reads basis element i as bit i, and holds
//             its basis in the subfield
//   Designated  the power basis at d = 16 is F.beta, of_scalar's basis
//   Counting  under CountingField<GF2_128> (the compiler's counted field,
//             which has no ExtensionBasis of its own) generator comes out
//             as in GF2_128, and the subfield-masks stages' bases are the
//             powers of g_t

#include <cstddef>
#include <cstdint>
#include <vector>

#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"
#include "gordiehowe/compiler/counting_field.h"
#include "gordiehowe/compiler/stage.h"
#include "gordiehowe/subfield.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe {
namespace {

std::vector<size_t> proper_divisors(size_t n) {
  std::vector<size_t> r;
  for (size_t d = 1; d < n; ++d)
    if (n % d == 0) r.push_back(d);
  return r;
}

template <class F>
void degrees(const F &f) {
  const size_t n = F::kBits;
  for (const size_t d : proper_divisors(n)) {
    const auto g = SubfieldInfo<F>::generator(f, d);
    EXPECT_TRUE(frobenius_power(f, g, d) == g) << n << " " << d;
    for (const size_t e : proper_divisors(d))
      EXPECT_FALSE(frobenius_power(f, g, e) == g) << n << " " << d << " " << e;
    if (d > 64) continue;
    const auto &s = SubfieldInfo<F>::get(f, d);
    ASSERT_EQ(s.basis.size(), d);
    for (size_t i = 0; i < d; ++i) {
      EXPECT_EQ(s.bits(f, s.basis[i]), uint64_t(1) << i) << n << " " << d << " " << i;
      EXPECT_TRUE(s.contains(f, s.basis[i])) << n << " " << d << " " << i;
    }
  }
}

template <class F>
void designated(const F &f) {
  const auto b = SubfieldInfo<F>::power_basis(f, 16);
  ASSERT_EQ(b.size(), 16u);
  for (size_t i = 0; i < 16; ++i) EXPECT_TRUE(b[i] == f.beta(i)) << i;
}

TEST(SubfieldPowerBasis, Degree128) { degrees(GF2_128<>()); }
TEST(SubfieldPowerBasis, Degree256) { degrees(GF2_256<>()); }
TEST(SubfieldPowerBasis, Designated128) { designated(GF2_128<>()); }
TEST(SubfieldPowerBasis, Designated256) { designated(GF2_256<>()); }

TEST(SubfieldPowerBasis, Counting128) {
  const GF2_128<> f;
  const compiler::CountingField<GF2_128<>> cf(f);
  for (const size_t d : proper_divisors(128)) {
    EXPECT_TRUE(SubfieldInfo<compiler::CountingField<GF2_128<>>>::generator(cf, d) ==
                SubfieldInfo<GF2_128<>>::generator(f, d))
        << d;
  }
  // The subfield-masks stages GF(2^32) and GF(2^64) over GF(2^16) (built
  // over the field itself): the powers of g_t.
  for (const size_t t : {size_t(32), size_t(64)}) {
    const compiler::PackingStage<GF2_128<>> st(f, 16, t);
    const auto b = SubfieldInfo<GF2_128<>>::power_basis(f, t);
    ASSERT_EQ(st.beta.size(), t / 16);
    for (size_t i = 0; i < st.beta.size(); ++i)
      EXPECT_TRUE(st.beta[i] == b[i]) << t << " " << i;
  }
}

}  // namespace
}  // namespace proofs::gordiehowe
