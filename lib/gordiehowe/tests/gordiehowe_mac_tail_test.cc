// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: mac_tail.h, the arithmetic of the MAC's tail by modular
// masking.
//
//   MacTail.Modulus          Qbar and the least characteristic at the
//                            tracked statements' accumulator bounds
//   MacTail.Fits             the characteristic's threshold, exactly: the
//                            least prime-sized value is taken and the one
//                            below it refused; a modulus above two bytes
//                            is refused
//   MacTail.UniformBelow     every 16-bit draw pattern: no result reaches
//                            the bound, each value below it is the result
//                            of the same number of accepted patterns, and
//                            a rejected draw is followed by another, up
//                            to the cap of kMacTailMaxDraws draws, at
//                            which the call throws
//   MacTail.Split            every honest (u, T, B, rho) of a small bound:
//                            m below Qbar, a Boolean carry, u - T + c - 2 m
//                            = 2 Qbar carry, and (B, rho) -> (T-free part)
//                            m a bijection in rho; any other s gives a
//                            message below Qbar
//   MacTail.ParityIsFixed    the soundness condition on a toy modulus: for
//                            a prime at the threshold no cell value admits
//                            both parities of u - T, and for the largest
//                            prime below it some cell does

#include "gordiehowe/mac_tail.h"

#include <cstdint>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

#include "gtest/gtest.h"

namespace proofs::gordiehowe {
namespace {

TEST(MacTail, Modulus) {
  // acc_max = nch convMax + 1: the mDL (6 chunks of GF(2^128), convMax
  // 504), ML-DSA-44 (52), Falcon-512 (64).
  EXPECT_EQ(mac_tail_modulus(3025), 1513u);
  EXPECT_EQ(mac_tail_min_characteristic(3025), 9076u);
  EXPECT_EQ(mac_tail_modulus(26209), 13105u);
  EXPECT_EQ(mac_tail_min_characteristic(26209), 78628u);
  EXPECT_EQ(mac_tail_modulus(32257), 16129u);
  EXPECT_EQ(mac_tail_min_characteristic(32257), 96772u);
  // An even bound.
  EXPECT_EQ(mac_tail_modulus(10), 6u);
  EXPECT_EQ(mac_tail_min_characteristic(10), 33u);
}

TEST(MacTail, Fits) {
  EXPECT_TRUE(mac_tail_fits(WideUint(9076), 3025));
  EXPECT_FALSE(mac_tail_fits(WideUint(9075), 3025));
  EXPECT_TRUE(mac_tail_fits(WideUint(33), 10));
  EXPECT_FALSE(mac_tail_fits(WideUint(32), 10));
  // Falcon's q = 12289 against 64 chunks; ML-DSA's q = 8380417 against 52.
  EXPECT_FALSE(mac_tail_fits(WideUint(12289), 32257));
  EXPECT_TRUE(mac_tail_fits(WideUint(8380417), 26209));
  // Goldilocks.
  EXPECT_TRUE(mac_tail_fits(WideUint(0xffffffff00000001ull), 32545));
  // Qbar = 2^16 fits two bytes (values up to 2^16 - 1); Qbar = 2^16 + 1
  // does not.
  EXPECT_TRUE(mac_tail_fits(WideUint(1) << 60, 2 * 65536 - 2));
  EXPECT_TRUE(mac_tail_fits(WideUint(1) << 60, 2 * 65536 - 1));
  EXPECT_FALSE(mac_tail_fits(WideUint(1) << 60, 2 * 65536));
  EXPECT_FALSE(mac_tail_fits(WideUint(1) << 60, 0));
}

TEST(MacTail, UniformBelow) {
  for (const uint32_t bound :
       {1u, 2u, 3u, 5u, 1000u, 1513u, 13105u, 16129u, 16273u, 32768u,
        40000u, 65536u}) {
    // One draw: every pattern, then a fixed accepted value should the
    // first be rejected.
    std::vector<uint32_t> hits(bound, 0);
    uint64_t rejected = 0;
    for (uint32_t pattern = 0; pattern < 65536; ++pattern) {
      size_t draws = 0;
      const uint32_t x = uniform_below(bound, [&] {
        return draws++ == 0 ? uint16_t(pattern) : uint16_t(0);
      });
      ASSERT_LT(x, bound);
      if (draws == 1)
        ++hits[x];
      else
        ++rejected;
      ASSERT_LE(draws, 2u);
    }
    // Each value is accepted from the same number of first draws.
    for (uint32_t x = 0; x < bound; ++x) ASSERT_EQ(hits[x], hits[0]) << bound;
    EXPECT_EQ(uint64_t(hits[0]) * bound + rejected, 65536u);
    // Fewer than half the draws are rejected.
    EXPECT_LT(rejected, 32768u) << bound;
    if ((bound & (bound - 1)) != 0) EXPECT_GT(rejected, 0u) << bound;
  }
  // Rejected draws are drawn again until one is taken.
  size_t draws = 0;
  EXPECT_EQ(uniform_below(1513, [&] {
              return uint16_t(draws++ < 7 ? 2000 : 77);
            }),
            77u);
  EXPECT_EQ(draws, 8u);
  // The cap: a value taken at the last draw the cap allows is returned;
  // with no draw taken, the call throws after exactly that many draws.
  draws = 0;
  EXPECT_EQ(uniform_below(1513, [&] {
              return uint16_t(++draws < kMacTailMaxDraws ? 2000 : 77);
            }),
            77u);
  EXPECT_EQ(draws, kMacTailMaxDraws);
  draws = 0;
  EXPECT_THROW(uniform_below(1513,
                             [&] {
                               ++draws;
                               return uint16_t(2000);
                             }),
               std::runtime_error);
  EXPECT_EQ(draws, kMacTailMaxDraws);
  // A power of two takes every draw.
  draws = 0;
  EXPECT_EQ(uniform_below(65536, [&] {
              ++draws;
              return uint16_t(0xffff);
            }),
            0xffffu);
  EXPECT_EQ(draws, 1u);
}

TEST(MacTail, Split) {
  for (const uint64_t acc_max : {uint64_t(9), uint64_t(10), uint64_t(41)}) {
    const uint64_t q = mac_tail_modulus(acc_max);
    for (uint64_t u = 0; u < acc_max; ++u)
      for (uint64_t b = 0; b < 2; ++b) {
        // T has the parity of u + B (def:macconv).
        const uint64_t t = (u + b) & 1;
        std::set<uint64_t> ms;
        for (uint64_t rho = 0; rho < q; ++rho) {
          const uint64_t c = b + 2 * rho;
          const MacTailSplit r = mac_tail_split(u + c - t, q);
          ASSERT_LT(r.m, q);
          ASSERT_LE(r.carry, 1u);
          ASSERT_EQ(u + c - t, 2 * r.m + 2 * q * r.carry);
          ASSERT_EQ(r.m, ((u + b - t) / 2 + rho) % q);
          ms.insert(r.m);
        }
        // m runs over every residue as rho does: a one-time pad.
        ASSERT_EQ(ms.size(), q);
      }
    // Any other s: a message the codec writes.
    for (uint64_t s = 0; s < 8 * q + 20; ++s) {
      const MacTailSplit r = mac_tail_split(s, q);
      ASSERT_LT(r.m, q);
      ASSERT_LE(r.carry, 1u);
    }
    ASSERT_LT(mac_tail_split(~uint64_t(0), q).m, q);
  }
}

// Whether some cell value of F_p admits both parities of u - T: two
// accepting (m, carry, u - T) with u - T of different parity and the same
// cell c = 2 m + 2 Qbar carry - (u - T) mod p.
bool both_parities(uint64_t p, uint64_t acc_max) {
  const int64_t q = int64_t(mac_tail_modulus(acc_max));
  std::map<uint64_t, int> parity;
  for (int64_t d = -1; d <= int64_t(acc_max) - 1; ++d)
    for (int64_t m = 0; m < q; ++m)
      for (int64_t w = 0; w < 2; ++w) {
        const int64_t s = 2 * m + 2 * q * w - d;
        const uint64_t c = uint64_t(((s % int64_t(p)) + int64_t(p)) % int64_t(p));
        const int bit = 1 << (d & 1);
        if ((parity[c] |= bit) == 3) return true;
      }
  return false;
}

TEST(MacTail, ParityIsFixed) {
  // acc_max = 9: Qbar = 5, threshold 28; primes 29 (above) and 23 (below).
  ASSERT_EQ(mac_tail_min_characteristic(9), 28u);
  EXPECT_FALSE(both_parities(29, 9));
  EXPECT_TRUE(both_parities(23, 9));
  EXPECT_TRUE(mac_tail_fits(WideUint(29), 9));
  EXPECT_FALSE(mac_tail_fits(WideUint(23), 9));
  // acc_max = 41: Qbar = 21, threshold 124; primes 127 and 113.
  ASSERT_EQ(mac_tail_min_characteristic(41), 124u);
  EXPECT_FALSE(both_parities(127, 41));
  EXPECT_TRUE(both_parities(113, 41));
  // Every modulus from the threshold on fixes the parity. For an odd
  // acc_max the modulus below the threshold is odd and does not fix it:
  // the interval's two ends are congruent modulo it and differ in parity,
  // so the threshold is exact. A MAC's acc_max = nch convMax + 1 is odd
  // when convMax is even (504 at GF(2^128)) and has the parity of nch + 1
  // when convMax is odd (1017 at GF(2^256)); for an even acc_max the
  // threshold is odd and the largest odd modulus that fails is two below
  // it, which this test does not check.
  for (const uint64_t acc_max : {uint64_t(9), uint64_t(10), uint64_t(17)}) {
    const uint64_t least = mac_tail_min_characteristic(acc_max);
    if (acc_max % 2 == 1)
      EXPECT_TRUE(both_parities(least - 1, acc_max)) << acc_max;
    for (uint64_t p = least; p < least + 12; ++p)
      EXPECT_FALSE(both_parities(p, acc_max)) << acc_max << " " << p;
  }
}

}  // namespace
}  // namespace proofs::gordiehowe
