// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the arithmetic of the MAC's tail by modular masking
// (compiler/mac.h's modular tail; CompileProfile::mac_modular_tail).
//
// For one tag bit of a MAC over nch chunks, with acc_max = nch convMax + 1
// (every accumulator u of 0/1 inputs lies in [0, acc_max - 1]), the public
// modulus is
//     Qbar = floor(acc_max / 2) + 1.
// The odd domain commits, before the key, one cell
//     c = B + 2 rho,   B the tag's pad bit, rho uniform in [0, Qbar),
// that is, an integer uniform in [0, 2 Qbar). After the key and the tag
// bit T, with s = u - T + c (even for an honest prover, in
// [0, acc_max + 2 Qbar - 2]):
//     m = (s / 2) mod Qbar,   carry = floor((s / 2) / Qbar) in {0, 1},
// so that u - T + c - 2 m = 2 Qbar carry. The prover sends m as an integer
// below Qbar (the verifier rejects any other), and the carry as a late
// Bit.
//
// The odd domain's characteristic p must satisfy
//     p >= 4 Qbar + acc_max - 1:
// the integers 2 m + 2 Qbar carry - (u - T) of every m in [0, Qbar), carry
// in {0, 1}, u in [0, acc_max - 1] and T in {0, 1} form the interval
// [1 - acc_max, 4 Qbar - 1] of 4 Qbar + acc_max - 1 integers, on which
// reduction modulo p must be injective, so that a committed cell fixes
// one parity of u - T.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_MAC_TAIL_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_MAC_TAIL_H_

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>

#include "gordiehowe/ct.h"
#include "gordiehowe/wide_int.h"

namespace proofs::gordiehowe {

// The largest modulus the message's two bytes hold.
inline constexpr uint64_t kMacTailMaxModulus = uint64_t(1) << 16;

// Qbar of a MAC whose accumulators are below ACC_MAX.
inline uint64_t mac_tail_modulus(uint64_t acc_max) { return acc_max / 2 + 1; }

// The least characteristic the modular tail admits at ACC_MAX: 4 Qbar +
// acc_max - 1.
inline uint64_t mac_tail_min_characteristic(uint64_t acc_max) {
  return 4 * mac_tail_modulus(acc_max) + acc_max - 1;
}

// Whether a MAC with accumulators below ACC_MAX takes the modular tail in
// a field of characteristic P: P is at least the least characteristic and
// Qbar fits the message's two bytes.
inline bool mac_tail_fits(const WideUint &p, uint64_t acc_max) {
  // The bound 2^40 keeps 4 Qbar + acc_max - 1 within 64 bits whatever the
  // order of the tests here. It never decides: an acc_max above 2^17 - 1
  // has Qbar above 2^16, which the next line refuses, so no acc_max
  // between 2^17 and 2^40 reaches the comparison with P.
  if (acc_max == 0 || acc_max > (uint64_t(1) << 40)) return false;
  if (mac_tail_modulus(acc_max) > kMacTailMaxModulus) return false;
  return !(p < WideUint(mac_tail_min_characteristic(acc_max)));
}

// The most draws one call of uniform_below makes. A draw is taken with
// probability BOUND / 2^ceil(log2 BOUND) > 1/2, so a call makes this many
// draws and takes none with probability below 2^-288. A proof that draws
// at most 2^32 values (a MAC draws one per tag bit, 128 or 256) meets the
// cap with probability below 2^32 2^-288 = 2^-256: one cap for every
// parameter set, below the 2^-128 asked of the V2 sets and the 2^-256
// asked of the QROM-sized sets. The proofs of a prover that does not meet
// the cap are the uncapped sampler's, draw for draw.
inline constexpr size_t kMacTailMaxDraws = 288;

// An integer exactly uniform in [0, BOUND), 1 <= BOUND <= 2^16, by
// rejection: DRAW16() returns 16 uniform bits; a draw is cut to the bits
// of BOUND - 1 and taken when below BOUND. Each value has the same number
// of accepted draw patterns, so the result is uniform whatever the number
// of draws. After kMacTailMaxDraws draws of which none is taken the call
// is a std::runtime_error (the prover fails; no value is returned in
// place of a uniform one). The draws are the prover's randomness and
// independent of the witness, and so is the number of them.
template <class Draw>
uint32_t uniform_below(uint32_t bound, Draw &&draw16) {
  uint32_t mask = 0;
  while (mask < bound - 1) mask = (mask << 1) | 1;
  for (size_t draws = 0; draws < kMacTailMaxDraws; ++draws) {
    const uint32_t x = uint32_t(draw16()) & mask;
    if (x < bound) return x;
  }
  throw std::runtime_error(
      "uniform_below: no draw below the bound in " +
      std::to_string(kMacTailMaxDraws) + " draws (probability below 2^-288)");
}

// One tag bit's message and carry from S = u - T + c (the header's s) at
// the modulus QBAR, with no branch on S: m = (S / 2) mod Qbar and carry =
// floor((S / 2) / Qbar) for an honest S. For any other S (a test's
// changed cell) the carry is 1 when S / 2 >= Qbar and m is cut to Qbar -
// 1 at most, so that the message is always one the codec writes.
struct MacTailSplit {
  uint64_t m = 0, carry = 0;
};
inline MacTailSplit mac_tail_split(uint64_t s, uint64_t qbar) {
  const uint64_t half = s >> 1;
  MacTailSplit r;
  r.carry = ct::lt(half, qbar) ^ 1;
  const uint64_t m = half - (qbar & ct::mask(r.carry));
  const uint64_t over = ct::lt(m, qbar) ^ 1;
  r.m = ct::select(ct::mask(over), qbar - 1, m);
  return r;
}

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_MAC_TAIL_H_
