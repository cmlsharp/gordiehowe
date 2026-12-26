// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The SLH-DSA parameter sets the relation proves, SLH-DSA-SHA2-128s and
// SLH-DSA-SHAKE-128s (FIPS 205, Table 2), and the sizes that follow from a
// set's parameters.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SLH_DSA_PARAMS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SLH_DSA_PARAMS_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>

namespace proofs::gordiehowe::examples::slh_dsa {

// The function family a set hashes with: SHA-256 with compressed addresses
// (FIPS 205 11.2.1), or SHAKE256 (11.1).
enum class Hash : uint8_t { kSha2, kShake };

// A parameter set. name: FIPS 205's (and OpenSSL's); tag: its name in
// system and bench config names; n: the hash output's bytes; h: the
// hypertree's height; d: its layers; a: a FORS tree's height; k: the FORS
// trees. Every set has the Winternitz parameter 16 and three checksum
// digits.
struct Parameters {
  const char *name, *tag;
  Hash hash;
  size_t n, h, d, a, k;
  constexpr bool sha2() const { return hash == Hash::kSha2; }

  // The height of one layer's XMSS tree.
  constexpr size_t hp() const { return h / d; }
  // The bits of the tree address below the top layer.
  constexpr size_t tree_bits() const { return h - hp(); }
  // The WOTS+ chains of a layer: 2 n message digits and the checksum's 3.
  constexpr size_t chains() const { return 2 * n + 3; }
  constexpr size_t key_bytes() const { return 2 * n; }
  // The signature's randomizer and FORS signature.
  constexpr size_t front_bytes() const { return (1 + k * (1 + a)) * n; }
  // A layer's WOTS+ signature and authentication path.
  constexpr size_t layer_bytes() const { return (chains() + hp()) * n; }
  constexpr size_t sig_bytes() const { return front_bytes() + d * layer_bytes(); }
  // H_msg's output: the FORS digits, the tree address and the leaf index.
  constexpr size_t fors_digest_bytes() const { return (k * a + 7) / 8; }
  constexpr size_t tree_bytes() const { return (tree_bits() + 7) / 8; }
  constexpr size_t digest_bytes() const {
    return fors_digest_bytes() + tree_bytes() + (hp() + 7) / 8;
  }
};

inline constexpr Parameters kSha2_128s{
    "SLH-DSA-SHA2-128s", "slh-dsa-sha2-128s", Hash::kSha2, 16, 63, 7, 12, 14};
inline constexpr Parameters kShake_128s{
    "SLH-DSA-SHAKE-128s", "slh-dsa-shake-128s", Hash::kShake, 16, 63, 7, 12, 14};
inline constexpr std::array<Parameters, 2> kParameterSets{kSha2_128s, kShake_128s};
static_assert(kSha2_128s.sig_bytes() == 7856 && kShake_128s.sig_bytes() == 7856);
// message_hash takes one block of MGF1-SHA-256 (verification.h).
static_assert(kSha2_128s.digest_bytes() <= 32);

// The parameter set NAME.
inline const Parameters &parameters(std::string_view name) {
  for (const Parameters &p : kParameterSets)
    if (name == p.name) return p;
  throw std::invalid_argument("SLH-DSA: no parameter set " + std::string(name));
}

}  // namespace proofs::gordiehowe::examples::slh_dsa

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SLH_DSA_PARAMS_H_
