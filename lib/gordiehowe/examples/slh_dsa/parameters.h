// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_PARAMETERS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_PARAMETERS_H_

#include <array>
#include <cstddef>
#include <stdexcept>
#include <string>
#include <string_view>

namespace proofs::gordiehowe::examples::slh_dsa {

// FIPS 205, Table 2. All parameter sets have w = 16 and len2 = 3.
struct Parameters {
  std::string_view suffix;
  size_t n, h, d, a, k;
  bool sha2 = false;
  constexpr bool operator==(const Parameters &) const = default;

  constexpr size_t hp() const { return h / d; }
  constexpr size_t tree_bits() const { return h - hp(); }
  constexpr size_t chains() const { return 2 * n + 3; }
  constexpr size_t key_bytes() const { return 2 * n; }
  constexpr size_t front_bytes() const { return (1 + k * (1 + a)) * n; }
  constexpr size_t layer_bytes() const { return (chains() + hp()) * n; }
  constexpr size_t sig_bytes() const { return front_bytes() + d * layer_bytes(); }
  constexpr size_t fors_digest_bytes() const { return (k * a + 7) / 8; }
  constexpr size_t tree_bytes() const { return (tree_bits() + 7) / 8; }
  constexpr size_t digest_bytes() const {
    return fors_digest_bytes() + tree_bytes() + (hp() + 7) / 8;
  }
  std::string name() const {
    return std::string(sha2 ? "SLH-DSA-SHA2-" : "SLH-DSA-SHAKE-") + std::string(suffix);
  }
};

inline constexpr std::array<Parameters, 6> kSizes{{
    {"128s", 16, 63, 7, 12, 14},
    {"128f", 16, 66, 22, 6, 33},
    {"192s", 24, 63, 7, 14, 17},
    {"192f", 24, 66, 22, 8, 33},
    {"256s", 32, 64, 8, 14, 22},
    {"256f", 32, 68, 17, 9, 35},
}};
inline constexpr Parameters kShake128s = kSizes[0];

inline Parameters parameters(std::string_view name) {
  for (auto p : kSizes) {
    for (bool family : {false, true}) {
      p.sha2 = family;
      if (p.name() == name) return p;
    }
  }
  throw std::invalid_argument("unknown FIPS 205 parameter set: " + std::string(name));
}

inline Parameters checked(Parameters p) {
  const Parameters canonical = parameters(p.name());
  if (canonical != p) throw std::invalid_argument("inconsistent FIPS 205 parameters");
  return canonical;
}

}  // namespace proofs::gordiehowe::examples::slh_dsa
#endif
