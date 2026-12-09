// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_KECCAK_PAIRS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_KECCAK_PAIRS_H_

#include "gordiehowe/lib/keccak.h"

namespace proofs::gordiehowe::lib::keccak {

// For each output of rho-pi, theta reads one lane and two five-lane
// parities. Each of these eleven source arrays has one coordinate per bit.
inline const std::array<StateIndex, 11> &theta_rho_pi_sources() {
  static const auto maps = [] {
    std::array<StateIndex, 11> m{};
    for (size_t y = 0; y < 5; ++y)
      for (size_t x = 0; x < 5; ++x)
        for (size_t z = 0; z < 64; ++z) {
          const size_t p = rho_pi()[y][x][z];
          const size_t xx = (p / 64) % 5, zz = p % 64;
          m[0][y][x][z] = p;
          for (size_t row = 0; row < 5; ++row) {
            m[1 + row][y][x][z] = state_at(row, (xx + 4) % 5, zz);
            m[6 + row][y][x][z] = state_at(row, (xx + 1) % 5, (zz + 63) % 64);
          }
        }
    return m;
  }();
  return maps;
}

// Run the entire Keccak-f permutation with a quartic predicate for each
// pair. In the optional parity variant, five 64-bit column parities of the
// intermediate state accompany each retained state. FULL carries no such
// advice. Both variants have the same input and output coordinates.
enum class PairMode { kFull, kParity };

template <class F>
std::vector<Ref<F, Bit, Committed>> keccak_f_pairs(Domain<F> &domain,
                                                   const std::string &name,
                                                   Expr<F, Bit> state,
                                                   PairMode mode) {
  static_assert(F::kCharacteristicTwo);
  const auto theta = [](const Expr<F, Bit> &v) {
    const auto c = v.sum(0);
    return v + c.rotate(1, 0) + c.rotate(-1, 0).rotate(1, 1);
  };
  std::vector<Ref<F, Bit, Committed>> states;
  for (size_t r = 0; r < 24; r += 2) {
    // Factor the first round into an affine part L and U*V. The round
    // constant is included before the following theta.
    const auto first = theta(state)[rho_pi()];
    const auto linear = first + round_constant(r);
    const auto u = ~first.rotate(-1, 1), v = first.rotate(-2, 1);
    Expr<F, Bit> second;
    if (mode == PairMode::kParity) {
      auto parity = linear.sum(0) + (u.at(0) & v.at(0));
      for (size_t j = 1; j < 5; ++j) parity = parity + (u.at(j) & v.at(j));
      HostStep<F> host{state.node, [r](const uint64_t *in, uint64_t *out) {
                         std::array<uint64_t, 25> s;
                         std::copy_n(in, 25, s.begin());
                         keccak_round_lanes(s.data(), r);
                         for (size_t x = 0; x < 5; ++x)
                           out[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^
                                    s[x + 20];
                       }};
      const auto advice = domain.priv(name + ".p" + std::to_string(r), parity,
                                      host, Placement::kBatch);
      const Expr<F, Bit> c(advice);
      const auto l = linear + c.rotate(1, 0) + c.rotate(-1, 0).rotate(1, 1);
      second = l[rho_pi()] + (u[rho_pi()] & v[rho_pi()]);
    } else {
      second = theta(linear)[rho_pi()];
      for (const auto &map : theta_rho_pi_sources())
        second = second + (u[map] & v[map]);
    }
    const auto out = second + (~second.rotate(-1, 1) & second.rotate(-2, 1)) +
                     round_constant(r + 1);
    HostStep<F> host{state.node, [r](const uint64_t *in, uint64_t *out) {
                       std::copy_n(in, 25, out);
                       keccak_round_lanes(out, r);
                       keccak_round_lanes(out, r + 1);
                     }};
    states.push_back(domain.priv(name + ".r" + std::to_string(r + 1), out, host,
                                 Placement::kBatch));
    state = states.back();
  }
  return states;
}

// SHA3 uses suffix 0x06 and SHAKE uses 0x1f. The selected sponge spec
// controls padding and the same paired permutation handles absorb and squeeze.
template <class F>
SpongeCall<F> sponge_pairs(const SpongeBatch<F> &batch, const std::string &name,
                           const SpongeSpec &spec, const SpongeInput<F> &message,
                           size_t output_bytes, const char *tag, PairMode mode) {
  return sponge_with_permutation(batch, name, spec, message, output_bytes, tag, false, 12,
      [mode](auto &domain, const auto &label, const auto &state, size_t p) {
        return keccak_f_pairs(domain, label + ".p" + std::to_string(p), state, mode);
      });
}

}  // namespace proofs::gordiehowe::lib::keccak

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_KECCAK_PAIRS_H_
