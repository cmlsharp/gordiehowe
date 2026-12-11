// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_KECCAK_PAIRS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_KECCAK_PAIRS_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "gordiehowe/lib/keccak.h"

namespace proofs::gordiehowe::lib::keccak {

// Keccak-f with one quartic predicate for each pair of rounds, written
// with the core's rho_pi and round_constant: the first round as an affine
// part and its chi products, so that the second round's theta is a sum of
// the products' columns. FULL commits the state after every second round
// (the coordinates of keccak_permutation(24, 2), whose sponge it runs in).
// PARITY also commits the five 64-bit column parities of the state between
// the two rounds, which the second round's theta reads in place of the
// sums of the first round's chi products. Both variants have the same
// input and output coordinates. Every pair is pinned to a field batch: by
// its estimated cost the compiler would place a chain's pairs in the
// circuit, which at the scale of a signature needs several times the
// batch's time and memory. A pair's inputs must then be committed values
// (a pinned predicate is not cut), which keeps its form within a batch.
enum class PairMode { kFull, kParity };

template <class F>
std::vector<Ref<F, Bit, Committed>> keccak_f_pairs(Domain<F> &domain, const std::string &name,
                                                   Expr<F, Bit> state, PairMode mode) {
  static_assert(F::kCharacteristicTwo);
  const auto theta = [](const Expr<F, Bit> &x) {
    const Expr<F, Bit> c = x.sum(0);
    return x + c.rotate(1, 0) + c.rotate(-1, 0).rotate(1, 1);
  };
  std::vector<Ref<F, Bit, Committed>> states;
  for (size_t r = 0; r < 24; r += 2) {
    // The first round as an affine part L and the chi products U V (its
    // round constant in L, before the second theta).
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
                           out[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
                       }};
      const Expr<F, Bit> c(
          domain.priv(name + ".p" + std::to_string(r), parity, host, Placement::kBatch));
      // The second round's theta, its column parities read from C.
      const auto l = linear + c.rotate(1, 0) + c.rotate(-1, 0).rotate(1, 1);
      second = l[rho_pi()] + (u[rho_pi()] & v[rho_pi()]);
    } else {
      // Theta is linear: of L, and of the products U V.
      second = theta(linear)[rho_pi()] + theta(u & v)[rho_pi()];
    }
    const auto out = second + (~second.rotate(-1, 1) & second.rotate(-2, 1)) +
                     round_constant(r + 1);
    HostStep<F> pair{state.node, [r](const uint64_t *in, uint64_t *out) {
                       std::copy_n(in, 25, out);
                       keccak_round_lanes(out, r);
                       keccak_round_lanes(out, r + 1);
                     }};
    states.push_back(
        domain.priv(name + ".r" + std::to_string(r + 1), out, pair, Placement::kBatch));
    state = states.back();
  }
  return states;
}

// SHAKE256 whose permutations check pairs of rounds under MODE.
template <class F>
SpongeCall<F> shake256_pairs(const SpongeBatch<F> &batch, const std::string &name,
                             const Expr<F, Bit> &message, size_t output_bytes, PairMode mode) {
  SpongePermutation<F> perm = keccak_permutation<F>(24, 2);
  perm.permute = [mode](Domain<F> &domain, const std::string &label, const Expr<F, Bit> &state,
                        size_t p) {
    return keccak_f_pairs(domain, label + ".p" + std::to_string(p), state, mode);
  };
  return sponge(batch, name, kShake256, sponge_input(message), output_bytes, "shake256", false,
                perm);
}

}  // namespace proofs::gordiehowe::lib::keccak

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_KECCAK_PAIRS_H_
