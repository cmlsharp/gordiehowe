// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_FIELD_WORDS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_FIELD_WORDS_H_

#include "gordiehowe/folding/aggregation_gkr.h"

namespace proofs::gordiehowe::folding {

// Decode a little-endian bit of the full or short native field encoding
// before lifting it. The 16-bit H encoding uses the wallet subfield basis.
template <class F>
auto wallet_word_basis(const F& f, bool subfield = false) {
  using Inner = std::conditional_t<F::kCharacteristicTwo, GF2_128<>, Fp64G2>;
  const Inner inner;
  const size_t width = 8 * (subfield ? Inner::kSubFieldBytes : Inner::kBytes);
  std::vector<typename F::Elt> basis(width);
  for (size_t j = 0; j < width; ++j) {
    std::array<uint8_t, 16> word{};
    word[j/8] = uint8_t{1} << (j%8);
    basis[j] = wallet_lift(f, subfield ? *inner.of_bytes_subfield(word.data())
                                      : *inner.of_bytes_field(word.data()));
  }
  return basis;
}

template <class F>
void bind_wallet_word(AggregateFieldProgram<F>& p, const F& f, size_t first_bit, size_t cell,
                      const std::vector<typename F::Elt>& basis) {
  const size_t row = p.equations++;
  p.corners.push_back({row, 1 + cell, 0, f.mone()});
  for (size_t j = 0; j < basis.size(); ++j)
    p.corners.push_back({row, 1 + first_bit + j, 0, basis[j]});
}

// A Goldilocks limb is canonical iff high32 != 0xffffffff or low32 == 0.
// With Boolean packet cells this is exactly the existence of t satisfying
// (32 - sum(high bits)) t = low32.
inline void canonical_wallet_limb(AggregateFieldProgram<Fp64G4>& p, const Fp64G4& f,
                                  size_t first_bit, size_t t) {
  const size_t row = p.equations++;
  p.corners.push_back({row, 0, 1 + t, f.of_scalar(32)});
  for (size_t j = 0; j < 32; ++j) {
    p.corners.push_back({row, 1 + first_bit + 32 + j, 1 + t, f.mone()});
    p.corners.push_back({row, 1 + first_bit + j, 0, f.negf(f.of_scalar(uint64_t{1} << j))});
  }
}

inline Fp64G4::Elt wallet_limb_quotient(const Fp64G4& f, const uint8_t* bytes) {
  const uint64_t u = u64_of_le(bytes);
  const unsigned missing = 32 - std::popcount(static_cast<uint32_t>(u >> 32));
  return missing ? f.mulf(f.of_scalar(static_cast<uint32_t>(u)), f.invertf(f.of_scalar(missing)))
                 : f.zero();
}

}  // namespace proofs::gordiehowe::folding
#endif
