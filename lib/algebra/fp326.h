// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// SQIsign level 1, p = 3 * 2^324 - 1. Six 64-bit words, Montgomery
// representation. Use the regular multiply, including for zero and one.

#ifndef PRIVACY_PROOFS_ZK_LIB_ALGEBRA_FP326_H_
#define PRIVACY_PROOFS_ZK_LIB_ALGEBRA_FP326_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <type_traits>

#include "algebra/fp_generic.h"

namespace proofs {

struct Fp326Reduce {
  static constexpr std::array<uint64_t, 6> kModulus = {~0ull, ~0ull, ~0ull,
                                                       ~0ull, ~0ull, 47};

  // -1/p = 1 modulo a limb. Adding a[0] p cancels the low limb and
  // adds 48 a[0] at bit 320. FpGeneric supplies two spare limbs.
  template <class T>
  static inline void reduction_step(T a[], T, const Nat<6> &) {
    constexpr size_t k = 320 / (8 * sizeof(T));
    constexpr unsigned w = 8 * sizeof(T);
    using Wide =
        std::conditional_t<sizeof(T) == 8, unsigned __int128, uint64_t>;
    const Wide v = Wide(a[0]) * 48 + a[k];
    a[0] = 0;
    a[k] = T(v);
    const Wide sum = Wide(a[k + 1]) + (v >> w);
    a[k + 1] = T(sum);
    a[k + 2] += T(sum >> w);
  }
};

class Fp326 final : public FpGeneric<6, false, Fp326Reduce> {
  using Base = FpGeneric<6, false, Fp326Reduce>;

 public:
  // Keep Montgomery arithmetic at 384 bits. Only the external encoding
  // uses the exact width of the modulus.
  static constexpr size_t kBits = 326;
  static constexpr size_t kBytes = (kBits + 7) / 8;
  static constexpr size_t kSubFieldBits = kBits;
  static constexpr size_t kSubFieldBytes = kBytes;

  std::optional<Elt> of_bytes_field(const uint8_t *bytes) const {
    std::array<uint8_t, Base::kBytes> full{};
    std::copy_n(bytes, kBytes, full.begin());
    // Preserve both unused high bits for the canonical < p check.
    return Base::of_bytes_field(full.data());
  }

  void to_bytes_field(uint8_t *bytes, const Elt &x) const {
    std::array<uint8_t, Base::kBytes> full;
    Base::to_bytes_field(full.data(), x);
    std::copy_n(full.begin(), kBytes, bytes);
  }

  std::optional<Elt> of_bytes_subfield(const uint8_t *bytes) const {
    return of_bytes_field(bytes);
  }

  void to_bytes_subfield(uint8_t *bytes, const Elt &x) const {
    to_bytes_field(bytes, x);
  }
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_ALGEBRA_FP326_H_
