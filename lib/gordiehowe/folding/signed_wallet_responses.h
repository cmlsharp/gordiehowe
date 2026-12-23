// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_RESPONSES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_RESPONSES_H_

#include "gordiehowe/folding/quadratic_aggregate.h"
#include "gordiehowe/folding/signed_wallet_field_words.h"
#include "gordiehowe/folding/signed_wallet_layout.h"

namespace proofs::gordiehowe::folding {

// The systematic entries used by LigeroVerifier::response_extensions are
// the E tail of y_dot and the first k entries of y_ldt, in that order.
// Both responses are fixed-width field elements, before the variable runs.
class SignedWalletResponses {
  struct Lane {
    size_t lane, offset, cells, quotient;
  };
  static constexpr size_t kOddWidth = 512, kOddLength = 3584;
  static constexpr size_t kBinaryWidth = 653, kBinaryLength = 9795;
  std::vector<Lane> odd_, binary_;

  template <class F>
  static bool bind_domain(AggregateFieldProgram<F>& p, const F& f,
      std::span<const SignedWalletLayout> layouts, std::span<const size_t> packet_bits,
      size_t& next, std::vector<Lane>& bindings) {
    constexpr bool binary = F::kCharacteristicTwo;
    constexpr size_t k = binary ? kBinaryWidth : kOddWidth, n = binary ? kBinaryLength : kOddLength;
    constexpr size_t extra = binary ? 0 : 2 * k;
    const auto basis = wallet_word_basis(f);
    for (size_t site = 0; site < 2; ++site) {
      AggregateWalletCodewords range{k, n, {}};
      for (size_t lane = 0; lane < layouts.size(); ++lane) {
        if (next > SIZE_MAX - n - extra) return false;
        const size_t offset = response_offset(layouts[lane], binary, site);
        if (offset > layouts[lane].packet_bytes() ||
            16*k > layouts[lane].packet_bytes() - offset) return false;
        const size_t start = next, quotient = start + n;
        range.lane_offsets.push_back(start);
        bindings.push_back({lane, offset, start, quotient});
        next += n + extra;
        for (size_t i = 0; i < k; ++i) {
          const size_t bit = packet_bits[lane] + 8 * offset + 128 * i;
          bind_wallet_word(p, f, bit, start + i, basis);
          if constexpr (!binary) {
            canonical_wallet_limb(p, f, bit, quotient + 2*i);
            canonical_wallet_limb(p, f, bit + 64, quotient + 2*i + 1);
          }
        }
      }
      range.lane_offsets.resize(std::bit_ceil(layouts.size()), range.lane_offsets.back());
      p.codewords.push_back(std::move(range));
    }
    return true;
  }

  template <class I, class F>
  static bool fill_domain(const I& inner, const F& f, const std::vector<Lane>& bindings,
      std::span<const ByteVector> packets, std::vector<typename F::Elt>& cells) {
    constexpr bool binary = I::kCharacteristicTwo;
    if (bindings.empty()) return true;
    constexpr size_t k = binary ? kBinaryWidth : kOddWidth, n = binary ? kBinaryLength : kOddLength;
    std::vector<typename I::Elt> word(n);
    for (const auto& b : bindings) {
      const auto* bytes = packets[b.lane].data() + b.offset;
      for (size_t i = 0; i < k; ++i) {
        const auto v = inner.of_bytes_field(bytes + 16*i);
        if (!v) return false;
        word[i] = *v;
        if constexpr (!binary) {
          for (size_t limb = 0; limb < 2; ++limb)
            cells[b.quotient + 2*i + limb] = wallet_limb_quotient(f, bytes + 16*i + 8*limb);
        }
      }
      if constexpr (binary) {
        LCH14ReedSolomon<I>(k, n, inner).interpolate(word.data());
      } else {
        SubgroupReedSolomon<I>(k, n, inner.of_scalar(goldilocks_root_2_32()), 32, inner)
            .interpolate(word.data());
      }
      for (size_t i = 0; i < n; ++i) cells[b.cells + i] = wallet_lift(f, word[i]);
    }
    return true;
  }

 public:
  // Site 1 is y_ldt's first k entries, site 0 y_dot's last k (E).
  static size_t response_offset(const SignedWalletLayout& layout, bool binary, size_t site) {
    const size_t k = binary ? kBinaryWidth : kOddWidth;
    return site ? layout.y_ldt_at(binary)
                : layout.y_dot_at(binary) + layout.y_dot_bytes(binary) - 16*k;
  }

  static size_t nonce_offset(const SignedWalletLayout& layout, bool binary) {
    return response_offset(layout, binary, 0) + 16*(binary ? kBinaryWidth : kOddWidth);
  }

  bool bind(AggregateProgram& program, std::span<const SignedWalletLayout> layouts,
      std::span<const size_t> packet_bits, size_t& next_a, size_t& next_h) {
    return bind_domain(program.odd, Fp64G4{}, layouts, packet_bits, next_a, odd_) &&
           bind_domain(program.binary, GF2_256<>{}, layouts, packet_bits, next_h, binary_);
  }

  bool fill(std::span<const ByteVector> packets, AggregateAssignment& w) const {
    return fill_domain(Fp64G2{}, Fp64G4{}, odd_, packets, w.odd) &&
           fill_domain(GF2_128<>{}, GF2_256<>{}, binary_, packets, w.binary);
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
