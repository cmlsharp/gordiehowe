// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_FIXED_FIELDS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_FIXED_FIELDS_H_

#include "gordiehowe/folding/signed_wallet_field_words.h"
#include "gordiehowe/folding/signed_wallet_layout.h"

namespace proofs::gordiehowe::folding {

// The remaining restrictions in the signed wallet's fixed-width decoder.
// Hashes, salts, the seal and full-width binary field elements admit every
// bit string. The A batch, GKR, masks and responses use canonical gold limbs.
class SignedWalletFixedFields {
  static constexpr size_t kQuotients = 128, kQuotientStart = 32+16, kMaxQuotient = 13104;
  static constexpr size_t kSlackBits = std::bit_width(kMaxQuotient);
  struct Limbs { size_t offset, count, aux; };
  struct Lane {
    size_t slack;
    std::vector<Limbs> limbs;
  };
  std::vector<Lane> lanes_;

 public:
  bool bind(AggregateFieldProgram<Fp64G4>& p, std::span<const SignedWalletLayout> layouts,
            std::span<const size_t> packet_bits, bool responses_checked, size_t& next) {
    const Fp64G4 f;
    for (size_t lane = 0; lane < layouts.size(); ++lane) {
      const size_t base = packet_bits[lane];
      if (next > SIZE_MAX - kQuotients*kSlackBits) return false;
      auto& binding = lanes_.emplace_back(Lane{next, {}});
      for (size_t i = 0; i < kQuotients; ++i) {
        const size_t row = p.equations++, bits = base + 8*(kQuotientStart + 2*i);
        p.corner(row, 0, 0, f.negf(f.of_scalar(kMaxQuotient)));
        for (size_t j = 0; j < 16; ++j)
          p.corner(row, 1 + bits + j, 0, f.of_scalar(uint64_t{1} << j));
        for (size_t j = 0; j < kSlackBits; ++j) {
          const size_t slot = 1 + next++, boolean = p.equations++;
          p.corner(row, slot, 0, f.of_scalar(uint64_t{1} << j));
          p.corner(boolean, slot, slot, f.one());
          p.corner(boolean, slot, 0, f.mone());
        }
      }
      auto limbs = [&](size_t bytes, size_t n) {
        if (next > SIZE_MAX-n || bytes > layouts[lane].packet_bytes() ||
            n > (layouts[lane].packet_bytes()-bytes)/8) return false;
        binding.limbs.push_back({bytes, n, next});
        for (size_t j = 0; j < n; ++j) canonical_wallet_limb(p, f, base + 8*bytes + 64*j, next++);
        return true;
      };
      // A's batch, its sumcheck through the stage measurements (after the
      // root), and its two responses, 16-byte elements of two limbs.
      const auto& a = layouts[lane];
      const size_t h = a.y_ldt_at(0), responses = a.y_ldt_bytes(0) + a.y_dot_bytes(0);
      if (!limbs(kQuotientStart + 2*kQuotients, 128) ||
          !limbs(a.sections()[0].start, a.batch_bytes(0)/8) ||
          !limbs(a.root_at(0) + 32, a.sumcheck_bytes(0)/8)) return false;
      // The 512 initial H and 512 final E elements already have limb rows
      // when the four systematic codeword constraints are present.
      if (responses_checked) {
        if (!limbs(h + 16*512, (responses - 2*16*512)/8)) return false;
      } else if (!limbs(h, responses/8)) return false;
    }
    return true;
  }

  bool fill(std::span<const ByteVector> packets, std::vector<Fp64G4::Elt>& cells) const {
    const Fp64G4 f;
    for (size_t lane = 0; lane < lanes_.size(); ++lane) {
      const auto& packet = packets[lane];
      const auto& b = lanes_[lane];
      for (size_t i = 0; i < kQuotients; ++i) {
        const auto* bytes = packet.data() + kQuotientStart + 2*i;
        const size_t q = bytes[0] + size_t{256}*bytes[1];
        if (q > kMaxQuotient) return false;
        for (size_t j = 0; j < kSlackBits; ++j)
          cells[b.slack + i*kSlackBits + j] = f.of_scalar(((kMaxQuotient-q) >> j) & 1);
      }
      for (const auto& r : b.limbs) {
        for (size_t j = 0; j < r.count; ++j) {
          const auto* bytes = packet.data() + r.offset + 8*j;
          if (!f.base_field().of_bytes_field(bytes)) return false;
          cells[r.aux+j] = wallet_limb_quotient(f, bytes);
        }
      }
    }
    return true;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
