// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_H_LEAF_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_H_LEAF_H_

#include "gordiehowe/folding/quadratic_sha256.h"
#include "gordiehowe/folding/signed_wallet_opened_columns.h"

namespace proofs::gordiehowe::folding {

// The encoder, fixture exporter and circuit shape consume the same wire order.
// Empty source bytes request the shape alone. Wire allocations are independent
// of the witness. All caller-supplied bytes start immediately after the leaf tag.
inline auto emit_signed_wallet_h_leaf(QuadraticSHA256& sha, std::span<const uint8_t> source = {}) {
  constexpr size_t bytes = 64+56*16;
  check(source.empty() || source.size() == bytes, "wallet H leaf requires 960 bytes");
  std::array<size_t,8*(bytes+1)> message;
  for (size_t i = 0; i < 8; ++i) message[i] = sha.literal((kMerkleLeafTag >> i) & 1);
  for (size_t b = 0; b < 8*bytes; ++b)
    message[8+b] = sha.add_wire(!source.empty() && ((source[b/8] >> (b%8)) & 1));
  return sha.hash_bytes(message);
}

// H hashes the 64-byte packet nonce followed by the full canonical encodings
// of fstar, R, R' and 53 witness rows. Even a subfield entry occupies 16 bytes.
class SignedWalletHLeaves {
  friend class PackedWalletHProof;
  using H = GF2_256<>;
  using Program = AggregateFieldProgram<H>;
  static constexpr size_t kRows = 56, kQueries = 34, kNonce = 64;
  static constexpr size_t kFirstWord = 2 + 8*kNonce, kFirstGate = kFirstWord + 128*kRows;

  // Keep one small copy of the normalized circuit, independent of the wallet,
  // for wiring and witness generation. Each gate emits its output last.
  struct Shape {
    struct Product { uint32_t left, right; };
    std::vector<uint32_t> ends;
    std::vector<Product> products;
    QuadraticSHA256::Bits digest;

    Shape() {
      Program program{};
      QuadraticSHA256 sha(program);
      digest = emit_signed_wallet_h_leaf(sha);
      check(sha.values().size() == kFirstGate + program.equations &&
            sha.values().size() <= UINT32_MAX && program.corners.size() <= UINT32_MAX,
            "wallet leaf gate range");
      ends.reserve(program.equations);
      products.reserve(program.corners.size()-program.equations);
      for (const auto& c : program.corners) {
        const size_t result = kFirstGate + ends.size();
        check(c.equation == ends.size(), "wallet leaf quadratic row order");
        if (c.left == result && c.right == 0) ends.push_back(products.size());
        else {
          check(c.left < result && c.right < result, "wallet leaf gate input");
          products.push_back({static_cast<uint32_t>(c.left), static_cast<uint32_t>(c.right)});
        }
      }
      check(ends.size() == program.equations, "wallet leaf gate outputs");
    }
  };
  static const Shape& shape() { static const Shape s; return s; }

  struct Leaf {
    size_t lane, nonce_offset, first_word;
    std::array<size_t,kRows> slots;
    AggregateDigest digest;
  };
  std::vector<Leaf> leaves_;

 public:
  // Count the invariant SHA rows and corners without expanding one copy
  // of the circuit for every private column in the block.
  static std::pair<size_t, size_t> sha_dimensions() {
    const auto& s = shape();
    return {s.ends.size(), s.products.size() + s.ends.size()};
  }

  bool bind_leaf(Program& p, size_t lane, size_t nonce_offset, size_t nonce_bit,
                 const std::array<size_t,kRows>& slots, const AggregateDigest& digest,
                 size_t& next, std::array<size_t,kRows>* word_rows = nullptr) {
    const H h;
    const auto basis = wallet_word_basis(h);
    if (nonce_bit > p.bit_cells.size() || 8*kNonce > p.bit_cells.size()-nonce_bit) return false;
    for (const auto slot : slots) if (!slot || slot > next) return false;
    const Leaf leaf{lane, nonce_offset, next, slots, digest};
    const auto& s = shape();
    const size_t cells = 128*kRows + s.ends.size();
    const size_t rows = cells + kRows + 256;
    if (next >= SIZE_MAX-cells || p.equations > SIZE_MAX-rows) return false;
    for (size_t i = 0; i < kRows; ++i) {
      const size_t first = next + 128*i;
      if (word_rows) (*word_rows)[i] = p.equations;
      bind_wallet_word(p, h, first, leaf.slots[i]-1, basis);
      for (size_t b = 0; b < 128; ++b) {
        const size_t slot = 1 + first+b, row = p.equations++;
        p.corners.push_back({row, slot, slot, h.one()});
        p.corners.push_back({row, slot, 0, h.one()});
      }
    }
    auto slot = [&](size_t wire) -> size_t {
      if (wire == 0) return 0;
      if (wire == 1) return 1+p.zero_pad;
      if (wire < kFirstWord) return 1+p.bit_cells[nonce_bit+wire-2];
      return 1+next+(wire-kFirstWord);
    };
    size_t j = 0;
    for (size_t gate = 0; gate < s.ends.size(); ++gate) {
      const size_t row = p.equations++;
      for (; j < s.ends[gate]; ++j) {
        const auto [l,r] = s.products[j];
        p.corners.push_back({row, slot(l), slot(r), h.one()});
      }
      p.corners.push_back({row, slot(kFirstGate+gate), 0, h.one()});
    }
    for (size_t b = 0; b < 256; ++b) {
      const size_t row = p.equations++;
      p.corners.push_back({row, slot(s.digest[b]), 0, h.one()});
      if ((leaf.digest.data[b/8] >> (b%8)) & 1) p.corners.push_back({row,0,0,h.one()});
    }
    next += cells;
    leaves_.push_back(leaf);
    return true;
  }

  bool bind(Program& p, std::span<const SignedWalletLayout> layouts,
            std::span<const size_t> starts, const SignedWalletColumns& columns,
            const SignedWalletOpenedColumns<H>& solved,
            std::span<const SignedWalletHLeafClaims> claims, size_t& next) {
    if (claims.empty()) return true;
    if (layouts.size() != claims.size() || starts.size() != layouts.size()) return false;
    for (size_t lane = 0; lane < claims.size(); ++lane) {
      for (const auto& claim : claims[lane]) {
        if (claim.ordinal >= kQueries) return false;
        const size_t nonce = SignedWalletResponses::nonce_offset(layouts[lane], true) + kNonce*claim.ordinal;
        if (nonce + kNonce > layouts[lane].sections()[1].end) return false;
        std::array<size_t,kRows> slots;
        const auto& pair = solved.slots(lane, claim.ordinal);
        slots[0] = pair[0];
        slots[1] = pair[1];
        for (size_t i = 2; i < kRows; ++i) {
          const auto cell = columns.cell(true, lane, (i-2)*kQueries + claim.ordinal);
          if (!cell) return false;
          slots[i] = 1 + *cell;
        }
        if (!bind_leaf(p, lane, nonce, starts[lane]+8*nonce, slots, claim.digest, next))
          return false;
      }
    }
    return true;
  }

  bool fill(std::span<const ByteVector> packets, std::vector<H::Elt>& cells) const {
    const H h;
    const GF2_128<> inner;
    for (const auto& leaf : leaves_) {
      const auto& s = shape();
      std::vector<uint8_t> bits(kFirstGate+s.ends.size());
      bits[0] = 1;
      const auto* nonce = packets[leaf.lane].data()+leaf.nonce_offset;
      for (size_t b = 0; b < 8*kNonce; ++b) bits[2+b] = (nonce[b/8] >> (b%8)) & 1;
      for (size_t i = 0; i < kRows; ++i) {
        const auto [word,high] = wallet_split(h, inner, cells[leaf.slots[i]-1]);
        if (high != inner.zero()) return false;
        std::array<uint8_t,16> bytes;
        inner.to_bytes_field(bytes.data(), word);
        for (size_t b = 0; b < 128; ++b) bits[kFirstWord+128*i+b] = (bytes[b/8] >> (b%8)) & 1;
      }
      size_t j = 0;
      for (size_t gate = 0; gate < s.ends.size(); ++gate) {
        uint8_t value = 0;
        for (; j < s.ends[gate]; ++j) {
          const auto [l,r] = s.products[j];
          value ^= bits[l] & bits[r];
        }
        bits[kFirstGate+gate] = value;
      }
      for (size_t b = 0; b < 256; ++b)
        if (bits[s.digest[b]] != ((leaf.digest.data[b/8] >> (b%8)) & 1)) return false;
      for (size_t b = kFirstWord; b < bits.size(); ++b)
        cells[leaf.first_word+b-kFirstWord] = bits[b] ? h.one() : h.zero();
    }
    return true;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
