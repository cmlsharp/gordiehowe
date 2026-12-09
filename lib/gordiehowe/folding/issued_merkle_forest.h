// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_MERKLE_FOREST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_MERKLE_FOREST_H_

#include "gordiehowe/folding/issued_merkle_block.h"
#include "gordiehowe/folding/merkle_forest.h"

namespace proofs::gordiehowe::folding {

// The outer circuit proves every internal node of the selected domains'
// canonical multiproofs. Wallet replay derives the leaves, roots and query
// indices independently on both sides. Only the sibling digests are omitted.
class IssuedMerkleForest {
  using Claim = MerkleForest::Claim;
  using Digest = MerkleForest::Digest;
  static constexpr std::array<uint8_t, 8> kMagic{'G', 'H', 'F', 'O', 'R', 'E', 'S', 1};
  static constexpr std::array<size_t, 2> kDomains{0, 1};

  // Encodings 0 and 1 select one domain, and 2 selects both in wire order.
  static std::span<const size_t> selected(size_t domain) {
    if (domain == 2) return kDomains;
    return std::span(kDomains).subspan(domain, 1);
  }

 public:
  template <class Prepare, class Outer>
  static std::optional<WalletBytes> prove(const Digest& pin, size_t domain,
      std::span<const WalletBytes> wallets, Prepare prepare, Outer outer) {
    if (wallets.empty() || wallets.size() > UINT32_MAX || domain > 2) return std::nullopt;
    WalletBytes packet(kMagic.begin(), kMagic.end());
    append_block_u32(packet, wallets.size());
    append_block_u32(packet, domain);
    std::vector<Claim> claims;
    for (size_t i = 0; i < wallets.size(); ++i) {
      const auto& wallet = wallets[i];
      auto openings = prepare(i).replay_for_merkle_openings(wallet, selected(domain),
                                                           MerklePathEncoding::kComplete);
      if (!openings) return std::nullopt;
      WalletBytes residual;
      size_t next = 0;
      for (auto& c : *openings) {
        if (c.path_offset < next || c.path_offset > wallet.size() ||
            c.sibling_count > (wallet.size() - c.path_offset) / Digest::kLength) return std::nullopt;
        residual.insert(residual.end(), wallet.begin() + next, wallet.begin() + c.path_offset);
        next = c.path_offset + c.sibling_count * Digest::kLength;
        claims.push_back(std::move(c));
      }
      residual.insert(residual.end(), wallet.begin() + next, wallet.end());
      if (residual.size() > UINT32_MAX) return std::nullopt;
      append_block_u32(packet, residual.size());
      packet.insert(packet.end(), residual.begin(), residual.end());
    }
    const auto plan = MerkleForest::make(claims);
    if (!plan) return std::nullopt;
    const auto nodes = plan->witness(claims);
    if (!nodes) return std::nullopt;
    const auto proof = outer(*plan, context(pin, packet), plan->public_values(claims), *nodes);
    if (!proof || proof->size() > UINT32_MAX) return std::nullopt;
    append_block_u32(packet, proof->size());
    packet.insert(packet.end(), proof->begin(), proof->end());
    return packet;
  }

  template <class Prepare, class Outer>
  static bool verify(const Digest& pin, size_t domain, size_t count,
                     const WalletBytes& packet, Prepare prepare, Outer outer) {
    if (!count || count > UINT32_MAX || domain > 2) return false;
    ReadBuffer in(packet);
    if (!in.have(16) || std::memcmp(in.next(8), kMagic.data(), kMagic.size()) ||
        u32_of_le(in.next(4)) != count || u32_of_le(in.next(4)) != domain) return false;
    std::vector<Claim> claims;
    for (size_t i = 0; i < count; ++i) {
      const auto residual = read_block_bytes(in);
      if (!residual) return false;
      auto openings = prepare(i).replay_for_merkle_openings(*residual, selected(domain),
                                                           MerklePathEncoding::kOmitted);
      if (!openings) return false;
      claims.insert(claims.end(), std::make_move_iterator(openings->begin()),
                    std::make_move_iterator(openings->end()));
    }
    const auto prefix = std::span(packet).first(packet.size()-in.remaining());
    const auto proof = read_block_bytes(in);
    if (!proof || in.remaining()) return false;
    const auto plan = MerkleForest::make(claims);
    return plan && outer(*plan, context(pin, prefix), plan->public_values(claims), *proof);
  }

 private:
  static Digest context(const Digest& pin, std::span<const uint8_t> prefix) {
    constexpr std::string_view label = "GH/issued-full-merkle-openings/v1";
    SHA256 h;
    h.Update(reinterpret_cast<const uint8_t*>(label.data()), label.size());
    h.Update(pin.data, Digest::kLength);
    h.Update(prefix.data(), prefix.size());
    Digest d;
    h.DigestData(d.data);
    return d;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
