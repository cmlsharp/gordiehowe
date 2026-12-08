// SPDX-License-Identifier: Apache-2.0
// A hybrid issued-wallet aggregate. The native verifier replays the wallet
// sections; one GH proof authenticates the selected Merkle paths in all lanes.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_MERKLE_BLOCK_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_MERKLE_BLOCK_H_

#include <array>
#include <cstdint>
#include <cstring>
#include <iterator>
#include <limits>
#include <optional>
#include <span>
#include <vector>

#include "gordiehowe/folding/merkle_path_circuit.h"
#include "util/readbuffer.h"
#include "util/serialization.h"

namespace proofs::gordiehowe::folding {

using WalletBytes = std::vector<uint8_t>;

inline void append_block_u32(WalletBytes &out, size_t n) {
  check(n <= UINT32_MAX, "issued block length");
  uint8_t buf[4];
  u32_to_le(buf, static_cast<uint32_t>(n));
  out.insert(out.end(), buf, buf + sizeof(buf));
}

inline std::optional<WalletBytes> read_block_bytes(ReadBuffer &in) {
  if (!in.have(4)) return std::nullopt;
  const size_t n = u32_of_le(in.next(4));
  if (!in.have(n)) return std::nullopt;
  const auto *data = in.next(n);
  return WalletBytes(data, data + n);
}

template <class F, class Outer>
class IssuedMerkleBlock {
  using Digest = BasicDigest<SHA256>;
  using Path = MerkleSubpath<SHA256>;
  static constexpr std::array<uint8_t, 8> kMagic{'G', 'H', 'I', 'S', 'S', 'U', 'E', 1};

 public:
  IssuedMerkleBlock(const MerklePathCircuit<F> &circuit, const Outer &outer,
                    size_t inner_domain)
      : circuit_(circuit), outer_(outer), domain_(inner_domain) {}

  // PIN is the application digest of the wallet VK, network and ordered public
  // statements. prepare(i) reconstructs that exact wallet verifier from them.
  template <class Prepare>
  std::optional<WalletBytes> prove(const Digest &pin,
      std::span<const WalletBytes> wallets, Prepare prepare, RandomEngine &rng,
      size_t *outer_bytes = nullptr, size_t *replaced = nullptr) const {
    if (!valid_count(wallets.size())) return std::nullopt;
    WalletBytes block(kMagic.begin(), kMagic.end());
    append_block_u32(block, wallets.size());
    append_block_u32(block, circuit_.depth);
    std::vector<Path> paths;
    size_t active = 0;
    for (size_t i = 0; i < wallets.size(); ++i) {
      const auto &wallet = wallets[i];
      const auto claim = prepare(i).replay_for_merkle_aggregation(
          wallet, domain_, MerklePathEncoding::kComplete);
      if (!claim || claim->siblings.size() != claim->sibling_count)
        return std::nullopt;
      const auto cut = plan_merkle_cut(*claim, circuit_.depth);
      if (!cut) return std::nullopt;
      std::vector<Digest> literal;
      paths.push_back(split_merkle_path(*claim, *cut, circuit_.depth, literal));
      active += cut->top != 0;
      const size_t start = claim->path_offset;
      const size_t length = claim->sibling_count * Digest::kLength;
      if (start > wallet.size() || length > wallet.size() - start)
        return std::nullopt;
      append_block_u32(block, wallet.size() - length);
      block.insert(block.end(), wallet.begin(), wallet.begin() + start);
      block.insert(block.end(), wallet.begin() + start + length, wallet.end());
      for (const auto &d : literal)
        block.insert(block.end(), std::begin(d.data), std::end(d.data));
    }
    typename Outer::Assignment statement, witness;
    circuit_.set_statement(statement, context(pin, block), paths);
    circuit_.set_witness(witness, paths);
    const auto proof = outer_.prepare(statement).prove(witness, rng);
    append_block_u32(block, proof.size());
    block.insert(block.end(), proof.begin(), proof.end());
    if (outer_bytes) *outer_bytes = proof.size();
    if (replaced) *replaced = active;
    return block;
  }

  template <class Prepare>
  bool verify(const Digest &pin, size_t count, const WalletBytes &packet,
              Prepare prepare) const {
    if (!valid_count(count)) return false;
    ReadBuffer in(packet);
    if (!in.have(16) || std::memcmp(in.next(8), kMagic.data(), 8) != 0 ||
        u32_of_le(in.next(4)) != count ||
        u32_of_le(in.next(4)) != circuit_.depth) return false;
    std::vector<Path> paths;
    for (size_t i = 0; i < count; ++i) {
      const auto residual = read_block_bytes(in);
      if (!residual) return false;
      const auto claim = prepare(i).replay_for_merkle_aggregation(
          *residual, domain_, MerklePathEncoding::kOmitted);
      if (!claim) return false;
      const auto cut = plan_merkle_cut(*claim, circuit_.depth);
      if (!cut) return false;
      const size_t words = cut->path_nodes.size() - cut->hidden_slots.size() +
                           size_t(cut->top != 0);
      if (words > in.remaining() / Digest::kLength) return false;
      std::vector<Digest> literal(words);
      for (auto &d : literal) in.next(Digest::kLength, d.data);
      auto path = check_merkle_remainder<SHA256>(*claim, *cut, circuit_.depth, literal);
      if (!path) return false;
      paths.push_back(std::move(*path));
    }
    const auto prefix = std::span(packet).first(packet.size() - in.remaining());
    const auto proof = read_block_bytes(in);
    if (!proof || in.remaining()) return false;
    typename Outer::Assignment statement;
    circuit_.set_statement(statement, context(pin, prefix), paths);
    return outer_.prepare(statement).verify(*proof);
  }

 private:
  bool valid_count(size_t n) const {
    return n && n <= UINT32_MAX && n == circuit_.lanes &&
           circuit_.depth >= 2 && circuit_.depth < std::numeric_limits<size_t>::digits;
  }

  Digest context(const Digest &pin, std::span<const uint8_t> prefix) const {
    constexpr char label[] = "GH/issued-merkle-block/v1";
    SHA256 h;
    h.Update(reinterpret_cast<const uint8_t *>(label), sizeof(label) - 1);
    h.Update(pin.data, Digest::kLength);
    h.Update(outer_.digest().data(), outer_.digest().size());
    uint8_t index[8];
    u64_to_le(index, domain_);
    h.Update(index, sizeof(index));
    h.Update(prefix.data(), prefix.size());
    Digest out;
    h.DigestData(out.data);
    return out;
  }

  const MerklePathCircuit<F> &circuit_;
  const Outer &outer_;
  size_t domain_;
};

}  // namespace proofs::gordiehowe::folding
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_MERKLE_BLOCK_H_
