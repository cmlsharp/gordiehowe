// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_PUBLIC_OPENINGS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_PUBLIC_OPENINGS_H_

#include "gordiehowe/folding/signed_wallet_batch_prefix.h"
#include "gordiehowe/folding/signed_wallet_opened_columns.h"

namespace proofs::gordiehowe::folding {

// In a public outer proof, the verifier may hash disclosed opening bytes.
// Pin the original root and every byte from the first nonce through the last
// sibling. The opening solver binds the missing fstar and R values separately.
struct SignedWalletPublicOpenings {
  struct Domain { AggregateDigest root; ByteVector tail; };
  std::vector<std::array<Domain,2>> lanes;

  static std::optional<std::array<Domain,2>> read(const SignedWalletLayout& layout,
                                                  std::span<const uint8_t> packet) {
    if (!layout.matches_controls(packet)) return std::nullopt;
    std::array<Domain,2> out;
    for (size_t d = 0; d < 2; ++d) {
      const auto section = layout.sections()[d];
      const size_t root = section.start+(d ? 1008 : 464);
      const size_t nonce = SignedWalletResponses::nonce_offset(layout, d);
      if (root+32 > nonce || nonce > section.end || section.end > packet.size()) return std::nullopt;
      std::copy_n(packet.begin()+root, 32, out[d].root.data);
      out[d].tail.assign(packet.begin()+nonce, packet.begin()+section.end);
    }
    return out;
  }

  template <class I>
  static bool verify(const I& inner, const SignedWalletLayout& layout, const Domain& data,
                     const EvaluationColumnInputs& columns,
                     std::span<const SignedWalletHLeaf> private_leaves) {
    constexpr bool binary = I::kCharacteristicTwo;
    constexpr size_t queries = binary ? 34 : 49, sent_rows = binary ? 54 : 30;
    constexpr size_t n = binary ? 9795-653 : 3584-512;
    const size_t nonce = SignedWalletResponses::nonce_offset(layout, binary);
    const auto section = layout.sections()[binary];
    if (nonce > section.end || data.tail.size() != section.end-nonce ||
        data.tail.size() < 64*queries || columns.positions.size() != queries) return false;
    for (const auto& control : layout.controls()) {
      if (control.offset >= nonce && control.offset < section.end &&
          u32_of_le(data.tail.data()+(control.offset-nonce)) != control.value) return false;
    }
    std::array<bool,queries> hidden{};
    std::array<AggregateDigest,queries> leaves;
    for (const auto& c : private_leaves) {
      if (!binary || c.ordinal >= queries || hidden[c.ordinal]) return false;
      hidden[c.ordinal] = true;
      leaves[c.ordinal] = c.digest;
    }
    const size_t public_queries = queries-private_leaves.size();
    if (columns.r.size() != 16*public_queries || columns.fstar.size() != 16*public_queries) return false;
    auto sorted = columns.positions;
    std::sort(sorted.begin(), sorted.end());
    if (sorted.back() >= n || std::adjacent_find(sorted.begin(), sorted.end()) != sorted.end()) return false;
    // Read each alternating native run once, using the wallet subfield basis.
    // Hash a full-width encoding even when the column stream used a short one.
    std::array<SHA256,queries> hashes;
    size_t pub = 0;
    for (size_t j = 0; j < queries; ++j) {
      if (hidden[j]) continue;
      if (!inner.of_bytes_field(columns.fstar.data()+16*pub) ||
          !inner.of_bytes_field(columns.r.data()+16*pub)) return false;
      hashes[j].Update(&kMerkleLeafTag, 1);
      hashes[j].Update(data.tail.data()+64*j, 64);
      hashes[j].Update(columns.fstar.data()+16*pub, 16);
      hashes[j].Update(columns.r.data()+16*pub, 16);
      ++pub;
    }
    size_t value = 0;
    for (const auto& run : layout.column_runs()[binary]) {
      if (run.offset < nonce || run.offset > section.end || run.count > (section.end-run.offset)/run.width)
        return false;
      const uint8_t* cursor = data.tail.data()+(run.offset-nonce);
      for (size_t i = 0; i < run.count; ++i, cursor += run.width, ++value) {
        const size_t j = value%queries;
        const auto x = run.subfield ? inner.of_bytes_subfield(cursor) : inner.of_bytes_field(cursor);
        if (!x || inner.in_subfield(*x) != run.subfield ||
            (value/queries == 1 && !run.subfield)) return false;
        if (!hidden[j]) {
          std::array<uint8_t,16> full;
          inner.to_bytes_field(full.data(), *x);
          hashes[j].Update(full.data(), full.size());
        }
      }
    }
    if (value != sent_rows*queries) return false;
    for (size_t j = 0; j < queries; ++j) if (!hidden[j]) hashes[j].DigestData(leaves[j].data);
    const auto path = layout.sibling_offset(binary, 0);
    if (!path || *path < nonce || *path > section.end || (section.end-*path)%32) return false;
    std::vector<AggregateDigest> siblings((section.end-*path)/32);
    for (size_t i = 0; i < siblings.size(); ++i)
      std::copy_n(data.tail.data()+(*path-nonce)+32*i, 32, siblings[i].data);
    return BasicMerkleTreeVerifier<SHA256>(n, data.root).verify_compressed_proof(
        siblings.data(), siblings.size(), leaves.data(), columns.positions.data(), queries);
  }

  bool bind(AggregateFieldProgram<GF2_256<>>& p, std::span<const SignedWalletLayout> layouts,
            std::span<const size_t> starts, std::span<const SignedWalletEvaluationInputs> openings,
            std::span<const SignedWalletHLeafClaims> leaves) const {
    if (lanes.size() != layouts.size() || starts.size() != layouts.size() ||
        openings.size() != layouts.size() || (!leaves.empty() && leaves.size() != layouts.size())) return false;
    for (size_t i = 0; i < lanes.size(); ++i) {
      for (size_t d = 0; d < 2; ++d) {
        const auto& data = lanes[i][d];
        const auto& columns = openings[i][d].columns;
        if (!columns) return false;
        const std::span<const SignedWalletHLeaf> hidden =
            d && !leaves.empty() ? std::span<const SignedWalletHLeaf>(leaves[i]) : std::span<const SignedWalletHLeaf>{};
        if (!(d ? verify(GF2_128<>{}, layouts[i], data, *columns, hidden)
                : verify(Fp64G2{}, layouts[i], data, *columns, {}))) return false;
        const size_t root = layouts[i].sections()[d].start + (d ? 1008 : 464);
        const size_t nonce = SignedWalletResponses::nonce_offset(layouts[i], d);
        if (!SignedWalletBatchDisclosure::pin_bytes(p, starts[i]+8*root, data.root.data) ||
            !SignedWalletBatchDisclosure::pin_bytes(p, starts[i]+8*nonce, data.tail)) return false;
      }
    }
    return true;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
