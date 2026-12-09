// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_BATCH_PREFIX_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_BATCH_PREFIX_H_

#include "gordiehowe/folding/signed_wallet_sumcheck.h"

namespace proofs::gordiehowe::folding {

// Public inputs to V2SignedBatchPrefix.aPreimage and hPreimage. The
// verifier supplies system metadata: two circuit IDs and the compiled
// system digest. Each lane discloses both roots, and optionally A's H
// response. The wallet statement already contains its public key and ID.
struct SignedWalletBatchDisclosure {
  struct Lane {
    std::array<std::array<uint8_t,32>,2> roots;
    ByteVector response;
  };
  std::array<uint8_t,96> system;
  std::vector<Lane> lanes;

  // With Boolean packet cells, one polynomial-basis equality checks up
  // to 256 original bits exactly. Every position is little-endian.
  static bool pin_bytes(AggregateFieldProgram<GF2_256<>>& p, size_t start,
                        std::span<const uint8_t> bytes) {
    if (start > p.bit_cells.size() || bytes.size() > (p.bit_cells.size()-start)/8) return false;
    const GF2_256<> h;
    for (size_t i = 0; i < bytes.size(); i += 32) {
      const size_t n = std::min<size_t>(32, bytes.size()-i);
      const size_t row = p.equations++;
      std::array<uint8_t,32> expected{};
      std::copy_n(bytes.begin()+i, n, expected.begin());
      const auto value = *h.of_bytes_field(expected.data());
      if (value != h.zero()) p.corners.push_back({row, 0, 0, value});
      for (size_t j = 0; j < 8*n; ++j) {
        std::array<uint64_t,4> mono{};
        mono[j/64] = uint64_t{1} << (j%64);
        p.corners.push_back({row, 1+p.bit_cells[start+8*i+j], 0, h.of_scalar_field(mono)});
      }
    }
    return true;
  }

  using Keys = std::array<ByteVector,2>;
  std::optional<Keys> derive(const Lane& data, std::span<const uint8_t> seed_bytes,
                             std::span<const uint8_t> statement) const {
    if (seed_bytes.size() != 32 || statement.size() != 1344 ||
        (!data.response.empty() && data.response.size() != 529*16)) return std::nullopt;
    Keys keys;
    BasicProofSeed<SHA256> seed;
    std::copy_n(seed_bytes.begin(), 32, seed.bytes);
    static constexpr char label[] = "gordiehowe:aggregation-signed-payment";
    BasicTranscript<SHA256> ts(reinterpret_cast<const uint8_t*>(label), sizeof(label)-1, seed);
    ts.write(system.data(), 32);
    ts.write(system.data()+32, 32);
    ts.write(statement.data(), statement.size());
    ts.write(system.data()+64, 32);
    static constexpr char tag[] = "experimental/relative-input-packing/v1";
    const std::array<std::array<uint64_t,4>,2> dimensions{{
        {2,24617,24197,463}, {8,248772,248219,619}}};
    for (size_t d = 0; d < 2; ++d) {
      std::array<uint8_t,32> dims;
      for (size_t j = 0; j < 4; ++j) u64_to_le(dims.data()+8*j, dimensions[d][j]);
      ts.write(reinterpret_cast<const uint8_t*>(tag), sizeof(tag));
      ts.write(dims.data(), dims.size());
      ts.write(data.roots[d].data(), 32);
    }
    keys[0].resize(32);
    ts.get(keys[0].data());
    if (!data.response.empty()) {
      const Fp64G2 inner;
      std::array<Fp64G2::Elt,529> elems;
      for (size_t j = 0; j < elems.size(); ++j) {
        const auto x = inner.of_bytes_field(data.response.data()+16*j);
        if (!x) return std::nullopt;
        elems[j] = *x;
      }
      // The first 32 stream bytes are the complete native write-back.
      // The remaining coefficient draws have no effect on the next key.
      std::array<uint8_t,32> head;
      ts.bytes(head.data(), head.size());
      ts.write(elems.data(), 1, elems.size(), inner);
      keys[1].resize(32);
      ts.get(keys[1].data());
    }
    return keys;
  }

  bool bind(AggregateFieldProgram<GF2_256<>>& p, std::span<const ByteVector> statements,
            std::span<const SignedWalletLayout> layouts, std::span<const size_t> packet_bits,
            std::vector<SignedWalletEvaluationInputs>& openings) const {
    if (lanes.size() != layouts.size() || lanes.size() != statements.size() ||
        lanes.size() != packet_bits.size() || lanes.size() != openings.size()) return false;
    for (size_t i = 0; i < lanes.size(); ++i) {
      auto& a = openings[i][0].columns;
      auto& h = openings[i][1].columns;
      if (!a || !h || !a->sampler || !h->sampler || !a->sampler->key.empty() ||
          a->sampler->seed.size() != 32 || h->sampler->seed != a->sampler->seed ||
          statements[i].size() != 1344) return false;
      const auto& data = lanes[i];
      const bool disclose_response = !data.response.empty();
      if ((disclose_response && (data.response.size() != 529*16 || !h->sampler->key.empty())) ||
          (!disclose_response && h->sampler->key.size() != 32)) return false;
      auto keys = derive(data, a->sampler->seed, statements[i]);
      if (!keys) return false;
      a->sampler->key = std::move((*keys)[0]);
      constexpr std::array<size_t,2> root_offset{464,1008};
      for (size_t d = 0; d < 2; ++d)
        if (!pin_bytes(p, packet_bits[i]+8*(layouts[i].sections()[d].start+root_offset[d]), data.roots[d]))
          return false;
      if (disclose_response) {
        h->sampler->key = std::move((*keys)[1]);
        const size_t offset = SignedWalletResponses::response_offset(layouts[i], false, 1);
        if (!pin_bytes(p, packet_bits[i]+8*offset, data.response)) return false;
      }
    }
    return true;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
