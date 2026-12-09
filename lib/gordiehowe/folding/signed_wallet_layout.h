// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_LAYOUT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_LAYOUT_H_

#include <array>
#include <cstdint>
#include <optional>
#include <span>
#include <vector>

#include "gordiehowe/folding/aggregation_gkr.h"

namespace proofs::gordiehowe::folding {

// The signed V2 ROM profile in V2WalletWireSigned.lean. The only controls
// affecting a domain's length are its alternating column runs and Merkle count.
// The caller's statement and program pin identify the field/layout profile.
class SignedWalletLayout {
 public:
  struct Control {
    size_t offset;
    uint32_t value;
    bool operator==(const Control&) const = default;
  };
  struct Section {
    size_t start, end;
    bool operator==(const Section&) const = default;
  };
  struct ColumnRun {
    size_t offset, count, width;
    bool subfield;
  };

  static constexpr size_t kSeedBytes = 32, kPhaseBytes = 1296, kSealBytes = 32;

  static std::optional<SignedWalletLayout> from_packet(std::span<const uint8_t> packet) {
    return decode(packet.size(), [&](size_t off) -> std::optional<uint32_t> {
      return u32_of_le(packet.data() + off);
    });
  }

  static std::optional<SignedWalletLayout> from_header(std::span<const uint8_t> header,
                                                      size_t packet_bytes) {
    auto decoded = decode(packet_bytes, [&](size_t) -> std::optional<uint32_t> {
      if (header.size() < 4) return std::nullopt;
      const uint32_t value = u32_of_le(header.data());
      header = header.subspan(4);
      return value;
    });
    return header.empty() ? decoded : std::nullopt;
  }

  ByteVector header() const {
    ByteVector bytes(4 * controls_.size());
    for (size_t i = 0; i < controls_.size(); ++i)
      u32_to_le(bytes.data() + 4*i, controls_[i].value);
    return bytes;
  }

  const std::vector<Control>& controls() const { return controls_; }
  const std::array<Section, 2>& sections() const { return sections_; }
  const std::array<std::vector<ColumnRun>, 2>& column_runs() const { return runs_; }
  size_t packet_bytes() const { return packet_bytes_; }

  std::optional<size_t> sibling_offset(size_t domain, size_t slot) const {
    if (domain >= sections_.size() || slot >= sibling_counts_[domain]) return std::nullopt;
    return sections_[domain].end - 32 * (sibling_counts_[domain] - slot);
  }

  // Only the public structural bytes are compared here. Field decoding,
  // authentication and acceptance belong to the ordinary wallet relation.
  bool matches_controls(std::span<const uint8_t> packet) const {
    if (packet.size() != packet_bytes_) return false;
    for (const auto& control : controls_)
      if (u32_of_le(packet.data() + control.offset) != control.value) return false;
    return true;
  }

  // The supplied bit tape already participates in the two-field equality
  // argument. Add a linear equation on its binary copy for each control bit.
  // first_bit is the first bit of this wallet's payload, after any framing.
  bool constrain_controls(AggregateFieldProgram<GF2_256<>>& program, size_t first_bit) const {
    if (first_bit > program.bit_cells.size() ||
        packet_bytes_ > (program.bit_cells.size() - first_bit) / 8 ||
        controls_.size() > (SIZE_MAX - program.equations) / 32 || program.schedule.empty())
      return false;
    for (const auto& c : controls_)
      for (size_t b = 0; b < 32; ++b)
        if (program.bit_cells[first_bit + 8*c.offset + b] >= program.cells()) return false;
    const GF2_256<> h;
    for (const auto& c : controls_) {
      for (size_t b = 0; b < 32; ++b) {
        constrain_bit(program, h, program.bit_cells[first_bit + 8*c.offset + b], (c.value >> b) & 1);
      }
    }
    return true;
  }

  static void constrain_bit(AggregateFieldProgram<GF2_256<>>& program, const GF2_256<>& h,
                            size_t cell, bool value) {
    const size_t row = program.equations++;
    program.corners.push_back({row, 1 + cell, 0, h.one()});
    if (value) program.corners.push_back({row, 0, 0, h.one()});
  }

 private:
  SignedWalletLayout() = default;
  struct Shape {
    size_t prefix, requests, sent_rows, short_width, path_height;
  };
  // Prefixes include GKR, the responses, and the per-column nonces.
  static constexpr std::array<Shape, 2> kDomains{{
    {6512 + 8464 + 8496 + 3136, 49, 30, 8, 13},
    {6800 + 10912 + 10784 + 2176, 34, 54, 2, 15}
  }};

  template <class Read>
  static std::optional<SignedWalletLayout> decode(size_t bytes, Read read) {
    if (bytes < kSeedBytes + kPhaseBytes + kSealBytes) return std::nullopt;
    SignedWalletLayout layout;
    layout.packet_bytes_ = bytes;
    size_t cursor = kSeedBytes + kPhaseBytes;
    const size_t end = bytes - kSealBytes;
    auto skip = [&](size_t n) {
      if (n > end - cursor) return false;
      cursor += n;
      return true;
    };
    auto word = [&]() -> std::optional<uint32_t> {
      const size_t off = cursor;
      if (!skip(4)) return std::nullopt;
      auto w = read(off);
      if (w) layout.controls_.push_back({off, *w});
      return w;
    };
    for (size_t d = 0; d < kDomains.size(); ++d) {
      const auto& shape = kDomains[d];
      const size_t start = cursor;
      if (!skip(shape.prefix)) return std::nullopt;
      size_t left = shape.requests * shape.sent_rows;
      bool full = true, first = true;
      while (left) {
        const auto count = word();
        // Both known row totals are below the native 2^25-1 run limit.
        if (!count || *count > left || (!first && !*count)) return std::nullopt;
        const size_t width = full ? 16 : shape.short_width;
        if (*count) layout.runs_[d].push_back({cursor, *count, width, !full});
        if (!skip(*count * width)) return std::nullopt;
        left -= *count;
        full = !full;
        first = false;
      }
      const auto siblings = word();
      if (!siblings || *siblings < shape.requests || *siblings > shape.requests * shape.path_height ||
          !skip(size_t{32} * *siblings)) return std::nullopt;
      layout.sections_[d] = {start, cursor};
      layout.sibling_counts_[d] = *siblings;
    }
    if (cursor != end) return std::nullopt;
    return layout;
  }

  size_t packet_bytes_ = 0;
  std::array<Section, 2> sections_{};
  std::array<std::vector<ColumnRun>, 2> runs_;
  std::array<size_t, 2> sibling_counts_{};
  std::vector<Control> controls_;
};

}  // namespace proofs::gordiehowe::folding
#endif
