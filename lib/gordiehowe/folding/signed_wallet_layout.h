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
#include "gordiehowe/proof_layout.h"

namespace proofs::gordiehowe::folding {

// A signed wallet proof's structural words: each domain's column-run
// lengths and Merkle digest count, the only words that move the domains'
// sections. The wallet system's proof layout (ProofLayout, the compiled
// system's proof_layout()) gives everything else: the head, the seal, and
// each fixed component's place in its domain's section. The caller's
// statement and program pin identify the system. The wallet has two
// domains, A then H.
//
// The folding circuits are written for one wallet's dimensions (fits):
// its queries, sent rows, code lengths, evaluation rounds and response
// sizes. A layout of any other wallet is refused here, where every reader
// of a wallet packet starts.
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

  // The words of PACKET, a proof of the wallet system WALLET lays out.
  static std::optional<SignedWalletLayout> from_packet(const ProofLayout& wallet,
                                                      std::span<const uint8_t> packet) {
    return decode(wallet, packet.size(), [&](size_t off) -> std::optional<uint32_t> {
      return u32_of_le(packet.data() + off);
    });
  }

  // The words HEADER lists (header()) for a proof of PACKET_BYTES bytes.
  static std::optional<SignedWalletLayout> from_header(const ProofLayout& wallet,
                                                      std::span<const uint8_t> header,
                                                      size_t packet_bytes) {
    auto decoded = decode(wallet, packet_bytes, [&](size_t) -> std::optional<uint32_t> {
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
  // The proof's seed bytes (its first bytes).
  size_t seed_bytes() const { return seed_bytes_; }
  // Domain D's fixed components in the packet: its batch messages (at the
  // section's start), its Merkle root, its sumcheck through the stage
  // measurements, its low-degree test's and linear test's responses; and
  // its tree's leaves.
  size_t batch_bytes(size_t d) const { return fixed_[d].batch; }
  size_t root_at(size_t d) const { return sections_[d].start + fixed_[d].root; }
  size_t sumcheck_bytes(size_t d) const { return fixed_[d].sumcheck; }
  size_t y_ldt_at(size_t d) const { return sections_[d].start + fixed_[d].y_ldt; }
  size_t y_ldt_bytes(size_t d) const { return fixed_[d].y_ldt_bytes; }
  size_t y_dot_at(size_t d) const { return y_ldt_at(d) + fixed_[d].y_ldt_bytes; }
  size_t y_dot_bytes(size_t d) const { return fixed_[d].y_dot_bytes; }
  size_t tree_size(size_t d) const { return fixed_[d].leaves; }

  // Whether WALLET is the wallet the folding circuits are written for: a
  // 32-byte seed and seal, canonical columns, and per domain (A, H) the
  // opened columns (49, 34), sent rows (30, 54), tree leaves (3072, 9142),
  // field element bytes (16 and 8, 16 and 2), the low-degree test's
  // response (512 + 17, 653 + 29 elements), the linear test's (1 + 2 * 9 +
  // 512, 1 + 2 * 10 + 653 elements), 32-byte roots and digests, no link,
  // and no quadratic test.
  static bool fits(const ProofLayout& wallet) {
    struct Shape { size_t opened, sent_rows, leaves, sub, k, ldt_extra, rounds; };
    constexpr std::array<Shape, 2> shapes{Shape{49, 30, 3072, 8, 512, 17, 9},
                                          Shape{34, 54, 9142, 2, 653, 29, 10}};
    if (wallet.seed != 32 || wallet.seal != 32 || wallet.domains.size() != 2 ||
        wallet.coding != ColumnCoding::kCanonical)
      return false;
    for (size_t d = 0; d < 2; ++d) {
      const Shape& e = shapes[d];
      const DomainProofLayout& l = wallet.domains[d];
      const ZkProofLayout& z = l.zk;
      if (l.link || l.link_gkr || z.opened != e.opened || z.sent_rows != e.sent_rows ||
          z.leaves != e.leaves || z.full_bytes != 16 || z.subfield_bytes != e.sub ||
          z.digest_bytes != 32 || z.fixed.root != 32 ||
          z.fixed.y_ldt != 16 * (e.k + e.ldt_extra) ||
          z.fixed.y_dot != 16 * (1 + 2 * e.rounds + e.k) || z.fixed.y_quad_0 ||
          z.fixed.y_quad_2 || z.fixed.nonces != 64 * e.opened)
        return false;
    }
    return true;
  }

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
    program.corner(row, 1 + cell, 0, h.one());
    if (value) program.corner(row, 0, 0, h.one());
  }

 private:
  SignedWalletLayout() = default;

  // As ProofLayout::locate, with the words from READ.
  template <class Read>
  static std::optional<SignedWalletLayout> decode(const ProofLayout& wallet, size_t bytes,
                                                  Read read) {
    const size_t head = wallet.seed + wallet.late_total();
    if (!fits(wallet) || bytes < head || bytes - head < wallet.seal) return std::nullopt;
    SignedWalletLayout layout;
    layout.packet_bytes_ = bytes;
    layout.seed_bytes_ = wallet.seed;
    for (size_t d = 0; d < 2; ++d) {
      const DomainProofLayout& l = wallet.domains[d];
      const ZkProofBytes& f = l.zk.fixed;
      const size_t root = l.batch + l.link + l.link_gkr;
      layout.fixed_[d] = {l.batch, root, f.sumcheck + f.packed_m + f.extension_m,
                          root + f.root + f.sumcheck + f.packed_m + f.extension_m,
                          f.y_ldt, f.y_dot, l.zk.leaves};
    }
    size_t cursor = head;
    const size_t end = bytes - wallet.seal;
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
    for (size_t d = 0; d < 2; ++d) {
      const ZkProofLayout& z = wallet.domains[d].zk;
      const size_t start = cursor;
      if (!skip(wallet.domains[d].prefix())) return std::nullopt;
      size_t left = z.elements();
      size_t prev = 0;
      bool full = true, first = true;
      while (left) {
        const auto count = word();
        // The reader's rules (ColumnRuns::read): at most the cap, and under
        // canonical coding no empty run but the first or one after the cap.
        if (!count || *count > left || *count > z.max_run ||
            (wallet.coding == ColumnCoding::kCanonical && !first && !*count &&
             prev != z.max_run))
          return std::nullopt;
        const size_t width = full ? z.full_bytes : z.subfield_bytes;
        if (*count) layout.runs_[d].push_back({cursor, *count, width, !full});
        if (*count > (end - cursor) / width || !skip(*count * width)) return std::nullopt;
        left -= *count;
        prev = *count;
        full = !full;
        first = false;
      }
      const auto siblings = word();
      if (!siblings || *siblings < z.min_digests || *siblings > z.max_digests ||
          *siblings > (end - cursor) / z.digest_bytes ||
          !skip(z.digest_bytes * *siblings)) return std::nullopt;
      layout.sections_[d] = {start, cursor};
      layout.sibling_counts_[d] = *siblings;
    }
    if (cursor != end) return std::nullopt;
    return layout;
  }

  // A domain's fixed components: offsets from its section's start, and
  // sizes.
  struct Fixed {
    size_t batch = 0, root = 0, sumcheck = 0, y_ldt = 0, y_ldt_bytes = 0, y_dot_bytes = 0;
    size_t leaves = 0;
  };
  size_t packet_bytes_ = 0, seed_bytes_ = 0;
  std::array<Fixed, 2> fixed_{};
  std::array<Section, 2> sections_{};
  std::array<std::vector<ColumnRun>, 2> runs_;
  std::array<size_t, 2> sibling_counts_{};
  std::vector<Control> controls_;
};

}  // namespace proofs::gordiehowe::folding
#endif
