// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_WALLET_PLAN_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_WALLET_PLAN_H_

#include "gordiehowe/folding/issued_merkle_block.h"
#include "gordiehowe/folding/packed_sha_rows.h"
#include "gordiehowe/folding/signed_wallet_opened_columns.h"
#include "gordiehowe/folding/wallet_replay.h"

namespace proofs::gordiehowe::folding {

// Logical addresses are in the concatenation of all SHA message blocks.
// The physical ports also include the incoming and outgoing chaining states.
struct PackedWalletPlan {
  using Block = PackedShaRows::Block;
  using Opening = MerkleOpening<SHA256>;
  using Segments = std::array<std::array<SHA256Segment, 2>, 2>;
  using Bytes = ByteVector;
  using State = SHA256Segment::State;
  static constexpr size_t kPrefix = 1328;
  static constexpr std::array<size_t, 2> kPre{6512, 6800}, kRound{304, 336}, kH{8464, 10912},
      kE{8192, 10448}, kRequests{49, 34}, kWidth{32, 56};
  static constexpr size_t kLaneBytes = kPrefix + 6512 + 6800 + 304 + 336 + 32 + 4 * 96;
  static constexpr std::array<size_t, 2> kDomains{0, 1};
  static constexpr size_t kOddWords = 529 + 512 + 49 * 32;
  static constexpr size_t kMaxRows = 4096;
  static constexpr size_t lane_bytes(bool early) {
    return early ? kLaneBytes - 16 * (308 + 29) + 48 * 31 + 192 : kLaneBytes;
  }
  static constexpr size_t odd_words(bool early) { return kOddWords + (early ? 357 : 0); }
  static constexpr size_t max_blocks(bool early) { return early ? 5632 : kMaxRows; }
  explicit PackedWalletPlan(bool early = false) : early(early) {}
  const bool early;
  std::vector<PackedTranscriptRows::Xof> xofs;

  struct Domain {
    EvaluationSumcheckInputs eval;
    Bytes rounds;
    IssuedRounds gkr;
    size_t gkr_start = 0;
    size_t h = 0, e = 0;
    std::vector<size_t> columns;
  };
  struct Link {
    uint32_t dest, src, length;
    bool fixed;
  };
  std::vector<std::array<Domain, 2>> lanes;
  std::vector<Block> blocks;
  std::vector<Link> links;
  Bytes constants;

  static size_t port(size_t message) { return 128 * (message / 64) + 32 + message % 64; }
  uint8_t byte(size_t message) const { return blocks[message / 64][32 + message % 64]; }
  size_t rows() const { return std::bit_ceil(blocks.size()); }

  // Only data still consumed by native replay goes on the wire. The two
  // roots and round coefficients remain at their original positions.
  template <class Prepare>
  bool add(std::span<const uint8_t> statement, const Bytes* packet, Bytes& prefix,
           Prepare& prepare) {
    if (statement.size() != 1344) return false;
    const Bytes st(statement.begin(), statement.end());
    auto wallet = prepare(st);
    Segments segments{};
    std::optional<SignedWalletLayout> layout;
    std::optional<WalletReplay> original;
    std::array<IssuedRounds, 2> capture, replay;
    const size_t stride = lane_bytes(early);
    const size_t offset = lanes.size() * stride;
    if (packet) {
      layout = SignedWalletLayout::from_packet(wallet.proof_layout(), *packet);
      if (!layout || offset != prefix.size()) return false;
      original = replay_wallet(wallet, *packet, kDomains, PathEncoding::kComplete,
                               options(SegmentCheck::kCapture));
      if (!original) return false;
      for (size_t d : kDomains) {
        const auto& t = original->domain(d);
        if (!t.opening.responses || (early && !t.gkr_rounds)) return false;
        segments[d] = *t.opening.responses;
        if (early) capture[d] = *t.gkr_rounds;
      }
      auto copy = [&](size_t off, size_t count) {
        prefix.insert(prefix.end(), packet->begin() + off, packet->begin() + off + count);
      };
      copy(0, kPrefix);
      for (size_t d : kDomains) {
        const auto start = layout->sections()[d].start;
        if (early) {
          copy(start, kGkrStart[d]);
          if (!write_rounds(capture[d], prefix, d)) return false;
          const auto last = kGkrStart[d] + 16 * kGkrWords[d];
          copy(start + last, kPre[d] - last);
        } else
          copy(start, kPre[d]);
        copy(start + kPre[d] + kH[d], kRound[d]);
        for (const auto& seg : segments[d]) {
          prefix.insert(prefix.end(), seg.end.begin(), seg.end.end());
          prefix.insert(prefix.end(), seg.suffix.begin(), seg.suffix.end());
        }
      }
      copy(packet->size() - 32, 32);
    }
    if (offset + stride > prefix.size()) return false;
    // Both parties reconstruct the identical native verifier around the
    // hidden sections. Zero columns have a canonical all-short encoding.
    ReadBuffer in(prefix.data() + offset, stride);
    Bytes placeholder;
    auto take = [&](size_t n) {
      const auto* b = in.next(n);
      placeholder.insert(placeholder.end(), b, b + n);
    };
    take(kPrefix);
    auto& lane = lanes.emplace_back();
    for (size_t d : kDomains) {
      if (early) {
        take(kGkrStart[d]);
        read_rounds(in, replay[d], placeholder, d);
        take(kPre[d] - kGkrStart[d] - 16 * kGkrWords[d]);
      } else
        take(kPre[d]);
      placeholder.resize(placeholder.size() + kH[d]);
      take(kRound[d]);
      lane[d].rounds.assign(placeholder.end() - kRound[d], placeholder.end());
      for (auto& seg : segments[d]) {
        seg = {};
        seg.replay = true;
        in.next(32, seg.end.data());
        in.next(64, seg.suffix.data());
      }
      placeholder.resize(placeholder.size() + kE[d] + 64 * kRequests[d]);
      const size_t sent = kRequests[d] * (kWidth[d] - 2);
      append_block_u32(placeholder, 0);
      append_block_u32(placeholder, sent);
      placeholder.resize(placeholder.size() + sent * (d ? 2 : 8));
      // Path lengths follow uniquely from the challenge positions.
      append_block_u32(placeholder, kRequests[d]);
    }
    take(32);
    if (in.remaining()) return false;
    std::array<DeferredSegments, 2> deferred;
    for (size_t d : kDomains) {
      deferred[d].responses = segments[d];
      if (early) deferred[d].rounds = std::move(replay[d]);
    }
    const auto pending = replay_wallet(wallet, placeholder, kDomains, PathEncoding::kOmitted,
                                       options(SegmentCheck::kDefer), deferred);
    if (!pending) return false;
    const auto first = blocks.size();
    for (size_t d : kDomains) {
      const auto& p = pending->opening(d);
      const auto& t = pending->domain(d);
      auto& x = lane[d];
      auto evaluation = evaluation_inputs(t.opening);
      if (!evaluation || !evaluation->columns || !t.opening.responses ||
          (early && !t.gkr_rounds) || p.tree_size != (d ? 9142 : 3072) ||
          p.positions.size() != kRequests[d] || p.positions != evaluation->columns->positions ||
          (original &&
           (original->opening(d).positions != p.positions || original->opening(d).root != p.root)))
        return false;
      // The replayed segments: the caller's outgoing states, completed.
      segments[d] = *t.opening.responses;
      x.eval = std::move(*evaluation);
      if (segments[d][0].bytes != kH[d] || segments[d][1].bytes != kE[d]) return false;
      auto response = [&](size_t j) {
        const auto* data =
            packet ? packet->data() + SignedWalletResponses::response_offset(*layout, d, 1 - j)
                   : nullptr;
        return segment(segments[d][j], data);
      };
      if (early) {
        x.gkr = *t.gkr_rounds;
        if (packet && (capture[d].points.size() != x.gkr.points.size() ||
                       capture[d].payload.size() != x.gkr.payload.size()))
          return false;
        bind_rounds(x, packet ? capture[d] : x.gkr, std::span(placeholder).first(32));
      }
      x.h = response(0);
      x.e = response(1);
      std::vector<Bytes> columns(kRequests[d], Bytes(64 + 16 * kWidth[d]));
      if (packet) {
        if (!original->domain(d).opening.columns) return false;
        const auto& c = *original->domain(d).opening.columns;
        if (c.r.size() != 16 * kRequests[d] || c.fstar.size() != c.r.size()) return false;
        for (size_t j = 0; j < kRequests[d]; ++j) {
          auto* out = columns[j].data();
          const auto base = SignedWalletResponses::nonce_offset(*layout, d);
          std::copy_n(packet->data() + base + 64 * j, 64, out);
          std::copy_n(c.fstar.data() + 16 * j, 16, out + 64);
          std::copy_n(c.r.data() + 16 * j, 16, out + 80);
        }
        if (!(d ? expand(GF2_128<>{}, *layout, *packet, columns)
                : expand(Fp64G2{}, *layout, *packet, columns)))
          return false;
      }
      if (!tree(p, columns, x, original ? &original->opening(d) : nullptr)) return false;
    }
    return blocks.size() - first <= max_blocks(early) &&
           (!early || xofs.size() == 339 * lanes.size());
  }

 private:
  // The replays' records: the evaluation test's and its columns', and the
  // responses and (with early rounds) the GKR rounds under CHECK.
  DomainTrace<SHA256>::Options options(SegmentCheck check) const {
    DomainTrace<SHA256>::Options o;
    o.opening.evaluation = o.opening.columns = o.opening.batch_seed = true;
    o.opening.responses = check;
    if (early) o.gkr_rounds = check;
    return o;
  }

  // The exact layer dimensions of the signed V2 ROM circuits. Replay
  // also checks the order and kind of every point against the circuit.
  static constexpr std::array<size_t, 16> kOddLogs{4,  4,  5,  6,  6,  7,  8,  11,
                                                   11, 12, 13, 14, 15, 16, 16, 15};
  static constexpr std::array<size_t, 15> kBinaryLogs{3,  4,  4,  5,  6,  7,  8, 11,
                                                      12, 13, 13, 13, 13, 14, 19};
  static constexpr std::array<size_t, 2> kGkrStart{496, 1040}, kGkrWords{374, 335};
  using Point = IssuedRounds::Point;
  static bool write_rounds(const IssuedRounds& cut, Bytes& out, size_t d) {
    auto write = [&](const auto& value) { out.insert(out.end(), value.begin(), value.end()); };
    const size_t begin = out.size();
    for (const auto& p : cut.points) {
      if (p.kind == Point::kMasked) {
        const auto skip = &p == &cut.points.back() ? 0 : 16;
        out.insert(out.end(), cut.payload.begin() + p.start() + skip,
                   cut.payload.begin() + p.start() + 32);
        write(p.key);
      } else {
        out.insert(out.end(), p.head.begin(), p.head.begin() + 16);
        if (p.kind == Point::kD) write(p.replacement);
      }
    }
    write(cut.segment.end);
    write(cut.segment.suffix);
    return out.size() - begin == 16 * (1 + (d ? 145 + 5 * 15 : 163 + 5 * 16)) + 96;
  }
  static void read_rounds(ReadBuffer& in, IssuedRounds& cut, Bytes& placeholder, size_t d) {
    auto logs = d ? std::span<const size_t>(kBinaryLogs) : std::span<const size_t>(kOddLogs);
    for (size_t layer = 0; layer < logs.size(); ++layer) {
      const auto log = logs[layer];
      for (size_t j = 0; j < log; ++j) in.next(16, cut.add(Point::kPair).head.data());
      placeholder.resize(placeholder.size() + 32 * log);
      auto& terminal = cut.add(Point::kD);
      in.next(16, terminal.head.data());
      in.next(16, terminal.replacement.data());
      placeholder.insert(placeholder.end(), terminal.replacement.begin(),
                         terminal.replacement.end());
      const size_t skip = layer + 1 == logs.size() ? 0 : 16;
      placeholder.resize(placeholder.size() + skip);
      auto* m = in.next(32 - skip);
      placeholder.insert(placeholder.end(), m, m + 32 - skip);
      in.next(32, cut.add(Point::kMasked).key.data());
    }
    cut.segment.replay = true;
    in.next(32, cut.segment.end.data());
    in.next(64, cut.segment.suffix.data());
  }

  // A point's key is the digest of the transcript up to (but excluding)
  // its own challenge write-back. Reuse all the completed compressions.
  // Hash just the remaining bytes, delimiter and *absolute* bit length.
  size_t snapshot(size_t begin, const SHA256Segment& seg, size_t length) {
    const size_t full = (seg.lead + length) / 64, rest = (seg.lead + length) % 64;
    const size_t start = begin - seg.lead + full * 64;
    const size_t prior = full ? start / 64 * 128 - 32 : SIZE_MAX;
    State state = seg.start;
    if (full) std::copy_n(blocks[prior / 128].data() + 96, 32, state.begin());
    Bytes bytes(rest < 56 ? 64 : 128);
    for (size_t i = 0; i < rest; ++i) bytes[i] = byte(start + i);
    bytes[rest] = 0x80;
    for (size_t i = 0; i < 8; ++i)
      bytes[bytes.size() - 1 - i] = ((seg.before + length) * 8) >> (8 * i);
    size_t dst = blocks.size() * 64;
    const auto last = chain(state, bytes, prior);
    if (rest) link(port(dst), port(start), rest);
    pin(port(dst + rest), std::span(bytes).subspan(rest, 64 - rest));
    if (bytes.size() == 128) pin(port(dst + 64), std::span(bytes).subspan(64));
    return last;
  }

  void bind_rounds(Domain& d, const IssuedRounds& data, std::span<const uint8_t> seed) {
    const auto& cut = d.gkr;
    const size_t base = segment(cut.segment, data.payload.data());
    d.gkr_start = base;
    auto parts = [&](size_t offset, size_t count, auto visit) {
      for (size_t i = 0; i < count;) {
        const size_t src = base + offset + i;
        const size_t step = std::min(count - i, 64 - src % 64);
        visit(port(src), i, step);
        i += step;
      }
    };
    auto fixed = [&](size_t offset, size_t count) {
      parts(offset, count, [&](size_t pos, size_t off, size_t n) {
        pin(pos, std::span(cut.payload).subspan(offset + off, n));
      });
    };
    for (size_t j = 0; j < cut.points.size(); ++j) {
      const auto& p = cut.points[j];
      fixed(p.offset, p.start() - p.offset);
      fixed(p.writeback() - 9, 9);
      const size_t hash = snapshot(base, cut.segment, p.writeback() - 9);
      if (p.kind == Point::kMasked) {
        const size_t skip = j + 1 == cut.points.size() ? 0 : 16;
        fixed(p.start() + skip, 32 - skip);
        pin(hash, p.key);
        fixed(p.writeback(), 32);
      } else {
        const auto& private_point = data.points[j];
        const size_t at = PackedTranscriptRows::kXofBase + 96 * xofs.size();
        auto& x = xofs.emplace_back();
        std::copy(private_point.key.begin(), private_point.key.end(), x.begin());
        std::copy(seed.begin(), seed.end(), x.begin() + 32);
        std::copy(private_point.head.begin(), private_point.head.end(), x.begin() + 64);
        copy(at, hash);
        pin(at + 32, seed);
        pin(at + 64, std::span(p.head).first(16));
        parts(p.writeback(), 32,
              [&](size_t dst, size_t i, size_t n) { link(dst, at + 64 + i, n); });
      }
    }
  }

  template <class I>
  static bool expand(const I& f, const SignedWalletLayout& layout, const Bytes& packet,
                     std::vector<Bytes>& columns) {
    constexpr size_t d = I::kCharacteristicTwo;
    size_t at = 0;
    for (const auto& run : layout.column_runs()[d]) {
      auto* b = packet.data() + run.offset;
      for (size_t j = 0; j < run.count; ++j, b += run.width, ++at) {
        auto x = run.subfield ? f.of_bytes_subfield(b) : f.of_bytes_field(b);
        if (!x || at >= kRequests[d] * (kWidth[d] - 2)) return false;
        f.to_bytes_field(columns[at % kRequests[d]].data() + 96 + 16 * (at / kRequests[d]), *x);
      }
    }
    return at == kRequests[d] * (kWidth[d] - 2);
  }

  void pin(size_t at, std::span<const uint8_t> value) {
    if (value.empty()) return;
    links.push_back({uint32_t(at), uint32_t(constants.size()), uint32_t(value.size()), true});
    constants.insert(constants.end(), value.begin(), value.end());
  }
  void link(size_t dest, size_t src, size_t n) {
    links.push_back({uint32_t(dest), uint32_t(src), uint32_t(n), false});
  }
  void copy(size_t dest, size_t src) { link(dest, src, 32); }
  static State iv() {
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    return SHA256Segment::state(ctx);
  }
  // All state inputs are either public or connected to a previous output.
  size_t chain(const State& start, std::span<const uint8_t> data, size_t prior = SIZE_MAX) {
    check(!data.empty() && data.size() % 64 == 0, "unaligned SHA chain");
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    for (size_t i = 0; i < 8; ++i) {
      ctx.h[i] = 0;
      for (size_t j = 0; j < 4; ++j) ctx.h[i] = (ctx.h[i] << 8) | start[4 * i + j];
    }
    for (size_t i = 0; i < data.size(); i += 64) {
      const size_t at = 128 * blocks.size();
      if (i)
        copy(at, at - 32);
      else if (prior != SIZE_MAX)
        copy(at, prior);
      else
        pin(at, start);
      auto& block = blocks.emplace_back();
      auto state = SHA256Segment::state(ctx);
      std::copy(state.begin(), state.end(), block.begin());
      std::copy_n(data.data() + i, 64, block.data() + 32);
      SHA256_Transform(&ctx, data.data() + i);
      state = SHA256Segment::state(ctx);
      std::copy(state.begin(), state.end(), block.data() + 96);
    }
    return blocks.size() * 128 - 32;
  }
  size_t segment(const SHA256Segment& seg, const uint8_t* values) {
    const size_t begin = 64 * blocks.size();
    Bytes msg(seg.lead + seg.bytes - seg.tail);
    std::copy_n(seg.prefix.data(), seg.lead, msg.begin());
    if (values) std::copy_n(values, seg.bytes - seg.tail, msg.data() + seg.lead);
    const size_t last = chain(seg.start, msg);
    pin(port(begin), std::span(seg.prefix).first(seg.lead));
    pin(last, seg.end);
    // A public suffix goes in the next message slot. The transcript
    // resumes from the preceding state with exactly this partial block.
    if (seg.tail) {
      chain(iv(), seg.suffix);
      pin(port(begin + msg.size()), seg.suffix);
    }
    return begin + seg.lead;
  }

  // Only explicitly designated payload bytes may be free. Hash inputs
  // include the native Merkle tag and the entire SHA padding.
  size_t hash(uint8_t tag, std::span<const uint8_t> payload) {
    const size_t size = 1 + payload.size();
    const size_t start = blocks.size() * 64;
    Bytes msg((size + 9 + 63) / 64 * 64);
    msg[0] = tag;
    std::copy(payload.begin(), payload.end(), msg.begin() + 1);
    msg[size] = 0x80;
    for (size_t j = 0; j < 8; ++j) msg[msg.size() - 1 - j] = (size * 8) >> (8 * j);
    const size_t digest = chain(iv(), msg);
    pin(port(start), std::span(msg).first(1));
    for (size_t i = size; i < msg.size();) {
      const size_t n = std::min(msg.size() - i, 64 - i % 64);
      pin(port(start + i), std::span(msg).subspan(i, n));
      i += n;
    }
    return digest;
  }
  bool tree(const Opening& p, const std::vector<Bytes>& columns, Domain& out,
            const Opening* witness) {
    const size_t n = p.tree_size;
    std::vector<size_t> slot(2 * n, SIZE_MAX);
    auto positions = p.positions;
    std::sort(positions.begin(), positions.end());
    if (positions.back() >= n ||
        std::adjacent_find(positions.begin(), positions.end()) != positions.end())
      return false;
    for (size_t j = 0; j < columns.size(); ++j) {
      out.columns.push_back(64 * blocks.size() + 1 + 64);
      slot[n + p.positions[j]] = hash(kMerkleLeafTag, columns[j]);
    }
    size_t sibling = 0;
    for (size_t j = n; j-- > 1;) {
      if (slot[2 * j] == SIZE_MAX && slot[2 * j + 1] == SIZE_MAX) continue;
      const size_t start = blocks.size() * 64;
      std::array<uint8_t, 64> input{};
      for (size_t side = 0; side < 2; ++side) {
        const auto child = slot[2 * j + side];
        if (child == SIZE_MAX) {
          if (witness) {
            if (sibling >= witness->siblings.size()) return false;
            std::copy_n(witness->siblings[sibling].data, 32, input.data() + 32 * side);
          }
          ++sibling;
        } else {
          std::copy_n(blocks[child / 128].data() + 96, 32, input.data() + 32 * side);
          const size_t first = port(start + 1 + 32 * side);
          // The last byte of the right input is in a second compression.
          if (!side)
            copy(first, child);
          else {
            links.push_back({uint32_t(first), uint32_t(child), 31, false});
            links.push_back({uint32_t(port(start + 64)), uint32_t(child + 31), 1, false});
          }
        }
      }
      slot[j] = hash(kMerkleNodeTag, input);
    }
    if (slot[1] == SIZE_MAX || sibling < columns.size() ||
        (witness && sibling != witness->siblings.size()))
      return false;
    pin(slot[1], p.root.data);
    return true;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
