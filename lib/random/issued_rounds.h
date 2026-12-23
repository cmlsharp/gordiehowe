// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_RANDOM_ISSUED_ROUNDS_H_
#define PRIVACY_PROOFS_ZK_LIB_RANDOM_ISSUED_ROUNDS_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

#include "util/sha256_segment.h"

namespace proofs {

// An explicit pending obligation for an issued, 16-byte single-hand
// protocol. A layer has a pair per round, d, then the two masked
// evaluations. The last point's public key gives alpha and every assertion
// weight in ordinary native order. All other points use one XOF block.
struct IssuedRounds {
  using Bytes = std::vector<uint8_t>;
  using Digest = SHA256Segment::State;

  struct Point {
    enum Kind { kPair, kD, kMasked };
    Kind kind;
    size_t offset;
    Digest key{}, head{};
    std::array<uint8_t, 16> replacement{};
    size_t width() const { return kind == kD ? 16 : 32; }
    size_t start() const { return offset + (kind == kD ? 1 : 9); }
    size_t writeback() const { return start() + width() + 9; }
  };

  SHA256Segment segment;
  std::vector<Point> points;
  Bytes payload;

  // The rounds a deferring verifier replays: these points' kinds, heads,
  // replacements and keys, and the segment's outgoing state and suffix.
  IssuedRounds deferred() const {
    IssuedRounds out;
    for (const auto& p : points) {
      auto& q = out.add(p.kind);
      q.key = p.key;
      q.head = p.head;
      q.replacement = p.replacement;
    }
    out.segment = segment.deferred();
    return out;
  }

  Point& add(Point::Kind kind) {
    auto& p = points.emplace_back(Point{kind, payload.size()});
    payload.resize(p.writeback() + 32);
    payload[p.offset] = kind == Point::kD ? 1 : 2;
    if (kind != Point::kD) payload[p.offset + 1] = 2;
    payload[p.writeback() - 9] = 3;
    payload[p.writeback() - 8] = 32;
    return p;
  }
};
}  // namespace proofs
#endif
