// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_UTIL_SHA256_SEGMENT_H_
#define PRIVACY_PROOFS_ZK_LIB_UTIL_SHA256_SEGMENT_H_

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <span>

#include "openssl/sha.h"

namespace proofs {

// How a verification absorbs a traced stretch of its SHA-256 transcript
// (LigeroTrace's responses, DomainTrace's GKR rounds): as usual (kAbsorb);
// as usual, recording each stretch as an SHA256Segment (kCapture); or from
// the caller's segments without the payload (kDefer), whose verdict holds
// only once the caller proves the segments (VerifierTrace::discharged).
enum class SegmentCheck { kAbsorb, kCapture, kDefer };

// An obligation for the aggregate circuit. The native transcript determines
// the incoming state, buffered bytes and length. A proof binds the intervening
// compressions to the outgoing state. The short suffix remains public.
struct SHA256Segment {
  using State = std::array<uint8_t, 32>;
  State start{}, end{};
  std::array<uint8_t, 64> prefix{}, suffix{};
  size_t lead = 0, tail = 0, bytes = 0;
  uint64_t before = 0;
  bool replay = false;

  // The segment a deferring verifier replays: this one's outgoing state
  // and suffix, nothing else.
  SHA256Segment deferred() const {
    SHA256Segment out;
    out.end = end;
    out.suffix = suffix;
    out.replay = true;
    return out;
  }

  static State state(const SHA256_CTX& ctx) {
    State out;
    for (size_t i = 0; i < 32; ++i) out[i] = ctx.h[i / 4] >> (24 - 8 * (i % 4));
    return out;
  }

  bool absorb(SHA256_CTX& ctx, std::span<const uint8_t> payload) {
    if (bytes || payload.size() < 64 || payload.size() > UINT32_MAX / 8 || ctx.num >= 64)
      return false;
    start = state(ctx);
    before = ((uint64_t(ctx.Nh) << 32) | ctx.Nl) / 8;
    lead = ctx.num;
    std::memcpy(prefix.data(), ctx.data, lead);
    bytes = payload.size();
    tail = (lead + bytes) % 64;
    const size_t full = bytes - tail;
    if (!replay) {
      SHA256_Update(&ctx, payload.data(), full);
      end = state(ctx);
      std::copy_n(payload.data() + full, tail, suffix.data());
    } else {
      if (!std::all_of(suffix.begin() + tail, suffix.end(), [](auto b) { return b == 0; }))
        return false;
      const uint64_t bits = (uint64_t(ctx.Nh) << 32) + ctx.Nl + 8 * full;
      ctx.Nl = uint32_t(bits);
      ctx.Nh = bits >> 32;
      ctx.num = 0;
      std::memset(ctx.data, 0, sizeof(ctx.data));
      for (size_t i = 0; i < 8; ++i) {
        ctx.h[i] = 0;
        for (size_t j = 0; j < 4; ++j) ctx.h[i] = (ctx.h[i] << 8) | end[4 * i + j];
      }
    }
    SHA256_Update(&ctx, suffix.data(), tail);
    return true;
  }
};
}  // namespace proofs
#endif
