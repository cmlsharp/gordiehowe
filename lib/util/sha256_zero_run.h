// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_UTIL_SHA256_ZERO_RUN_H_
#define PRIVACY_PROOFS_ZK_LIB_UTIL_SHA256_ZERO_RUN_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>

#include "openssl/sha.h"

namespace proofs {

// A run of zero bytes in a SHA-256 hash chain, as a circuit replays it: the
// chain's state at the first block boundary of the run (START, after
// ALIGNED_BYTES bytes hashed), the BLOCKS whole zero blocks that follow,
// and the TAIL zero bytes after them that end the run (fewer than a
// block). States are the eight SHA-256 words, each big-endian.
class SHA256ZeroRun {
 public:
  using State = std::array<uint8_t, 32>;

  static std::optional<SHA256ZeroRun> at(State start, uint64_t aligned,
                                         size_t blocks, size_t tail) {
    constexpr uint64_t max_bytes = UINT64_MAX / 8;
    if (aligned % 64 || tail >= 64 || aligned > max_bytes - tail ||
        blocks > (max_bytes - aligned - tail) / 64)
      return std::nullopt;
    return SHA256ZeroRun(start, aligned, blocks, tail);
  }

  // The run of ZEROS zero bytes about to be hashed into CTX, a context that
  // has hashed whole bytes: the zeros up to CTX's next block boundary are
  // hashed into a copy here, and START is the state there. None when the
  // run does not reach that boundary.
  static std::optional<SHA256ZeroRun> from_prefix(SHA256_CTX ctx,
                                                  size_t zeros) {
    const uint64_t bits = (uint64_t{ctx.Nh} << 32) | ctx.Nl;
    if ((bits % 8) || ctx.num != (bits / 8) % 64) return std::nullopt;
    const size_t lead = (64 - ctx.num) % 64;
    if (zeros < lead || zeros > (UINT64_MAX - bits) / 8) return std::nullopt;
    const std::array<uint8_t, 64> zero{};
    SHA256_Update(&ctx, zero.data(), lead);
    return at(state(ctx), bits / 8 + lead, (zeros - lead) / 64,
              (zeros - lead) % 64);
  }

  const State &start() const { return start_; }
  size_t blocks() const { return blocks_; }
  uint64_t aligned_bytes() const { return aligned_bytes_; }
  size_t tail() const { return tail_; }

  // The state after the whole zero blocks, from START: the tail and
  // SHA-256's padding are not hashed.
  State advance() const {
    auto ctx = after_blocks();
    return state(ctx);
  }

  // The digest of the chain ended right after the run (tail and padding
  // included), from START.
  State challenge_digest() const {
    auto ctx = after_blocks();
    const std::array<uint8_t, 64> zeros{};
    SHA256_Update(&ctx, zeros.data(), tail_);
    State digest;
    SHA256_Final(digest.data(), &ctx);
    return digest;
  }

 private:
  SHA256ZeroRun(State start, uint64_t aligned, size_t blocks, size_t tail)
      : start_(start), aligned_bytes_(aligned), blocks_(blocks), tail_(tail) {}
  State start_;
  uint64_t aligned_bytes_;
  size_t blocks_, tail_;

  static State state(const SHA256_CTX &ctx) {
    State out;
    for (size_t i = 0; i < 8; ++i)
      for (size_t j = 0; j < 4; ++j) out[4 * i + j] = ctx.h[i] >> (24 - 8 * j);
    return out;
  }

  SHA256_CTX after_blocks() const {
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    ctx.Nl = static_cast<uint32_t>(aligned_bytes_ << 3);
    ctx.Nh = static_cast<uint32_t>(aligned_bytes_ >> 29);
    for (size_t i = 0; i < 8; ++i) {
      ctx.h[i] = 0;
      for (size_t j = 0; j < 4; ++j)
        ctx.h[i] = (ctx.h[i] << 8) | start_[4 * i + j];
    }
    static constexpr std::array<uint8_t, 4096> zeros{};
    for (size_t left = blocks_; left;) {
      const size_t take = std::min(left, zeros.size() / 64);
      SHA256_Update(&ctx, zeros.data(), 64 * take);
      left -= take;
    }
    return ctx;
  }
};

// A transcript's record of a run of zero bytes it absorbed
// (BasicTranscript::write0): the run, when the transcript's hash is SHA-256
// and the run reaches a block boundary, and then the transcript's digest
// right after it (a snapshot, as BasicTranscript::get takes it).
struct ZeroRunRecord {
  std::optional<SHA256ZeroRun> run;
  SHA256ZeroRun::State digest{};
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_UTIL_SHA256_ZERO_RUN_H_
