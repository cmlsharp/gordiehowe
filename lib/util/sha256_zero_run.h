// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_UTIL_SHA256_ZERO_RUN_H_
#define PRIVACY_PROOFS_ZK_LIB_UTIL_SHA256_ZERO_RUN_H_

#include <algorithm>
#include <array>
#include <cstdint>
#include <optional>
#include "openssl/sha.h"

namespace proofs {

// A hash chain can expose its state before a known sequence of entire zero
// blocks. The next circuit uses the state the verifier computes from it.
// Wire states are the eight unsigned SHA-256 words in big-endian order.
class SHA256ZeroRun {
 public:
  using State = std::array<uint8_t, 32>;

  static std::optional<SHA256ZeroRun> at(State start, uint64_t aligned, size_t blocks, size_t tail) {
    constexpr uint64_t max_bytes = UINT64_MAX / 8;
    if (aligned%64 || tail >= 64 || aligned > max_bytes-tail ||
        blocks > (max_bytes-aligned-tail)/64) return std::nullopt;
    return SHA256ZeroRun(start, aligned, blocks, tail);
  }

  const State& start() const { return start_; }
  size_t blocks() const { return blocks_; }
  uint64_t aligned_bytes() const { return aligned_bytes_; }
  size_t tail() const { return tail_; }

  static std::optional<SHA256ZeroRun> from_prefix(SHA256_CTX ctx, size_t zeros) {
    const uint64_t bits = (uint64_t{ctx.Nh} << 32) | ctx.Nl;
    if ((bits % 8) || ctx.num != (bits/8)%64) return std::nullopt;
    const size_t lead = (64 - ctx.num) % 64;
    if (zeros < lead || zeros > (UINT64_MAX-bits)/8) return std::nullopt;
    const std::array<uint8_t,64> zero{};
    SHA256_Update(&ctx, zero.data(), lead);
    return at(state(ctx), bits/8 + lead, (zeros-lead)/64, (zeros-lead)%64);
  }

  // Restore the public starting state and hash the specified full blocks.
  // The returned words exclude both the trailing bytes and FIPS padding.
  State advance() const {
    auto ctx = after_blocks();
    return state(ctx);
  }

  // An independent comparison with the native first challenge digest.
  State challenge_digest() const {
    auto ctx = after_blocks();
    const std::array<uint8_t,64> zeros{};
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

  static State state(const SHA256_CTX& ctx) {
    State out;
    for (size_t i = 0; i < 8; ++i)
      for (size_t j = 0; j < 4; ++j) out[4*i+j] = ctx.h[i] >> (24-8*j);
    return out;
  }

  SHA256_CTX after_blocks() const {
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    ctx.Nl = static_cast<uint32_t>(aligned_bytes_ << 3);
    ctx.Nh = static_cast<uint32_t>(aligned_bytes_ >> 29);
    for (size_t i = 0; i < 8; ++i) {
      ctx.h[i] = 0;
      for (size_t j = 0; j < 4; ++j) ctx.h[i] = (ctx.h[i] << 8) | start_[4*i+j];
    }
    static constexpr std::array<uint8_t,4096> zeros{};
    for (size_t left = blocks_; left;) {
      const size_t take = std::min(left, zeros.size()/64);
      SHA256_Update(&ctx, zeros.data(), 64*take);
      left -= take;
    }
    return ctx;
  }
};

struct SHA256ZeroRunCapture {
  std::optional<SHA256ZeroRun> run;
  SHA256ZeroRun::State native_digest{};
};

}  // namespace proofs
#endif
