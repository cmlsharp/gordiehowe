// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHA256_STEP_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHA256_STEP_H_

#include <array>
#include <bit>
#include <cstdint>
#include <optional>
#include <span>
#include <vector>

#include "gordiehowe/lib/sha256.h"
#include "util/serialization.h"

namespace proofs::gordiehowe::folding::sha256_step {

namespace sha = lib::sha256::sha256_internal;
using State = std::array<uint32_t, 8>;
using Block = std::array<uint8_t, 64>;
using WordGate = std::array<uint32_t, 3>;

// Blocks and boundary states are shared with the binding circuit. The local
// witness is precisely one block of GH's existing bit-sliced SHA-256 trace.
struct Step {
  Block block;
  State in;
  sha::HostTrace trace;
};

inline constexpr auto kFamilyWords = [] {
  std::array<size_t, sha::kNumTraceFamilies> widths{};
  for (const auto &family : sha::kFamilies)
    widths[size_t(family.f)] = family.rows * family.parts;
  return widths;
}();
inline constexpr size_t kStepBytes = [] {
  size_t bytes = 64 + 8 * 4;
  for (size_t width : kFamilyWords) bytes += 4 * width;
  return bytes;
}();
static_assert(kStepBytes == 3008);

// Fixed-shape disclosed witness payload. The public block count and the
// SHA trace family shapes determine all boundaries, so there are no per-step
// or per-family length words. This is the canonical raw payload whose size
// the dense benchmark previously left implicit.
inline std::vector<uint8_t> disclose_steps(std::span<const Step> steps) {
  std::vector<uint8_t> out;
  for (const auto &s : steps) {
    out.insert(out.end(), s.block.begin(), s.block.end());
    auto word = [&](uint32_t value) {
      uint8_t bytes[4];
      u32_to_le(bytes, value);
      out.insert(out.end(), bytes, bytes + 4);
    };
    for (uint32_t x : s.in) word(x);
    for (const auto &family : s.trace.fam)
      for (uint32_t x : family) word(x);
  }
  return out;
}

inline std::optional<std::vector<Step>> read_steps(std::span<const uint8_t> bytes,
                                                   size_t blocks) {
  if (blocks != bytes.size() / kStepBytes || bytes.size() % kStepBytes)
    return std::nullopt;
  std::vector<Step> result(blocks);
  auto word = [&] {
    const uint32_t value = u32_of_le(bytes.data());
    bytes = bytes.subspan(4);
    return value;
  };
  for (auto &step : result) {
    std::copy_n(bytes.begin(), step.block.size(), step.block.begin());
    bytes = bytes.subspan(step.block.size());
    for (auto &h : step.in) h = word();
    for (size_t i = 0; i < kFamilyWords.size(); ++i) {
      auto &family = step.trace.fam[i];
      family.resize(kFamilyWords[i]);
      for (auto &value : family) value = word();
    }
  }
  return result;
}

inline State iv() {
  State h;
  std::copy_n(sha::kIV, 8, h.begin());
  return h;
}

inline std::vector<Step> instances(std::span<const Block> blocks) {
  std::vector<Step> steps;
  auto h = iv();
  for (const auto &block : blocks) {
    Step s{block, h, {}};
    sha::host_block(h.data(), block.data(), s.trace);
    steps.push_back(std::move(s));
  }
  return steps;
}

inline const std::vector<uint32_t> &output(const Step &step) {
  return step.trace.fam[size_t(sha::Family::kH)];
}

// Binding circuit for a fixed-length SHA-256 preimage, opened densely in
// this experiment. The message is the prefix of the shared padded blocks.
inline bool binding(std::span<const Step> steps, size_t bytes,
                    const State &digest) {
  if (steps.empty() || bytes > UINT64_MAX / 8 ||
      steps.size() != bytes / 64 + ((bytes % 64 < 56) ? 1 : 2))
    return false;
  State prev = iv();
  for (const auto &s : steps) {
    if (s.in != prev) return false;
    for (size_t i = 0; i < kFamilyWords.size(); ++i)
      if (s.trace.fam[i].size() != kFamilyWords[i]) return false;
    std::copy_n(output(s).begin(), 8, prev.begin());
  }
  if (prev != digest) return false;
  const size_t end = steps.size() * 64;
  for (size_t i = bytes; i < end; ++i) {
    uint8_t expected = 0;
    if (i == bytes)
      expected = 0x80;
    else if (end - i <= 8)
      expected = uint8_t((uint64_t(bytes) * 8) >> (8 * (end - i - 1)));
    if (steps[i / 64].block[i % 64] != expected) return false;
  }
  return true;
}

// Every row represents 32 coordinates of A*B+C over GF(2). Each entry is
// affine in the shared block, boundary and native trace. The three columns
// are views, so a prover cannot set a gate operand independently.
inline std::vector<WordGate> operands(const Step &s) {
  using sha::Family;
  auto word = [&](Family fam, size_t i) {
    return s.trace.fam[size_t(fam)].at(i);
  };
  std::vector<WordGate> gates;
  auto add = [&](uint32_t x, uint32_t y, uint32_t z) {
    constexpr uint32_t mask = UINT32_MAX >> 1;
    const uint32_t carry = x ^ y ^ z;
    gates.push_back(
        {(z ^ y) & mask, (z ^ x) & mask, (carry & mask) ^ std::rotr(carry, 1)});
  };
  uint32_t w[64];
  for (size_t t = 0; t < 16; ++t) {
    const uint8_t *p = s.block.data() + 4 * t;
    w[t] = uint32_t(p[0]) << 24 | uint32_t(p[1]) << 16 | uint32_t(p[2]) << 8 |
           p[3];
  }
  for (size_t t = 16; t < 64; ++t) {
    const size_t j = t - 16;
    const uint32_t x = w[t - 2], y = w[t - 15];
    const auto p2 = word(Family::kWp, 2 * j), p3 = word(Family::kWp, 2 * j + 1);
    w[t] = word(Family::kW, j);
    add(std::rotr(x, 17) ^ std::rotr(x, 19) ^ (x >> 10), w[t - 7], p2);
    add(p2, std::rotr(y, 7) ^ std::rotr(y, 18) ^ (y >> 3), p3);
    add(p3, w[t - 16], w[t]);
  }
  auto [a, b, c, d, e, f, g, h] = s.in;
  for (size_t t = 0; t < 64; ++t) {
    const auto ch = word(Family::kCh, t), maj = word(Family::kMaj, t);
    gates.push_back({e, f ^ g, ch ^ g});
    gates.push_back({a ^ c, b ^ c, maj ^ c});
    const auto p2 = word(Family::kT1p, 3 * t);
    const auto p3 = word(Family::kT1p, 3 * t + 1);
    const auto p4 = word(Family::kT1p, 3 * t + 2);
    const auto t1 = word(Family::kT1, t), t2 = word(Family::kT2, t);
    add(h, std::rotr(e, 6) ^ std::rotr(e, 11) ^ std::rotr(e, 25), p2);
    add(p2, ch, p3);
    add(p3, w[t], p4);
    add(p4, sha::kK[t], t1);
    add(std::rotr(a, 2) ^ std::rotr(a, 13) ^ std::rotr(a, 22), maj, t2);
    const auto na = word(Family::kA, t), ne = word(Family::kE, t);
    add(t1, t2, na);
    add(d, t1, ne);
    h = g;
    g = f;
    f = e;
    e = ne;
    d = c;
    c = b;
    b = a;
    a = na;
  }
  const State final{a, b, c, d, e, f, g, h};
  for (size_t i = 0; i < 8; ++i) add(s.in[i], final[i], word(Family::kH, i));
  return gates;
}

}  // namespace proofs::gordiehowe::folding::sha256_step

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHA256_STEP_H_
