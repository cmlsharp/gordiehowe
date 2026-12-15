// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_STREAMED_WORD_COMMITMENT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_STREAMED_WORD_COMMITMENT_H_

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <map>
#include <span>
#include <utility>
#include <vector>

#include "gordiehowe/folding/recursive_switch.h"

namespace proofs::gordiehowe::folding {

// The polynomial basis used by the 32-bit switch grid, in four bytes.
// Derive the modulus directly from the embedded generator. For a product
// l + h X^32 of degree < 64, its quotient by P is the high half of
// h * floor(X^64/P). Only the low half of the final reduction is needed.
class SwitchWordField {
 public:
  using Elt = uint32_t;
  static constexpr size_t kSubFieldBits = 32;
  static constexpr bool kCharacteristicTwo = true;

  SwitchWordField() {
    const auto& f = switch_binary32();
    uint8_t bytes[4];
    f.to_bytes_subfield(bytes, f.mulf(f.beta(31), f.beta(1)));
    modulus_ = u32_of_le(bytes);
    uint64_t rem = uint64_t(modulus_) << 32;
    for (size_t j = 32; j-- > 0;) {
      if (rem >> (32 + j)) {
        reciprocal_ |= uint32_t{1} << j;
        rem ^= ((uint64_t{1} << 32) | modulus_) << j;
      }
    }
  }

  Elt zero() const { return 0; }
  Elt beta(size_t i) const { return uint32_t{1} << i; }
  Elt addf(Elt x, Elt y) const { return x ^ y; }
  void add(Elt& x, Elt y) const { x ^= y; }
  void sub(Elt& x, Elt y) const { x ^= y; }

  Elt mulf(Elt x, Elt y) const {
    const uint64_t p = product(x, y);
    const Elt h = p >> 32;
    const Elt q = h ^ (product(h, reciprocal_) >> 32);
    return static_cast<Elt>(p ^ product(q, modulus_));
  }

  Elt invertf(Elt x) const {
    check(x != 0, "zero switch word inverse");
    Elt y = x;
    for (size_t i = 1; i < 31; ++i) y = mulf(mulf(y, y), x);
    return mulf(y, y);
  }

 private:
  static uint64_t product(Elt x, Elt y) {
#if defined(__x86_64__)
    return _mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(x), _mm_cvtsi64_si128(y), 0));
#elif defined(__aarch64__) && defined(__ARM_FEATURE_AES) && !defined(PROOFS_NO_NEON)
    return vgetq_lane_u64(vreinterpretq_u64_p128(vmull_p64(x, y)), 0);
#else
    uint64_t out = 0;
    for (size_t i = 0; i < 32; ++i) out ^= (uint64_t(x) << i) & (0 - uint64_t((y >> i) & 1));
    return out;
#endif
  }

  uint32_t modulus_, reciprocal_ = 0;
};

// One complete systematic coset resides in the caller's tape. Recompute
// the coefficients on each subsequent coset to avoid another tape-sized
// allocation. A second pass after the Fiat-Shamir draw extracts only the
// requested columns and siblings. The root pass holds one digest per level.
class StreamedWordCommitment {
 public:
  static constexpr size_t kRows = 128, kRate = 8;
  static constexpr size_t kMaxWords = size_t{1} << 34;
  using Column = std::array<uint8_t, kRows * 4>;
  using Digest = AggregateDigest;

  struct Opening {
    Digest root{};
    std::vector<Column> columns;
    std::map<size_t, Digest> siblings;
  };

  static bool valid(size_t words) {
    return std::has_single_bit(words) && words >= kRows * 16 && words <= kMaxWords;
  }

  static Digest leaf(const Column& bytes) {
    SHA256 h;
    h.Update(&kMerkleLeafTag, 1);
    h.Update(bytes.data(), bytes.size());
    Digest digest;
    h.DigestData(digest.data);
    return digest;
  }

  static Opening scan(std::span<const uint32_t> words, std::span<const size_t> positions = {}) {
    check(valid(words.size()), "bad word commitment size");
    const size_t k = words.size() / kRows, n = kRate * k;
    const size_t log_k = std::countr_zero(k);
    check(positions.empty() || (positions.back() < n &&
                                std::adjacent_find(positions.begin(), positions.end(),
                                                   std::greater_equal<>{}) == positions.end()),
          "bad word commitment positions");
    const SwitchWordField field;
    const LCH14<SwitchWordField> fft(field);
    struct Node {
      Digest hash{};
      bool selected = false;
    };
    std::array<Node, 33> stack{};
    Opening out;
    size_t next = 0;
    std::vector<uint32_t> work;
    for (size_t base = 0; base < n; base += k) {
      auto tape = words;
      if (base) {
        work.assign(words.begin(), words.end());
        // Limit concurrent twiddle buffers to 128 MiB above the
        // single-worker budget, even at the largest supported scale.
        const size_t grain = k <= (1u << 22) ? kRows / parallel::kChunks : kRows;
        parallel::for_each(kRows, grain, [&](size_t row) {
          auto* values = work.data() + row * k;
          fft.IFFT(log_k, 0, values);
          fft.FFT(log_k, base, values);
        });
        tape = work;
      }
      // Hash tiles in parallel. The serial frontier keeps the same
      // left-to-right Merkle order regardless of worker count.
      auto column = [&](size_t q) {
        Column bytes;
        for (size_t row = 0; row < kRows; ++row)
          u32_to_le(bytes.data() + 4 * row, tape[row * k + q]);
        return bytes;
      };
      const size_t tile = std::min<size_t>(k, 32768);
      std::vector<Digest> hashes(tile);
      for (size_t start = 0; start < k; start += tile) {
        parallel::for_each(tile, parallel::grain_for(tile, parallel::kChunks),
                           [&](size_t j) { hashes[j] = leaf(column(start + j)); });
        for (size_t q = start; q < start + tile; ++q) {
          const bool hit = next < positions.size() && positions[next] == base + q;
          if (hit) {
            out.columns.push_back(column(q));
            ++next;
          }
          Node current{hashes[q - start], hit};
          size_t index = n + base + q, height = 0;
          while (index & 1) {
            const auto& left = stack[height++];
            if (left.selected != current.selected) {
              if (left.selected)
                out.siblings.emplace(index, current.hash);
              else
                out.siblings.emplace(index - 1, left.hash);
            }
            current = {Digest::hash2(left.hash, current.hash), left.selected || current.selected};
            index >>= 1;
            if (index == 1) break;
          }
          stack[height] = current;
        }
      }
    }
    out.root = stack[std::countr_zero(n)].hash;
    return out;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
