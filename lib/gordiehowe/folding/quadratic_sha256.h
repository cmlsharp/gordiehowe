// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_QUADRATIC_SHA256_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_QUADRATIC_SHA256_H_

#include <algorithm>
#include <array>
#include <cstdint>
#include <initializer_list>
#include <span>
#include <vector>

#include "gordiehowe/folding/quadratic_aggregate.h"
#include "gordiehowe/lib/sha256.h"

namespace proofs::gordiehowe::folding {

// Boolean full adders, choice and majority emit one sparse quadratic row
// per nonconstant output wire. Input wires must be constrained to bits by
// the caller. The row order also determines the witness evaluation order.
class QuadraticSHA256 {
 public:
  using Wire = size_t;
  using Bits = std::array<Wire,256>;
  using H = GF2_256<>;
  static constexpr Wire kOne = 0, kZero = 1;

  explicit QuadraticSHA256(AggregateFieldProgram<H>& rows) : rows_(rows) {}
  const std::vector<uint8_t>& values() const { return values_; }
  void equal(Wire x, Wire y) { assert_equal(x,y); }

  static Wire literal(bool b) { return b ? kOne : kZero; }

  static Bits digest_bits(const AggregateDigest& digest) {
    Bits out;
    for (size_t t = 0; t < out.size(); ++t)
      out[t] = literal((digest.data[t / 8] >> (t % 8)) & 1);
    return out;
  }

  Wire add_wire(bool b) {
    values_.push_back(b);
    return values_.size() - 1;
  }

 private:
  using Word = std::array<Wire,32>;
  using Term = std::pair<Wire,Wire>;

  // Simplification depends only on public wire indices. As all wires are
  // Boolean, x*x=x and two copies of a term cancel in the binary field.
  Wire gate(std::initializer_list<Term> terms) {
    std::array<Term, 4> kept;
    size_t n = 0;
    for (auto [x, y] : terms) {
      if (x == kZero || y == kZero) continue;
      if (x < y) std::swap(x, y);
      if (x == y) y = kOne;
      const Term t{x, y};
      const auto end = kept.begin() + n;
      const auto it = std::find(kept.begin(), end, t);
      if (it == end) kept[n++] = t;
      else *it = kept[--n];
    }
    if (n == 0) return kZero;
    if (n == 1 && kept[0].second == kOne) return kept[0].first;
    bool value = false;
    auto& p = rows_;
    for (size_t i = 0; i < n; ++i) {
      const auto [x, y] = kept[i];
      value ^= values_[x] & values_[y];
      p.corners.push_back({p.equations, x, y, h_.one()});
    }
    const Wire result = add_wire(value);
    p.corners.push_back({p.equations++, result, kOne, h_.one()});
    return result;
  }

  void assert_equal(Wire x, Wire y) {
    if (x == y) return;
    auto& p = rows_;
    if (x != kZero) p.corners.push_back({p.equations, x, kOne, h_.one()});
    if (y != kZero) p.corners.push_back({p.equations, y, kOne, h_.one()});
    ++p.equations;
  }

  static Word constant(uint32_t v) {
    Word out;
    for (size_t i = 0; i < 32; ++i) out[i] = literal((v >> i) & 1);
    return out;
  }

  Word add(const Word& x, const Word& y) {
    Word s;
    Wire c = kZero;
    for (size_t i = 0; i < 32; ++i) {
      s[i] = gate({{x[i], kOne}, {y[i], kOne}, {c, kOne}});
      if (i + 1 < 32) c = gate({{x[i], y[i]}, {x[i], c}, {y[i], c}});
    }
    return s;
  }

  Word sigma(const Word& x, size_t a, size_t b, size_t c, bool shift = false) {
    Word y;
    for (size_t i = 0; i < 32; ++i) {
      const Wire last = shift && i + c >= 32 ? kZero : x[(i + c) % 32];
      y[i] = gate({{x[(i + a) % 32], kOne}, {x[(i + b) % 32], kOne}, {last, kOne}});
    }
    return y;
  }

  using State = std::array<Word, 8>;
  State compress(const State& iv, std::array<Word, 64>& w) {
    auto [a, b, c, d, e, f, g, h] = iv;
    for (size_t t = 0; t < 64; ++t) {
      if (t >= 16) {
        const Word s0 = sigma(w[t - 15], 7, 18, 3, true);
        const Word left = add(w[t - 16], s0);
        const Word s1 = sigma(w[t - 2], 17, 19, 10, true);
        const Word right = add(w[t - 7], s1);
        w[t] = add(left, right);
      }
      Word ch, maj;
      for (size_t i = 0; i < 32; ++i) {
        ch[i] = gate({{g[i], kOne}, {e[i], f[i]}, {e[i], g[i]}});
        maj[i] = gate({{a[i], b[i]}, {a[i], c[i]}, {b[i], c[i]}});
      }
      const Word s1 = sigma(e, 6, 11, 25);
      const Word h_s1 = add(h, s1);
      const Word k_w = add(constant(lib::sha2::kSha256.k(t)), w[t]);
      const Word ch_k_w = add(ch, k_w);
      const Word t1 = add(h_s1, ch_k_w);
      const Word s0 = sigma(a, 2, 13, 22);
      const Word t2 = add(s0, maj);
      h = g;
      g = f;
      f = e;
      e = add(d, t1);
      d = c;
      c = b;
      b = a;
      a = add(t1, t2);
    }
    State out{a, b, c, d, e, f, g, h};
    for (size_t j = 0; j < 8; ++j) out[j] = add(out[j], iv[j]);
    return out;
  }

 public:
  // Compression with a variable input chaining state. All three strings
  // use SHA byte order, least-significant bit first within each byte.
  Bits compression(const Bits& input, std::span<const Wire, 512> block) {
    State iv;
    std::array<Word, 64> w;
    auto bit = [](size_t i) { return (i & ~size_t(31)) + (i % 32 ^ 24); };
    for (size_t i = 0; i < 256; ++i) iv[i/32][i%32] = input[bit(i)];
    for (size_t i = 0; i < 512; ++i) w[i/32][i%32] = block[bit(i)];
    const auto state = compress(iv, w);
    Bits out;
    for (size_t i = 0; i < 256; ++i) out[bit(i)] = state[i/32][i%32];
    return out;
  }

  // Hash any byte-aligned input bit string; bit zero is the least significant
  // bit of the first byte, as in the wallet serializer.
  Bits hash_bytes(std::span<const Wire> message) {
    check(message.size()%8 == 0 && message.size() <= SIZE_MAX-576, "SHA-256 message length");
    const size_t bytes = message.size()/8;
    const size_t padded = ((bytes+9+63)/64)*64;
    std::vector<Wire> msg(8*padded, kZero);
    std::copy(message.begin(),message.end(),msg.begin());
    auto byte = [&](size_t i, uint8_t v) {
      for (size_t t = 0; t < 8; ++t) msg[8*i+t] = literal((v >> t) & 1);
    };
    byte(bytes, 0x80);
    const uint64_t bits = message.size();
    for (size_t j = 0; j < 8; ++j) byte(padded-1-j, bits >> (8*j));
    State state;
    for (size_t j = 0; j < 8; ++j) state[j] = constant(lib::sha2::kSha256.iv[j]);
    for (size_t block = 0; block < padded/64; ++block) {
      std::array<Word, 64> w;
      for (size_t j = 0; j < 16; ++j)
        for (size_t i = 0; i < 32; ++i)
          w[j][i] = msg[512 * block + 32 * j + 8 * (3 - i / 8) + i % 8];
      state = compress(state, w);
    }
    Bits out;
    for (size_t i = 0; i < 256; ++i)
      out[i] = state[i / 32][8 * (3 - (i / 8) % 4) + i % 8];
    return out;
  }

 private:
  H h_;
  AggregateFieldProgram<H>& rows_;
  std::vector<uint8_t> values_{1,0};
};

}  // namespace proofs::gordiehowe::folding
#endif
