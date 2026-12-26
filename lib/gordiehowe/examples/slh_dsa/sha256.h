// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// FIPS 180-4 compression from a caller-supplied chaining value. Each call
// commits one trace and checks all schedule rows and all rounds in parallel.
// Sharing a constrained compression of PK.seed is particularly important to
// SLH-DSA, whose thousands of short SHA2 hashes start with that same block.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHA256_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHA256_H_

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/lib/arith.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/sha2.h"

namespace proofs::gordiehowe::examples::slh_dsa::sha256 {

// The words of one block's trace: the schedule's two partial sums and W_t
// for t = 16..63, then each round's Ch, Maj, t1's three partial sums, t1,
// t2 and the new a and e, then the chaining value after the block.
struct Trace {
  static constexpr size_t rounds = 64, extra = rounds - 16;
  static constexpr size_t w0 = 0, w1 = extra, w = 2 * extra;
  static constexpr size_t ch = 3 * extra, maj = ch + rounds, p1 = maj + rounds,
                          p2 = p1 + rounds, p3 = p2 + rounds, t1 = p3 + rounds,
                          t2 = t1 + rounds, a = t2 + rounds, e = a + rounds,
                          output = e + rounds, words = output + 8;
};
inline constexpr lib::sha2::Rotations kRot = lib::sha2::Words<uint32_t>::kRot;

inline uint32_t sigma(uint32_t v, const unsigned (&d)[3], bool shift) {
  return std::rotr(v, int(d[0])) ^ std::rotr(v, int(d[1])) ^
         (shift ? v >> d[2] : std::rotr(v, int(d[2])));
}

inline std::array<uint32_t, Trace::words> trace(
    const std::array<uint32_t, 16> &input,
    const std::array<uint32_t, 8> &initial) {
  using S = Trace;
  std::array<uint32_t, S::words> out{};
  std::array<uint32_t, S::rounds> w{};
  std::copy(input.begin(), input.end(), w.begin());
  for (size_t j = 16; j < S::rounds; ++j) {
    const size_t k = j - 16;
    out[S::w0 + k] = sigma(w[j - 2], kRot.small1, true) + w[j - 7];
    out[S::w1 + k] = out[S::w0 + k] + sigma(w[j - 15], kRot.small0, true);
    out[S::w + k] = w[j] = out[S::w1 + k] + w[j - 16];
  }
  auto [a, b, c, d, e, f, g, h] = initial;
  for (size_t j = 0; j < S::rounds; ++j) {
    out[S::ch + j] = (e & (f ^ g)) ^ g;
    out[S::maj + j] = ((a ^ c) & (b ^ c)) ^ c;
    out[S::p1 + j] = h + sigma(e, kRot.big1, false);
    out[S::p2 + j] = out[S::p1 + j] + out[S::ch + j];
    out[S::p3 + j] = out[S::p2 + j] + w[j];
    const uint32_t t1 = out[S::t1 + j] =
        out[S::p3 + j] + uint32_t(lib::sha2::kSha256.k(j));
    const uint32_t t2 = out[S::t2 + j] =
        sigma(a, kRot.big0, false) + out[S::maj + j];
    out[S::a + j] = t1 + t2;
    out[S::e + j] = d + t1;
    h = g;
    g = f;
    f = e;
    e = out[S::e + j];
    d = c;
    c = b;
    b = a;
    a = out[S::a + j];
  }
  const std::array<uint32_t, 8> last{a, b, c, d, e, f, g, h};
  for (size_t k = 0; k < 8; ++k) out[S::output + k] = initial[k] + last[k];
  return out;
}

template <class F>
class Compression {
  using Bits = Expr<F, Bit>;
  using S = Trace;
  // The bits of a word and the bytes of a block.
  static constexpr size_t w = 32, block = 64;
  Domain<F> &h_;
  Bits iv_, constants_;

  // The same byte permutation converts both input blocks and output digests.
  static Bits reverse_bytes(const Bits &input) {
    std::vector<size_t> ix(input.size());
    for (size_t i = 0; i < ix.size(); ++i) {
      const size_t word = i / w, byte = (i % w) / 8;
      ix[i] = word * w + 8 * (w / 8 - 1 - byte) + i % 8;
    }
    return input.reindex(ix);
  }

  Bits bit_sigma(const Bits &x, const unsigned (&d)[3], bool shift) {
    Bits third = x.rotate(-long(d[2]), 2);
    if (shift) {
      const size_t lanes = x.dims()[0], rows = x.dims()[1], s = d[2];
      const Bits zeros =
          h_.constant(Bit{}, std::vector<uint64_t>(lanes * rows * s), Shape{lanes, rows, s});
      third = x.slice(s, w, 2).concat(zeros, 2);
    }
    return x.rotate(-long(d[0]), 2) ^ x.rotate(-long(d[1]), 2) ^ third;
  }

  Bits padding(size_t n, size_t prior) {
    if (n > std::numeric_limits<uint64_t>::max() / 8 - prior)
      throw std::invalid_argument("SLH-DSA: SHA-256 message too long");
    const size_t length_field = w / 4;
    const size_t len = 1 + length_field + (block - (n + 1 + length_field) % block) % block;
    std::vector<uint8_t> bytes(len);
    bytes[0] = 0x80;
    const uint64_t bit_length = 8 * (uint64_t(n) + prior);
    for (size_t i = 0; i < 8; ++i) bytes[len - 1 - i] = uint8_t(bit_length >> (8 * i));
    return lib::keccak::constant_input(h_, lib::keccak::constant_bytes(bytes));
  }

 public:
  explicit Compression(Domain<F> &h)
      : h_(h),
        iv_(lib::sha2::constant_words(h, lib::sha2::kSha256.initial(), w)),
        constants_(lib::sha2::constant_words(
            h, lib::sha2::kSha256.round_constants(), w)) {}

  Bits first(const Bits &raw, const std::string &name) {
    return compress_many({raw}, iv_, name).at(0);
  }

  Bits digest(const Bits &msg, const Bits *seed_state, const std::string &name,
              size_t &count) {
    const size_t n = msg.size() / 8, prior = seed_state ? block : 0;
    const Bits padded = msg.concat(padding(n, prior));
    Bits state = seed_state ? *seed_state : iv_;
    for (size_t off = 0; off < padded.size() / 8; off += block) {
      state = compress_many({padded.slice(8 * off, 8 * (off + block))}, state,
                            name + "." + std::to_string(off / block))
                  .at(0);
      ++count;
    }
    return reverse_bytes(state).flat();
  }

  // All WOTS+ chains of one layer have identical short-message length
  // and the same constrained seed state. Batch their F calls at each
  // step to share a set of predicates across both rounds and chains.
  std::vector<Bits> short_digests(const std::vector<Bits> &inputs, const Bits &state,
                                  const std::string &name, size_t &count) {
    const size_t n = inputs.at(0).size() / 8;
    const Bits pad = padding(n, block);
    std::vector<Bits> blocks;
    for (const auto &input : inputs) {
      if (input.size() != 8 * n || input.size() + pad.size() != block * 8)
        throw std::invalid_argument("SLH-DSA: a SHA-256 batch takes one-block suffixes of one length");
      blocks.push_back(input.concat(pad));
    }
    const Bits ends = compress_many(std::move(blocks), state, name);
    std::vector<Bits> out;
    for (size_t lane = 0; lane < inputs.size(); ++lane)
      out.push_back(reverse_bytes(ends.at(lane)).flat());
    count += inputs.size();
    return out;
  }

 private:
  Bits compress_many(std::vector<Bits> blocks, const Bits &iv, const std::string &name) {
    const size_t lanes = blocks.size();
    for (auto &raw : blocks) raw = reverse_bytes(raw).reshape({1, 16, w});
    while (blocks.size() > 1) {
      std::vector<Bits> pairs;
      for (size_t j = 0; j < blocks.size(); j += 2)
        pairs.push_back(j + 1 == blocks.size() ? blocks[j] : blocks[j].concat(blocks[j + 1]));
      blocks = std::move(pairs);
    }
    const Bits msg = blocks.at(0);
    const std::vector<size_t> repeat(lanes, 0);
    const Bits initial = iv.reshape({1, 8, w}).reindex(repeat, 0);
    const Bits constants = constants_.reshape({1, S::rounds, w}).reindex(repeat, 0);
    const auto *field = &h_.field();
    const Bits witness =
        h_.priv(Bit{}, name + ".trace", Shape{lanes, S::words, w}, depends_on(msg, iv),
                [field, lanes](const auto &message, const auto &state) {
                  auto load = [field](const auto &values, size_t offset, auto &out) {
                    for (size_t j = 0; j < out.size(); ++j)
                      for (size_t i = 0; i < w; ++i)
                        out[j] |= uint32_t(ct::bit_of(*field, values[offset + w * j + i])) << i;
                  };
                  std::array<uint32_t, 8> start{};
                  load(state, 0, start);
                  PackedBits bits{std::vector<uint64_t>((lanes * S::words * w + 63) / 64)};
                  for (size_t lane = 0; lane < lanes; ++lane) {
                    std::array<uint32_t, 16> input{};
                    load(message, lane * 16 * w, input);
                    const auto values = trace(input, start);
                    for (size_t i = 0; i < values.size(); ++i) {
                      const size_t offset = (lane * S::words + i) * w;
                      bits.w[offset / 64] |= uint64_t(values[i]) << (offset % 64);
                    }
                  }
                  return bits;
                });
    auto rows = [&](size_t offset, size_t n = S::rounds) {
      return witness.slice(offset, offset + n, 1);
    };
    const Bits W = msg.concat(rows(S::w, S::extra), 1);
    auto add = [&](const Bits &sum, const Bits &x, const Bits &y, const std::string &label) {
      lib::arith::assert_add_majority(sum, x, y, Name(name + "." + label));
    };
    add(rows(S::w0, S::extra), bit_sigma(W.slice(14, S::rounds - 2, 1), kRot.small1, true),
        W.slice(9, S::rounds - 7, 1), "w0");
    add(rows(S::w1, S::extra), rows(S::w0, S::extra),
        bit_sigma(W.slice(1, S::rounds - 15, 1), kRot.small0, true), "w1");
    add(rows(S::w, S::extra), rows(S::w1, S::extra), W.slice(0, S::extra, 1), "w");
    const Bits A = initial.reindex({3, 2, 1, 0}, 1).concat(rows(S::a), 1);
    const Bits E = initial.reindex({7, 6, 5, 4}, 1).concat(rows(S::e), 1);
    auto lag = [](const Bits &x, size_t offset) {
      return x.slice(offset, offset + S::rounds, 1);
    };
    const Bits a = lag(A, 3), b = lag(A, 2), c = lag(A, 1);
    const Bits e = lag(E, 3), f = lag(E, 2), g = lag(E, 1);
    assert_equal(rows(S::ch), (e & (f ^ g)) ^ g, Name(name + ".ch"));
    assert_equal(rows(S::maj), ((a ^ c) & (b ^ c)) ^ c, Name(name + ".maj"));
    add(rows(S::p1), lag(E, 0), bit_sigma(e, kRot.big1, false), "p1");
    add(rows(S::p2), rows(S::p1), rows(S::ch), "p2");
    add(rows(S::p3), rows(S::p2), W, "p3");
    add(rows(S::t1), rows(S::p3), constants, "t1");
    add(rows(S::t2), bit_sigma(a, kRot.big0, false), rows(S::maj), "t2");
    add(rows(S::a), rows(S::t1), rows(S::t2), "a");
    add(rows(S::e), lag(A, 0), rows(S::t1), "e");
    const std::vector<size_t> last{S::rounds + 3, S::rounds + 2, S::rounds + 1, S::rounds};
    const Bits output = rows(S::output, 8);
    add(output, initial, A.reindex(last, 1).concat(E.reindex(last, 1), 1), "state");
    return output;
  }
};

}  // namespace proofs::gordiehowe::examples::slh_dsa::sha256
#endif
