// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// FIPS 180-4 compression from a caller-supplied chaining value. Each call
// commits one trace and checks all schedule rows and all rounds in parallel.
// Sharing a constrained compression of PK.seed is particularly important to
// SLH-DSA, whose thousands of short SHA2 hashes start with that same block.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHA2_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHA2_H_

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

namespace proofs::gordiehowe::examples::slh_dsa::sha2 {

inline constexpr std::array<uint64_t, 8> kIv{
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL, 0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL, 0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL,
};

inline constexpr std::array<uint64_t, 80> kRound{
    0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
    0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL, 0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
    0xd807aa98a3030242ULL, 0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
    0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
    0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL, 0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
    0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
    0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
    0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL, 0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
    0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
    0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
    0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL, 0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
    0xd192e819d6ef5218ULL, 0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
    0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
    0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL, 0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
    0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
    0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
    0xca273eceea26619cULL, 0xd186b8c721c0c207ULL, 0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
    0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
    0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
    0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL, 0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL,
};

template <class T>
inline constexpr size_t width = std::numeric_limits<T>::digits;

template <class T>
constexpr T constant(uint64_t x) {
  return T(x >> (64 - width<T>));
}

template <class T>
struct Schedule {
  static constexpr size_t rounds = width<T> == 32 ? 64 : 80;
  static constexpr size_t extra = rounds - 16;
  // Three schedule families, then nine round families and the output.
  static constexpr size_t w0 = 0, w1 = extra, w = 2 * extra;
  static constexpr size_t ch = 3 * extra, maj = ch + rounds, p1 = maj + rounds,
                          p2 = p1 + rounds, p3 = p2 + rounds, t1 = p3 + rounds,
                          t2 = t1 + rounds, a = t2 + rounds, e = a + rounds,
                          output = e + rounds, words = output + 8;
  static constexpr std::array<int, 3> small0 =
      width<T> == 32 ? std::array{7, 18, 3} : std::array{1, 8, 7};
  static constexpr std::array<int, 3> small1 =
      width<T> == 32 ? std::array{17, 19, 10} : std::array{19, 61, 6};
  static constexpr std::array<int, 3> big0 =
      width<T> == 32 ? std::array{2, 13, 22} : std::array{28, 34, 39};
  static constexpr std::array<int, 3> big1 =
      width<T> == 32 ? std::array{6, 11, 25} : std::array{14, 18, 41};
};

template <class T>
T sigma(T v, const std::array<int, 3> &d, bool shift) {
  return std::rotr(v, d[0]) ^ std::rotr(v, d[1]) ^ (shift ? v >> d[2] : std::rotr(v, d[2]));
}

template <class T>
std::array<T, Schedule<T>::words> trace(const std::array<T, 16> &input,
                                        const std::array<T, 8> &initial) {
  using S = Schedule<T>;
  std::array<T, S::words> out{};
  std::array<T, S::rounds> w{};
  std::copy(input.begin(), input.end(), w.begin());
  for (size_t j = 16; j < S::rounds; ++j) {
    const size_t k = j - 16;
    out[S::w0 + k] = sigma(w[j - 2], S::small1, true) + w[j - 7];
    out[S::w1 + k] = out[S::w0 + k] + sigma(w[j - 15], S::small0, true);
    out[S::w + k] = w[j] = out[S::w1 + k] + w[j - 16];
  }
  auto [a, b, c, d, e, f, g, h] = initial;
  for (size_t j = 0; j < S::rounds; ++j) {
    out[S::ch + j] = (e & (f ^ g)) ^ g;
    out[S::maj + j] = ((a ^ c) & (b ^ c)) ^ c;
    out[S::p1 + j] = h + sigma(e, S::big1, false);
    out[S::p2 + j] = out[S::p1 + j] + out[S::ch + j];
    out[S::p3 + j] = out[S::p2 + j] + w[j];
    const T t1 = out[S::t1 + j] = out[S::p3 + j] + constant<T>(kRound[j]);
    const T t2 = out[S::t2 + j] = sigma(a, S::big0, false) + out[S::maj + j];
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
  const std::array<T, 8> last{a, b, c, d, e, f, g, h};
  for (size_t k = 0; k < 8; ++k) out[S::output + k] = initial[k] + last[k];
  return out;
}

template <class F, class T>
class Compression {
  using Bits = Expr<F, Bit>;
  using S = Schedule<T>;
  static_assert(width<T> == 32 || width<T> == 64);
  static constexpr size_t w = width<T>, block = 2 * w;
  Domain<F> &h_;
  Bits iv_, constants_;

  template <size_t N>
  Bits words(const std::array<uint64_t, N> &input, size_t count) {
    std::vector<uint64_t> bits(count * w);
    for (size_t k = 0; k < count; ++k)
      for (size_t i = 0; i < w; ++i) bits[k * w + i] = (constant<T>(input[k]) >> i) & 1;
    return h_.constant(Bit{}, bits, Shape{count, w});
  }

  // The same byte permutation converts both input blocks and output digests.
  static Bits reverse_bytes(const Bits &input) {
    std::vector<size_t> ix(input.size());
    for (size_t i = 0; i < ix.size(); ++i) {
      const size_t word = i / w, byte = (i % w) / 8;
      ix[i] = word * w + 8 * (w / 8 - 1 - byte) + i % 8;
    }
    return input.reindex(ix);
  }

  Bits bit_sigma(const Bits &x, const std::array<int, 3> &d, bool shift) {
    Bits third = x.rotate(-d[2], 2);
    if (shift) {
      const size_t lanes = x.dims()[0], rows = x.dims()[1], s = size_t(d[2]);
      const Bits zeros =
          h_.constant(Bit{}, std::vector<uint64_t>(lanes * rows * s), Shape{lanes, rows, s});
      third = x.slice(s, w, 2).concat(zeros, 2);
    }
    return x.rotate(-d[0], 2) ^ x.rotate(-d[1], 2) ^ third;
  }

  Bits padding(size_t n, size_t prior) {
    if (n > std::numeric_limits<uint64_t>::max() / 8 - prior)
      throw std::invalid_argument("SLH SHA2 message too long");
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
      : h_(h), iv_(words(kIv, 8)), constants_(words(kRound, S::rounds)) {}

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
        throw std::invalid_argument("SLH SHA2 batch requires equal one-block suffixes");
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
                        out[j] |= T(ct::bit_of(*field, values[offset + w * j + i])) << i;
                  };
                  std::array<T, 8> start{};
                  load(state, 0, start);
                  PackedBits bits{std::vector<uint64_t>((lanes * S::words * w + 63) / 64)};
                  for (size_t lane = 0; lane < lanes; ++lane) {
                    std::array<T, 16> input{};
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
    add(rows(S::w0, S::extra), bit_sigma(W.slice(14, S::rounds - 2, 1), S::small1, true),
        W.slice(9, S::rounds - 7, 1), "w0");
    add(rows(S::w1, S::extra), rows(S::w0, S::extra),
        bit_sigma(W.slice(1, S::rounds - 15, 1), S::small0, true), "w1");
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
    add(rows(S::p1), lag(E, 0), bit_sigma(e, S::big1, false), "p1");
    add(rows(S::p2), rows(S::p1), rows(S::ch), "p2");
    add(rows(S::p3), rows(S::p2), W, "p3");
    add(rows(S::t1), rows(S::p3), constants, "t1");
    add(rows(S::t2), bit_sigma(a, S::big0, false), rows(S::maj), "t2");
    add(rows(S::a), rows(S::t1), rows(S::t2), "a");
    add(rows(S::e), lag(A, 0), rows(S::t1), "e");
    const std::vector<size_t> last{S::rounds + 3, S::rounds + 2, S::rounds + 1, S::rounds};
    const Bits output = rows(S::output, 8);
    add(output, initial, A.reindex(last, 1).concat(E.reindex(last, 1), 1), "state");
    return output;
  }
};

}  // namespace proofs::gordiehowe::examples::slh_dsa::sha2
#endif
