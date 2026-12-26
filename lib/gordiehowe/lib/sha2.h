// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the SHA-2 family (FIPS 180-4) as library functions over the
// core, and its host reference.
//
// A function of the family (Variant) is its word width (32 or 64 bits),
// which fixes the rounds, the round constants and the sigma rotations
// (Words<W>), its initial chaining value and its digest length, the first
// bytes of the final chaining value (FIPS 180-4's truncation):
//   kSha224, kSha256           32-bit words, 64 rounds, 64-byte blocks
//   kSha384, kSha512,
//   kSha512_256                64-bit words, 80 rounds, 128-byte blocks
//
// Circuits (characteristic 2, words [..., w] with bit 0 least significant):
//   compress(H, name, v, m, K, start)  the compression of NB blocks M
//                                      ([nb, 16, w]) from START: the
//                                      variant's IV, or a chaining value
//                                      the caller gives ([8, w], or [nb,
//                                      8, w] per block), chained (block j
//                                      starts from block j - 1's output) or
//                                      independent (each block from its
//                                      own start). Returns the committed
//                                      families (Families), the outputs
//                                      their h ([nb, 8, w]).
//   chain(H, name, v, bits, pad[, start])
//                                      the blocks of message bits BITS
//                                      padded by PAD, chained.
//   digest(H, name, v, bits[, start, prior])
//                                      the digest of BITS, Bit [8 d] for a
//                                      d-byte digest, from START having
//                                      absorbed PRIOR bytes, which the
//                                      length field counts (a midstate
//                                      continues a message).
//   lanes(H, name, v, blocks, state)   one block per lane ([lanes, 16 w]
//                                      bits), each from STATE ([8, w]) or
//                                      its own ([lanes, 8, w]): the outputs
//                                      [lanes, 8, w] (many short messages
//                                      after one shared prefix).
//   digest_order(v, j)                 block J's output among the outputs
//                                      ([nb, 8, w] flat) in digest byte
//                                      order, truncated.
//
// The compression states FIPS 180-4 as written, every block at once (a
// working variable is a word of each block, [nb, w]):
//   schedule  W_t = sigma1(W_{t-2}) + W_{t-7} + sigma0(W_{t-15}) + W_{t-16}
//             for t = 16..R-1, W_0..W_15 the message words (views);
//   round t   ch = Ch(e, f, g), maj = Maj(a, b, c) in their one-product
//             forms e & (f ^ g) ^ g and (a ^ c) & (b ^ c) ^ c,
//             t1 = h + Sigma1(e) + ch + W_t + K_t, t2 = Sigma0(a) + maj,
//             (a, ..., h) <- (t1 + t2, a, b, c, d + t1, e, f, g);
//   chain     H' = Hin + (a, ..., h) after round R - 1.
// A sum of k words is arith.h's assert_sum over k - 2 committed partial
// sums, each step one assert_add_majority (one product per bit): every
// predicate has degree 2 and Keccak's chi shape, so placement merges the
// calls' predicates in a domain into one batch. Rotations, shifts and XOR
// commit nothing. The committed families (FamilyInfo) are computed by the
// honest prover's host trace (host_trace), one per witness run.
//
// The host reference: host_block<Word>(H, block, put) compresses one block
// in place, reporting every committed word to PUT; host_state and
// host_digest(v, msg, start, prior) hash whole blocks or a message from a
// chaining value.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_SHA2_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_SHA2_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <type_traits>
#include <vector>

#include "gordiehowe/ct.h"
#include "gordiehowe/domain.h"
#include "gordiehowe/lib/arith.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::lib::sha2 {

// ------------------------------------------------------------ tables --

// SHA-384/512's round constants K_0..K_79 (FIPS 180-4 4.2.3); SHA-224/256's
// K_0..K_63 are their high 32 bits (4.2.2).
inline constexpr uint64_t kK64[80] = {
    0x428a2f98d728ae22u, 0x7137449123ef65cdu, 0xb5c0fbcfec4d3b2fu,
    0xe9b5dba58189dbbcu, 0x3956c25bf348b538u, 0x59f111f1b605d019u,
    0x923f82a4af194f9bu, 0xab1c5ed5da6d8118u, 0xd807aa98a3030242u,
    0x12835b0145706fbeu, 0x243185be4ee4b28cu, 0x550c7dc3d5ffb4e2u,
    0x72be5d74f27b896fu, 0x80deb1fe3b1696b1u, 0x9bdc06a725c71235u,
    0xc19bf174cf692694u, 0xe49b69c19ef14ad2u, 0xefbe4786384f25e3u,
    0x0fc19dc68b8cd5b5u, 0x240ca1cc77ac9c65u, 0x2de92c6f592b0275u,
    0x4a7484aa6ea6e483u, 0x5cb0a9dcbd41fbd4u, 0x76f988da831153b5u,
    0x983e5152ee66dfabu, 0xa831c66d2db43210u, 0xb00327c898fb213fu,
    0xbf597fc7beef0ee4u, 0xc6e00bf33da88fc2u, 0xd5a79147930aa725u,
    0x06ca6351e003826fu, 0x142929670a0e6e70u, 0x27b70a8546d22ffcu,
    0x2e1b21385c26c926u, 0x4d2c6dfc5ac42aedu, 0x53380d139d95b3dfu,
    0x650a73548baf63deu, 0x766a0abb3c77b2a8u, 0x81c2c92e47edaee6u,
    0x92722c851482353bu, 0xa2bfe8a14cf10364u, 0xa81a664bbc423001u,
    0xc24b8b70d0f89791u, 0xc76c51a30654be30u, 0xd192e819d6ef5218u,
    0xd69906245565a910u, 0xf40e35855771202au, 0x106aa07032bbd1b8u,
    0x19a4c116b8d2d0c8u, 0x1e376c085141ab53u, 0x2748774cdf8eeb99u,
    0x34b0bcb5e19b48a8u, 0x391c0cb3c5c95a63u, 0x4ed8aa4ae3418acbu,
    0x5b9cca4f7763e373u, 0x682e6ff3d6b2b8a3u, 0x748f82ee5defb2fcu,
    0x78a5636f43172f60u, 0x84c87814a1f0ab72u, 0x8cc702081a6439ecu,
    0x90befffa23631e28u, 0xa4506cebde82bde9u, 0xbef9a3f7b2c67915u,
    0xc67178f2e372532bu, 0xca273eceea26619cu, 0xd186b8c721c0c207u,
    0xeada7dd6cde0eb1eu, 0xf57d4f7fee6ed178u, 0x06f067aa72176fbau,
    0x0a637dc5a2c898a6u, 0x113f9804bef90daeu, 0x1b710b35131c471bu,
    0x28db77f523047d84u, 0x32caab7b40c72493u, 0x3c9ebe0a15c9bebcu,
    0x431d67c49c100d4cu, 0x4cc5d4becb3e42b6u, 0x597f299cfc657e2au,
    0x5fcb6fab3ad6faecu, 0x6c44198c4a475817u};

// The rotations of a function of the family: Sigma0 and Sigma1 rotate by
// all three amounts, sigma0 and sigma1 by the first two and shift by the
// third (FIPS 180-4 4.1.2, 4.1.3).
struct Rotations {
  unsigned big0[3], big1[3], small0[3], small1[3];
};

// What a word width fixes: the rounds and the rotations.
template <class Word>
struct Words;
template <>
struct Words<uint32_t> {
  static constexpr unsigned kBits = 32, kRounds = 64;
  static constexpr Rotations kRot{
      {2, 13, 22}, {6, 11, 25}, {7, 18, 3}, {17, 19, 10}};
};
template <>
struct Words<uint64_t> {
  static constexpr unsigned kBits = 64, kRounds = 80;
  static constexpr Rotations kRot{
      {28, 34, 39}, {14, 18, 41}, {1, 8, 7}, {19, 61, 6}};
};

// A function of the family: its word width, initial chaining value and
// digest length in bytes (the first bytes of the final chaining value).
struct Variant {
  const char *name;
  unsigned word;  // 32 or 64
  uint64_t iv[8];
  size_t digest_bytes;

  constexpr unsigned rounds() const { return word == 32 ? 64 : 80; }
  constexpr const Rotations &rotations() const {
    return word == 32 ? Words<uint32_t>::kRot : Words<uint64_t>::kRot;
  }
  constexpr size_t word_bytes() const { return word / 8; }
  constexpr size_t block_bytes() const { return 16 * word_bytes(); }
  // The length field's bytes: 64 or 128 bits.
  constexpr size_t length_bytes() const { return 2 * word_bytes(); }
  constexpr uint64_t k(size_t t) const {
    return word == 32 ? kK64[t] >> 32 : kK64[t];
  }
  std::vector<uint64_t> round_constants() const {
    std::vector<uint64_t> out;
    for (size_t t = 0; t < rounds(); ++t) out.push_back(k(t));
    return out;
  }
  std::vector<uint64_t> initial() const {
    return std::vector<uint64_t>(std::begin(iv), std::end(iv));
  }
};

// FIPS 180-4 5.3.2 - 5.3.6.
inline constexpr Variant kSha224{
    "SHA-224",
    32,
    {0xc1059ed8u, 0x367cd507u, 0x3070dd17u, 0xf70e5939u, 0xffc00b31u,
     0x68581511u, 0x64f98fa7u, 0xbefa4fa4u},
    28};
inline constexpr Variant kSha256{
    "SHA-256",
    32,
    {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au, 0x510e527fu,
     0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u},
    32};
inline constexpr Variant kSha384{
    "SHA-384",
    64,
    {0xcbbb9d5dc1059ed8u, 0x629a292a367cd507u, 0x9159015a3070dd17u,
     0x152fecd8f70e5939u, 0x67332667ffc00b31u, 0x8eb44a8768581511u,
     0xdb0c2e0d64f98fa7u, 0x47b5481dbefa4fa4u},
    48};
inline constexpr Variant kSha512{
    "SHA-512",
    64,
    {0x6a09e667f3bcc908u, 0xbb67ae8584caa73bu, 0x3c6ef372fe94f82bu,
     0xa54ff53a5f1d36f1u, 0x510e527fade682d1u, 0x9b05688c2b3e6c1fu,
     0x1f83d9abfb41bd6bu, 0x5be0cd19137e2179u},
    64};
inline constexpr Variant kSha512_256{
    "SHA-512/256",
    64,
    {0x22312194fc2bf72cu, 0x9f555fa3c84c64c2u, 0x2393b86b6f53b151u,
     0x963877195940eabdu, 0x96283ee2a88effe3u, 0xbe5e1e2553863992u,
     0x2b0199fc2c85b8aau, 0x0eb72ddc81c52ca2u},
    32};

// ------------------------------------------------------------- host --

// The committed families of a compression, by the trace's order of words
// per block (bit 0 of a word least significant), R the rounds:
//   w    [R - 16]      W_16..W_{R-1}
//   w.p  [R - 16, 2]   their partial sums sigma1(W_{t-2}) + W_{t-7} and
//                      that + sigma0(W_{t-15})
//   ch, maj, t1, t2, a, e  [R]  each round's Ch, Maj, t1, t2 and new a and
//                      e
//   t1.p [R, 3]        t1's partial sums h + Sigma1(e), + ch, + W_t
//   h    [8]           the chaining value after the block
enum class Family : uint8_t { kW, kWp, kCh, kMaj, kT1p, kT1, kT2, kA, kE, kH };
constexpr size_t kNumTraceFamilies = size_t(Family::kH) + 1;

// The host trace of blocks: every family's words, the blocks one after
// another.
template <class Word>
struct HostTrace {
  std::vector<Word> fam[kNumTraceFamilies];
};

template <class Word>
constexpr Word rotr_word(Word x, unsigned r) {
  return Word((x >> r) | (x << (Words<Word>::kBits - r)));
}

// One block's compression of the chaining value H (updated in place) with
// the bytes BLOCK (16 big-endian words), each committed word passed to
// PUT(family, word). Branch-free in the message.
template <class Word, class Put>
void host_block(Word H[8], const uint8_t *block, Put &&put) {
  using Ws = Words<Word>;
  constexpr unsigned R = Ws::kRounds, B = Ws::kBits / 8;
  constexpr Rotations r = Ws::kRot;
  Word W[R];
  for (size_t t = 0; t < 16; ++t) {
    Word x = 0;
    for (size_t b = 0; b < B; ++b) x = Word(x << 8) | block[B * t + b];
    W[t] = x;
  }
  for (size_t t = 16; t < R; ++t) {
    const Word x = W[t - 2], y = W[t - 15];
    const Word s1 =
        rotr_word(x, r.small1[0]) ^ rotr_word(x, r.small1[1]) ^
        (x >> r.small1[2]);
    const Word s0 =
        rotr_word(y, r.small0[0]) ^ rotr_word(y, r.small0[1]) ^
        (y >> r.small0[2]);
    const Word p2 = s1 + W[t - 7];
    const Word p3 = p2 + s0;
    W[t] = p3 + W[t - 16];
    put(Family::kWp, p2);
    put(Family::kWp, p3);
    put(Family::kW, W[t]);
  }
  Word a = H[0], b = H[1], c = H[2], d = H[3];
  Word e = H[4], f = H[5], g = H[6], h = H[7];
  for (size_t t = 0; t < R; ++t) {
    const Word vch = (e & f) ^ (~e & g);
    const Word vmaj = (a & b) ^ (a & c) ^ (b & c);
    const Word S1 = rotr_word(e, r.big1[0]) ^ rotr_word(e, r.big1[1]) ^
                    rotr_word(e, r.big1[2]);
    const Word S0 = rotr_word(a, r.big0[0]) ^ rotr_word(a, r.big0[1]) ^
                    rotr_word(a, r.big0[2]);
    const Word p2 = h + S1;
    const Word p3 = p2 + vch;
    const Word p4 = p3 + W[t];
    const Word t1 = p4 + Word(Ws::kBits == 32 ? kK64[t] >> 32 : kK64[t]);
    const Word t2 = S0 + vmaj;
    put(Family::kCh, vch);
    put(Family::kMaj, vmaj);
    put(Family::kT1p, p2);
    put(Family::kT1p, p3);
    put(Family::kT1p, p4);
    put(Family::kT1, t1);
    put(Family::kT2, t2);
    h = g;
    g = f;
    f = e;
    e = d + t1;
    d = c;
    c = b;
    b = a;
    a = t1 + t2;
    put(Family::kA, a);
    put(Family::kE, e);
  }
  const Word X[8] = {a, b, c, d, e, f, g, h};
  for (size_t k = 0; k < 8; ++k) {
    H[k] += X[k];
    put(Family::kH, H[k]);
  }
}

// The trace of the NB blocks of PADDED, block j from START + 8 j (or START
// for every block when SHARED), or, when CHAINED, block 0 from START and
// block j from block j - 1's output.
template <class Word>
HostTrace<Word> host_trace(const uint8_t *padded, size_t nb,
                           const Word *start, bool chained, bool shared) {
  HostTrace<Word> T;
  auto put = [&T](Family f, Word v) { T.fam[size_t(f)].push_back(v); };
  constexpr size_t B = 16 * Words<Word>::kBits / 8;
  Word H[8];
  for (size_t k = 0; k < 8; ++k) H[k] = start[k];
  for (size_t j = 0; j < nb; ++j) {
    if (j > 0 && !chained)
      for (size_t k = 0; k < 8; ++k) H[k] = start[(shared ? 0 : 8 * j) + k];
    host_block(H, &padded[B * j], put);
  }
  return T;
}

// The padded message of MSG_BYTES bytes after PRIOR bytes (whole blocks a
// chaining value already absorbed): for each padded byte, the message byte
// it holds (its index) or, past the message, the constant byte. Public.
struct PaddedByte {
  long msg;  // the message byte, or -1
  uint8_t constant;
};
inline size_t blocks_of(const Variant &v, size_t msg_bytes) {
  const size_t B = v.block_bytes();
  return (msg_bytes + 1 + v.length_bytes() + B - 1) / B;
}
inline std::vector<PaddedByte> padding(const Variant &v, size_t msg_bytes,
                                       size_t prior = 0) {
  if (prior % v.block_bytes() != 0)
    fail("SHA-2: the prior bytes are whole blocks");
  const size_t n = v.block_bytes() * blocks_of(v, msg_bytes);
  std::vector<PaddedByte> out(n, PaddedByte{-1, 0});
  for (size_t i = 0; i < msg_bytes; ++i) out[i].msg = long(i);
  out[msg_bytes].constant = 0x80;
  // The bit length's low 64 bits (a 128-bit field's high bytes are zero).
  const uint64_t bits = (uint64_t(msg_bytes) + prior) * 8;
  for (size_t i = 0; i < 8; ++i)
    out[n - 1 - i].constant = uint8_t(bits >> (8 * i));
  return out;
}
// The layout of a message of whole blocks the caller padded: every byte is
// a message byte.
inline std::vector<PaddedByte> unpadded(const Variant &v, size_t msg_bytes) {
  if (msg_bytes % v.block_bytes() != 0)
    fail(std::string(v.name) + ": an unpadded message of whole blocks");
  std::vector<PaddedByte> out(msg_bytes, PaddedByte{-1, 0});
  for (size_t i = 0; i < msg_bytes; ++i) out[i].msg = long(i);
  return out;
}

// The chaining value after hashing MSG's blocks, from START (the IV
// when null) after PRIOR bytes, unpadded: MSG is whole blocks.
template <class Word>
std::vector<uint64_t> host_state(const Variant &v,
                                 const std::vector<uint8_t> &msg,
                                 const uint64_t *start = nullptr) {
  if (msg.size() % v.block_bytes() != 0) fail("SHA-2: whole blocks");
  Word H[8];
  for (size_t k = 0; k < 8; ++k) H[k] = Word(start ? start[k] : v.iv[k]);
  for (size_t j = 0; j < msg.size() / v.block_bytes(); ++j)
    host_block(H, &msg[v.block_bytes() * j], [](Family, Word) {});
  return std::vector<uint64_t>(H, H + 8);
}

// The digest of MSG under V, from START (the IV when null), START having
// absorbed PRIOR bytes (whole blocks).
inline std::vector<uint8_t> host_digest(const Variant &v,
                                        const std::vector<uint8_t> &msg,
                                        const uint64_t *start = nullptr,
                                        size_t prior = 0) {
  const auto pad = padding(v, msg.size(), prior);
  std::vector<uint8_t> padded(pad.size());
  for (size_t i = 0; i < pad.size(); ++i)
    padded[i] = pad[i].msg >= 0 ? msg[size_t(pad[i].msg)] : pad[i].constant;
  const std::vector<uint64_t> H =
      v.word == 32 ? host_state<uint32_t>(v, padded, start)
                   : host_state<uint64_t>(v, padded, start);
  std::vector<uint8_t> out(v.digest_bytes);
  const size_t wb = v.word_bytes();
  for (size_t m = 0; m < out.size(); ++m)
    out[m] = uint8_t(H[m / wb] >> (8 * (wb - 1 - m % wb)));
  return out;
}

// ---------------------------------------------------------- circuits --

// The bytes of message bits BITS (bit 8 m + i is bit i of byte m), by
// shifts and masks.
template <class F>
std::vector<uint8_t> message_bytes(const F &f,
                                   const std::vector<typename F::Elt> &bits) {
  std::vector<uint8_t> m(bits.size() / 8, 0);
  for (size_t k = 0; k < bits.size(); ++k)
    m[k / 8] |= uint8_t(ct::bit_of(f, bits[k]) << (k % 8));
  return m;
}

// The message words of the padded blocks, [nb, 16, w]: word t of block j
// is big-endian bytes B j + (w / 8) t .., B the block's bytes, bit p of the
// word (least significant first) bit p mod 8 of its byte w / 8 - 1 - p / 8.
// BITS are the message bits, PAD the padding's constant bytes after them.
template <class F>
Expr<F, Bit> padded_words(const Domain<F> &H, const Variant &v,
                          const Expr<F, Bit> &bits,
                          const std::vector<PaddedByte> &pad) {
  const size_t msg_bits = bits.size(), n = pad.size();
  const size_t B = v.block_bytes(), wb = v.word_bytes(), nb = n / B;
  std::vector<uint64_t> tail;
  for (size_t m = msg_bits / 8; m < n; ++m)
    for (size_t i = 0; i < 8; ++i) tail.push_back((pad[m].constant >> i) & 1);
  const Expr<F, Bit> all =
      tail.empty() ? bits : Expr<F, Bit>(bits.concat(H.constant(Bit{}, tail)));
  std::vector<size_t> in_word(v.word);
  for (size_t p = 0; p < v.word; ++p)
    in_word[p] = 8 * (wb - 1 - p / 8) + p % 8;
  return expr_internal::along_axes(
      all,
      {{nb, 8 * B, {}}, {16, 8 * wb, {}}, {v.word, 0, std::move(in_word)}});
}

// The bit functions on words [..., w] (least significant bit first):
// rotr(x, r) is x.rotate(-r) along the last axis; shr fills zeros.
template <class F>
Expr<F, Bit> rotr(const Expr<F, Bit> &x, long r) {
  return x.rotate(-r, x.dims().size() - 1);
}
template <class F>
Expr<F, Bit> shr(const Domain<F> &H, const Expr<F, Bit> &x, size_t s) {
  const auto d = x.dims();
  const size_t w = d.back(), m = x.size() / w;
  const auto z = H.constant(Bit{}, std::vector<uint64_t>(m * s, 0),
                            Shape{m, s});
  return x.reshape({m, w}).slice(s, w, 1).concat(z, 1).reshape(Shape(d));
}
template <class F>
Expr<F, Bit> big_sigma0(const Rotations &r, const Expr<F, Bit> &x) {
  return lib::arith::xor3(rotr(x, r.big0[0]), rotr(x, r.big0[1]),
                          rotr(x, r.big0[2]));
}
template <class F>
Expr<F, Bit> big_sigma1(const Rotations &r, const Expr<F, Bit> &x) {
  return lib::arith::xor3(rotr(x, r.big1[0]), rotr(x, r.big1[1]),
                          rotr(x, r.big1[2]));
}
template <class F>
Expr<F, Bit> small_sigma0(const Domain<F> &H, const Rotations &r,
                          const Expr<F, Bit> &x) {
  return lib::arith::xor3(rotr(x, r.small0[0]), rotr(x, r.small0[1]),
                          shr(H, x, r.small0[2]));
}
template <class F>
Expr<F, Bit> small_sigma1(const Domain<F> &H, const Rotations &r,
                          const Expr<F, Bit> &x) {
  return lib::arith::xor3(rotr(x, r.small1[0]), rotr(x, r.small1[1]),
                          shr(H, x, r.small1[2]));
}
// Constant words W ([m]) of WIDTH bits as Bit words [m, width].
template <class F>
Expr<F, Bit> constant_words(const Domain<F> &H, const std::vector<uint64_t> &w,
                            size_t width) {
  std::vector<uint64_t> b;
  for (uint64_t x : w)
    for (size_t p = 0; p < width; ++p) b.push_back((x >> p) & 1);
  return H.constant(Bit{}, b, Shape{w.size(), width});
}

// The working variables a..h before a round, each a word [nb, w].
template <class F>
struct State {
  Expr<F, Bit> a, b, c, d, e, f, g, h;
};

// The values X, each of one shape, stacked along a new first axis.
template <class F>
Expr<F, Bit> stack(const std::vector<Expr<F, Bit>> &x) {
  std::vector<size_t> d = x.at(0).dims();
  d.insert(d.begin(), 1);
  Expr<F, Bit> out = x[0].reshape(Shape(d));
  for (size_t k = 1; k < x.size(); ++k)
    out = out.concat(x[k].reshape(Shape(d)));
  return out;
}

// The word X ([w]) in every one of NB blocks, [nb, w].
template <class F>
Expr<F, Bit> every_block(const Expr<F, Bit> &x, size_t nb) {
  return expr_internal::along_axes(x, {{nb, 0, {}}, {x.size(), 1, {}}});
}
// The words X ([nb, 8, w]) of each block by word, [8, nb, w].
template <class F>
Expr<F, Bit> by_word(const Expr<F, Bit> &x, size_t nb, size_t w) {
  return expr_internal::along_axes(
      x, {{8, w, {}}, {nb, 8 * w, {}}, {w, 1, {}}});
}

// Where a compression of NB blocks starts. VALUE: the chaining value, [8,
// w] (every block's, or block 0's when chained) or [nb, 8, w] (each
// block's own); none for the variant's IV. CHAINED: block j > 0 starts
// from block j - 1's output.
template <class F>
struct Start {
  std::optional<Expr<F, Bit>> value;
  bool chained = true;
};
template <class F>
Start<F> from_iv() {
  return {};
}
// Chained from the chaining value S ([8, w]): a midstate continued.
template <class F>
Start<F> continuing(const Expr<F, Bit> &s) {
  return {s, true};
}
// Each block from S ([8, w], shared, or [nb, 8, w]).
template <class F>
Start<F> independent(const Expr<F, Bit> &s) {
  return {s, false};
}

// A committed family: its trace family, name, ROWS rows of PARTS words per
// block, and which blocks: every block row-major ([rows, (parts,) nb, w]),
// or the blocks before the last or the last block, block-major ([nb - 1,
// rows, w], [rows, w]).
enum class Blocks : uint8_t { kAll, kButLast, kLast };
struct FamilyInfo {
  Family f;
  const char *name;
  size_t rows, parts;
  Blocks blocks;
};
// The families of a compression of R rounds; the outputs split so that a
// circuit reading the last block's output (a digest) reads its words only.
inline std::array<FamilyInfo, 11> family_infos(size_t R) {
  return {{{Family::kW, "w", R - 16, 1, Blocks::kAll},
           {Family::kWp, "w.p", R - 16, 2, Blocks::kAll},
           {Family::kCh, "ch", R, 1, Blocks::kAll},
           {Family::kMaj, "maj", R, 1, Blocks::kAll},
           {Family::kT1p, "t1.p", R, 3, Blocks::kAll},
           {Family::kT1, "t1", R, 1, Blocks::kAll},
           {Family::kT2, "t2", R, 1, Blocks::kAll},
           {Family::kA, "a", R, 1, Blocks::kAll},
           {Family::kE, "e", R, 1, Blocks::kAll},
           {Family::kH, "h", 8, 1, Blocks::kButLast},
           {Family::kH, "h.last", 8, 1, Blocks::kLast}}};
}

// A compression's committed families: each family's value (kAll ones), and
// the outputs: H, every block's ([nb, 8, w], a view of h and h.last), and
// LAST, the last block's ([8, w]).
template <class F>
struct Families {
  Expr<F, Bit> fam[kNumTraceFamilies];
  Expr<F, Bit> h;
  Ref<F, Bit, Committed> last;
  const Expr<F, Bit> &operator[](Family f) const { return fam[size_t(f)]; }
};

namespace sha2_internal {

// The committed words of NB blocks (host_trace's), packed as the
// families' values hold them (PackedBits), W bits to a slot, slot s at bit
// W (s % (64 / W)) of word s / (64 / W): family K's word q of block j at
// slot q nb + j (row-major), H's at 8 j + q (block-major).
template <class Word>
struct PackedTrace {
  std::vector<uint64_t> fam[kNumTraceFamilies];
};
template <class Word>
PackedTrace<Word> packed_trace(const uint8_t *padded, size_t nb,
                               const Word *start, bool chained, bool shared) {
  constexpr size_t wbits = Words<Word>::kBits, per64 = 64 / wbits;
  constexpr size_t B = 16 * wbits / 8;
  // Blocks are compressed a tile at a time, their words kept block-major in
  // a buffer of the tile's (some 190 KB of SHA-256's), then written to the
  // packed words: each family word's slots of the tile's blocks lie in one
  // run (q nb + j for j in the tile), so the writes go in order.
  constexpr size_t kTile = 64;
  // Each family's words per block, and its words' place in the buffer.
  size_t per[kNumTraceFamilies] = {}, off[kNumTraceFamilies + 1] = {};
  for (const FamilyInfo &fi : family_infos(Words<Word>::kRounds))
    per[size_t(fi.f)] = fi.rows * fi.parts;
  for (size_t k = 0; k < kNumTraceFamilies; ++k)
    off[k + 1] = off[k] + per[k] * kTile;
  PackedTrace<Word> T;
  for (size_t k = 0; k < kNumTraceFamilies; ++k)
    T.fam[k].assign((per[k] * nb + per64 - 1) / per64, 0);
  std::vector<Word> buf(off[kNumTraceFamilies]);
  // The block within the tile, and each family's words so far in it.
  size_t t = 0, q[kNumTraceFamilies] = {};
  auto put = [&](Family f, Word v) {
    const size_t k = size_t(f);
    buf[off[k] + per[k] * t + q[k]++] = v;
  };
  auto slot = [&](std::vector<uint64_t> &w, size_t s, Word v) {
    w[s / per64] |= uint64_t(v) << (wbits * (s % per64));
  };
  Word H[8];
  for (size_t i = 0; i < 8; ++i) H[i] = start[i];
  for (size_t j0 = 0; j0 < nb; j0 += kTile) {
    const size_t m = std::min(kTile, nb - j0);
    for (t = 0; t < m; ++t) {
      const size_t j = j0 + t;
      if (j > 0 && !chained)
        for (size_t i = 0; i < 8; ++i) H[i] = start[(shared ? 0 : 8 * j) + i];
      for (size_t &c : q) c = 0;
      host_block(H, &padded[B * j], put);
    }
    for (size_t k = 0; k < kNumTraceFamilies; ++k) {
      const Word *b = &buf[off[k]];
      if (Family(k) == Family::kH) {
        for (size_t u = 0; u < m * per[k]; ++u)
          slot(T.fam[k], per[k] * j0 + u, b[u]);
        continue;
      }
      for (size_t w = 0; w < per[k]; ++w)
        for (size_t u = 0; u < m; ++u)
          slot(T.fam[k], w * nb + j0 + u, b[per[k] * u + w]);
    }
  }
  return T;
}

// Family K's value (PER words per block) of blocks J0 .. J1 - 1 of T: every
// block's (ALL) moves out of T; H's blocks copy their whole words.
template <class Word>
PackedBits take_family(PackedTrace<Word> &T, size_t k, size_t per, size_t nb,
                       size_t j0, size_t j1, bool all) {
  constexpr size_t per64 = 64 / Words<Word>::kBits;
  if (all) return PackedBits{std::move(T.fam[k])};
  const size_t s0 = per * j0, slots = per * (j1 - j0);
  if (s0 % per64 != 0 || (j1 != nb && slots % per64 != 0))
    fail("SHA-2: a family's blocks start and end at whole words");
  const auto from = T.fam[k].begin() + std::ptrdiff_t(s0 / per64);
  return PackedBits{std::vector<uint64_t>(
      from, from + std::ptrdiff_t((slots + per64 - 1) / per64))};
}

// The bytes of the NB blocks of message words MV ([nb, 16, w] bits): word
// q big-endian at (w / 8) q, in chunks of words under a runner.
template <class Word, class F>
std::vector<uint8_t> block_bytes(const F &f,
                                 const std::vector<typename F::Elt> &mv,
                                 size_t nb) {
  constexpr size_t wbits = Words<Word>::kBits, wb = wbits / 8;
  std::vector<uint8_t> padded(16 * wb * nb);
  uint8_t *const pd = padded.data();
  const auto *const mp = mv.data();
  const F *pf = &f;
  parallel::for_chunks(
      16 * nb, parallel::grain_for(16 * nb, parallel::kChunks),
      [pd, mp, pf](size_t q0, size_t q1) {
        for (size_t q = q0; q < q1; ++q) {
          Word w = 0;
          for (size_t p = 0; p < wbits; ++p)
            w |= Word(ct::bit_of(*pf, mp[wbits * q + p])) << p;
          for (size_t b = 0; b < wb; ++b)
            pd[wb * q + b] = uint8_t(w >> (wbits - 8 - 8 * b));
        }
      });
  return padded;
}

// The chaining values of CV (bits, words of W bits low first), as words.
template <class Word, class F>
std::vector<Word> chaining_words(const F &f,
                                 const std::vector<typename F::Elt> &cv) {
  constexpr size_t wbits = Words<Word>::kBits;
  std::vector<Word> out(cv.size() / wbits, 0);
  for (size_t q = 0; q < out.size(); ++q)
    for (size_t p = 0; p < wbits; ++p)
      out[q] |= Word(ct::bit_of(f, cv[wbits * q + p])) << p;
  return out;
}

// A witness run's packed trace, shared by a call's family closures
// (WitnessRun::memos): the first computes it, the others find it under the
// message's address and size, NB and the start's words. TAKEN: the
// families moved out (take_family), which a second read recomputes.
template <class Word>
struct Memo {
  const void *at = nullptr;
  size_t n = 0, nb = 0;
  std::vector<Word> start;
  PackedTrace<Word> trace;
  uint32_t taken = 0;
};
template <class Word>
inline constexpr char kMemoKey = 0;

// The families of compressing the message words M ([nb, 16, w]) of call
// NAME in H from START, each a Bit value NAME.<family> of its shape, which
// the honest prover computes on the host (host_trace): one closure per
// family, each finding the run's packed trace (Memo). From the IV a closure
// reads M only; from a chaining value it reads M and the value.
template <class F, class Word>
Families<F> families(Domain<F> &H, const Variant &v, const std::string &name,
                     const Expr<F, Bit> &m, const Start<F> &start) {
  using Elt = typename F::Elt;
  constexpr size_t wbits = Words<Word>::kBits;
  const F *pf = &H.field();
  const size_t nb = m.dims().at(0);
  const std::vector<Word> iv(std::begin(v.iv), std::end(v.iv));
  const bool chained = start.chained;
  const bool shared = start.value && start.value->size() == 8 * wbits;
  Families<F> out;
  Expr<F, Bit> before;
  for (const FamilyInfo &fi : family_infos(Words<Word>::kRounds)) {
    // Its blocks j0 .. j1 - 1.
    const size_t j0 = fi.blocks == Blocks::kLast ? nb - 1 : 0;
    const size_t j1 = fi.blocks == Blocks::kButLast ? nb - 1 : nb;
    if (j1 == j0) continue;
    const bool all = fi.blocks == Blocks::kAll;
    const Shape shape = !all ? (fi.blocks == Blocks::kLast
                                    ? Shape{fi.rows, wbits}
                                    : Shape{j1 - j0, fi.rows, wbits})
                        : fi.parts == 1 ? Shape{fi.rows, nb, wbits}
                                        : Shape{fi.rows, fi.parts, nb, wbits};
    const size_t k = size_t(fi.f), per = fi.rows * fi.parts;
    // Family K of the trace of the blocks MV from START words.
    auto family = [pf, k, per, nb, j0, j1, all, chained, shared](
                      const std::vector<Elt> &mv,
                      const std::vector<Word> &start) {
      auto compute = [&] {
        const auto padded = block_bytes<Word>(*pf, mv, nb);
        return packed_trace<Word>(padded.data(), nb, start.data(), chained,
                                  shared);
      };
      auto *memos = WitnessRun::memos();
      if (memos == nullptr) {
        auto T = compute();
        return take_family<Word>(T, k, per, nb, j0, j1, all);
      }
      auto &slot = (*memos)[&kMemoKey<Word>];
      auto *mo = static_cast<Memo<Word> *>(slot.get());
      if (mo == nullptr || mo->at != mv.data() || mo->n != mv.size() ||
          mo->nb != nb || mo->start != start ||
          (all && ((mo->taken >> k) & 1) != 0)) {
        slot = std::make_shared<Memo<Word>>(
            Memo<Word>{mv.data(), mv.size(), nb, start, compute(), 0});
        mo = static_cast<Memo<Word> *>(slot.get());
      }
      if (all) mo->taken |= uint32_t(1) << k;
      return take_family<Word>(mo->trace, k, per, nb, j0, j1, all);
    };
    const std::string nm = name + "." + fi.name;
    const auto value =
        !start.value
            ? H.priv(Bit{}, nm, shape, depends_on(m),
                     [family, iv](const std::vector<Elt> &mv) {
                       return family(mv, iv);
                     })
            : H.priv(Bit{}, nm, shape, depends_on(m, *start.value),
                     [family, pf](const std::vector<Elt> &mv,
                                  const std::vector<Elt> &cv) {
                       return family(mv, chaining_words<Word>(*pf, cv));
                     });
    if (all) out.fam[k] = value;
    if (fi.blocks == Blocks::kButLast) before = value;
    if (fi.blocks == Blocks::kLast) out.last = value;
  }
  const Expr<F, Bit> last = Expr<F, Bit>(out.last).reshape({1, 8, wbits});
  out.h = nb == 1 ? last : Expr<F, Bit>(before.concat(last));
  return out;
}

// compress's predicates over its families C.
template <class F>
void constraints(const Domain<F> &H, const std::string &name, const Variant &v,
                 const Expr<F, Bit> &m, const Expr<F, Bit> &K,
                 const Start<F> &start, const Families<F> &C) {
  using lib::arith::assert_sum;
  const size_t nb = m.dims().at(0), w = v.word, R = v.rounds();
  const Rotations &r = v.rotations();
  // The start, [8, 1, w] (every block's, or block 0's) or [8, nb, w].
  Expr<F, Bit> s0;
  if (!start.value) {
    s0 = constant_words(H, v.initial(), w).reshape({8, 1, w});
  } else if (start.value->size() == 8 * w) {
    s0 = start.value->reshape({8, 1, w});
  } else if (!start.chained && start.value->size() == 8 * w * nb) {
    s0 = by_word(*start.value, nb, w);
  } else {
    fail(std::string(v.name) + " '" + name +
         "': a start of [8, w] or, independent, [nb, 8, w] bits");
  }
  // The outputs by word, [8, nb, w] (a view of h).
  const Expr<F, Bit> hw = by_word(C.h, nb, w);
  Expr<F, Bit> hin = s0;
  if (nb > 1 && s0.dims()[1] == 1) {
    if (start.chained) {
      hin = s0.concat(hw.slice(0, nb - 1, 1), 1);
    } else {
      hin = expr_internal::along_axes(
          s0, {{8, w, {}}, {nb, 0, {}}, {w, 1, {}}});
    }
  }
  std::vector<Expr<F, Bit>> W;
  for (size_t t = 0; t < 16; ++t) W.push_back(m.at(1, t));
  for (size_t t = 16; t < R; ++t) {
    W.push_back(C[Family::kW][t - 16]);
    assert_sum(W[t],
               {small_sigma1(H, r, W[t - 2]), W[t - 7],
                small_sigma0(H, r, W[t - 15]), W[t - 16]},
               C[Family::kWp][t - 16], Name(name + ".w" + std::to_string(t)));
  }
  State<F> s{hin[0], hin[1], hin[2], hin[3], hin[4], hin[5], hin[6], hin[7]};
  for (size_t t = 0; t < R; ++t) {
    const std::string rn = name + ".r" + std::to_string(t);
    const Expr<F, Bit> ch = C[Family::kCh][t];
    const Expr<F, Bit> maj = C[Family::kMaj][t];
    const Expr<F, Bit> t1 = C[Family::kT1][t];
    const Expr<F, Bit> t2 = C[Family::kT2][t];
    const Expr<F, Bit> a = C[Family::kA][t];
    const Expr<F, Bit> e = C[Family::kE][t];
    assert_equal(ch, (s.e & (s.f ^ s.g)) ^ s.g, Name(rn + ".ch"));
    assert_equal(maj, ((s.a ^ s.c) & (s.b ^ s.c)) ^ s.c, Name(rn + ".maj"));
    assert_sum(t1, {s.h, big_sigma1(r, s.e), ch, W[t], every_block(K[t], nb)},
               C[Family::kT1p][t], Name(rn + ".t1"));
    assert_sum(t2, {big_sigma0(r, s.a), maj}, Name(rn + ".t2"));
    assert_sum(a, {t1, t2}, Name(rn + ".a"));
    assert_sum(e, {s.d, t1}, Name(rn + ".e"));
    s = State<F>{a, s.a, s.b, s.c, e, s.e, s.f, s.g};
  }
  assert_sum(hw, {hin, stack<F>({s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h})},
             Name(name + ".h"));
}

}  // namespace sha2_internal

// The compression of every block of call NAME in H under V: the message
// words M ([nb, 16, w]), the round constants K ([R, w]), from START. Its
// families and its predicates, named NAME.*, each over every block (a
// working variable is a word [nb, w]); block j's input chaining value
// Hin_j is START's (the IV when it has none) or, chained, block j - 1's
// output for j > 0. Returns the families; the outputs are their h ([nb, 8,
// w]).
template <class F>
Families<F> compress(Domain<F> &H, const std::string &name, const Variant &v,
                     const Expr<F, Bit> &m, const Expr<F, Bit> &K,
                     const Start<F> &start = {}) {
  static_assert(F::kCharacteristicTwo, "sha2: a binary field");
  const size_t nb = m.dims().at(0), w = v.word;
  if (m.dims() != std::vector<size_t>{nb, 16, w})
    fail(std::string(v.name) + " '" + name + "': message words [nb, 16, " +
         std::to_string(w) + "]");
  const Families<F> C =
      w == 32 ? sha2_internal::families<F, uint32_t>(H, v, name, m, start)
              : sha2_internal::families<F, uint64_t>(H, v, name, m, start);
  internal::assertion(
      H, [](const auto &...in) { sha2_internal::constraints(in...); }, H, name,
      v, m, K, start, C);
  return C;
}

// The chained blocks of call NAME in H on message bits BITS, padded by
// PAD, from START. Returns the families, the outputs their h ([nb, 8, w]).
template <class F>
Families<F> chain(Domain<F> &H, const std::string &name, const Variant &v,
                  const Expr<F, Bit> &bits, const std::vector<PaddedByte> &pad,
                  const Start<F> &start = {}) {
  if (!start.chained) fail("SHA-2: a message's blocks are chained");
  const Expr<F, Bit> K = constant_words(H, v.round_constants(), v.word);
  return compress(H, name, v, padded_words(H, v, bits, pad), K, start);
}

// Block J's output among the outputs of blocks ([nb, 8, w] flat) in
// digest byte order, truncated to V's digest: digest bit 8 m + i is bit 8
// (w / 8 - 1 - m mod (w / 8)) + i of word m / (w / 8).
inline std::vector<size_t> digest_order(const Variant &v, size_t j) {
  const size_t w = v.word, wb = v.word_bytes();
  std::vector<size_t> order;
  for (size_t m = 0; m < v.digest_bytes; ++m)
    for (size_t i = 0; i < 8; ++i)
      order.push_back(w * (8 * j + m / wb) + 8 * (wb - 1 - m % wb) + i);
  return order;
}

// The digest under V of message bits BITS in H (call NAME), from START: the
// IV, or a chaining value ([8, w]) that absorbed PRIOR bytes (whole
// blocks), which the length field counts. Returns the digest, Bit [8 d]:
// bit 8 m + i is bit i of digest byte m.
template <class F>
Ref<F, Bit, Committed> digest(Domain<F> &H, const std::string &name,
                              const Variant &v, const Expr<F, Bit> &bits,
                              const Start<F> &start = {}, size_t prior = 0) {
  if (bits.size() % 8 != 0) fail(std::string(v.name) + ": message bits");
  if (prior != 0 && !start.value)
    fail(std::string(v.name) + ": prior bytes need a chaining value");
  const auto C =
      chain(H, name, v, bits, padding(v, bits.size() / 8, prior), start);
  return C.last.reindex(digest_order(v, 0)).named(name + ".out");
}

// One block per lane under V in H (call NAME): BLOCKS ([lanes, 16 w] bits,
// each block's bytes in order, bit 8 m + i bit i of byte m), each lane from
// STATE ([8, w], shared, or [lanes, 8, w]). Returns the outputs [lanes, 8,
// w]; digest_order(v, j) reads lane j's digest.
template <class F>
Expr<F, Bit> lanes(Domain<F> &H, const std::string &name, const Variant &v,
                   const Expr<F, Bit> &blocks, const Expr<F, Bit> &state) {
  const size_t B = v.block_bytes();
  if (blocks.size() % (8 * B) != 0)
    fail(std::string(v.name) + " '" + name + "': whole blocks per lane");
  const Expr<F, Bit> K = constant_words(H, v.round_constants(), v.word);
  const Expr<F, Bit> m =
      padded_words(H, v, blocks.flat(), unpadded(v, blocks.size() / 8));
  return compress(H, name, v, m, K, independent(state)).h;
}

}  // namespace proofs::gordiehowe::lib::sha2

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_SHA2_H_
