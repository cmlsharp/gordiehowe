// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: SHA-256 (FIPS 180-4) as a library function over the core. A
// target that uses it links flatsha (lib/circuits/sha), the host witness of the
// GKR mode.
//
//   sha256(s, H, name, msg[, mode])         -> the digest, Bit [256]
//   sha256_batch(s[H], name[, mode])        -> a scope for calls;
//                                              sha256(batch, name, msg)
//                                              adds a call to it
//   sha256_varlen(batch, name, buf, in_message[, min_blocks])
//                                           -> the digest of a message of
//                                              private length in BUF
//
// The message is a SpongeInput, as shake256 takes (keccak.h): Bit values of
// H (committed, statement values or public computations) and constant
// bytes, in order; message bit 8 m + i is bit i of byte m. The gadget pads
// the message and runs as many blocks as its length needs (public). The
// digest's bit 8 m + i is bit i of digest byte m.
//
// Two modes (Sha256Mode):
//   kBatched (the default)  every 32-bit sum, Ch and Maj of every block
//                           committed, and the step relations as
//                           assert_zero predicates of degree 2, which
//                           placement merges, with every other call's in
//                           the domain, into one batch;
//   kGkr                    Longfellow's FlatSHA256Circuit checks as
//                           predicates in GKR, over Bit advice of its
//                           block witnesses (FlatSHA256Witness): 184 words
//                           of 32 bits per block, the rounds recomputed in
//                           GKR, the additions checked by arith.h's
//                           assert_sum_mod (BitAdder's characteristic-2
//                           form) with ch, maj and xor3.
//
// The batched mode is the SHA-2 family's compression (sha2.h) at
// sha2::kSha256: every block of a call at once, its working variables,
// schedule words, partial sums and chaining values committed as named
// families, every predicate of degree 2 in Keccak's chi shape, so
// placement merges them, with every other call's and Keccak's in the
// domain, into one batch. Per block: 48 x 3 schedule words, 64 x 9 round
// words (ch, maj, three partial sums and t1, t2, a, e) and H', 728 words of
// 32 bits. The digest is the last block's H' in digest order.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_SHA256_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_SHA256_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <iterator>
#include <map>
#include <memory>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "circuits/sha/flatsha256_witness.h"
#include "gordiehowe/ct.h"
#include "gordiehowe/domain.h"
#include "gordiehowe/lib/arith.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/sha2.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::lib::sha256 {

// How sha256 proves a call: one batched relation over every call of the
// batch, or Longfellow's flat SHA-256 checks as predicates in GKR.
enum class Sha256Mode : uint8_t { kBatched = 0, kGkr = 1 };

namespace sha256_internal {

// SHA-256 as the family's instance (sha2.h): its padding, words, bit
// functions, host trace and batched compression.
using sha2::Blocks;
using sha2::Families;
using sha2::Family;
using sha2::FamilyInfo;
using sha2::kNumTraceFamilies;
using sha2::message_bytes;
using sha2::PaddedByte;
using HostTrace = sha2::HostTrace<uint32_t>;
// The committed families of a block (sha2::family_infos), 64 rounds.
inline const std::array<FamilyInfo, 11> kFamilies = sha2::family_infos(64);

inline size_t blocks_of(size_t msg_bytes) {
  return sha2::blocks_of(sha2::kSha256, msg_bytes);
}
inline std::vector<PaddedByte> padding(size_t msg_bytes) {
  return sha2::padding(sha2::kSha256, msg_bytes);
}
inline std::vector<PaddedByte> unpadded(size_t msg_bytes) {
  return sha2::unpadded(sha2::kSha256, msg_bytes);
}
template <class F>
Expr<F, Bit> padded_words(const Domain<F> &H, const Expr<F, Bit> &bits,
                          const std::vector<PaddedByte> &pad) {
  return sha2::padded_words(H, sha2::kSha256, bits, pad);
}
template <class F>
Expr<F, Bit> big_sigma0(const Expr<F, Bit> &x) {
  return sha2::big_sigma0(sha2::Words<uint32_t>::kRot, x);
}
template <class F>
Expr<F, Bit> big_sigma1(const Expr<F, Bit> &x) {
  return sha2::big_sigma1(sha2::Words<uint32_t>::kRot, x);
}
template <class F>
Expr<F, Bit> small_sigma0(const Domain<F> &H, const Expr<F, Bit> &x) {
  return sha2::small_sigma0(H, sha2::Words<uint32_t>::kRot, x);
}
template <class F>
Expr<F, Bit> small_sigma1(const Domain<F> &H, const Expr<F, Bit> &x) {
  return sha2::small_sigma1(H, sha2::Words<uint32_t>::kRot, x);
}
// Constant words W ([m]) as Bit words [m, 32].
template <class F>
Expr<F, Bit> constant_words(const Domain<F> &H,
                            const std::vector<uint64_t> &w) {
  return sha2::constant_words(H, w, 32);
}
// Every block of the padded message PADDED, from the IV.
inline HostTrace host_trace(const std::vector<uint8_t> &padded,
                            size_t restart_every = 0) {
  uint32_t iv[8];
  for (size_t k = 0; k < 8; ++k) iv[k] = uint32_t(sha2::kSha256.iv[k]);
  return sha2::host_trace<uint32_t>(padded.data(), padded.size() / 64, iv,
                                    true, true, restart_every);
}
// A batched call NAME in domain H on message bits BITS, padded by PAD:
// every block's compression from the IV. Returns the families, the
// chaining values after the blocks their h ([nb, 8, 32]).
template <class F>
Families<F> chain(Domain<F> &H, const std::string &name,
                  const Expr<F, Bit> &bits,
                  const std::vector<PaddedByte> &pad) {
  return sha2::chain(H, name, sha2::kSha256, bits, pad);
}
// The digest order of block J's chaining value among the blocks'.
inline std::vector<size_t> digest_order(size_t j) {
  return sha2::digest_order(sha2::kSha256, j);
}
// A batched call NAME in domain H on message bits BITS: the digest, the
// last chaining value in digest order.
template <class F>
Ref<F, Bit, Committed> batched_call(Domain<F> &H, const std::string &name,
                                    const Expr<F, Bit> &bits) {
  return sha2::digest(H, name, sha2::kSha256, bits);
}

// One fixed-length message per row. Share one compression table across all
// messages, restarting from the IV at the first padded block of each row.
template <class F>
Expr<F, Bit> independent_calls(Domain<F> &H, const std::string &name,
                               const Expr<F, Bit> &messages) {
  const auto dims = messages.dims();
  check(dims.size() == 2 && dims[0] && dims[1] && dims[1] % 8 == 0,
        "SHA-256: independent byte strings");
  const size_t count = dims[0], bytes = dims[1] / 8;
  const auto pad = padding(bytes);
  const size_t period = pad.size() / 64;
  std::vector<uint64_t> tail;
  for (size_t i = bytes; i < pad.size(); ++i)
    for (size_t bit = 0; bit < 8; ++bit)
      tail.push_back((pad[i].constant >> bit) & 1);
  const auto ends = H.constant(Bit{}, tail, Shape{1, tail.size()})
                        .reindex(std::vector<size_t>(count, 0), 0);
  const auto padded = messages.concat(ends, 1).flat();
  const auto C = sha2::chain(H, name, sha2::kSha256, padded,
                             unpadded(count * pad.size()), sha2::from_iv<F>(period));
  std::vector<size_t> output;
  for (size_t i = 1; i <= count; ++i) {
    const auto group = digest_order(i * period - 1);
    output.insert(output.end(), group.begin(), group.end());
  }
  return C.h.reindex(output).reshape({count, 256});
}

}  // namespace sha256_internal


// A batch of SHA-256 calls in domain H: a scope for their names, and their
// mode. In the batched mode placement merges the calls' step predicates
// (of one shape, and Keccak's) into one batch; in the GKR mode each call
// has its own circuit predicates.
template <class F>
class Sha256Batch {
 public:
  Sha256Batch(Domain<F> &d, std::string name, Sha256Mode mode,
              std::function<std::string(const std::string &)> scoped)
      : d_(&d), name_(std::move(name)), mode_(mode),
        scoped_(std::move(scoped)) {
    static_assert(F::kCharacteristicTwo && F::kSubFieldBits == 16,
                  "sha256: a binary field with its GF(2^16) subfield");
  }
  Domain<F> &domain() const { return *d_; }
  const std::string &name() const { return name_; }
  Sha256Mode mode() const { return mode_; }
  // A call's name in the batch's scope.
  std::string scoped(const std::string &nm) const { return scoped_(nm); }

 private:
  Domain<F> *d_;
  std::string name_;
  Sha256Mode mode_;
  std::function<std::string(const std::string &)> scoped_;
};

// A SHA-256 batch in H named NAME, in MODE.
template <class F>
Sha256Batch<F> sha256_batch(Domain<F> &H, const std::string &name,
                            Sha256Mode mode = Sha256Mode::kBatched) {
  return Sha256Batch<F>(H, name, mode,
                        [](const std::string &nm) { return nm; });
}
// The same through a scope: the batch's and its calls' names carry its
// prefix.
template <class F>
Sha256Batch<F> sha256_batch(const ScopedDomain<F> &H, const std::string &name,
                            Sha256Mode mode = Sha256Mode::kBatched) {
  return Sha256Batch<F>(H.domain(), H.scoped(name), mode,
                        [H](const std::string &nm) { return H.scoped(nm); });
}

namespace sha256_internal {

// Words of 32 bits in FlatSHA256Circuit's block witness (outw, oute, outa,
// h1), the GKR mode's advice.
constexpr size_t kWitnessWords = 48 + 64 + 64 + 8;


// A GKR call NAME on message bits BITS: Bit advice of FlatSHA256Witness's
// block witnesses (per block outw, oute, outa, h1, each word's bits low
// first) and, per block, FlatSHA256Circuit::assert_transform_block's checks
// as predicates over the words, every round at once:
//   schedule  W_t = sigma1(W_{t-2}) + W_{t-7} + sigma0(W_{t-15}) +
//             W_{t-16} mod 2^32 (t >= 16; four words);
//   E         E_t = d + T1 (six words), T1 = h + Sigma1(e) + Ch(e, f, g) +
//             K_t + W_t;
//   A         A_t = T1 + Sigma0(a) + Maj(a, b, c) (seven words);
//   chain     H1_k = H0_k + X_k (two words),
// each by arith.h's assert_sum_mod (BitAdder's characteristic-2 form), the
// state words read from the committed A and E words (a = A_{t-1}, b =
// A_{t-2}, ..., the chaining value before round 4) and T1's encoded sum
// shared by E and A. The padded message's constant bits are constants. The
// digest is the last block's h1 words in digest order.
template <class F>
Ref<F, Bit, Committed> gkr_call(Domain<F> &H, const std::string &name,
                                const Expr<F, Bit> &message) {
  using Elt = typename F::Elt;
  namespace ar = lib::arith;
  const size_t msg_bytes = message.size() / 8, nb = blocks_of(msg_bytes);
  const F *pf = &H.field();
  const auto wit = H.priv(
      Bit{}, name + ".witness", Shape(nb * kWitnessWords * 32),
      depends_on(message), [pf, nb](const std::vector<Elt> &bits) {
        const auto m = message_bytes(*pf, bits);
        uint8_t numb = 0;
        std::vector<uint8_t> padded(64 * nb);
        std::vector<FlatSHA256Witness::BlockWitness> bw(nb);
        FlatSHA256Witness::transform_and_witness_message(
            m.size(), m.data(), nb, numb, padded.data(), bw.data());
        std::vector<Elt> out;
        out.reserve(nb * kWitnessWords * 32);
        auto push = [&](const uint32_t *w, size_t count) {
          for (size_t i = 0; i < count; ++i)
            for (size_t p = 0; p < 32; ++p)
              out.push_back(ct::bit_elt(*pf, w[i] >> p));
        };
        for (const auto &x : bw) {
          push(x.outw, 48);
          push(x.oute, 64);
          push(x.outa, 64);
          push(x.h1, 8);
        }
        return out;
      });
  const Expr<F, Bit> in = padded_words(H, message, padding(msg_bytes));
  const Expr<F, Bit> w = Expr<F, Bit>(wit).reshape({nb, kWitnessWords, 32});
  const Expr<F, Bit> K = constant_words(H, sha2::kSha256.round_constants());
  Expr<F, Bit> h0 = constant_words(H, sha2::kSha256.initial());
  auto value = [&H](const Expr<F, Bit> &x) {
    return ar::word_value(H, x, 7);
  };
  for (size_t j = 0; j < nb; ++j) {
    const std::string bn = name + ".block" + std::to_string(j);
    const Expr<F, Bit> wj = w.at(j);
    const Expr<F, Bit> outw = wj.slice(0, 48);
    const Expr<F, Bit> oute = wj.slice(48, 112);
    const Expr<F, Bit> outa = wj.slice(112, 176);
    const Expr<F, Bit> h1 = wj.slice(176, 184);
    // The schedule W_0..W_63.
    const Expr<F, Bit> W = in.at(j).concat(outw);
    ar::assert_sum_mod(H, outw,
                       {small_sigma1(H, W.slice(14, 62)), W.slice(9, 57),
                        small_sigma0(H, W.slice(1, 49)), W.slice(0, 48)},
                       Name(bn + ".schedule"))
        .pin(Placement::kCircuit);
    // The state before round t: a = A[t + 3], b = A[t + 2], c = A[t + 1],
    // d = A[t]; e = E[t + 3], f = E[t + 2], g = E[t + 1], h = E[t].
    std::vector<size_t> ra = {3, 2, 1, 0}, re = {7, 6, 5, 4};
    const Expr<F, Bit> A = h0.reindex(ra, 0).concat(outa);
    const Expr<F, Bit> E = h0.reindex(re, 0).concat(oute);
    const Expr<F, Bit> a = A.slice(3, 67), bb = A.slice(2, 66),
                       c = A.slice(1, 65);
    const Expr<F, Bit> e = E.slice(3, 67), f = E.slice(2, 66),
                       g = E.slice(1, 65);
    const Expr<F> vE = value(E), vA = value(A);
    const Expr<F> t1 = ar::add_values(
        ar::add_values(ar::add_values(vE.slice(0, 64),
                                      value(big_sigma1(e))),
                       ar::add_values(value(ar::ch(e, f, g)), value(K))),
        value(W));
    ar::assert_sum_mod(H, oute, ar::add_values(t1, vA.slice(0, 64)), 6,
                       Name(bn + ".e"))
        .pin(Placement::kCircuit);
    ar::assert_sum_mod(
        H, outa,
        ar::add_values(t1, ar::add_values(value(big_sigma0(a)),
                                          value(ar::maj(a, bb, c)))),
        7, Name(bn + ".a"))
        .pin(Placement::kCircuit);
    // H1_k = H0_k + X_k, X = (a, b, c, d, e, f, g, h) after round 63.
    std::vector<size_t> rx = {67, 66, 65, 64};
    const Expr<F, Bit> X = A.reindex(rx, 0).concat(E.reindex(rx, 0));
    ar::assert_sum_mod(H, h1, {h0, X}, Name(bn + ".chain"))
        .pin(Placement::kCircuit);
    h0 = h1;
  }
  // The digest: bit 8 m + i is bit 8 (3 - m mod 4) + i of the last block's
  // h1 word m / 4.
  std::vector<size_t> order;
  for (size_t m = 0; m < 32; ++m)
    for (size_t i = 0; i < 8; ++i)
      order.push_back(((nb - 1) * kWitnessWords + 176 + m / 4) * 32 +
                      8 * (3 - m % 4) + i);
  return wit.reindex(order).named(name + ".out");
}

}  // namespace sha256_internal

// Adds SHA-256(MSG) to batch B as the call NM. Returns the digest, Bit
// [256]: bit 8 m + i is bit i of digest byte m.
template <class F>
Ref<F, Bit, Committed> sha256(const Sha256Batch<F> &b, const std::string &nm,
                              const lib::keccak::SpongeInput<F> &msg) {
  const std::string name = b.scoped(nm);
  const Expr<F, Bit> bits = lib::keccak::message_bits(b.domain(), msg);
  check(bits.size() % 8 == 0, "SHA-256 message bits");
  return b.mode() == Sha256Mode::kBatched
             ? sha256_internal::batched_call(b.domain(), name, bits)
             : sha256_internal::gkr_call(b.domain(), name, bits);
}
// A message of one Bit value.
template <class F, class T, class P>
Ref<F, Bit, Committed> sha256(const Sha256Batch<F> &b, const std::string &nm,
                              Ref<F, T, P> msg) {
  return sha256(b, nm, lib::keccak::sponge_input(msg));
}

// SHA-256(MSG) in scope S of domain H (its names under NAME.chi in the
// batched mode), in MODE. Returns the digest, Bit [256].
template <class F, class M>
Ref<F, Bit, Committed> sha256(const Scope &s, Domain<F> &H,
                              const std::string &name, const M &msg,
                              Sha256Mode mode = Sha256Mode::kBatched) {
  return sha256(sha256_batch(s[H], name + ".chi", mode), name, msg);
}

// ------------------------------------------------------ private length --

namespace sha256_internal {

// Byte O (0..7) of the length field of a J-byte message: byte O of the
// 64-bit big-endian bit length 8 J.
inline uint8_t length_byte(size_t j, size_t o) {
  return uint8_t((uint64_t(j) * 8) >> (8 * (7 - o)));
}

}  // namespace sha256_internal

// SHA-256 of a message of private length L in a buffer of N blocks. BUF holds
// 64 N bytes: the message, its padding, and zeros after them. IN_MESSAGE is a
// Bit per buffer byte, f_i = [i < L]. Every block's compression is stated as in
// sha256 (the caller's padding, sha256_internal::chain), and predicates
// NAME.padding.* in GKR check, with f_{-1} = 1 and B_i the GF(2^16) value of
// buffer byte i:
//   monotone   f_i (1 + f_{i-1}) = 0 for i >= 1, and f_{64 N - 9} = 0; so
//              f_i = [i < L] for one L <= 64 N - 9, and g_i = f_{i-1} + f_i
//              = [i = L] is one-hot;
//   blocks     G_0 = 1, G_b = f_{64 b - 9} = [L + 9 > 64 b] (0 < b < N),
//              G_N = 0, and sigma_b = G_b + G_{b+1} = [b = nb - 1] for
//              nb = ceil((L + 9) / 64), one-hot over b < N;
//   0x80       g_i (B_i + 0x80) = 0;
//   zeros      (1 + f_{i-1}) B_i = 0 at offsets 0..55 of every block: each
//              byte past the 0x80 byte is zero there;
//   length     (1 + f_{i-1}) (B_i + sigma_b LB_o) = 0 at offset 56 + o of
//              block b, with LB_o = sum_j g_j byte_o(8 j) the length
//              field's byte o, linear in f: block nb - 1 ends with 8 L
//              (big-endian), and the other bytes past the message are zero;
//   digest     sigma_b (digest + H'_b) = 0 for every block b, H'_b the
//              chaining value after block b in digest order: the digest
//              is H'_(nb - 1), as Longfellow's selection
//              (FlatSHA256Circuit::assert_hash) states it; these are
//              degree-2 predicates on committed bits, placed by cost (the
//              others in GKR).
// Soundness: the constraints hold exactly when bytes 0..64 nb - 1 of BUF
// are the FIPS 180-4 padding of M = B_0..B_{L-1}, every later byte is zero,
// and the digest is the chaining value after block nb - 1, which the
// batched relation makes SHA-256(M). Characteristic 2 has no integer sums,
// so the length is a one-hot selection of public constants (LB_o) and the
// block count a difference of monotone flags. MIN_BLOCKS adds
// G_{MIN_BLOCKS - 1} = 1, nb >= MIN_BLOCKS (Longfellow's attribute items
// fix nb = 2). The digest is advice: the committed chaining value at block
// nb - 1, read by a masked scan over the blocks. Returns the digest, Bit
// [256], bit 8 m + i of byte m as sha256 returns it.
template <class F, class PF>
Ref<F, Bit, Committed> sha256_varlen(const Sha256Batch<F> &b,
                                     const std::string &nm,
                                     const lib::keccak::SpongeInput<F> &buf,
                                     Ref<F, Bit, PF> in_message,
                                     size_t min_blocks = 1) {
  namespace si = sha256_internal;
  using Elt = typename F::Elt;
  const std::string name = b.scoped(nm);
  const std::string what = "sha256_varlen '" + name + "'";
  Domain<F> &H = b.domain();
  if (b.mode() != Sha256Mode::kBatched) fail(what + ": batched mode only");
  const Expr<F, Bit> bits = lib::keccak::message_bits(H, buf);
  if (bits.size() == 0 || bits.size() % 512 != 0)
    fail(what + ": the buffer is not a whole number of blocks");
  const size_t n = bits.size() / 8, N = n / 64;
  if (in_message.n != n)
    fail(what + ": " + std::to_string(in_message.n) + " flags for " +
         std::to_string(n) + " bytes");
  if (min_blocks < 1 || min_blocks > N)
    fail(what + ": min_blocks outside 1.." + std::to_string(N));
  // The chaining values after every block, [N, 8, 32].
  const Expr<F, Bit> h = si::chain(H, name, bits, si::unpadded(n)).h;
  const F *pf = &H.field();

  const auto digest = H.priv(
      Bit{}, name + ".out", Shape(256), depends_on(h, in_message),
      [pf, n, N](const std::vector<Elt> &hv, const std::vector<Elt> &flags) {
        const F &f = *pf;
        // No branch on the chaining values or the flags: a count, then a
        // masked scan over the blocks.
        uint64_t len = 0;
        for (size_t i = 0; i < n; ++i) len += ct::bit_of(f, flags[i]);
        const uint64_t last = (len + 9 + 63) / 64 - 1;
        std::vector<Elt> out(256, f.zero());
        for (size_t j = 0; j < N; ++j) {
          const uint64_t mk = ct::mask(ct::eq(j, last));
          const auto order = si::digest_order(j);
          for (size_t q = 0; q < 256; ++q)
            out[q] = ct::select(mk, hv[order[q]], out[q]);
        }
        return out;
      });

  // The padding's predicates (above), over the buffer's byte values and the
  // flags, each pinned to the GKR circuit but the digest's.
  const Expr<F, Bit> fw = in_message;
  const auto one = H.constant(Bit{}, std::vector<uint64_t>{1});
  const auto zero = H.constant(Bit{}, std::vector<uint64_t>{0});
  std::vector<Elt> beta8(8);
  for (size_t c = 0; c < 8; ++c) beta8[c] = pf->beta(c);
  // Byte values: sum_t beta_t bit_t.
  const Expr<F> B =
      (Expr<F>(bits.reshape({n, 8})) *
       H.constant(beta8))
          .sum(1);
  const Expr<F, Bit> fprev = one.concat(fw.slice(0, n - 1));
  // Monotone, and room for the 0x80 byte and the length.
  assert_zero(fw.slice(1, n) & (fw.slice(0, n - 1) ^ 1),
              Name(name + ".padding.monotone"))
      .pin(Placement::kCircuit);
  assert_zero(fw.slice(n - 9, n - 8), Name(name + ".padding.room"))
      .pin(Placement::kCircuit);
  const Expr<F, Bit> g = fprev ^ fw;
  // The 0x80 byte at L.
  assert_zero(g * (B + pf->of_scalar(0x80)), Name(name + ".padding.end"))
      .pin(Placement::kCircuit);
  // The block flags and the selector.
  std::vector<size_t> gi;
  for (size_t bk = 1; bk < N; ++bk) gi.push_back(64 * bk - 9);
  const Expr<F, Bit> G =
      N > 1 ? Expr<F, Bit>(one.concat(fw.reindex(gi)).concat(zero))
            : Expr<F, Bit>(one.concat(zero));
  if (min_blocks >= 2)
    assert_zero(G.slice(min_blocks - 1, min_blocks) ^ 1,
                Name(name + ".padding.min_blocks"))
        .pin(Placement::kCircuit);
  const Expr<F, Bit> sigma = G.slice(0, N) ^ G.slice(1, N + 1);
  // The length field's bytes, linear in g: LB_o = sum_j byte_o(8 j) g_j.
  std::vector<Elt> lc(8 * (n - 8));
  for (size_t o = 0; o < 8; ++o)
    for (size_t j = 0; j + 9 <= n; ++j)
      lc[o * (n - 8) + j] = pf->of_scalar(si::length_byte(j, o));
  const Expr<F> LB = (Expr<F>(g.slice(0, n - 8).reshape({1, n - 8})) *
                      H.constant(lc, Shape{8, n - 8}))
                         .sum(1);
  // Zeros past the 0x80 byte; the length in block nb - 1: byte i of block
  // bk at offset o >= 56 is sigma_bk LB_(o - 56).
  const Expr<F> P =
      (Expr<F>(sigma.reshape({N, 1})) * LB.reshape({1, 8})).flat();
  std::vector<size_t> ti(n);
  for (size_t i = 0; i < n; ++i)
    ti[i] = i % 64 < 56 ? 8 * N : 8 * (i / 64) + (i % 64 - 56);
  const Expr<F> T = P.concat(H.constant(std::vector<Elt>{pf->zero()})).reindex(ti);
  assert_zero((fprev ^ 1) * (B + T), Name(name + ".padding.zeros"))
      .pin(Placement::kCircuit);
  // The digest is the chaining value after block nb - 1: for every block b,
  // sigma_b (digest + H'_b) = 0 bit by bit, H'_b in digest order (sigma is
  // one-hot), one degree-2 predicate over the committed bits of every
  // block, [N, 256], which placement batches with the blocks' relations.
  std::vector<size_t> at, row, bit;
  for (size_t bk = 0; bk < N; ++bk) {
    const auto order = si::digest_order(bk);
    for (size_t q = 0; q < 256; ++q) {
      at.push_back(order[q]);
      row.push_back(bk);
      bit.push_back(q);
    }
  }
  assert_zero(sigma.reindex(row) &
                  (Expr<F, Bit>(digest).reindex(bit) ^ h.reindex(at)),
              Name(name + ".padding.digest"));
  // The plan export: the buffer's blocks and bytes, the least block count
  // and the length field's bits (FIPS 180-4's 64-bit big-endian 8 L).
  internal::predicate_scope(internal::operand_graph(digest), Name(),
                            "sha256_varlen")
      .note("sha256-varlen", name,
            NoteValues{{"maxBlocks", __int128(N)},
                       {"minBlocks", __int128(min_blocks)},
                       {"bufferBytes", __int128(n)},
                       {"lengthBits", 64}},
            H);
  return digest;
}

}  // namespace proofs::gordiehowe::lib::sha256

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_SHA256_H_
