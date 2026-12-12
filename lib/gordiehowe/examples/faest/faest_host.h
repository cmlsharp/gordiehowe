// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the host side of the proof of possession of a FAEST v3
// signature (faest.h): the parameter sets with lambda = 128 and a
// re-implementation of the reference verifier (the round-3 package's
// faest_verify, specification Figure 8.3) that keeps every intermediate
// value, free of the proof system's headers.
//
// The verifier, for a public key pk = (x, y), a message and a signature
//   sigma = (c_1..c_{tau-1}, c_mult, u~, d, a~_1..a~_6, decom_I, chall_3,
//            iv_pre, ctr):
//   1. chall_3's top w_grind bits are zero, and its other bits split into
//      the hidden indices Delta_0..Delta_{tau-1};
//   2. mu = H2_0(pk || msg), iv = H4(iv_pre || mu);
//   3. BAVC.Reconstruct: the GGM tree's nodes outside the hidden paths
//      from the at most T_open opened nodes of decom_I (unused node slots
//      zero), every leaf commitment but the hidden ones, and h_com;
//   4. ConvertToVOLE on every vector's opened seeds, the corrections c_i,
//      and the CRT masks' shares q-bar_0..9 (the residues from the mask
//      rows, the AND gates' shares from H5 of the gates' labels and
//      c_mult); the rows lifted to GF(2^128) by W_crt, as is Delta;
//   5. chall_1 = H2_1(mu || h_com || c || c_mult || iv_pre), Q~ =
//      VOLEHash(chall_1, Q || q-bar), D = Q~ + u~ Delta, chall_2 =
//      H2_2(chall_1 || u~ || D || d);
//   6. a~_0 from the QuickSilver check of the one-way function at degree 7;
//   7. accept when H2_3(chall_2 || a~_0 || a~_1..6 || ctr) = chall_3.
// GF(2^128) is GF(2)[X] / (X^128 + X^7 + X^2 + X + 1), an element's bytes
// little-endian. Every hash is SHAKE128 with a trailing domain byte.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_FAEST_HOST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_FAEST_HOST_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>

#include "gordiehowe/examples/faest/faest_tables.h"
#include "gordiehowe/examples/sigpop/host.h"

namespace proofs::gordiehowe::examples::faest {

using sigpop::ByteVec;
using Block = sigpop::aes::Block;

inline constexpr unsigned kLambda = 128;
inline constexpr unsigned kMasks = 10;   // n_mask = d_zk + 3
inline constexpr unsigned kDzk = 7;
inline constexpr unsigned kGates = 312;  // n_mult
inline constexpr unsigned kRounds = 10;  // R

// A FAEST or FAEST-EM parameter set with lambda = 128 (Tables 3.1-3.3 and
// 5.1) and its CRT tables.
struct Params {
  const char *name;
  bool em;
  unsigned tau, w_grind, t_open;
  const uint64_t *g, *w_tree, *w_gate, *w_crt, *moduli;

  constexpr unsigned n_delta() const { return kLambda - w_grind; }
  constexpr unsigned k() const { return n_delta() / tau + 1; }
  constexpr unsigned tau1() const { return n_delta() % tau; }
  // Vector i's hidden-index bits d_i and leaves N_i.
  constexpr unsigned depth(unsigned i) const {
    return i < tau1() ? k() : k() - 1;
  }
  constexpr unsigned leaves(unsigned i) const { return 1u << depth(i); }
  constexpr unsigned d0() const { return depth(0); }
  // The first challenge bit (and column) of vector i.
  constexpr unsigned start(unsigned i) const {
    return i < tau1() ? i * k() : tau1() * k() + (i - tau1()) * (k() - 1);
  }
  // The GGM tree's leaves; its nodes are 0 .. 2 L - 2, the leaves last.
  constexpr unsigned L() const {
    return tau1() * (1u << k()) + (tau - tau1()) * (1u << (k() - 1));
  }
  // BAVC.PosInTree.
  constexpr unsigned pos_in_tree(unsigned i, unsigned j) const {
    const unsigned half = 1u << (k() - 1);
    if (j < half) return L() - 1 + tau * j + i;
    return L() - 1 + tau * half + tau1() * (j & (half - 1)) + i;
  }
  // The one-way function: the witness bits of the key schedule and of the
  // encryption, and the witness's length.
  constexpr unsigned l_ke() const { return em ? 128 : 448; }
  constexpr unsigned l_enc() const { return 512; }
  constexpr unsigned ell() const { return l_ke() + l_enc(); }
  constexpr unsigned s_ke() const { return em ? 0 : 40; }
  constexpr unsigned constraints() const { return ell() + 2 * s_ke() + 80 + 1; }
  constexpr unsigned ell_hat() const { return ell() + kMasks * d0(); }
  constexpr unsigned ell_hat_bytes() const { return (ell_hat() + 7) / 8; }
  // The lambda-bit blocks of a leaf commitment.
  constexpr unsigned com_blocks() const { return em ? 2 : 3; }
  constexpr unsigned com_bytes() const { return 16 * com_blocks(); }
  constexpr size_t pk_bytes() const { return 32; }
  // The signature's parts, in order.
  constexpr size_t c_bytes() const { return size_t(tau - 1) * ell() / 8; }
  constexpr size_t cmult_bytes() const { return kMasks * ((kGates + 7) / 8); }
  constexpr size_t off_cmult() const { return c_bytes(); }
  constexpr size_t off_utilde() const { return off_cmult() + cmult_bytes(); }
  constexpr size_t off_d() const { return off_utilde() + 64; }
  constexpr size_t off_a() const { return off_d() + ell() / 8; }
  constexpr size_t off_com() const { return off_a() + 16 * (kDzk - 1); }
  constexpr size_t off_nodes() const { return off_com() + tau * com_bytes(); }
  constexpr size_t off_chall3() const { return off_nodes() + 16 * t_open; }
  constexpr size_t off_ivpre() const { return off_chall3() + 16; }
  constexpr size_t off_ctr() const { return off_ivpre() + 16; }
  constexpr size_t sig_bytes() const { return off_ctr() + 4; }
};

inline constexpr Params kEm128f{"faest-em-128f", true, 17, 8, 105,
                                tables::set_128f::kG,
                                tables::set_128f::kWTree,
                                tables::set_128f::kWGate,
                                tables::set_128f::kWCrt,
                                tables::set_128f::kModuli};
inline constexpr Params k128f{"faest-128f", false, 17, 8, 108,
                              tables::set_128f::kG,
                              tables::set_128f::kWTree,
                              tables::set_128f::kWGate,
                              tables::set_128f::kWCrt,
                              tables::set_128f::kModuli};
inline constexpr Params kEm128s{"faest-em-128s", true, 11, 7, 103,
                                tables::set_128s::kG,
                                tables::set_128s::kWTree,
                                tables::set_128s::kWGate,
                                tables::set_128s::kWCrt,
                                tables::set_128s::kModuli};
inline constexpr Params k128s{"faest-128s", false, 11, 7, 102,
                              tables::set_128s::kG,
                              tables::set_128s::kWTree,
                              tables::set_128s::kWGate,
                              tables::set_128s::kWCrt,
                              tables::set_128s::kModuli};
static_assert(kEm128f.sig_bytes() == 4170 && k128f.sig_bytes() == 5170 &&
              kEm128s.sig_bytes() == 3466 && k128s.sig_bytes() == 4066);
static_assert(kEm128f.L() == 2304 && kEm128s.L() == 22528);
static_assert(kEm128f.constraints() == 721 && k128f.constraints() == 1121);
// The tables' word counts are the same for both table sets.
static_assert(tables::set_128f::kGWords == 2 && tables::set_128s::kGWords == 2 &&
              tables::set_128f::kWGateWords == 5 &&
              tables::set_128s::kWGateWords == 5);
inline constexpr unsigned kGWords = 2, kWTreeWords = 2, kWGateWords = 5,
                          kWCrtWords = 2;

namespace host {

// --------------------------------------------------------------- field --

// An element of GF(2^128): bit i of (lo, hi) is the coefficient of X^i.
struct Gf {
  uint64_t lo = 0, hi = 0;
  constexpr bool operator==(const Gf &o) const {
    return lo == o.lo && hi == o.hi;
  }
  constexpr bool bit(unsigned i) const {
    return ((i < 64 ? lo >> i : hi >> (i - 64)) & 1) != 0;
  }
};
constexpr Gf operator+(Gf a, Gf b) { return Gf{a.lo ^ b.lo, a.hi ^ b.hi}; }
constexpr Gf times_x(Gf a) {
  const uint64_t carry = a.hi >> 63;
  return Gf{(a.lo << 1) ^ (carry * 0x87), (a.hi << 1) | (a.lo >> 63)};
}
constexpr Gf operator*(Gf a, Gf b) {
  Gf r;
  for (unsigned i = 0; i < 128; ++i) {
    const uint64_t m = 0 - uint64_t(b.bit(i));
    r.lo ^= a.lo & m;
    r.hi ^= a.hi & m;
    a = times_x(a);
  }
  return r;
}
constexpr Gf kOne{1, 0};
constexpr Gf gf_bit(bool b) { return Gf{b ? 1u : 0u, 0}; }
inline Gf gf_load(const uint8_t *p) {
  Gf r;
  for (unsigned i = 0; i < 8; ++i) {
    r.lo |= uint64_t(p[i]) << (8 * i);
    r.hi |= uint64_t(p[8 + i]) << (8 * i);
  }
  return r;
}
inline void gf_store(uint8_t *p, Gf a) {
  for (unsigned i = 0; i < 8; ++i) {
    p[i] = uint8_t(a.lo >> (8 * i));
    p[8 + i] = uint8_t(a.hi >> (8 * i));
  }
}

// The generator of GF(2^8) in GF(2^128) that ByteCombine uses (Appendix
// A.1; the reference's bf128_alpha[0]): a root of X^8 + X^4 + X^3 + X + 1.
constexpr Gf kAlpha{0xa13fe8ac5560ce0dull, 0x053d8555a9979a1cull};
constexpr std::array<Gf, 8> alpha_powers() {
  std::array<Gf, 8> p{};
  p[0] = kOne;
  for (unsigned i = 1; i < 8; ++i) p[i] = p[i - 1] * kAlpha;
  return p;
}
inline constexpr std::array<Gf, 8> kAlphaPow = alpha_powers();
static_assert(kAlphaPow[7] * kAlpha + kAlphaPow[4] + kAlphaPow[3] +
                  kAlphaPow[1] + kOne ==
              Gf{});
// ByteCombine of a constant byte.
constexpr Gf byte_combine(uint8_t v) {
  Gf r;
  for (unsigned i = 0; i < 8; ++i)
    if ((v >> i) & 1) r = r + kAlphaPow[i];
  return r;
}
// The coefficients of the S-box's affine layer on the conjugates of the
// inverse, and its constant (Figure 7.7's chi_0..chi_8).
inline constexpr uint8_t kChi[9] = {0x05, 0x09, 0xf9, 0x25, 0xf4,
                                    0x01, 0xb5, 0x8f, 0x63};
// SquareBits (Figure 7.5) as a matrix: bit i of kSquare[j] is the
// coefficient of input bit i in output bit j.
inline constexpr uint8_t kSquare[8] = {0x51, 0xd0, 0x22, 0xf0,
                                       0x94, 0x60, 0x28, 0xc0};

// --------------------------------------------------------------- bits ---

inline bool get_bit(const uint8_t *p, size_t i) {
  return ((p[i / 8] >> (i % 8)) & 1) != 0;
}
inline void xor_bit(uint8_t *p, size_t i, bool b) {
  p[i / 8] ^= uint8_t(unsigned(b) << (i % 8));
}
// Whether row ROW of a table of WORDS words per row has bit I.
inline bool table_bit(const uint64_t *table, unsigned words, size_t row,
                      size_t i) {
  return ((table[row * words + i / 64] >> (i % 64)) & 1) != 0;
}
// TABLE (128 rows of WORDS words) at the bit vector SRC of BITS bits, as
// an element of GF(2^128): bit r is <TABLE[r], SRC>.
inline Gf table_apply(const uint64_t *table, unsigned words,
                      const uint8_t *src, size_t bits) {
  Gf out;
  for (unsigned r = 0; r < 128; ++r) {
    bool acc = false;
    for (size_t i = 0; i < bits; ++i)
      acc ^= table_bit(table, words, r, i) && get_bit(src, i);
    if (acc) (r < 64 ? out.lo : out.hi) |= uint64_t{1} << (r % 64);
  }
  return out;
}

// --------------------------------------------------------- primitives ---

// H_i(m) = SHAKE128(m || domain) squeezed to OUT bytes.
inline ByteVec hash(ByteVec m, uint8_t domain, size_t out) {
  m.push_back(domain);
  return sigpop::shake128(m, out);
}
inline void append(ByteVec &to, const uint8_t *p, size_t n) {
  to.insert(to.end(), p, p + n);
}
inline void append(ByteVec &to, const ByteVec &b) {
  to.insert(to.end(), b.begin(), b.end());
}

// The PRG's input block COUNTER of tweak TWEAK (Figure 3.6): IV with TWEAK
// added to its upper and COUNTER to its lower little-endian 32-bit word.
inline Block prg_block(const Block &iv, uint32_t tweak, uint32_t counter) {
  Block b = iv;
  auto add = [&b](unsigned at, uint32_t v) {
    uint32_t w = uint32_t(b[at]) | uint32_t(b[at + 1]) << 8 |
                 uint32_t(b[at + 2]) << 16 | uint32_t(b[at + 3]) << 24;
    w += v;
    for (unsigned i = 0; i < 4; ++i) b[at + i] = uint8_t(w >> (8 * i));
  };
  add(12, tweak);
  add(0, counter);
  return b;
}
// PRG(key, iv, tweak; 8 OUT bits): AES-128 in counter mode.
inline ByteVec prg(const Block &key, const Block &iv, uint32_t tweak,
                   size_t out) {
  const auto rk = sigpop::aes::expand(key);
  ByteVec r;
  for (uint32_t i = 0; r.size() < out; ++i) {
    const Block c = sigpop::aes::encrypt(rk, prg_block(iv, tweak, i));
    r.insert(r.end(), c.begin(), c.end());
  }
  r.resize(out);
  return r;
}

// FAEST.LeafHash: x0 u + x1 in GF(2^384) = GF(2)[X] / (X^384 + X^12 + X^3
// + X^2 + 1), for u = UHASH (48 bytes), x0 the first 16 bytes of X and x1
// its other 48.
inline ByteVec leaf_hash(const uint8_t *uhash, const uint8_t *x) {
  std::array<uint64_t, 6> t{}, acc{};
  for (unsigned i = 0; i < 48; ++i) t[i / 8] |= uint64_t(uhash[i]) << (8 * (i % 8));
  for (unsigned bit = 0; bit < 128; ++bit) {
    if (get_bit(x, bit))
      for (unsigned i = 0; i < 6; ++i) acc[i] ^= t[i];
    const uint64_t carry = t[5] >> 63;
    for (unsigned i = 5; i > 0; --i) t[i] = (t[i] << 1) | (t[i - 1] >> 63);
    t[0] = (t[0] << 1) ^ (carry * 0x100d);
  }
  ByteVec out(48);
  for (unsigned i = 0; i < 48; ++i)
    out[i] = uint8_t(acc[i / 8] >> (8 * (i % 8))) ^ x[16 + i];
  return out;
}

// The quotient of LeafHash's reduction: the polynomial q of degree below
// 127 with x0 u + x1 + h = q (X^384 + X^12 + X^3 + X^2 + 1) over GF(2), for
// h = leaf_hash(UHASH, X); sixteen bytes.
inline ByteVec leaf_quotient(const uint8_t *uhash, const uint8_t *x) {
  // The product x0 u, 511 bits, in 64-bit words.
  std::array<uint64_t, 6> u{};
  for (unsigned i = 0; i < 48; ++i) u[i / 8] |= uint64_t(uhash[i]) << (8 * (i % 8));
  std::array<uint64_t, 9> prod{};
  for (unsigned i = 0; i < 128; ++i) {
    if (!get_bit(x, i)) continue;
    const unsigned w = i / 64, sh = i % 64;
    for (unsigned j = 0; j < 6; ++j) {
      prod[w + j] ^= u[j] << sh;
      if (sh != 0) prod[w + j + 1] ^= u[j] >> (64 - sh);
    }
  }
  auto flip = [&prod](unsigned at) { prod[at / 64] ^= uint64_t{1} << (at % 64); };
  ByteVec q(16, 0);
  for (unsigned d = 511; d-- > 384;) {
    if (((prod[d / 64] >> (d % 64)) & 1) == 0) continue;
    xor_bit(q.data(), d - 384, true);
    for (unsigned e : {384u, 12u, 3u, 2u, 0u}) flip(d - 384 + e);
  }
  return q;
}

// ------------------------------------------------------- QuickSilver ----

// The verifier's side of the degree-7 constraints of the one-way function
// (Figures 7.7-7.19; the reference's aes_128_verifier): a committed value
// is its key gamma = rho(Delta) in GF(2^128).
struct Owf {
  std::array<Gf, 8> delta;  // Delta^0 .. Delta^7
  std::vector<Gf> out;      // the constraints' keys, in the hash's order

  static Gf combine(const Gf *bits) {
    Gf r = bits[0];
    for (unsigned i = 1; i < 8; ++i) r = r + bits[i] * kAlphaPow[i];
    return r;
  }
  static void square_bits(Gf *out, const Gf *in) {
    for (unsigned j = 0; j < 8; ++j) {
      Gf r;
      for (unsigned i = 0; i < 8; ++i)
        if ((kSquare[j] >> i) & 1) r = r + in[i];
      out[j] = r;
    }
  }
  // The eight conjugates of each byte of the bits STATE (16 bytes).
  static std::vector<Gf> conjugates(const std::vector<Gf> &state) {
    std::vector<Gf> y(128);
    for (unsigned i = 0; i < 16; ++i) {
      Gf x[8], next[8];
      for (unsigned j = 0; j < 8; ++j) x[j] = state[8 * i + j];
      for (unsigned j = 0; j < 8; ++j) {
        y[8 * i + j] = combine(x);
        square_bits(next, x);
        for (unsigned q = 0; q < 8; ++q) x[q] = next[q];
      }
    }
    return y;
  }
  // ZK.SBoxEval: the S-boxes' outputs at degree 7, from the inputs' bits.
  std::vector<Gf> sbox(const std::vector<Gf> &bits) const {
    const std::vector<Gf> c = conjugates(bits);
    std::vector<Gf> out(16);
    for (unsigned j = 0; j < 16; ++j) {
      Gf p1[4], f1[4], p2[2], f2[2];
      for (unsigned i = 0; i < 4; ++i) {
        p1[i] = c[8 * j + 2 * i] * c[8 * j + 2 * i + 1];
        f1[i] = byte_combine(kChi[2 * i]) * c[8 * j + 2 * i + 1] +
                byte_combine(kChi[2 * i + 1]) * c[8 * j + 2 * i];
      }
      for (unsigned i = 0; i < 2; ++i) {
        p2[i] = p1[2 * i] * p1[2 * i + 1];
        f2[i] = f1[2 * i] * p1[2 * i + 1] + f1[2 * i + 1] * p1[2 * i];
      }
      out[j] = f2[0] * p2[1] + f2[1] * p2[0] + byte_combine(kChi[8]) * delta[7];
    }
    return out;
  }
  // ZK.InverseAffine on one byte's bits.
  void inverse_affine(Gf *y, const Gf *x) const {
    for (unsigned i = 0; i < 8; ++i)
      y[i] = x[(i + 7) % 8] + x[(i + 5) % 8] + x[(i + 2) % 8];
    y[0] = y[0] + delta[1];
    y[2] = y[2] + delta[1];
  }
  // ZK.InverseSBoxEval: the S-boxes' inputs at degree 7, from the outputs'
  // bits.
  std::vector<Gf> inverse_sbox(const std::vector<Gf> &bits) const {
    std::vector<Gf> s(128);
    for (unsigned i = 0; i < 16; ++i) inverse_affine(&s[8 * i], &bits[8 * i]);
    const std::vector<Gf> c = conjugates(s);
    std::vector<Gf> out(16);
    for (unsigned j = 0; j < 16; ++j) {
      out[j] = c[8 * j + 1];
      for (unsigned i = 2; i < 8; ++i) out[j] = out[j] * c[8 * j + i];
    }
    return out;
  }
  // ZK.EncCstrnts: 80 constraints, from the keys of the bits of the input
  // IN, the output OUT, the witness W (512 bits) and the round keys RK (11
  // of 128 bits).
  void encryption(const std::vector<Gf> &in, const std::vector<Gf> &outk,
                  const Gf *w, const std::vector<Gf> &rk) {
    std::vector<Gf> state(128);
    for (unsigned i = 0; i < 128; ++i) state[i] = in[i] + rk[i];
    for (unsigned r = 0; r < kRounds / 2; ++r) {
      const std::vector<Gf> sb = sbox(state);
      std::vector<Gf> sr(16), st(16);
      for (unsigned row = 0; row < 4; ++row)
        for (unsigned c = 0; c < 4; ++c)
          sr[4 * c + row] = sb[4 * ((c + row) % 4) + row];
      for (unsigned c = 0; c < 4; ++c) {
        const Gf *q = &sr[4 * c];
        const Gf sum = q[0] + q[1] + q[2] + q[3];
        for (unsigned row = 0; row < 4; ++row)
          st[4 * c + row] = q[row] + sum + (q[row] + q[(row + 1) % 4]) * kAlpha;
      }
      for (unsigned i = 0; i < 16; ++i)
        st[i] = st[i] + combine(&rk[(2 * r + 1) * 128 + 8 * i]) * delta[6];
      std::vector<Gf> tilde(128), dd(128);
      for (unsigned i = 0; i < 128; ++i)
        tilde[i] = r == kRounds / 2 - 1 ? outk[i] + rk[kRounds * 128 + i]
                                        : w[128 * r + i];
      for (unsigned row = 0; row < 4; ++row)
        for (unsigned c = 0; c < 4; ++c)
          for (unsigned j = 0; j < 8; ++j)
            dd[8 * (4 * c + row) + j] =
                tilde[8 * (4 * ((c + 4 - row) % 4) + row) + j];
      const std::vector<Gf> b = inverse_sbox(dd);
      for (unsigned i = 0; i < 16; ++i) out.push_back(b[i] + st[i]);
      if (r == kRounds / 2 - 1) break;
      // ZK.BitwiseMixColumns and the next round key.
      for (unsigned c = 0; c < 4; ++c) {
        const Gf *a = &tilde[32 * c];
        Gf bb[32];
        for (unsigned row = 0; row < 4; ++row) {
          const Gf *x = a + 8 * row;
          Gf *o = bb + 8 * row;
          o[0] = x[7];
          o[1] = x[0] + x[7];
          o[2] = x[1];
          o[3] = x[2] + x[7];
          o[4] = x[3] + x[7];
          o[5] = x[4];
          o[6] = x[5];
          o[7] = x[6];
        }
        for (unsigned j = 0; j < 8; ++j) {
          const Gf sum = a[j] + a[8 + j] + a[16 + j] + a[24 + j];
          for (unsigned row = 0; row < 4; ++row)
            state[32 * c + 8 * row + j] =
                a[8 * row + j] + sum + bb[8 * row + j] +
                bb[8 * ((row + 1) % 4) + j] +
                rk[(2 * r + 2) * 128 + 32 * c + 8 * row + j];
        }
      }
    }
  }
  // FAEST.KeyExpCstrnts for AES-128: the round keys' bits from the witness
  // W (448 bits), and 80 constraints.
  std::vector<Gf> key_expansion(const Gf *w) {
    std::vector<Gf> k(11 * 128);
    for (unsigned i = 0; i < 128; ++i) k[i] = w[i];
    unsigned iwd = 128;
    for (unsigned j = 4; j < 44; ++j) {
      if (j % 4 == 0) {
        for (unsigned i = 0; i < 32; ++i) k[32 * j + i] = w[iwd + i];
        iwd += 32;
      } else {
        for (unsigned i = 0; i < 32; ++i)
          k[32 * j + i] = k[32 * (j - 4) + i] + k[32 * (j - 1) + i];
      }
    }
    // KeyExpBkwd: the inverses' outputs' bits.
    std::vector<Gf> flat(320);
    uint8_t rcon = 1;
    for (unsigned j = 0; j < 40; ++j) {
      Gf x[8];
      for (unsigned i = 0; i < 8; ++i) {
        x[i] = w[128 + 8 * j + i] + k[128 * (j / 4) + 8 * (j % 4) + i];
        if (j % 4 == 0 && ((rcon >> i) & 1)) x[i] = x[i] + delta[1];
      }
      inverse_affine(&flat[8 * j], x);
      if (j % 4 == 3) rcon = sigpop::aes::xtime(rcon);
    }
    for (unsigned j = 0; j < 40; j += 4) {
      const unsigned at = 128 * (j / 4) + 96;
      for (unsigned r = 0; r < 4; ++r) {
        const Gf *kb = &k[at + 8 * ((r + 1) % 4)];
        const Gf *wb = &flat[8 * (j + r)];
        Gf ksq[8], wsq[8];
        square_bits(ksq, kb);
        square_bits(wsq, wb);
        const Gf kh = combine(kb), wh = combine(wb);
        out.push_back((combine(ksq) * wh + delta[1] * kh) * delta[5]);
        out.push_back((kh * combine(wsq) + delta[1] * wh) * delta[5]);
      }
    }
    return k;
  }
};

// ------------------------------------------------------------ verifier --

// Everything the verifier computes on one signature.
struct Trace {
  // Why the verifier rejects: nothing, the signature's or key's length,
  // the grinding bits, more than T_open opened nodes, a nonzero unused
  // node slot, or the final challenge.
  enum Verdict { kAccept, kLength, kGrinding, kOpening, kPadding, kChallenge };
  Verdict verdict = kLength;
  bool ok() const { return verdict == kAccept; }

  ByteVec mu;                  // 32 bytes
  Block iv{};
  std::vector<unsigned> delta;  // tau hidden indices
  std::vector<uint8_t> mark;    // S, 2 L - 1 nodes
  size_t opened = 0;            // the nodes read from decom_I
  // The node keys: a node on a hidden path keeps zero.
  std::vector<Block> key;
  // Per tree leaf (node L - 1 + a): the commitment hashed into h_i, the
  // seed, and the PRG's bytes that ConvertToVOLE reads (zero at a hidden
  // leaf).
  std::vector<ByteVec> com;
  std::vector<Block> seed;
  std::vector<ByteVec> r;
  // FAEST, per tree leaf: the quotient of the leaf hash's reduction (zero
  // at a hidden leaf).
  std::vector<ByteVec> quotient;
  ByteVec uhash;                 // FAEST: H0(iv), 48 bytes
  std::vector<ByteVec> h;        // h_0 .. h_{tau-1}
  ByteVec hcom;                  // 32 bytes
  // Q's columns after the corrections: n_delta columns of ell-hat bits.
  std::vector<ByteVec> q;
  std::vector<ByteVec> label;    // L'_e, 16 bytes each
  ByteVec gamma;                 // gamma_e, one byte each
  std::vector<ByteVec> gate;     // H5's two bytes per gate
  std::vector<Gf> rows;          // Q[0..ell), lifted
  std::array<Gf, kMasks> qbar{};
  Gf big_delta;
  ByteVec chall1, chall2, chall3;  // 136, 56 and 16 bytes (recomputed)
  std::array<Gf, 5> y{};           // VOLEHash's five evaluations
  std::array<Gf, 4> d{};           // D
  std::vector<Gf> wkey;            // Q[i] + d[i] Delta
  std::vector<Gf> constraint;      // the constraints' keys
  Gf h0, h1, qstar, a0;
};

// The reference verifier on (PK, MSG, SIG), every intermediate value kept.
// A rejection before the last step leaves the later values empty.
inline Trace trace(const Params &p, const ByteVec &pk, const ByteVec &msg,
                   const ByteVec &sig) {
  Trace t;
  if (pk.size() != p.pk_bytes() || sig.size() != p.sig_bytes()) return t;
  const unsigned tau = p.tau, ell = p.ell(), L = p.L(), nd = p.n_delta();
  const uint8_t *c = sig.data();
  const uint8_t *cmult = sig.data() + p.off_cmult();
  const uint8_t *utilde = sig.data() + p.off_utilde();
  const uint8_t *dw = sig.data() + p.off_d();
  const uint8_t *a = sig.data() + p.off_a();
  const uint8_t *coms = sig.data() + p.off_com();
  const uint8_t *nodes = sig.data() + p.off_nodes();
  const uint8_t *chall3 = sig.data() + p.off_chall3();
  const uint8_t *ivpre = sig.data() + p.off_ivpre();
  const uint8_t *ctr = sig.data() + p.off_ctr();

  for (unsigned i = nd; i < kLambda; ++i)
    if (get_bit(chall3, i)) {
      t.verdict = Trace::kGrinding;
      return t;
    }
  {
    ByteVec m = pk;
    append(m, msg);
    t.mu = hash(std::move(m), 8, 32);
    ByteVec v(ivpre, ivpre + 16);
    append(v, t.mu);
    const ByteVec iv = hash(std::move(v), 4, 16);
    std::copy(iv.begin(), iv.end(), t.iv.begin());
  }
  t.delta.resize(tau);
  for (unsigned i = 0; i < tau; ++i)
    for (unsigned b = 0; b < p.depth(i); ++b)
      t.delta[i] |= unsigned(get_bit(chall3, p.start(i) + b)) << b;

  // BAVC.Reconstruct.
  t.mark.assign(2 * L - 1, 0);
  t.key.assign(2 * L - 1, Block{});
  for (unsigned i = 0; i < tau; ++i) t.mark[p.pos_in_tree(i, t.delta[i])] = 1;
  for (unsigned i = L - 1; i-- > 0;) {
    t.mark[i] = t.mark[2 * i + 1] | t.mark[2 * i + 2];
    if (t.mark[2 * i + 1] != t.mark[2 * i + 2]) {
      if (t.opened == p.t_open) {
        t.verdict = Trace::kOpening;
        return t;
      }
      std::copy(nodes + 16 * t.opened, nodes + 16 * t.opened + 16,
                t.key[2 * i + 1 + t.mark[2 * i + 1]].begin());
      ++t.opened;
    }
  }
  for (size_t i = 16 * t.opened; i < 16 * size_t(p.t_open); ++i)
    if (nodes[i] != 0) {
      t.verdict = Trace::kPadding;
      return t;
    }
  for (unsigned i = 0; i + 1 < L; ++i) {
    if (t.mark[i]) continue;
    const ByteVec kids = prg(t.key[i], t.iv, i, 32);
    std::copy(kids.begin(), kids.begin() + 16, t.key[2 * i + 1].begin());
    std::copy(kids.begin() + 16, kids.end(), t.key[2 * i + 2].begin());
  }
  if (!p.em) t.uhash = hash(ByteVec(t.iv.begin(), t.iv.end()), 0, 48);
  t.com.resize(L);
  if (!p.em) t.quotient.assign(L, ByteVec(16, 0));
  t.seed.assign(L, Block{});
  t.r.assign(L, ByteVec(p.ell_hat_bytes(), 0));
  ByteVec hs;
  for (unsigned i = 0; i < tau; ++i) {
    ByteVec all;
    for (unsigned j = 0; j < p.leaves(i); ++j) {
      const unsigned node = p.pos_in_tree(i, j), leaf = node - (L - 1);
      if (t.mark[node]) {
        t.com[leaf].assign(coms + i * p.com_bytes(),
                           coms + (i + 1) * p.com_bytes());
      } else if (p.em) {
        t.com[leaf] = prg(t.key[node], t.iv, i + L - 1, 32);
        t.seed[leaf] = t.key[node];
      } else {
        const ByteVec buf = prg(t.key[node], t.iv, i + L - 1, 64);
        std::copy(buf.begin(), buf.begin() + 16, t.seed[leaf].begin());
        t.com[leaf] = leaf_hash(t.uhash.data(), buf.data());
        t.quotient[leaf] = leaf_quotient(t.uhash.data(), buf.data());
      }
      if (!t.mark[node])
        t.r[leaf] = prg(t.seed[leaf], t.iv, i ^ 0x80000000u, p.ell_hat_bytes());
      append(all, t.com[leaf]);
    }
    t.h.push_back(hash(std::move(all), 1, 32));
    append(hs, t.h.back());
  }
  t.hcom = hash(std::move(hs), 1, 32);

  // ConvertToVOLE with the seeds permuted by Delta_i: column b of vector i
  // is the sum of the r of the leaves j != Delta_i whose bit b differs from
  // Delta_i's; then the corrections.
  t.q.assign(nd, ByteVec(p.ell_hat_bytes(), 0));
  for (unsigned i = 0; i < tau; ++i)
    for (unsigned j = 0; j < p.leaves(i); ++j) {
      if (j == t.delta[i]) continue;
      const ByteVec &r = t.r[p.pos_in_tree(i, j) - (L - 1)];
      for (unsigned b = 0; b < p.depth(i); ++b)
        if (((j ^ t.delta[i]) >> b) & 1) {
          ByteVec &col = t.q[p.start(i) + b];
          for (size_t x = 0; x < col.size(); ++x) col[x] ^= r[x];
        }
    }
  for (unsigned i = 1; i < tau; ++i)
    for (unsigned b = 0; b < p.depth(i); ++b)
      if ((t.delta[i] >> b) & 1)
        for (unsigned x = 0; x < ell / 8; ++x)
          t.q[p.start(i) + b][x] ^= c[(i - 1) * (ell / 8) + x];
  // Row ROW of Q as n_delta bits.
  auto row_bits = [&](unsigned row) {
    ByteVec bits((nd + 7) / 8, 0);
    for (unsigned col = 0; col < nd; ++col)
      xor_bit(bits.data(), col, get_bit(t.q[col].data(), row));
    return bits;
  };
  t.big_delta = table_apply(p.w_crt, kWCrtWords, chall3, nd);

  // The masks' shares: the residues of the mask rows modulo each M_i,
  std::vector<ByteVec> residues(kMasks, ByteVec((nd + 7) / 8, 0));
  for (unsigned m = 0; m < kMasks; ++m) {
    const unsigned lm = ell + m * p.d0();
    for (unsigned i = 0; i < tau; ++i) {
      const unsigned deg = p.depth(i);
      uint32_t acc = 0;
      for (unsigned d = 0; d < deg; ++d)
        for (unsigned b = 0; b < deg; ++b)
          if (get_bit(t.q[p.start(i) + b].data(), lm + d))
            acc ^= uint32_t{1} << (d + b);
      for (unsigned x = 2 * deg; x-- > deg;)
        if ((acc >> x) & 1) acc ^= uint32_t(p.moduli[i]) << (x - deg);
      for (unsigned b = 0; b < deg; ++b)
        xor_bit(residues[m].data(), p.start(i) + b, ((acc >> b) & 1) != 0);
    }
  }
  // and the gates' shares, from the labels of the first lambda rows.
  std::vector<ByteVec> gates(kMasks, ByteVec((kGates + 7) / 8, 0));
  for (unsigned e = 0; e < kGates; ++e) {
    ByteVec label(16, 0);
    bool gamma = false;
    for (unsigned col = 0; col < nd; ++col) {
      if (!table_bit(p.g, kGWords, e, col)) continue;
      gamma ^= get_bit(chall3, col);
      for (unsigned x = 0; x < 16; ++x) label[x] ^= t.q[col][x];
    }
    ByteVec m(t.iv.begin(), t.iv.end());
    for (unsigned x = 0; x < 4; ++x) m.push_back(uint8_t(e >> (8 * x)));
    append(m, label);
    const ByteVec he = hash(std::move(m), 5, 2);
    for (unsigned mk = 0; mk < kMasks; ++mk)
      xor_bit(gates[mk].data(), e,
              get_bit(he.data(), mk) !=
                  (gamma && get_bit(cmult + mk * ((kGates + 7) / 8), e)));
    t.label.push_back(std::move(label));
    t.gamma.push_back(gamma ? 1 : 0);
    t.gate.push_back(he);
  }
  for (unsigned m = 0; m < kMasks; ++m)
    t.qbar[m] = table_apply(p.w_tree, kWTreeWords, residues[m].data(), nd) +
                table_apply(p.w_gate, kWGateWords, gates[m].data(), kGates);
  t.rows.resize(ell);
  for (unsigned row = 0; row < ell; ++row)
    t.rows[row] = table_apply(p.w_crt, kWCrtWords, row_bits(row).data(), nd);

  // chall_1, the VOLE hash, D and chall_2.
  {
    ByteVec m = t.mu;
    append(m, t.hcom);
    append(m, c, p.c_bytes());
    append(m, cmult, p.cmult_bytes());
    append(m, ivpre, 16);
    t.chall1 = hash(std::move(m), 9, 136);
  }
  {
    Gf s[5];
    for (unsigned j = 0; j < 4; ++j) s[j] = gf_load(&t.chall1[64 + 16 * j]);
    uint8_t pad[16] = {0};
    std::memcpy(pad, &t.chall1[128], 8);
    s[4] = gf_load(pad);
    std::vector<Gf> x = t.rows;
    for (unsigned m = 0; m < kMasks; ++m) x.push_back(t.qbar[m]);
    for (unsigned j = 0; j < 5; ++j) {
      Gf yj = x[0];
      for (unsigned i = 1; i < ell + kDzk - 1; ++i) yj = yj * s[j] + x[i];
      t.y[j] = yj;
    }
    ByteVec m = t.chall1;
    append(m, utilde, 64);
    for (unsigned i = 0; i < 4; ++i) {
      const Gf hi = gf_load(&t.chall1[16 * i]) * t.y[0] + t.y[i + 1] +
                    x[ell + kDzk - 1 + i];
      t.d[i] = hi + gf_load(utilde + 16 * i) * t.big_delta;
      uint8_t buf[16];
      gf_store(buf, t.d[i]);
      append(m, buf, 16);
    }
    append(m, dw, ell / 8);
    t.chall2 = hash(std::move(m), 10, 56);
  }

  // The QuickSilver check.
  Owf owf;
  owf.delta[0] = kOne;
  for (unsigned j = 1; j < 8; ++j) owf.delta[j] = owf.delta[j - 1] * t.big_delta;
  const Gf dl = t.big_delta;
  t.wkey.resize(ell);
  for (unsigned i = 0; i < ell; ++i)
    t.wkey[i] = t.rows[i] + (get_bit(dw, i) ? dl : Gf{});
  t.qstar = t.qbar[0];
  for (unsigned j = 1; j < kDzk - 1; ++j)
    t.qstar = t.qstar + t.qbar[j] * owf.delta[j];
  for (unsigned i = 0; i < ell; ++i)
    owf.out.push_back(t.wkey[i] * (t.wkey[i] + dl) * owf.delta[5]);
  owf.out.push_back(t.wkey[0] * t.wkey[1] * owf.delta[5]);
  const uint8_t *in = pk.data(), *out = pk.data() + 16;
  std::vector<Gf> rk(11 * 128), in_key(128), out_key(128);
  if (p.em) {
    Block x;
    std::copy(in, in + 16, x.begin());
    const auto keys = sigpop::aes::expand(x);
    for (unsigned r = 0; r < 11; ++r)
      for (unsigned i = 0; i < 128; ++i)
        rk[128 * r + i] = get_bit(keys[r].data(), i) ? dl : Gf{};
    for (unsigned i = 0; i < 128; ++i) {
      in_key[i] = t.wkey[i];
      out_key[i] = t.wkey[i] + (get_bit(out, i) ? dl : Gf{});
    }
  } else {
    for (unsigned i = 0; i < 128; ++i) {
      in_key[i] = get_bit(in, i) ? dl : Gf{};
      out_key[i] = get_bit(out, i) ? dl : Gf{};
    }
    rk = owf.key_expansion(t.wkey.data());
  }
  owf.encryption(in_key, out_key, t.wkey.data() + p.l_ke(), rk);
  t.constraint = owf.out;
  {
    const Gf r0 = gf_load(&t.chall2[0]), r1 = gf_load(&t.chall2[16]);
    const Gf s = gf_load(&t.chall2[32]);
    uint8_t pad[16] = {0};
    std::memcpy(pad, &t.chall2[48], 8);
    const Gf tt = gf_load(pad);
    for (const Gf &v : t.constraint) {
      t.h0 = t.h0 * s + v;
      t.h1 = t.h1 * tt + v;
    }
    t.a0 = r0 * t.h0 + r1 * t.h1 + t.qstar;
    for (unsigned j = 1; j < kDzk; ++j)
      t.a0 = t.a0 + gf_load(a + 16 * (j - 1)) * owf.delta[j];
  }
  {
    ByteVec m = t.chall2;
    uint8_t buf[16];
    gf_store(buf, t.a0);
    append(m, buf, 16);
    append(m, a, 16 * (kDzk - 1));
    append(m, ctr, 4);
    t.chall3 = hash(std::move(m), 11, 16);
  }
  t.verdict = std::equal(t.chall3.begin(), t.chall3.end(), chall3)
                  ? Trace::kAccept
                  : Trace::kChallenge;
  return t;
}

// Whether the reference verifier accepts SIG on MSG under PK.
inline bool verify(const Params &p, const ByteVec &pk, const ByteVec &msg,
                   const ByteVec &sig) {
  return trace(p, pk, msg, sig).ok();
}

}  // namespace host

}  // namespace proofs::gordiehowe::examples::faest

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_FAEST_HOST_H_
