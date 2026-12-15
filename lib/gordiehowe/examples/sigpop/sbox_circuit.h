// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: 32-AND AES S-box. The outer layers use Boyar and
// Peralta's depth-16 circuit ("A small depth-16 circuit for the AES
// S-box", SEC 2012). The middle uses five ANDs for inversion, as in
// Boyar, Matthews and Peralta, J. Cryptology, 2013, Fig. 11. Two
// extra layers save two committed bits. U0 and S0 are the MSBs.
// sbox_circuit_matches_aes checks all 256 inputs against the definition.
// Both the host and the bit batch supply the layer operations.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_SBOX_CIRCUIT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_SBOX_CIRCUIT_H_

#include <array>
#include <cstddef>
#include <cstdint>

#include "gordiehowe/examples/sigpop/host.h"

namespace proofs::gordiehowe::examples::sigpop {

inline constexpr size_t kSboxLayers = 6;
inline constexpr std::array<size_t, kSboxLayers> kSboxAnds{9, 1, 2, 1, 1, 18};
inline constexpr size_t kSboxAndCount = 32;

template <class B>
struct SboxCircuit {
  // t[1..27], and m[1..45] as they become known.
  std::array<B, 28> t;
  std::array<B, 46> m;
  B d;

  // U[i] is bit i of the input byte (bit 7 the most significant).
  void top(const std::array<B, 8> &x) {
    const B &u0 = x[7], &u1 = x[6], &u2 = x[5], &u3 = x[4], &u4 = x[3],
            &u5 = x[2], &u6 = x[1], &u7 = x[0];
    t[1] = u0 ^ u3;
    t[2] = u0 ^ u5;
    t[3] = u0 ^ u6;
    t[4] = u3 ^ u5;
    t[5] = u4 ^ u6;
    t[6] = t[1] ^ t[5];
    t[7] = u1 ^ u2;
    t[8] = u7 ^ t[6];
    t[9] = u7 ^ t[7];
    t[10] = t[6] ^ t[7];
    t[11] = u1 ^ u5;
    t[12] = u2 ^ u5;
    t[13] = t[3] ^ t[4];
    t[14] = t[6] ^ t[11];
    t[15] = t[5] ^ t[11];
    t[16] = t[5] ^ t[12];
    t[17] = t[9] ^ t[16];
    t[18] = u3 ^ u7;
    t[19] = t[7] ^ t[18];
    t[20] = t[1] ^ t[19];
    t[21] = u6 ^ u7;
    t[22] = t[7] ^ t[21];
    t[23] = t[2] ^ t[22];
    t[24] = t[2] ^ t[10];
    t[25] = t[20] ^ t[17];
    t[26] = t[3] ^ t[16];
    t[27] = t[1] ^ t[12];
    d = u7;
  }
  // M1, M2, M4, M6, M7, M9, M11, M12, M14.
  void ops1(std::array<B, 9> &a, std::array<B, 9> &b) const {
    a = {t[13], t[23], t[19], t[3], t[22], t[20], t[1], t[4], t[2]};
    b = {t[6], t[8], d, t[16], t[9], t[17], t[15], t[27], t[10]};
  }
  void set1(const std::array<B, 9> &p) {
    m[1] = p[0];
    m[2] = p[1];
    m[4] = p[2];
    m[6] = p[3];
    m[7] = p[4];
    m[9] = p[5];
    m[11] = p[6];
    m[12] = p[7];
    m[14] = p[8];
    m[3] = t[14] ^ m[1];
    m[5] = m[4] ^ m[1];
    m[8] = t[26] ^ m[6];
    m[10] = m[9] ^ m[6];
    m[13] = m[12] ^ m[11];
    m[15] = m[14] ^ m[11];
    m[16] = m[3] ^ m[2];
    m[17] = m[5] ^ t[24];
    m[18] = m[8] ^ m[7];
    m[19] = m[10] ^ m[15];
    m[20] = m[16] ^ m[13];
    m[21] = m[17] ^ m[15];
    m[22] = m[18] ^ m[13];
    m[23] = m[19] ^ t[25];
  }
  // Given M20..M23, compute M37..M45. Commit the affine part of
  // each gate with its product, so M37..M40 are single wires going
  // into the last layer. LAYER computes a & b ^ z componentwise.
  template <class Layer>
  void middle(Layer layer) {
    const B &r = m[20], &s = m[21], &t0 = m[22], &u = m[23];
    using One = std::array<B, 1>;
    using Two = std::array<B, 2>;
    // x = (r & t0) ^ u
    const B x = layer("p2", One{r}, One{t0}, One{u})[0];
    const auto y = layer("p3", Two{r ^ s, s ^ x ^ u}, Two{x, t0 ^ u},
                         Two{s, u});
    m[37] = y[0];
    m[39] = y[1];
    m[40] = layer("p4", One{u}, One{x ^ m[39]}, One{t0 ^ m[39]})[0];
    m[38] = layer("p5", One{m[37]}, One{x ^ m[40] ^ t0 ^ m[39]},
                  One{r ^ s})[0];
    m[41] = m[38] ^ m[40];
    m[42] = m[37] ^ m[39];
    m[43] = m[37] ^ m[38];
    m[44] = m[39] ^ m[40];
    m[45] = m[42] ^ m[41];
  }
  // M46 .. M63.
  void ops6(std::array<B, 18> &a, std::array<B, 18> &b) const {
    a = {m[44], m[40], m[39], m[43], m[38], m[37], m[42], m[45], m[41],
         m[44], m[40], m[39], m[43], m[38], m[37], m[42], m[45], m[41]};
    b = {t[6],  t[8],  d,     t[16], t[9],  t[17], t[15], t[27], t[10],
         t[13], t[23], t[19], t[3],  t[22], t[20], t[1],  t[4],  t[2]};
  }
  // The output byte's bits (bit 7 the most significant) from M46 .. M63.
  template <class Neg>
  std::array<B, 8> out(const std::array<B, 18> &p, Neg neg) const {
    auto mm = [&](unsigned i) -> const B & { return p[i - 46]; };
    const B l0 = mm(61) ^ mm(62), l1 = mm(50) ^ mm(56), l2 = mm(46) ^ mm(48);
    const B l3 = mm(47) ^ mm(55), l4 = mm(54) ^ mm(58), l5 = mm(49) ^ mm(61);
    const B l6 = mm(62) ^ l5, l7 = mm(46) ^ l3, l8 = mm(51) ^ mm(59);
    const B l9 = mm(52) ^ mm(53), l10 = mm(53) ^ l4, l11 = mm(60) ^ l2;
    const B l12 = mm(48) ^ mm(51), l13 = mm(50) ^ l0, l14 = mm(52) ^ mm(61);
    const B l15 = mm(55) ^ l1, l16 = mm(56) ^ l0, l17 = mm(57) ^ l1;
    const B l18 = mm(58) ^ l8, l19 = mm(63) ^ l4, l20 = l0 ^ l1;
    const B l21 = l1 ^ l7, l22 = l3 ^ l12, l23 = l18 ^ l2, l24 = l15 ^ l9;
    const B l25 = l6 ^ l10, l26 = l7 ^ l9, l27 = l8 ^ l10, l28 = l11 ^ l14;
    const B l29 = l11 ^ l17;
    std::array<B, 8> s;
    s[7] = l6 ^ l24;
    s[6] = neg(l16 ^ l26);
    s[5] = neg(l19 ^ l28);
    s[4] = l6 ^ l21;
    s[3] = l20 ^ l22;
    s[2] = l25 ^ l29;
    s[1] = neg(l13 ^ l27);
    s[0] = neg(l6 ^ l23);
    return s;
  }
};

// The circuit on the 256 inputs at once (bit v of a word is input v): the
// output bits' words.
inline std::array<std::array<uint64_t, 4>, 8> sbox_circuit_table() {
  struct W {
    std::array<uint64_t, 4> v{};
    W operator^(const W &o) const {
      W r;
      for (unsigned i = 0; i < 4; ++i) r.v[i] = v[i] ^ o.v[i];
      return r;
    }
    W operator&(const W &o) const {
      W r;
      for (unsigned i = 0; i < 4; ++i) r.v[i] = v[i] & o.v[i];
      return r;
    }
  };
  std::array<W, 8> x;
  for (unsigned v = 0; v < 256; ++v)
    for (unsigned b = 0; b < 8; ++b)
      if ((v >> b) & 1) x[b].v[v / 64] |= uint64_t{1} << (v % 64);
  SboxCircuit<W> c;
  c.top(x);
  std::array<W, 9> a1, b1, p1;
  c.ops1(a1, b1);
  for (unsigned i = 0; i < 9; ++i) p1[i] = a1[i] & b1[i];
  c.set1(p1);
  c.middle([]<size_t N>(const char *, std::array<W, N> a,
                        const std::array<W, N> &b, const std::array<W, N> &z) {
    for (size_t i = 0; i < N; ++i) a[i] = (a[i] & b[i]) ^ z[i];
    return a;
  });
  std::array<W, 18> a6, b6, p6;
  c.ops6(a6, b6);
  for (unsigned i = 0; i < 18; ++i) p6[i] = a6[i] & b6[i];
  const auto s = c.out(p6, [](const W &w) {
    W r;
    for (unsigned i = 0; i < 4; ++i) r.v[i] = ~w.v[i];
    return r;
  });
  std::array<std::array<uint64_t, 4>, 8> out;
  for (unsigned b = 0; b < 8; ++b) out[b] = s[b].v;
  return out;
}
inline bool sbox_circuit_matches_aes() {
  const auto table = sbox_circuit_table();
  for (unsigned v = 0; v < 256; ++v) {
    const uint8_t want =
        sigpop::aes::affine(sigpop::aes::inverse(uint8_t(v)));
    for (unsigned b = 0; b < 8; ++b)
      if (((table[b][v / 64] >> (v % 64)) & 1) != ((want >> b) & 1u))
        return false;
  }
  return true;
}

}  // namespace proofs::gordiehowe::examples::sigpop

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_SBOX_CIRCUIT_H_
