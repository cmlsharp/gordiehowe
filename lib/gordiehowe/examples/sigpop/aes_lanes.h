// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: AES-128 (FIPS 197) under many private keys in the bit-sliced
// batch, written for SDitH's seed tree, whose every node is an AES key.
// MAYO uses it with its blocks on the lane axis under one key.
//
// Layout. A batch of K keys (K a multiple of 64) keeps every bit array
// with the keys on its last axis: a state is Bit [16, 8, K], bit j of byte
// a of key k at ((8 a) + j) K + k. The proof system's bit-sliced batch
// works on lanes of 64 consecutive bits, so a lane holds one bit of one
// byte for 64 keys, and every step of the cipher (the S-box's gates,
// ShiftRows, MixColumns, the round keys) moves whole lanes.
//
// S-box. sbox_circuit.h's circuit: 32 AND gates in six layers. Each
// layer's products are one committed array, NAME.p<l> = (A & B) + Z with A, B, Z
// the layer's operand arrays, GF(2)-affine expressions of earlier committed
// bits; the batch's relation is x y + z = 0 (the kernel Keccak's chi uses).
// Four of the first layer's products are committed with a linear term
// added (z absorbs it), so that the middle layers' operands and
// the last layer's first operands are expressions of committed products
// alone:
//   q1 = m1 + t14, q4 = m4 + t24 + t14, q6 = m6 + t26, q9 = m9 + t26 + t25,
// from which m3 = q1, m5 + t24 = q4 + q1, m8 = q6 and m10 + t25 = q9 + q6.
// Nothing else is committed per S-box: the S-box's output bits and the next
// round's input bits are expressions of the last layer's products and of
// the round key, which the next round's first and last layers read.
//
// Schedule. Round key i is committed, NAME.rk<i> = the schedule's step on
// round key i - 1 and its four S-boxes: a predicate of degree 1.
//
// Soundness. By induction on the layers, each committed bit equals
// the gate's product plus its stated linear term, so the S-box's output
// expressions are the AES S-box's (sbox_circuit_matches_aes checks the
// circuit on the 256 inputs); the round keys are FIPS 197's by their linear
// predicates; hence the ciphertext expressions encrypt() returns are
// AES-128 of the input expressions under the key, for every key and block,
// whatever the committed key bits are.
//
// The honest witness of every committed array is the value of its
// expression, which the compiler evaluates: no advice closure, no table
// lookup indexed by secret data.
//
// Placement. Every predicate here lands in one bit-sliced batch of the
// relation x y + z. A predicate of degree 1 joins it too, because its
// expression has complements (the S-box's XNOR gates) and therefore no
// affine form; with an affine form the compiler would send it to affine
// rows, one row per bit.
//
// Original 34-AND version on an AMD EPYC 9754 at v2, one thread, K keys
// of 11 blocks in groups of 256 (sdith/aes_lanes_testing.h):
// 460,800 S-boxes prove in 0.38 s and verify in 0.07 s with 1.0 GB,
// and 1,843,200 S-boxes in 1.9 s and
// 0.44 s with 3.0 GB. sigpop/aes.h's encoding with a leading axis over the
// keys (cells for an S-box's input and inverse, the inverse's bits, the
// linear layers as equalities in the GKR circuit; measured here before it
// was replaced) took 1.5 s and 0.43 s for 460,800 S-boxes with 24.5 GB and
// a compile time that grew faster than the count (15 s at 115,200 S-boxes,
// 94 s at 460,800): about 3.3 us and 53 KB per S-box against 1.0 us and 2
// KB here. Groups of 64 to 1024 keys prove alike; smaller groups compile
// faster (their predicates share templates).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_AES_LANES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_AES_LANES_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/sbox_circuit.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::sigpop {

template <class F>
struct AesLanes {
  using Bits = Expr<F, Bit>;

  // An expression as the circuit's bit type.
  struct Wire {
    Bits e;
    Wire() = default;
    explicit Wire(Bits x) : e(std::move(x)) {}
    Wire operator^(const Wire &o) const { return Wire(Bits(e + o.e)); }
  };

  // The constant bits V (one per coordinate of SHAPE, in order).
  static Bits constant(const Domain<F> &h, const std::vector<uint8_t> &v,
                       Shape shape) {
    std::vector<uint64_t> w(v.begin(), v.end());
    return h.constant(Bit{}, std::move(w), std::move(shape));
  }
  // The bytes BYTES[a] broadcast over K keys: Bit [|BYTES|, 8, K].
  static Bits byte_planes(const Domain<F> &h, const std::vector<uint8_t> &bytes,
                          size_t K) {
    std::vector<uint8_t> v(bytes.size() * 8 * K);
    for (size_t a = 0; a < bytes.size(); ++a)
      for (unsigned j = 0; j < 8; ++j)
        for (size_t k = 0; k < K; ++k)
          v[(a * 8 + j) * K + k] = (bytes[a] >> j) & 1;
    return constant(h, v, Shape{bytes.size(), 8, K});
  }
  // Per-key bytes, BYTES[k][a] for a < W: Bit [W, 8, K] (a host layout
  // helper for constants and witnesses).
  template <class Get>
  static std::vector<uint8_t> key_last(size_t W, size_t K, Get get) {
    std::vector<uint8_t> v(W * 8 * K);
    for (size_t k = 0; k < K; ++k)
      for (size_t a = 0; a < W; ++a) {
        const uint8_t byte = get(k, a);
        for (unsigned j = 0; j < 8; ++j)
          v[(a * 8 + j) * K + k] = (byte >> j) & 1;
      }
    return v;
  }

  // PLANES ([B, K] each) as [B, |PLANES|, K].
  template <size_t N>
  static Bits stack(const std::array<Wire, N> &planes, size_t B, size_t K) {
    Bits out = planes[0].e.reshape({B, 1, K});
    for (size_t i = 1; i < N; ++i)
      out = out.concat(planes[i].e.reshape({B, 1, K}), 1);
    return out;
  }
  template <size_t N>
  static std::array<Wire, N> unstack(const Bits &x, size_t B, size_t K) {
    std::array<Wire, N> out;
    for (size_t i = 0; i < N; ++i)
      out[i] = Wire(x.slice(i, i + 1, 1).reshape({B, K}));
    return out;
  }

  // The S-boxes of the bytes X ([B, 8, K], expressions of committed bits):
  // commits the layers' products NAME.p1 .. NAME.p6 and returns the output
  // bytes, [B, 8, K].
  static Bits sbox(Domain<F> &h, const std::string &name, const Bits &x) {
    const size_t B = x.dims().at(0), K = x.dims().at(2);
    SboxCircuit<Wire> c;
    c.top(unstack<8>(x, B, K));
    std::array<Wire, 9> a1, b1;
    c.ops1(a1, b1);
    // The first layer, with the linear terms of q1, q4, q6 and q9.
    std::array<Wire, 9> z;
    const Wire zero(constant(h, std::vector<uint8_t>(B * K, 0), Shape{B, K}));
    for (auto &w : z) w = zero;
    z[0] = c.t[14];
    z[2] = c.t[24] ^ c.t[14];
    z[3] = c.t[26];
    z[5] = c.t[26] ^ c.t[25];
    const Bits p1 = h.priv(name + ".p1", (stack(a1, B, K) & stack(b1, B, K)) +
                                             stack(z, B, K));
    // q = product + z; the circuit's m values from them.
    const auto q = unstack<9>(p1, B, K);
    auto &m = c.m;
    m[2] = q[1];
    m[7] = q[4];
    m[11] = q[6];
    m[12] = q[7];
    m[14] = q[8];
    m[13] = m[12] ^ m[11];
    m[15] = m[14] ^ m[11];
    m[20] = q[0] ^ m[2] ^ m[13];           // m3 + m2 + m13
    m[21] = q[2] ^ q[0] ^ m[15];           // m5 + t24 + m15
    m[22] = q[3] ^ m[7] ^ m[13];           // m8 + m7 + m13
    m[23] = q[5] ^ q[3] ^ m[15];           // m10 + m15 + t25
    c.middle([&]<size_t N>(const char *tag, const std::array<Wire, N> &a,
                           const std::array<Wire, N> &b,
                           const std::array<Wire, N> &z) {
      const Bits p = h.priv(name + "." + tag,
                            (stack(a, B, K) & stack(b, B, K)) + stack(z, B, K));
      return unstack<N>(p, B, K);
    });
    std::array<Wire, 18> a6, b6;
    c.ops6(a6, b6);
    const Bits p6 = h.priv(name + ".p6", stack(a6, B, K) & stack(b6, B, K));
    const auto s = c.out(unstack<18>(p6, B, K),
                         [](const Wire &w) { return Wire(Bits(~w.e)); });
    return stack(s, B, K);
  }

  // xtime of the bytes A ([.., 8, K], the bits on axis AXIS).
  static Bits xtime(const Bits &a, size_t axis) {
    auto bit = [&](size_t i) { return Bits(a.slice(i, i + 1, axis)); };
    const Bits top = bit(7);
    Bits out = top;
    out = out.concat(Bits(bit(0) + top), axis);
    out = out.concat(bit(1), axis);
    out = out.concat(Bits(bit(2) + top), axis);
    out = out.concat(Bits(bit(3) + top), axis);
    out = out.concat(bit(4), axis);
    out = out.concat(bit(5), axis);
    out = out.concat(bit(6), axis);
    return out;
  }
  // ShiftRows of a state [16, 8, K]: byte 4 c + r is byte 4 ((c + r) mod 4)
  // + r.
  static Bits shift_rows(const Bits &s) {
    std::vector<size_t> rows;
    for (unsigned c = 0; c < 4; ++c)
      for (unsigned r = 0; r < 4; ++r) rows.push_back(4 * ((c + r) % 4) + r);
    return s.reindex(rows, 0);
  }
  // MixColumns of a state [16, 8, K]: 2 p_r + 3 p_{r+1} + p_{r+2} + p_{r+3}
  // down a column.
  static Bits mix_columns(const Bits &s) {
    const size_t K = s.dims().at(2);
    const Bits a = s.reshape({4, 4, 8, K});
    const Bits b = a.rotate(-1, 1);
    const Bits out = xtime(Bits(a + b), 2) + b + a.rotate(-2, 1) +
                     a.rotate(-3, 1);
    return out.reshape({16, 8, K});
  }

  // The round keys of the keys KEY ([16, 8, K], committed bits or an
  // expression of them): KEY, then the committed NAME.rk1 .. NAME.rk10.
  static std::array<Bits, 11> schedule(Domain<F> &h, const std::string &name,
                                       const Bits &key) {
    const size_t K = key.dims().at(2);
    std::array<Bits, 11> rk;
    rk[0] = key;
    uint8_t rc = 1;
    for (unsigned i = 1; i <= 10; ++i) {
      const Bits &last = rk[i - 1];
      const Bits s = sbox(h, name + ".ks" + std::to_string(i),
                          last.reindex(std::vector<size_t>{13, 14, 15, 12}, 0));
      Bits word = last.slice(0, 4, 0) + s + byte_planes(h, {rc, 0, 0, 0}, K);
      Bits next = word;
      for (unsigned j = 4; j < 16; j += 4) {
        word = word + last.slice(j, j + 4, 0);
        next = next.concat(word, 0);
      }
      rk[i] = h.priv(name + ".rk" + std::to_string(i), next,
                     Placement::kBatch);
      rc = sigpop::aes::xtime(rc);
    }
    return rk;
  }

  // AES-128 of the blocks INPUT ([16, 8, K], one block per key) under the
  // round keys RK: the ciphertexts as an expression, [16, 8, K], of the
  // committed NAME.r<i>.p<l> and RK[10].
  static Bits encrypt(Domain<F> &h, const std::string &name,
                      const std::array<Bits, 11> &rk, const Bits &input) {
    Bits x = input + rk[0];
    for (unsigned i = 1; i <= 10; ++i) {
      const Bits s = shift_rows(sbox(h, name + ".r" + std::to_string(i), x));
      x = (i == 10 ? s : mix_columns(s)) + rk[i];
    }
    return x;
  }
};

}  // namespace proofs::gordiehowe::examples::sigpop

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_AES_LANES_H_
