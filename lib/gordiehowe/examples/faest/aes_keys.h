// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: AES-128 (FIPS 197) under many private keys, a few blocks per
// key, in a binary domain: the PRG of FAEST's GGM tree, leaf commitments
// and seed expansion, where every tree node is its own key.
//
// faest.h no longer uses this form: its ciphers run bit-sliced
// (sigpop/aes_lanes.h). This header is kept as the measured alternative on
// cells; faest_lab.cc's aes command measures it on its own.
//
// A byte of AES is an element of GF(2^8) = GF(2)[X] / (X^8 + X^4 + X^3 + X
// + 1), and e is the embedding of GF(2^8) in the domain's field F
// (sigpop/common.h's Embedding). Every byte of the cipher is a value of F in
// e(GF(2^8)); ShiftRows, MixColumns and AddRoundKey are linear over
// GF(2^8), so they are linear maps of such values with constant
// coefficients. Only SubBytes's affine map is not: it is linear over GF(2).
//
// For every S-box the prover commits
//   - the inverse y of its input and t = A y, the linear part of SubBytes's
//     affine map at y (the S-box's output is s = t + 63), as cells of F's
//     designated subfield GF(2^16), and
//   - the eight bits b of y.
// The S-box's input x is not committed: it is an affine expression of
// committed cells (the previous round's outputs through ShiftRows and
// MixColumns, plus a round-key cell; in round 1 the plaintext plus the
// key). Four predicates state the S-box:
//
//   x^2 y = x,  x y^2 = y       two batches over the subfield
//   y = sum_j b_j e(X^j)        the GKR circuit
//   t = sum_j b_j e(A X^j)      the GKR circuit
//
// Soundness. b is a Bit value, so the third predicate puts y in e(GF(2^8))
// and makes b the bits of e^-1(y), and the fourth makes t = e(A e^-1(y)).
// The first two predicates hold in F: for x != 0 the first gives y = 1 / x,
// so x = 1 / y lies in e(GF(2^8)) as well; for x = 0 the second gives y =
// 0, the S-box's convention. So every x lies in e(GF(2^8)) and t + e(63) =
// e(SubBytes(e^-1(x))), whatever the cells that x reads hold. The round
// keys 1 to 10 are committed cells, each defined from the previous key and
// the schedule's four S-boxes by an equality in the circuit. The first key
// word with a byte outside e(GF(2^8)) puts the same byte of key 1 outside
// it (the two differ by S-box outputs or by the word before, which lie
// inside), and so the second round's x, which the predicates refuse; with
// the key inside, a plaintext byte outside does the same to the first
// round's x. MixColumns fixes a column of equal bytes, so the constant 63
// of the outputs that a round reads adds e(63) to each of the next inputs.
//
// Against sigpop/aes.h (the same content, with x a committed cell tied to
// forty bits in the circuit): the cost per S-box is again 40 committed
// bits and two products of degree 3, but 18 terms of the circuit instead
// of about 50, since x never meets a bit. One equality y + g t = sum_j b_j
// (e(X^j) + g e(A X^j)), g the generator of F, states both links in 10
// terms, but its coefficients leave the subfield and the circuit's prover
// and verifier were measured slower with it (1.4 against 1.05 and 0.73
// against 0.42 microseconds per S-box on an EPYC 9754; faest_lab.cc).
//
// The gadget declares its committed values as private inputs; assign fills
// them from the keys and the plaintext blocks (table lookups indexed by
// secret bytes, which is not constant time).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_AES_KEYS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_AES_KEYS_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::faest {

template <class F>
struct AesKeys {
  using E = typename F::Elt;
  using Val = Expr<F, Field>;
  using Bits = Expr<F, Bit>;
  using Cell = Subfield<>;
  using CellRef = Ref<F, Cell, Committed>;
  using BitRef = Ref<F, Bit, Committed>;
  using Block = sigpop::aes::Block;

  size_t keys = 0, blocks = 0;
  CellRef rk;      // round keys 1..10, [K, 10, 16]
  CellRef ky, ks;  // the schedule's inverses y and t = A y, [K, 10, 4]
  BitRef kb;       // the bits of ky, [K, 10, 4, 8]
  CellRef y, s;    // the rounds' inverses y and t = A y, [K, B, 10, 16]
  BitRef b;        // the bits of y, [K, B, 10, 16, 8]
  Val ct;          // the ciphertexts' values, [K, B, 16]

  // The linear part of SubBytes's affine map on a byte.
  static constexpr uint8_t affine_linear(uint8_t v) {
    return sigpop::aes::affine(v) ^ 0x63;
  }

  AesKeys() = default;
  // AES-128 of the blocks INPUTS ([K, B, 16]) under the keys KEY ([K, 16]),
  // both affine expressions of committed cells of domain H, as the values
  // NAME.*. K256 is the embedding of the AES field.
  AesKeys(Domain<F> &h, const std::string &name,
          const sigpop::Embedding<F> &k256, const Val &key, const Val &inputs)
      : keys(inputs.dims().at(0)), blocks(inputs.dims().at(1)) {
    const F &f = h.field();
    const size_t K = keys, B = blocks;
    if (key.dims() != std::vector<size_t>{K, 16} || inputs.dims().at(2) != 16)
      throw std::runtime_error("aes_keys: the shapes of the keys and blocks");
    rk = h.priv(Cell{}, name + ".rk", Shape{K, 10, 16});
    ky = h.priv(Cell{}, name + ".ky", Shape{K, 10, 4});
    ks = h.priv(Cell{}, name + ".ks", Shape{K, 10, 4});
    kb = h.priv(Bit{}, name + ".kb", Shape{K, 10, 4, 8});
    y = h.priv(Cell{}, name + ".y", Shape{K, B, 10, 16});
    s = h.priv(Cell{}, name + ".s", Shape{K, B, 10, 16});
    b = h.priv(Bit{}, name + ".b", Shape{K, B, 10, 16, 8});

    // e(X^j) is root^j; e(A X^j) for the linear parts, and e(63).
    std::vector<E> alpha(8);
    for (unsigned j = 0; j < 8; ++j)
      alpha[j] = k256.embed[affine_linear(uint8_t(1u << j))];
    const E c63 = k256.embed[0x63];
    const Placement link = Placement::kCircuit;
    auto sbox = [&](const std::string &nm, const Val &x, const CellRef &yc,
                    const CellRef &tc, const BitRef &bits, size_t axis) {
      const Val yv = Val(yc);
      assert_zero(x * x * yv - x, nm + ".inverse.x").pin(Placement::kBatch);
      assert_zero(x * yv * yv - yv, nm + ".inverse.y").pin(Placement::kBatch);
      assert_zero(yv - Bits(bits).from_digits(k256.root), nm + ".bits")
          .pin(link);
      assert_zero(Val(tc) - (Val(bits) * h.constant(alpha, Shape{8})).sum(axis),
                  nm + ".linear")
          .pin(link);
    };

    // The schedule. Round r + 1 reads RotWord of the last word of key r
    // (key 0 is KEY) and defines key r + 1: w_0 = k[0:4] + S + rc, w_j =
    // w_{j-1} + k[4j:4j+4].
    const Val rkv = Val(rk);
    const Val prev = key.reshape({K, 1, 16}).concat(rkv.slice(0, 9, 1), 1);
    sbox(name + ".schedule",
         prev.reindex(std::vector<size_t>{13, 14, 15, 12}, 2), ky, ks, kb, 3);
    // The constants of key r + 1's first word: 63 of each S-box output, and
    // the round constant in its first byte.
    std::vector<E> rc(160, f.zero());
    uint8_t c = 1;
    for (unsigned r = 0; r < 10; ++r) {
      for (unsigned j = 0; j < 4; ++j) rc[16 * r + j] = c63;
      f.add(rc[16 * r], k256.embed[c]);
      c = sigpop::aes::xtime(c);
    }
    assert_zero(rkv - prev - Val(ks).concat(rkv.slice(0, 12, 2), 2) -
                    h.constant(rc, Shape{10, 16}),
                name + ".keys")
        .pin(link);

    // The rounds. ShiftRows: byte 4 c + r is row r of column c.
    std::vector<size_t> rows;
    for (unsigned col = 0; col < 4; ++col)
      for (unsigned r = 0; r < 4; ++r)
        rows.push_back(4 * ((col + r) % 4) + r);
    const Val sv = Val(s);
    // MixColumns of ShiftRows of the outputs of rounds 1..9: 2 p_r + 3
    // p_{r+1} + p_{r+2} + p_{r+3} down a column.
    const Val p =
        sv.slice(0, 9, 2).reindex(rows, 3).reshape({K, B, 9, 4, 4});
    const Val mixed = k256.embed[2] * p + k256.embed[3] * p.rotate(-1, 4) +
                      p.rotate(-2, 4) + p.rotate(-3, 4);
    const Val first = (inputs + key.reshape({K, 1, 16})).reshape({K, B, 1, 16});
    const Val later = mixed.reshape({K, B, 9, 16}) +
                      rkv.slice(0, 9, 1).reshape({K, 1, 9, 16}) +
                      h.constant(std::vector<E>{c63}, Shape{1});
    sbox(name + ".rounds", first.concat(later, 2), y, s, b, 4);

    // The ciphertexts: ShiftRows of round 10's outputs, and key 10.
    ct = sv.slice(9, 10, 2).reshape({K, B, 16}).reindex(rows, 2) +
         rkv.slice(9, 10, 1).reshape({K, 1, 16}) +
         h.constant(std::vector<E>{c63}, Shape{1});
  }

  // The gadget's committed values for the keys KEY (K of them) and the
  // blocks IN (B per key, key after key), set in W; the ciphertexts, in
  // the blocks' order, are returned.
  template <class Assignment>
  std::vector<Block> assign(Assignment &w, const F &f,
                            const sigpop::Embedding<F> &k256,
                            const std::vector<Block> &key,
                            const std::vector<Block> &in) const {
    const size_t K = keys, B = blocks;
    if (key.size() != K || in.size() != K * B)
      throw std::runtime_error("aes_keys: the host's keys and blocks");
    const auto &inv = sigpop::aes::inverses();
    std::vector<E> vrk(K * 160), vky(K * 40), vks(K * 40), vkb(K * 320);
    std::vector<E> vy(K * B * 160), vs(K * B * 160), vb(K * B * 1280);
    std::vector<Block> out(K * B);
    auto put_bits = [&](std::vector<E> &dst, size_t at, uint8_t v) {
      for (unsigned j = 0; j < 8; ++j)
        dst[8 * at + j] = (v >> j) & 1 ? f.one() : f.zero();
    };
    for (size_t k = 0; k < K; ++k) {
      std::array<Block, 11> keys11;
      keys11[0] = key[k];
      uint8_t c = 1;
      for (unsigned r = 0; r < 10; ++r) {
        const Block &last = keys11[r];
        Block &next = keys11[r + 1];
        for (unsigned j = 0; j < 4; ++j) {
          const uint8_t x = last[12 + (j + 1) % 4], yi = inv[x];
          const uint8_t si = sigpop::aes::affine(yi);
          const size_t at = (k * 10 + r) * 4 + j;
          vky[at] = k256.embed[yi];
          vks[at] = k256.embed[si ^ 0x63];
          put_bits(vkb, at, yi);
          next[j] = last[j] ^ si ^ (j ? 0 : c);
        }
        for (unsigned i = 4; i < 16; ++i) next[i] = last[i] ^ next[i - 4];
        for (unsigned i = 0; i < 16; ++i)
          vrk[(k * 10 + r) * 16 + i] = k256.embed[next[i]];
        c = sigpop::aes::xtime(c);
      }
      for (size_t blk = 0; blk < B; ++blk) {
        Block st = in[k * B + blk];
        for (unsigned j = 0; j < 16; ++j) st[j] ^= keys11[0][j];
        for (unsigned r = 0; r < 10; ++r) {
          Block t;
          for (unsigned j = 0; j < 16; ++j) {
            const uint8_t yi = inv[st[j]], si = sigpop::aes::affine(yi);
            const size_t at = ((k * B + blk) * 10 + r) * 16 + j;
            vy[at] = k256.embed[yi];
            vs[at] = k256.embed[si ^ 0x63];
            put_bits(vb, at, yi);
            st[j] = si;
          }
          for (unsigned col = 0; col < 4; ++col)
            for (unsigned row = 0; row < 4; ++row)
              t[4 * col + row] = st[4 * ((col + row) % 4) + row];
          st = t;
          if (r != 9) {
            for (unsigned col = 0; col < 4; ++col) {
              const uint8_t *q = &t[4 * col];
              const uint8_t sum = q[0] ^ q[1] ^ q[2] ^ q[3];
              for (unsigned row = 0; row < 4; ++row)
                st[4 * col + row] =
                    q[row] ^ sum ^ sigpop::aes::xtime(q[row] ^ q[(row + 1) % 4]);
            }
          }
          for (unsigned j = 0; j < 16; ++j) st[j] ^= keys11[r + 1][j];
        }
        out[k * B + blk] = st;
      }
    }
    w.set(rk, vrk);
    w.set(ky, vky);
    w.set(ks, vks);
    w.set(kb, vkb);
    w.set(y, vy);
    w.set(s, vs);
    w.set(b, vb);
    return out;
  }
};

}  // namespace proofs::gordiehowe::examples::faest

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_AES_KEYS_H_
