// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: AES-128 (FIPS 197) in a binary domain, for the signatures
// whose verifiers key AES with a value the proof hides.
//
// A byte of AES is an element of GF(2^8) = GF(2)[X] / (X^8 + X^4 + X^3 + X
// + 1). The domain's field F contains GF(2^8), and a root of the AES
// polynomial in F identifies the two (sigpop/common.h's Embedding), so a
// byte is also a value of F.
//
// For every S-box the prover commits
//   - its input x and the inverse y of x as cells of F's designated
//     subfield GF(2^16), which the commitment packs, and
//   - the eight bits of y.
// Two predicates of degree 3 on the cells alone state
//
//   x^2 y = x   and   x y^2 = y:
//
// for x != 0 the first gives y = 1 / x, and for x = 0 the second gives
// y = 0, the S-box's convention. They are two batches over the subfield
// whose operands are the cells themselves. Two equalities, in the GKR
// circuit, tie the cells to the bits: y is the value of its bits, and x is
// the value the cipher computes from earlier bits. ShiftRows, MixColumns
// and AddRoundKey are linear over GF(2^8) and SubBytes's affine map is
// linear over GF(2), so that value is an affine expression of the bits of
// four inverses and of a round key. The round keys are committed bits.
// Every x therefore lies in GF(2^8), and so does every y.
//
// The cost per S-box is 40 committed bits, two products of degree 3 on
// cells and about fifty terms of the circuit. Measured on MAYO-2's 172
// blocks at v2 (one thread, Apple M2 Pro), against the alternatives:
//
//   this form                                             61 ms to prove
//   the inverse's bits alone, products of affine           84 ms
//     expressions of them (research/faest-owf's gadget;
//     the compiler places the products in the circuit,
//     which evaluates each operand)
//   the same equations bit by bit in a bit-sliced batch    99 ms, and
//     (sixteen predicates of about 32 monomials)             minutes to
//                                                            compile
//   cells alone, the bits read as bit views of the cells  141 ms
//   the equalities as affine rows instead of the circuit  407 ms
//
// Affine rows cost microseconds each and suit hundreds of rows; tens of
// thousands belong in a batch or the circuit. A lookup per S-box is not
// available: assert_in needs an odd characteristic. (FAEST v2 commits less
// per S-box at degree 3 by a norm argument; docs/signature-pop.md lists it
// as an ablation.)
//
// A sixth form came later and beats all of these: aes_lanes.h's bit-sliced
// cipher, whose S-box is a depth-16 circuit of 34 AND gates with every
// product in the Keccak batch's x y + z kernel and nothing in the circuit.
// MAYO-2 proves in 29 ms with it (same machine), and MAYO moved to it, so
// no scheme uses Aes128 below any more. It stays as the measured cell
// form; this header's helpers (repeated, constant_bytes_expr, bits_bytes)
// are still in use.
//
// The cells and bits are advice that the prover computes from the
// committed value the key and the blocks derive from (Aes128::Host). The
// advice is computed with table lookups indexed by secret bytes, which is
// not constant time.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_AES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_AES_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <mutex>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::sigpop {

// The bytes of bits (field elements 0 and 1), eight per byte, least
// significant first.
template <class F>
ByteVec bits_bytes(const F &f, const std::vector<typename F::Elt> &bits) {
  ByteVec out(bits.size() / 8, 0);
  for (size_t i = 0; i < out.size(); ++i)
    for (unsigned b = 0; b < 8; ++b)
      out[i] |= uint8_t((bits[8 * i + b] == f.one() ? 1u : 0u) << b);
  return out;
}

// The constant bytes B as Bits of shape SHAPE in domain H.
template <class F>
Expr<F, Bit> constant_bytes_expr(const Domain<F> &h, const ByteVec &b,
                                 Shape shape) {
  return lib::keccak::constant_input(h, lib::keccak::constant_bytes(b),
                                     std::move(shape));
}

// X, of N coordinates, repeated COUNT times along a new leading axis, flat.
template <class F, class T>
auto repeated(const Expr<F, T> &x, size_t count) {
  const size_t n = x.size();
  std::vector<size_t> idx(count * n);
  for (size_t i = 0; i < idx.size(); ++i) idx[i] = i % n;
  return x.flat().reindex(idx);
}

template <class F>
struct Aes128 {
  using E = typename F::Elt;
  using Bits = Expr<F, Bit>;
  using Val = Expr<F, Field>;
  using Cell = Subfield<>;
  using Columns = std::array<uint8_t, 16>;

  // The host's view of one batch: the key and the input blocks, computed
  // from the bytes of the committed value the batch depends on.
  struct Inputs {
    aes::Block key;
    std::vector<aes::Block> blocks;
  };
  using Host = std::function<Inputs(const ByteVec &)>;

  // The linear part of SubBytes's affine map on a byte.
  static constexpr uint8_t affine_linear(uint8_t b) {
    return aes::affine(b) ^ 0x63;
  }

  // The bits V, [COUNT, WIDTH], through the GF(2)-linear map that sends
  // bit j to the byte COLUMN[j], as the bits of the image bytes plus the
  // constant byte ADD, [COUNT, 8]. Output bit l is the sum of the bits j
  // with bit l of COLUMN[j] set: a sum of at most WIDTH index maps of V
  // extended by a zero bit at index WIDTH (an index map and + keep the
  // expression affine, which a gate on a constant would not).
  static Bits bit_map(const Domain<F> &h, const Bits &v, const Columns &column,
                      uint8_t add) {
    const size_t count = v.dims().at(0), width = v.dims().at(1);
    const Bits zero =
        constant_bytes_expr(h, ByteVec(count, 0), {count, 8}).slice(0, 1, 1);
    const Bits wide = v.concat(zero, 1);  // [COUNT, WIDTH + 1]
    Bits out = constant_bytes_expr(h, ByteVec(count, add), {count, 8});
    for (unsigned t = 0; t < width; ++t) {
      std::vector<size_t> idx(8, width);
      bool any = false;
      for (unsigned l = 0; l < 8; ++l) {
        unsigned seen = 0;
        for (unsigned j = 0; j < width; ++j)
          if ((column[j] >> l) & 1) {
            if (seen == t) {
              idx[l] = j;
              any = true;
            }
            ++seen;
          }
      }
      if (any) out = out + wide.reindex(idx, 1);
    }
    return out;
  }
  // The values (elements of GF(2^8) in F) of the bits V, [COUNT, WIDTH],
  // through the same kind of map: sum_j v_j embed(COLUMN[j]) + embed(ADD),
  // [COUNT].
  static Val value_map(const Domain<F> &h, const Embedding<F> &k256,
                       const Bits &v, const Columns &column, uint8_t add) {
    const size_t count = v.dims().at(0), width = v.dims().at(1);
    std::vector<E> w(width);
    for (unsigned j = 0; j < width; ++j) w[j] = k256.embed[column[j]];
    return (Val(v) * h.constant(w, Shape{width})).sum(1) +
           h.constant(std::vector<E>(count, k256.embed[add]), Shape{count});
  }
  // X scaled by the byte C, coordinate by coordinate.
  static Val scaled(const Domain<F> &h, const Embedding<F> &k256, const Val &x,
                    uint8_t c) {
    return x * h.constant(std::vector<E>(x.size(), k256.embed[c]),
                          Shape(x.dims()));
  }

  // AES-128 of the N blocks INPUTS ([N, 16, 8], AES bits) under the key
  // KEY ([16, 8]), both expressions of committed Bits of domain H, as the
  // values NAME.*: the ciphertexts' bits, [N, 16, 8]. SRC is the committed
  // value from whose bytes HOST computes the key and the blocks (the
  // advice's dependency); HOST must agree with KEY and INPUTS, or an honest
  // prover fails. K256 is the embedding of the AES field.
  template <class PS>
  static Bits encrypt(Domain<F> &h, const std::string &name,
                      const Embedding<F> &k256, Ref<F, Bit, PS> src,
                      Host host, const Bits &key, const Bits &inputs) {
    const F *pf = &h.field();
    const F &f = *pf;
    const size_t n = inputs.dims().at(0);
    const size_t total = 40 + 160 * n;
    const Embedding<F> emb = k256;
    // Bit j of a byte, j < 8, is the coefficient of X^j.
    Columns beta{}, sbox{};
    for (unsigned j = 0; j < 8; ++j) {
      beta[j] = uint8_t(1u << j);
      sbox[j] = affine_linear(beta[j]);
    }

    auto cells = [emb](const ByteVec &b) {
      std::vector<E> out(b.size());
      for (size_t i = 0; i < b.size(); ++i) out[i] = emb.embed[b[i]];
      return out;
    };
    // The four advice values share one trace per dependency value.
    struct Memo {
      std::mutex mu;
      ByteVec src;
      bool have = false;
      aes::Trace trace;
      std::array<aes::Block, 11> rk;
    };
    const auto memo = std::make_shared<Memo>();
    auto run = [pf, host, n, memo](const std::vector<E> &bits,
                                   std::array<aes::Block, 11> *rk) {
      const ByteVec src_bytes = bits_bytes(*pf, bits);
      std::lock_guard<std::mutex> lock(memo->mu);
      if (!memo->have || memo->src != src_bytes) {
        const Inputs in = host(src_bytes);
        if (in.blocks.size() != n)
          throw std::runtime_error("aes: the host's block count");
        memo->trace = aes::trace(in.key, in.blocks, &memo->rk);
        memo->src = src_bytes;
        memo->have = true;
      }
      if (rk != nullptr) *rk = memo->rk;
      return memo->trace;
    };
    // Every S-box's input and inverse as cells, and the inverse's bits:
    // the schedule's forty, then round r's 16 n, block after block.
    const auto xc = h.priv(Cell{}, name + ".x", Shape{total}, depends_on(src),
                           [run, cells](const std::vector<E> &bits) {
                             return cells(run(bits, nullptr).x);
                           });
    const auto yc = h.priv(Cell{}, name + ".y", Shape{total}, depends_on(src),
                           [run, cells](const std::vector<E> &bits) {
                             return cells(run(bits, nullptr).y);
                           });
    const auto yb = h.priv(Bit{}, name + ".y.bits", Shape{total, 8},
                           depends_on(src),
                           [run, pf](const std::vector<E> &bits) {
                             return byte_bits(*pf, run(bits, nullptr).y);
                           });
    // Round keys 1..10, as bits.
    const auto kb = h.priv(Bit{}, name + ".keys", Shape{160, 8},
                           depends_on(src),
                           [run, pf](const std::vector<E> &bits) {
                             std::array<aes::Block, 11> rk;
                             run(bits, &rk);
                             ByteVec all;
                             for (unsigned r = 1; r <= 10; ++r)
                               all.insert(all.end(), rk[r].begin(),
                                          rk[r].end());
                             return byte_bits(*pf, all);
                           });
    const Val x = Val(xc), y = Val(yc);
    assert_zero(x * x * y - x, name + ".inverse.x").pin(Placement::kBatch);
    assert_zero(x * y * y - y, name + ".inverse.y").pin(Placement::kBatch);
    const Placement link = Placement::kCircuit;
    const Bits yv = Bits(yb);
    assert_zero(y - yv.from_digits(k256.root), name + ".inverse.bits").pin(link);

    // The S-boxes' outputs as values, from the inverses' bits.
    const Val sub = value_map(h, k256, yv, sbox, 0x63);  // [total]

    // The round keys as values: round 0 from the key's bits.
    std::array<Val, 11> keys;
    keys[0] = key.reshape({16, 8}).from_digits(k256.root);
    const Val kval = Bits(kb).from_digits(k256.root);  // [160]
    for (unsigned i = 1; i <= 10; ++i)
      keys[i] = kval.slice(16 * (i - 1), 16 * i);

    // The expressions the committed inputs equal, in the cells' order.
    // The schedule: round i reads RotWord of the last word of key i,
    const std::vector<size_t> rot{13, 14, 15, 12};
    Val want = keys[0].reindex(rot);
    for (unsigned i = 1; i < 10; ++i)
      want = want.concat(keys[i].reindex(rot));
    // and defines key i + 1: w_0 = k[0:4] + S + rc, w_j = w_{j-1} +
    // k[4j:4j+4].
    uint8_t rc = 1;
    for (unsigned i = 0; i < 10; ++i) {
      Val word = keys[i].slice(0, 4) + sub.slice(4 * i, 4 * i + 4) +
                 h.constant(std::vector<E>{k256.embed[rc], f.zero(), f.zero(),
                                           f.zero()},
                            Shape{4});
      Val next = word;
      for (unsigned j = 4; j < 16; j += 4) {
        word = word + keys[i].slice(j, j + 4);
        next = next.concat(word);
      }
      assert_zero(keys[i + 1] - next, name + ".key" + std::to_string(i + 1))
          .pin(link);
      rc = aes::xtime(rc);
    }
    // The rounds. ShiftRows: byte 4 c + r is row r of column c.
    std::vector<size_t> rows;
    for (unsigned c = 0; c < 4; ++c)
      for (unsigned r = 0; r < 4; ++r) rows.push_back(4 * ((c + r) % 4) + r);
    auto round_key = [&](unsigned i) {
      return repeated(keys[i], n).reshape({n, 16});
    };
    Val state = inputs.from_digits(k256.root) + round_key(0);  // [N, 16]
    for (unsigned i = 0; i < 10; ++i) {
      want = want.concat(state.flat());
      if (i == 9) break;
      const Val s = sub.slice(40 + 16 * n * i, 40 + 16 * n * (i + 1))
                        .reshape({n, 16});
      // MixColumns of ShiftRows: 2 p_r + 3 p_{r+1} + p_{r+2} + p_{r+3} down
      // a column.
      const Val c = s.reindex(rows, 1).reshape({n, 4, 4});
      const Val mixed = scaled(h, k256, c, 2) +
                        scaled(h, k256, c.rotate(-1, 2), 3) + c.rotate(-2, 2) +
                        c.rotate(-3, 2);
      state = mixed.reshape({n, 16}) + round_key(i + 1);
    }
    assert_zero(x - want, name + ".inputs").pin(link);

    // The ciphertexts' bits: SubBytes of round 10's inverses, ShiftRows,
    // and key 10.
    const Bits y10 = yv.slice(40 + 16 * n * 9, total);  // [16 n, 8]
    const Bits s10 = bit_map(h, y10, sbox, 0x63).reshape({n, 16, 8});
    const Bits k10 = Bits(kb).slice(144, 160);  // [16, 8]
    return s10.reindex(rows, 1) + repeated(k10, n).reshape({n, 16, 8});
  }
};

}  // namespace proofs::gordiehowe::examples::sigpop

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_AES_H_
