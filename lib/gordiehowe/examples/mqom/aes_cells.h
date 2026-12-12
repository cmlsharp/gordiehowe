// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: AES-128 (FIPS 197) under many private keys in a binary
// domain, on cells alone, for MQOM's GGM trees, seed commitments and seed
// expansions: K keys and B blocks, block b encrypted under key key_of[b].
//
// sigpop/aes.h commits the bits of every S-box's inverse and ties them to
// cells in the GKR circuit, about fifty circuit terms an S-box. That form,
// vectorized over keys, was measured first on one of MQOM's seventeen
// repetitions (245,920 S-boxes; AMD EPYC 9754, one thread, v2): 13.5 GB of
// compiler memory and 38 s of compile time per repetition, both in the
// circuit's terms, against 1.9 GB and 7.6 s for the form below, at the
// same proving time (about 0.9 s a repetition). So here no interior S-box
// touches the circuit. A byte is an element of GF(2^8) =
// GF(2)[X] / (X^8 + X^4 + X^3 + X + 1) inside the domain's field F
// (sigpop::Embedding), and for every S-box the prover commits cells of F's
// designated subfield GF(2^16):
//
//   y = c_0     the inverse of the S-box's input x (0 for 0);
//   c_1 .. c_J  a Frobenius chain, c_j = c_{j-1}^(2^e_j);
//   s           the S-box's output.
//
// The input x is not committed. It is an affine view of other cells: a
// key byte plus a block byte in round 0, MixColumns and ShiftRows of four
// outputs s plus a round-key byte later, and RotWord of a round key in the
// schedule. Four batched predicates over the cells state, per S-box,
//
//   x^2 y = x,  x y^2 = y            y = x^-1, or x = y = 0;
//   c_j = c_{j-1}^(2^e_j)            c_j = y^(2^f_j), f_j = e_1 + .. + e_j;
//   s = 63 + sum_k lambda_k y^(2^k)  with y^(2^k) = c_j^(2^(k - f_j)) for
//                                    the last j with f_j <= k.
//
// SubBytes's affine map is linear over GF(2), so on GF(2^8) it is the
// linearized polynomial sum_k lambda_k y^(2^k) (plus 63); the lambda_k are
// solved from the map on a basis and checked on all 256 bytes when the
// gadget is built. The round keys 1..10 are committed cells, and the
// schedule's recursion (round key i + 1 is an affine function of round key
// i and of four outputs s) is an equality in the GKR circuit, which
// therefore reads the round keys and the schedule's forty outputs per key
// and nothing else of the cipher.
//
// Soundness. Suppose the key and block cells the caller passes are
// elements of GF(2^8) (the caller's obligation: here they are tied to
// committed bits or are outputs of this gadget). By induction over the
// schedule and the rounds every x is in GF(2^8): it is a GF(2^8)-linear
// combination of earlier outputs, round keys and inputs. Then the first
// two predicates give y = x^-1 or x = y = 0, so y is in GF(2^8); the chain
// gives c_j = y^(2^f_j); and the last predicate gives s = S(x), in
// GF(2^8). Without the hypothesis the predicates still hold over GF(2^16)
// but mean nothing, which is why the caller must establish it for every
// input whose value matters.
//
// The steps e_j trade cells for degree. Measured on the same repetition:
// {2, 2, 2} (five cells an S-box, degrees 4 and 2) proves in 0.90 s;
// {3, 3} (four cells, degrees 8 and 4) in 0.95 s; {4} (three cells,
// degrees 16 and 8) is refused at v2, whose per-round target a batch of
// degree 16 misses.
//
// The advice is computed with table lookups indexed by secret bytes, which
// is not constant time.
//
// mqom.h no longer uses AesCells: the bit-sliced sigpop/aes_lanes.h proves
// the same ciphers in less than half the time. The gadget stays as the
// measured cell form; Unembed below is still in use.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MQOM_AES_CELLS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MQOM_AES_CELLS_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <mutex>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/aes.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::mqom {

// The inverse of an embedding of GF(2^8): the byte of an element of F (0
// for an element outside the image, which an honest run does not meet).
template <class F>
struct Unembed {
  using E = typename F::Elt;
  using Key = std::array<uint8_t, F::kBytes>;
  const F* f;
  std::map<Key, uint8_t> byte_of;

  Unembed(const F& field, const sigpop::Embedding<F>& k256) : f(&field) {
    for (unsigned b = 0; b < 256; ++b) byte_of[key(k256.embed[b])] = uint8_t(b);
  }
  Key key(const E& x) const {
    Key k;
    f->to_bytes_field(k.data(), x);
    return k;
  }
  uint8_t operator()(const E& x) const {
    const auto it = byte_of.find(key(x));
    return it == byte_of.end() ? 0 : it->second;
  }
  sigpop::ByteVec bytes(const std::vector<E>& v) const {
    sigpop::ByteVec out(v.size());
    for (size_t i = 0; i < v.size(); ++i) out[i] = (*this)(v[i]);
    return out;
  }
};

// The coefficients lambda_k of the linear part of SubBytes's affine map as
// a linearized polynomial: affine(y) = 63 + sum_k lambda_k y^(2^k) on
// GF(2^8). Solved on the basis 1, X, .., X^7 and checked on every byte.
inline std::array<uint8_t, 8> affine_polynomial() {
  namespace aes = sigpop::aes;
  // Row j: (X^j)^(2^k) for k = 0..7, then the map's value.
  uint8_t m[8][9];
  for (unsigned j = 0; j < 8; ++j) {
    uint8_t p = uint8_t(1u << j);
    for (unsigned k = 0; k < 8; ++k) {
      m[j][k] = p;
      p = aes::mul(p, p);
    }
    m[j][8] = uint8_t(aes::affine(uint8_t(1u << j)) ^ 0x63);
  }
  for (unsigned c = 0; c < 8; ++c) {
    unsigned piv = c;
    while (piv < 8 && m[piv][c] == 0) ++piv;
    if (piv == 8) throw std::runtime_error("aes: a singular Moore matrix");
    for (unsigned q = 0; q < 9; ++q) std::swap(m[c][q], m[piv][q]);
    const uint8_t inv = aes::inverse(m[c][c]);
    for (unsigned q = 0; q < 9; ++q) m[c][q] = aes::mul(m[c][q], inv);
    for (unsigned r = 0; r < 8; ++r) {
      if (r == c || m[r][c] == 0) continue;
      const uint8_t t = m[r][c];
      for (unsigned q = 0; q < 9; ++q) m[r][q] ^= aes::mul(t, m[c][q]);
    }
  }
  std::array<uint8_t, 8> lambda;
  for (unsigned k = 0; k < 8; ++k) lambda[k] = m[k][8];
  for (unsigned y = 0; y < 256; ++y) {
    uint8_t acc = 0x63, p = uint8_t(y);
    for (unsigned k = 0; k < 8; ++k) {
      acc ^= aes::mul(lambda[k], p);
      p = aes::mul(p, p);
    }
    if (acc != aes::affine(uint8_t(y)))
      throw std::runtime_error("aes: the affine map's polynomial");
  }
  return lambda;
}

template <class F>
struct AesCells {
  using E = typename F::Elt;
  using Val = Expr<F, Field>;
  using Cell = Subfield<>;
  using ByteVec = sigpop::ByteVec;

  // Rows KEY_OF[b] of X ([K, WIDTH]) as [B, WIDTH].
  static Val per_block(const Val& x, size_t width,
                       const std::vector<size_t>& key_of) {
    std::vector<size_t> idx(key_of.size() * width);
    for (size_t b = 0; b < key_of.size(); ++b)
      for (size_t j = 0; j < width; ++j)
        idx[b * width + j] = key_of[b] * width + j;
    return x.flat().reindex(idx).reshape({key_of.size(), width});
  }
  // X scaled by the byte C, coordinate by coordinate.
  static Val scaled(const Domain<F>& h, const sigpop::Embedding<F>& k256,
                    const Val& x, uint8_t c) {
    return x *
           h.constant(std::vector<E>(x.size(), k256.embed[c]), Shape(x.dims()));
  }
  // X^(2^LOG), as a product.
  static Val power(const Val& x, unsigned log) {
    Val p = x;
    for (unsigned i = 0; i < log; ++i) p = p * p;
    return p;
  }

  // AES-128 of the blocks INPUTS ([B, 16]), block b under row KEY_OF[b] of
  // KEYS ([K, 16]), both affine views of cells of domain H whose values are
  // elements of GF(2^8) (the header's hypothesis), as the values NAME.*.
  // Returns the ciphertexts, [B, 16]: an affine view of the committed
  // cells NAME.out ([B, 16], the last round's S-box outputs) and NAME.rk.
  // STEPS is the Frobenius chain's e_1 .. e_J (their sum at most 7).
  static Val encrypt(Domain<F>& h, const std::string& name,
                     const sigpop::Embedding<F>& k256, const Val& keys,
                     const Val& inputs, const std::vector<size_t>& key_of,
                     const std::vector<unsigned>& steps) {
    namespace aes = sigpop::aes;
    const F* pf = &h.field();
    const F& f = *pf;
    const size_t nk = keys.dims().at(0), nb = inputs.dims().at(0);
    if (key_of.size() != nb) fail("aes '" + name + "': a key per block");
    for (size_t q : key_of)
      if (q >= nk) fail("aes '" + name + "': a block's key index");
    const size_t sched = 40 * nk, total = sched + 160 * nb;
    const size_t links = steps.size();
    std::vector<unsigned> frob{0};  // f_0 .. f_J
    for (unsigned e : steps) frob.push_back(frob.back() + e);
    if (frob.back() > 7) fail("aes '" + name + "': the chain's steps");
    const sigpop::Embedding<F> emb = k256;
    const auto unembed = std::make_shared<Unembed<F>>(f, k256);
    const std::array<uint8_t, 8> lambda = affine_polynomial();

    // The advice values share one trace per value of the keys and blocks.
    struct Memo {
      std::mutex mu;
      ByteVec keys, blocks;
      bool have = false;
      ByteVec y, rk;  // the inverses in the cells' order; round keys 1..10
    };
    const auto memo = std::make_shared<Memo>();
    auto run = [nk, nb, key_of, memo, unembed](const std::vector<E>& kv,
                                               const std::vector<E>& iv) {
      ByteVec kb = unembed->bytes(kv), ib = unembed->bytes(iv);
      std::lock_guard<std::mutex> lock(memo->mu);
      if (!memo->have || memo->keys != kb || memo->blocks != ib) {
        aes::Trace t;
        std::vector<std::array<aes::Block, 11>> rk(nk);
        memo->rk.clear();
        for (size_t q = 0; q < nk; ++q) {
          aes::Block key;
          for (size_t j = 0; j < 16; ++j) key[j] = kb[16 * q + j];
          rk[q] = aes::expand(key, &t);
          for (unsigned r = 1; r <= 10; ++r)
            memo->rk.insert(memo->rk.end(), rk[q][r].begin(), rk[q][r].end());
        }
        std::array<aes::Trace, 10> rounds;
        for (size_t b = 0; b < nb; ++b) {
          aes::Block in;
          for (size_t j = 0; j < 16; ++j) in[j] = ib[16 * b + j];
          aes::encrypt(rk[key_of[b]], in, &rounds);
        }
        for (const aes::Trace& r : rounds)
          t.y.insert(t.y.end(), r.y.begin(), r.y.end());
        memo->y = std::move(t.y);
        memo->keys = std::move(kb);
        memo->blocks = std::move(ib);
        memo->have = true;
      }
      return memo;
    };
    // The cells of the bytes B[LO, HI) through MAP.
    auto cells = [emb](const ByteVec& b, size_t lo, size_t hi, auto map) {
      std::vector<E> out(hi - lo);
      for (size_t i = lo; i < hi; ++i) out[i - lo] = emb.embed[map(b[i])];
      return out;
    };
    using Args = const std::vector<E>&;
    const auto deps = depends_on(keys, inputs);
    // The chain c_0 .. c_J of every S-box: the schedules' forty per key,
    // then round r's sixteen per block, r = 0..9.
    std::vector<Val> chain;
    for (size_t j = 0; j <= links; ++j) {
      const unsigned fj = frob[j];
      chain.push_back(
          Val(h.priv(Cell{}, name + ".y" + std::to_string(fj), Shape{total},
                     deps, [run, cells, total, fj](Args k, Args i) {
                       return cells(run(k, i)->y, 0, total, [fj](uint8_t y) {
                         for (unsigned q = 0; q < fj; ++q) y = aes::mul(y, y);
                         return y;
                       });
                     })));
    }
    // The outputs: the schedules', rounds 0..8, and the last round.
    auto outputs = [&](const std::string& nm, size_t lo, size_t hi) {
      return Val(h.priv(Cell{}, nm, Shape{hi - lo}, deps,
                        [run, cells, lo, hi](Args k, Args i) {
                          return cells(run(k, i)->y, lo, hi, [](uint8_t y) {
                            return aes::affine(y);
                          });
                        }));
    };
    const Val ks = outputs(name + ".ks", 0, sched);
    const Val mid = outputs(name + ".s", sched, total - 16 * nb);
    const Val last = outputs(name + ".out", total - 16 * nb, total);
    const Val rk = Val(h.priv(Cell{}, name + ".rk", Shape{nk, 160}, deps,
                              [run, cells](Args k, Args i) {
                                const auto m = run(k, i);
                                return cells(m->rk, 0, m->rk.size(),
                                             [](uint8_t b) { return b; });
                              }));

    // The round keys, [K, 16] each, and the schedule: round i reads RotWord
    // of the last word of key i and defines key i + 1 by w_0 = k[0:4] + S +
    // rc, w_j = w_{j-1} + k[4j:4j+4].
    std::array<Val, 11> rkv;
    rkv[0] = keys.reshape({nk, 16});
    for (unsigned i = 1; i <= 10; ++i)
      rkv[i] = rk.slice(16 * (i - 1), 16 * i, 1);
    const std::vector<size_t> rot{13, 14, 15, 12};
    Val x = rkv[0].reindex(rot, 1);
    for (unsigned i = 1; i < 10; ++i) x = x.concat(rkv[i].reindex(rot, 1), 1);
    x = x.flat();  // [40 K]
    const Val ksm = ks.reshape({nk, 40});
    uint8_t rc = 1;
    for (unsigned i = 0; i < 10; ++i) {
      std::vector<E> rcv(4 * nk, f.zero());
      for (size_t q = 0; q < nk; ++q) rcv[4 * q] = k256.embed[rc];
      Val word = rkv[i].slice(0, 4, 1) + ksm.slice(4 * i, 4 * i + 4, 1) +
                 h.constant(rcv, Shape{nk, 4});
      Val next = word;
      for (unsigned j = 4; j < 16; j += 4) {
        word = word + rkv[i].slice(j, j + 4, 1);
        next = next.concat(word, 1);
      }
      assert_zero(rkv[i + 1] - next, name + ".key" + std::to_string(i + 1))
          .pin(Placement::kCircuit);
      rc = aes::xtime(rc);
    }
    // The rounds' inputs. ShiftRows: byte 4 c + r is row r of column c.
    std::vector<size_t> rows;
    for (unsigned c = 0; c < 4; ++c)
      for (unsigned r = 0; r < 4; ++r) rows.push_back(4 * ((c + r) % 4) + r);
    Val state = inputs.reshape({nb, 16}) + per_block(rkv[0], 16, key_of);
    for (unsigned i = 0; i < 10; ++i) {
      x = x.concat(state.flat());
      if (i == 9) break;
      // MixColumns of ShiftRows: 2 p_r + 3 p_{r+1} + p_{r+2} + p_{r+3} down
      // a column.
      const Val c = mid.slice(16 * nb * i, 16 * nb * (i + 1))
                        .reshape({nb, 16})
                        .reindex(rows, 1)
                        .reshape({nb, 4, 4});
      const Val mixed = scaled(h, k256, c, 2) +
                        scaled(h, k256, c.rotate(-1, 2), 3) + c.rotate(-2, 2) +
                        c.rotate(-3, 2);
      state = mixed.reshape({nb, 16}) + per_block(rkv[i + 1], 16, key_of);
    }

    // The predicates, over every S-box.
    const Val& y = chain[0];
    assert_zero(x * x * y - x, name + ".inverse.x").pin(Placement::kBatch);
    assert_zero(x * y * y - y, name + ".inverse.y").pin(Placement::kBatch);
    for (size_t j = 1; j <= links; ++j)
      assert_zero(chain[j] - power(chain[j - 1], steps[j - 1]),
                  name + ".frobenius" + std::to_string(frob[j]))
          .pin(Placement::kBatch);
    Val image =
        ks.concat(mid).concat(last) +
        h.constant(std::vector<E>(total, k256.embed[0x63]), Shape{total});
    for (unsigned k = 0; k < 8; ++k) {
      size_t j = links;
      while (frob[j] > k) --j;
      image = image + scaled(h, k256, power(chain[j], k - frob[j]), lambda[k]);
    }
    assert_zero(image, name + ".affine").pin(Placement::kBatch);

    // The ciphertexts: ShiftRows of the last outputs, and key 10.
    return last.reshape({nb, 16}).reindex(rows, 1) +
           per_block(rkv[10], 16, key_of);
  }
};

}  // namespace proofs::gordiehowe::examples::mqom

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MQOM_AES_CELLS_H_
