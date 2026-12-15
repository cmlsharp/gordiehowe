// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: possession of a SNOVA signature (version 3 specification,
// Algorithm 21; the verifier of snova_host.h), in one binary domain H.
//
// Each of the o l r elements Y_e that the verifier compares with the hash
// is a quadratic form in the N = n l r elements x of the signature
// (snova_host.h):
//
//   Y_e = sum_{mi-th block's alpha} sum_{u,v} A[i1][u] B[v][j1]
//         sum_{i,j,k,k'} X_i[k][u] X_j[k'][v] (Q1^T P[m'][i][j] Q2)[k][k'].
//
// As in uov.h the equations are packed d = [F : F_16] at a time into
// G = ceil(o l r / d) equations of F and factored by their left variable:
//
//   sum_p x_p (sum_q C^g_{p,q} x_q) = T^g,
//   C^g_{(i,k,u),(j,k',v)} = sum_{m'} sum_{k1,k2}
//       K^{g,m'}_{(k,u),(k',v),(k1,k2)} embed(P[m'][i][j][k1][k2]).
//
// K collects everything that does not depend on the key: the packing
// weights of the equations, the fixed A and B, and the fixed Q1 and Q2 of
// every (mi, alpha) whose m' = (mi + alpha) mod m1 is the same,
//
//   K^{g,m'} = sum_{(mi,alpha) -> m'} D^{g,mi,alpha}[u][v]
//              embed(Q1[k1][k] Q2[k2][k']),
//   D^{g,mi,alpha}[u][v] = sum_{(i1,j1) in group g} x^(e mod d)
//                          embed(A[i1][u] B[v][j1]).
//
// It is computed once when the system is built. C is a public computation
// on the key, cached: the key's expansion (SHAKE128 in counter mode or
// AES-128-CTR) and a contraction with K. Store C[p,q] + C[q,p] for p < q
// and C[p,p] on the diagonal, preserving x^T C x even for asymmetric P.
// The N G linear forms and the N G products are committed.
//
// The target is SHAKE256(SHAKE256(pk, 48) || SHAKE256(M, 64) || salt), one
// permutation in the Keccak batch with the private salt. The key's digest
// is a public computation. The message's digest is public when the message
// is, and a second sponge call of private length (at least one byte)
// otherwise.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SNOVA_SNOVA_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SNOVA_SNOVA_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/examples/sigpop/upper.h"
#include "gordiehowe/examples/snova/snova_host.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/message.h"
#include "gordiehowe/lib/message_builders.h"
#include "gordiehowe/ops/operators.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::snova {

using sigpop::Message;

// The proof of possession at the parameter set P of the proof system, for
// the SNOVA parameters SET, with the message public (exactly MSG_BYTES
// bytes) or hidden (1 to MSG_BYTES bytes).
template <class P>
struct Pop {
  using F = typename P::HashField;
  using E = typename F::Elt;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<F, Bit>;

  Params set;
  Message mode;
  size_t msg_bytes;
  HashEnv<P> env;
  sigpop::Embedding<F> k16;
  size_t groups;
  lib::message::Layout layout;  // hidden messages
  Sys sys;
  Ref<F, Bytes, Public> pk;
  Ref<F, Bytes, Public> msg;        // public messages
  Ref<F, Bit, Committed> vec;       // the signature's elements, [N, 4]
  Ref<F, Bit, Committed> salt;
  Ref<F, Bit, Committed> x, flags;  // hidden messages

  // K^{g,m'} times root^bit, as [((g m1 + m') l^2 + k1 l + k2) 4 + bit]
  // [(k r + u) l r + (k' r + v)].
  static std::shared_ptr<const std::vector<E>> key_free_table(
      const F &f, const Params &p, const sigpop::Embedding<F> &k, size_t G) {
    const size_t l = p.l, r = p.r, lr = p.lr(), m1 = p.m1, d = k.width;
    const host::Abq abq = host::fixed_abq(p);
    const auto s = host::s_powers(p);
    auto table = std::make_shared<std::vector<E>>(G * m1 * l * l * 4 * lr * lr,
                                                  f.zero());
    std::vector<E> dm(G * r * r);
    for (size_t mi = 0; mi < p.o; ++mi)
      for (size_t al = 0; al < p.alpha(); ++al) {
        const size_t slot = mi * p.alpha() + al, mp = (mi + al) % m1;
        const uint8_t *am = &abq.a[slot * r * r], *bm = &abq.b[slot * lr];
        // D^g[u][v].
        std::fill(dm.begin(), dm.end(), f.zero());
        for (size_t i1 = 0; i1 < r; ++i1)
          for (size_t j1 = 0; j1 < l; ++j1) {
            const size_t e = (mi * r + i1) * l + j1, g = e / d;
            for (size_t u = 0; u < r; ++u)
              for (size_t v = 0; v < r; ++v)
                f.add(dm[(g * r + u) * r + v],
                      k.packed(f, e % d,
                               host::kF.mul(am[i1 * r + u], bm[v * l + j1])));
          }
        // Q1 and Q2.
        host::Gf q1(l * l, 0), q2(l * l, 0);
        for (size_t a = 0; a < l; ++a)
          for (size_t i = 0; i < l * l; ++i) {
            q1[i] ^= host::kF.mul(abq.q1[slot * l + a], s[a][i]);
            q2[i] ^= host::kF.mul(abq.q2[slot * l + a], s[a][i]);
          }
        for (size_t g = 0; g < G; ++g)
          for (size_t k1 = 0; k1 < l; ++k1)
            for (size_t k2 = 0; k2 < l; ++k2)
              for (size_t kk = 0; kk < l; ++kk)
                for (size_t kq = 0; kq < l; ++kq) {
                  const uint8_t c =
                      host::kF.mul(q1[k1 * l + kk], q2[k2 * l + kq]);
                  if (c == 0) continue;
                  for (unsigned bit = 0; bit < 4; ++bit) {
                    const E w = k.embed[host::kF.mul(c, uint8_t(1u << bit))];
                    E *row =
                        &(*table)[((((g * m1 + mp) * l + k1) * l + k2) * 4 +
                                   bit) *
                                  lr * lr];
                    for (size_t u = 0; u < r; ++u)
                      for (size_t v = 0; v < r; ++v)
                        f.add(row[(kk * r + u) * lr + (kq * r + v)],
                              f.mulf(dm[(g * r + u) * r + v], w));
                  }
                }
      }
    return table;
  }

  // Contract K with the public nibbles of P. A tile spans a few entries
  // of each (i,j) block. Expand the four basis rows into all 16 choices
  // in local storage, then reuse them across all n^2 blocks. The indices
  // are entirely public. Combining four terms per pass amortizes traffic
  // to the running sums without storing 16 copies of the whole table.
  static std::vector<E> pack_key(const F &f, const Params &p, size_t groups,
                                 const std::vector<E> &table,
                                 const host::Expanded &ex) {
    const size_t n = p.n(), lr = p.lr(), N = p.vars(), l2 = p.l * p.l;
    const size_t terms = p.m1 * l2, blocks = n * n;
    constexpr size_t kWidth = 4, kBatch = 4;
    using Tile = std::array<E, kWidth>;
    std::array<std::array<Tile, 16>, kBatch> lut{};
    std::vector<Tile> sums(blocks);
    // [m, k1, k2, i, j], zero padded to a full batch.
    const size_t padded = kBatch * ((terms + kBatch - 1) / kBatch);
    std::vector<uint8_t> indices(padded * blocks);
    for (size_t u = 0; u < terms; ++u)
      for (size_t b = 0; b < blocks; ++b)
        indices[u * blocks + b] = ex.p[((u / l2) * blocks + b) * l2 + u % l2];

    std::vector<E> out(groups * sigpop::triangle(N), f.zero());
    for (size_t g = 0; g < groups; ++g)
      for (size_t h = 0; h < lr * lr; h += kWidth) {
        const size_t len = std::min(kWidth, lr * lr - h);
        std::fill(sums.begin(), sums.end(), Tile{});
        for (size_t u = 0; u < terms; u += kBatch) {
          for (size_t a = 0; a < kBatch && u + a < terms; ++a)
            for (size_t bit = 0; bit < 4; ++bit) {
              const E *row =
                  &table[((g * terms + u + a) * 4 + bit) * lr * lr + h];
              const size_t mask = size_t{1} << bit;
              for (size_t v = 0; v < mask; ++v)
                for (size_t t = 0; t < len; ++t)
                  lut[a][mask + v][t] = f.addf(lut[a][v][t], row[t]);
            }
          const uint8_t *idx = &indices[u * blocks];
          for (size_t b = 0; b < blocks; ++b)
            for (size_t a = 0; a < kBatch; ++a) {
              const Tile &x = lut[a][idx[a * blocks + b]];
              for (size_t t = 0; t < kWidth; ++t) f.add(sums[b][t], x[t]);
            }
        }
        for (size_t t = 0; t < len; ++t) {
          const size_t r = (h + t) / lr, c = (h + t) % lr;
          for (size_t i = 0; i < n; ++i)
            for (size_t j = 0; j < n; ++j) {
              const size_t x = i * lr + r, y = j * lr + c;
              f.add(out[sigpop::upper_index(N, g, std::min(x, y),
                                            std::max(x, y))],
                    sums[i * n + j][t]);
            }
        }
      }
    return out;
  }

  Pop(const Params &params, Message message, size_t bytes)
      : set(params),
        mode(message),
        msg_bytes(bytes),
        k16(env.hf, sigpop::kGF16),
        groups((params.eqs() + k16.width - 1) / k16.width),
        sys(std::string("gh-sigpop-") + params.name + "-" +
            sigpop::message_name(message) + "-v1") {
    using namespace lib::keccak;
    const F &f = env.hf;
    const F *pf = &f;
    const Params p = set;
    if (p.vars() % 2 != 0 || p.eqs() % 2 != 0)
      fail(std::string(p.name) + ": an odd count of elements (the packed "
                                 "encoding's unused nibble is not handled)");
    auto &h = sys.domain(sigpop::hash_profile<P>(env), "H");
    const size_t N = p.vars(), G = groups, width = k16.width;

    pk = h.pub_bytes("pk", p.pk_bytes());
    vec = h.priv(Bit{}, "sig.vector", Shape{N, 4});
    salt = h.priv(Bit{}, "sig.salt", 8 * kSaltBytes);

    // Fold the asymmetric C^g into its upper triangle.
    const auto table = key_free_table(f, p, k16, G);
    const auto matrix =
        h.pub(Field{}, "pk.packed", Shape{G, sigpop::triangle(N)}, depends_on(pk),
              computes("snova-upper-map",
                       {p.v, p.o, p.l, p.r, p.m1, p.aes, width}),
              [p, pf, G, table](const std::vector<uint8_t> &keyb) {
                try {
                  return pack_key(*pf, p, G, *table, host::expand_pk(p, keyb));
                } catch (const std::invalid_argument &e) {
                  throw StatementRefused(e.what());
                }
              })
            .cache();

    // x in F, the linear forms and the products.
    const auto s = Bits(vec).from_digits(k16.root);
    const auto forms = h.priv("map.forms", sigpop::upper_dot(matrix, G, N)(s));
    std::vector<size_t> rep(G * N);
    for (size_t r = 0; r < rep.size(); ++r) rep[r] = r % N;
    const auto products = h.priv("map.products", forms * s.reindex(rep));
    const auto image = Expr<F>(products).reshape(Shape{G, N}).sum(1);

    // The target.
    const auto pk_hash =
        h.pub(Bit{}, "pk.hash", 8 * kPkHashBytes, depends_on(pk),
              computes("shake256", {kPkHashBytes}),
              [pf](const std::vector<uint8_t> &keyb) {
                return sigpop::byte_bits(*pf,
                                         sigpop::shake256(keyb, kPkHashBytes));
              })
            .cache();
    const auto keccak = keccak_batch(h, "keccak");
    Bits digest;
    if (mode == Message::kPublic) {
      msg = h.pub_bytes("msg", msg_bytes);
      digest = h.pub(Bit{}, "msg.digest", 8 * kDigestBytes, depends_on(msg),
                     computes("shake256", {kDigestBytes}),
                     [pf](const std::vector<uint8_t> &mb) {
                       return sigpop::byte_bits(*pf, host::message_digest(mb));
                     });
    } else {
      layout = lib::message::shake256_layout(0, msg_bytes);
      x = h.priv(Bit{}, "msg", 8 * layout.part);
      flags = h.priv(Bit{}, "msg.in_message", layout.part);
      digest = shake256_varlen(keccak, "msg.digest", sponge_input(x), flags,
                               kDigestBytes, 1, msg_bytes);
    }
    const Bits t = shake256(keccak, "target",
                            sponge_input(pk_hash, digest, salt), p.hash_bytes())
                       .out;
    const auto te = t.reshape(Shape{p.eqs(), 4}).from_digits(k16.root);
    for (size_t g = 0; g < G; ++g) {
      const size_t lo = g * width, hi = std::min(lo + width, p.eqs());
      assert_zero(image[g] - te.slice(lo, hi).from_digits(f.of_scalar_field(2)),
                  "map.image" + std::to_string(g));
    }
  }

  Assignment statement(const sigpop::ByteVec &key,
                       const sigpop::ByteVec &message) const {
    Assignment st;
    st.set(pk, key);
    if (mode == Message::kPublic) {
      if (message.size() != msg_bytes)
        throw std::runtime_error("snova: the public message's length");
      st.set(msg, message);
    }
    return st;
  }
  Assignment witness(const sigpop::ByteVec &message,
                     const sigpop::ByteVec &sig) const {
    if (sig.size() != set.sig_bytes())
      throw std::runtime_error("snova: the signature's length");
    const F &f = env.hf;
    Assignment w;
    w.set(vec, sigpop::byte_bits(
                   f, sigpop::ByteVec(sig.begin(), sig.end() - kSaltBytes)));
    w.set(salt, sigpop::byte_bits(
                    f, sigpop::ByteVec(sig.end() - kSaltBytes, sig.end())));
    if (mode == Message::kHidden) {
      if (message.empty() || message.size() > msg_bytes)
        throw std::runtime_error("snova: a hidden message of 1 to MAX bytes");
      w.set(x, sigpop::byte_bits(
                   f, lib::message::shake256_part(layout, message)));
      w.set(flags,
            lib::message::length_flags(f, layout.part, message.size()));
    }
    return w;
  }
};

}  // namespace proofs::gordiehowe::examples::snova

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SNOVA_SNOVA_H_
