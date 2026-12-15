// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: possession of a MAYO signature (round-3 specification,
// Algorithm 8; the verifier of mayo_host.h), in one binary domain H.
//
// With K = F_16, R = K[z] / f(z) and d = [F : K] = |F| bits / 4, the
// verifier's equation in R (mayo_host.h),
//
//   sum_{i <= j} z^{e(i,j)} u_ij + sum_i z^{e(0,i)} sum_r s_i[r] lambda_r = t,
//
// is m equations over K, bilinear in the signature's k n elements s_i[r]
// and in (s, lambda). They are packed d at a time into G = ceil(m / d)
// equations of F (sigpop/common.h) and factored by their left variable:
//
//   sum_{i, p} s_i[p] W^g_{i,p} = T^g,
//   W^g_{i,p} = sum_{j, q} M^g_{(i,p),(j,q)} s_j[q]
//             + sum_a C^g_{i,a} lambda_p[a].
//
// M^g packs the coefficient vectors z^{e(i,j)} P[p,q] of the key (for
// j = i the upper triangle q >= p, for j > i the symmetrized P[p,q] +
// P[q,p], zero for j < i): a public computation on the key, cached. C^g
// packs the constant matrices of multiplication by z^{e(0,i)}. The k n G
// values W and the k n G products s W are committed, as in uov.h.
//
// The salt is private, so t, the AES key and the counter block are
// private: SHAKE256(digest || salt) runs in the Keccak batch, and the
// ceil(n m / 32) AES-128 blocks of lambda under the private key run
// bit-sliced in the same batch (sigpop/aes_lanes.h; half the proving time
// of sigpop/aes.h's cells, which put a million linear terms in the circuit). With a public message the digest SHAKE256(M) is a public
// computation; with a hidden message of private length (at least one byte)
// it is a second sponge call in the batch.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MAYO_MAYO_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MAYO_MAYO_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/mayo/mayo_host.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sigpop/aes_lanes.h"
#include "gordiehowe/examples/sigpop/aes.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/examples/sigpop/upper.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/message.h"
#include "gordiehowe/lib/message_builders.h"
#include "gordiehowe/ops/operators.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::mayo {

using sigpop::Message;

// The proof of possession at the parameter set P of the proof system, for
// the MAYO parameters SET, with the message public (exactly MSG_BYTES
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
  sigpop::Embedding<F> k16, k256;
  size_t groups;
  lib::message::Layout layout;  // hidden messages
  Sys sys;
  Ref<F, Bytes, Public> pk;
  Ref<F, Bytes, Public> msg;        // public messages
  Ref<F, Bit, Committed> vec;       // the k n elements, [k n, 4]
  Ref<F, Bit, Committed> salt;
  Ref<F, Bit, Committed> x, flags;  // hidden messages

  // The packed form of element V at position B of R, per group:
  // table[b][v] = x^(b mod d) embed(v).
  static std::vector<std::array<E, 16>> packed_table(
      const F &f, const sigpop::Embedding<F> &k, size_t m) {
    std::vector<std::array<E, 16>> t(m);
    for (size_t b = 0; b < m; ++b)
      for (unsigned v = 0; v < 16; ++v)
        t[b][v] = k.packed(f, b % k.width, uint8_t(v));
    return t;
  }

  Pop(const Params &params, Message message, size_t bytes)
      : set(params),
        mode(message),
        msg_bytes(bytes),
        k16(env.hf, sigpop::kGF16),
        k256(env.hf, sigpop::kGF256),
        groups((params.m + k16.width - 1) / k16.width),
        sys(std::string("gh-sigpop-") + params.name + "-" +
            sigpop::message_name(message) + "-v1") {
    using namespace lib::keccak;
    const F &f = env.hf;
    const F *pf = &f;
    const Params p = set;
    auto &h = sys.domain(sigpop::hash_profile<P>(env), "H");
    const size_t n = p.n, m = p.m, k = p.k, kn = k * n, G = groups;
    const size_t width = k16.width;
    const sigpop::Embedding<F> emb = k16;

    pk = h.pub_bytes("pk", p.pk_bytes());
    vec = h.priv(Bit{}, "sig.vector", Shape{kn, 4});
    salt = h.priv(Bit{}, "sig.salt", 8 * p.salt_bytes);

    // The message digest, then hash = SHAKE256(digest || salt).
    const auto keccak = keccak_batch(h, "keccak");
    Bits digest;
    if (mode == Message::kPublic) {
      msg = h.pub_bytes("msg", msg_bytes);
      digest = h.pub(Bit{}, "msg.digest", 8 * p.digest_bytes, depends_on(msg),
                     computes("shake256", {p.digest_bytes}),
                     [pf, p](const std::vector<uint8_t> &mb) {
                       return sigpop::byte_bits(*pf,
                                                host::message_digest(p, mb));
                     });
    } else {
      layout = lib::message::shake256_layout(0, msg_bytes);
      x = h.priv(Bit{}, "msg", 8 * layout.part);
      flags = h.priv(Bit{}, "msg.in_message", layout.part);
      digest = shake256_varlen(keccak, "msg.digest", sponge_input(x), flags,
                               p.digest_bytes, 1, msg_bytes);
    }
    const auto hash = shake256(keccak, "hash", sponge_input(digest, salt),
                               p.hash_bytes());
    const Bits hbits = Bits(hash.out);
    const size_t mb8 = 8 * p.m_bytes();
    const Bits t = hbits.slice(0, mb8);
    const Bits key = hbits.slice(mb8, mb8 + 128).reshape({16, 8});
    const Bits iv = hbits.slice(mb8 + 128, mb8 + 256);

    // lambda: block j is AES-128(key, iv xor j), j big-endian in the last
    // four bytes.
    const size_t blocks = p.lambda_blocks();
    sigpop::ByteVec counters(16 * blocks, 0);
    for (size_t j = 0; j < blocks; ++j)
      for (size_t b = 0; b < 4; ++b)
        counters[16 * j + 12 + b] = uint8_t(uint32_t(j) >> (8 * (3 - b)));
    const Bits inputs =
        sigpop::repeated(iv, blocks).reshape({blocks, 16, 8}) +
        sigpop::constant_bytes_expr(h, counters, {blocks, 16, 8});
    // Only the counter varies. Share one 64-lane schedule across all
    // groups of blocks. Using a full word of identical keys keeps the
    // round-key reads aligned in the bit-sliced batch. Pad the last
    // group with copies of its final block and discard those outputs.
    using Lanes = sigpop::AesLanes<F>;
    const size_t KB = 64 * ((blocks + 63) / 64);
    const Bits keys =
        key.reshape({16, 8, 1}).reindex(std::vector<size_t>(64, 0), 2);
    auto rk = Lanes::schedule(h, "lambda.key", keys);
    std::vector<size_t> repeat(KB);
    for (size_t i = 0; i < KB; ++i) repeat[i] = i % 64;
    for (Bits &round : rk) round = round.reindex(repeat, 2);
    std::vector<size_t> spread_in(128 * KB), gather(128 * blocks);
    for (size_t q = 0; q < 128; ++q)
      for (size_t kk = 0; kk < KB; ++kk)
        spread_in[q * KB + kk] = std::min(kk, blocks - 1) * 128 + q;
    for (size_t j = 0; j < blocks; ++j)
      for (size_t q = 0; q < 128; ++q) gather[j * 128 + q] = q * KB + j;
    const Bits ct = Lanes::encrypt(
        h, "lambda", rk,
        Bits(inputs.flat().reindex(spread_in).reshape({16, 8, KB})));
    const Bits stream = Bits(h.priv(
        "lambda.bits", Bits(ct.flat().reindex(gather)), Placement::kBatch));
    // lambda_r[a] in F, [n, m].
    const auto lam = stream.flat()
                         .slice(0, 8 * p.lambda_bytes())
                         .reshape({n, m, 4})
                         .from_digits(k16.root);

    // C^g_{i,a}, as [G k, m]: column a of multiplication by z^{e(0,i)},
    // packed.
    const auto table = packed_table(f, k16, m);
    std::vector<E> cvals(G * k * n * m, f.zero());
    for (size_t i = 0; i < k; ++i) {
      const auto mat = host::power_matrix(p, p.exponent(0, i));
      for (size_t a = 0; a < m; ++a)
        for (size_t b = 0; b < m; ++b) {
          const E c = table[b][mat[b][a]];
          const size_t g = b / width;
          for (size_t r = 0; r < n; ++r)
            f.add(cvals[(((g * k + i) * n) + r) * m + a], c);
        }
    }
    // Row (g, i, r) reads lambda_r: sum_a C^g_{i,a} lambda_r[a].
    std::vector<size_t> lam_idx(G * k * n * m);
    for (size_t row = 0; row < G * k * n; ++row)
      for (size_t a = 0; a < m; ++a)
        lam_idx[row * m + a] = (row % n) * m + a;
    // A constant of the system (not a public value: an affine row
    // multiplies an expression with constant terms by constants alone).
    const auto linear = (Expr<F>(lam).flat().reindex(lam_idx) *
                         h.constant(cvals, Shape{G * kn * m}))
                            .reshape({G * kn, m})
                            .sum(1);

    // M^g already vanishes below the diagonal.
    const auto matrix =
        h.pub(Field{}, "pk.packed", Shape{G, sigpop::triangle(kn)}, depends_on(pk),
              computes("mayo-upper-map", {n, m, p.o, k, width}),
              [p, emb, pf, G](const std::vector<uint8_t> &keyb) {
                const F &f = *pf;
                const size_t n = p.n, m = p.m, k = p.k, kn = k * n;
                const size_t mb = p.m_bytes();
                sigpop::ByteVec epk;
                try {
                  epk = host::expand_pk(p, keyb);
                } catch (const std::invalid_argument &e) {
                  throw StatementRefused(e.what());
                }
                const auto table = packed_table(f, emb, m);
                std::vector<E> out(G * sigpop::triangle(kn), f.zero());
                std::vector<uint8_t> coef(m);
                for (size_t i = 0; i < k; ++i)
                  for (size_t j = i; j < k; ++j) {
                    // z^e as a table: col[a][v] = packed(z^(e + a) v), by
                    // group.
                    const auto mat = host::power_matrix(p, p.exponent(i, j));
                    std::vector<E> col(G * m * 16, f.zero());
                    std::vector<std::vector<size_t>> active(G);
                    for (size_t a = 0; a < m; ++a)
                      for (size_t b = 0; b < m; ++b) {
                        if (!mat[b][a]) continue;
                        const size_t g = b / emb.width;
                        if (active[g].empty() || active[g].back() != a)
                          active[g].push_back(a);
                        for (unsigned v = 1; v < 16; ++v)
                          f.add(col[(g * m + a) * 16 + v],
                                table[b][host::kF.mul(mat[b][a], uint8_t(v))]);
                      }
                    for (size_t r = 0; r < n; ++r)
                      for (size_t c = r + (i != j); c < n; ++c) {
                        const uint8_t *src = &epk[host::term(p, r, c) * mb];
                        for (size_t a = 0; a < m; ++a)
                          coef[a] = host::nibble(src, a);
                        for (size_t g = 0; g < G; ++g) {
                          E w = f.zero();
                          for (size_t a : active[g])
                            f.add(w, col[(g * m + a) * 16 + coef[a]]);
                          const size_t row = i * n, col0 = j * n;
                          out[sigpop::upper_index(kn, g, row + r, col0 + c)] = w;
                          if (i != j)
                            out[sigpop::upper_index(kn, g, row + c, col0 + r)] = w;
                        }
                      }
                  }
                return out;
              })
            .cache();

    // s in F, the forms W and the products.
    const auto s = Bits(vec).from_digits(k16.root);
    const auto forms =
        h.priv("map.forms", sigpop::upper_dot(matrix, G, kn)(s) + linear);
    std::vector<size_t> rep(G * kn);
    for (size_t r = 0; r < rep.size(); ++r) rep[r] = r % kn;
    const auto products = h.priv("map.products", forms * s.reindex(rep));
    const auto image = Expr<F>(products).reshape(Shape{G, kn}).sum(1);

    const auto te = t.reshape(Shape{m, 4}).from_digits(k16.root);
    for (size_t g = 0; g < G; ++g) {
      const size_t lo = g * width, hi = std::min(lo + width, m);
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
        throw std::runtime_error("mayo: the public message's length");
      st.set(msg, message);
    }
    return st;
  }
  Assignment witness(const sigpop::ByteVec &message,
                     const sigpop::ByteVec &sig) const {
    if (sig.size() != set.sig_bytes())
      throw std::runtime_error("mayo: the signature's length");
    const F &f = env.hf;
    Assignment w;
    // The k n nibbles; an odd count leaves the last byte's high nibble
    // unread, as the reference's decoder does.
    auto bits = sigpop::byte_bits(
        f, sigpop::ByteVec(sig.begin(), sig.begin() + set.vec_bytes()));
    bits.resize(4 * set.n * set.k);
    w.set(vec, bits);
    w.set(salt, sigpop::byte_bits(
                    f, sigpop::ByteVec(sig.begin() + set.vec_bytes(), sig.end())));
    if (mode == Message::kHidden) {
      if (message.empty() || message.size() > msg_bytes)
        throw std::runtime_error("mayo: a hidden message of 1 to MAX bytes");
      w.set(x, sigpop::byte_bits(
                   f, lib::message::shake256_part(layout, message)));
      w.set(flags,
            lib::message::length_flags(f, layout.part, message.size()));
    }
    return w;
  }
};

}  // namespace proofs::gordiehowe::examples::mayo

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MAYO_MAYO_H_
