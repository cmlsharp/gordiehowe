// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: possession of a UOV signature (round-3 specification, the
// pqov reference verifier ov_expand_and_verify), in one binary domain H.
//
// The verifier parses a signature as a vector s of N elements of K
// (GF(256), or GF(16) packed two to a byte, low nibble first) followed by a
// 16-byte salt, and accepts when
//
//   P_k(s) = sum_{i <= j} c^(k)_{ij} s_i s_j = t_k      for k < M,
//
// where t = SHAKE256(m || salt), M elements of K, and the coefficients
// c^(k) are the public key: P1 and P2 from AES-128-CTR under the 16-byte
// seed with a zero nonce, P3 from the key (the pkc encoding), or all three
// from the key (the classic encoding).
//
// The relation. The public key is a statement value and the coefficient
// matrix a public computation on it, which both parties run and cache. The
// witness is the signature's bytes. With d = [F : K], the M equations are
// packed d at a time into G = ceil(M / d) equations of F (sigpop/common.h):
//
//   C^g_{ij} = sum_{k in group g} x^(k mod d) embed(c^(k)_{ij}),
//   sum_i s_i (sum_{j >= i} C^g_{ij} s_j) = sum_k x^(k mod d) embed(t_k).
//
// Each product s_i s_j lies in K, so a packed equation is its d equations
// over K. The N G linear forms are committed (the public matrix is a
// structured operator, which only affine rows read), as are the N G
// products s_i * form^g_i, whose sums are affine in them. The compiler
// places the products; pinning them to a batch, or leaving the forms or the
// products uncommitted, is rejected or costs more.
//
// The message. With a public message the sponge absorbs m (public bits)
// and the private salt. With a hidden message the verifier's hash input
// m || salt is one private string X of private length |m| + 16: the
// relation "there are m and salt with t = SHAKE256(m || salt)" is "there is
// X of at least 16 bytes with t = SHAKE256(X)", and the signature's salt is
// X's last 16 bytes, which no other check reads. X is at most MAX + 16
// bytes.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_UOV_UOV_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_UOV_UOV_H_

#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include <openssl/evp.h>

#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/message.h"
#include "gordiehowe/lib/message_builders.h"
#include "gordiehowe/ops/operators.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::uov {

using sigpop::ByteVec;
using sigpop::Message;

constexpr size_t kSaltBytes = 16;
constexpr size_t kSeedBytes = 16;

// A UOV parameter set and key encoding.
struct Params {
  const char *name;
  sigpop::SmallField field;
  size_t n, m;      // variables and equations
  bool compressed;  // the pkc encoding: a seed and P3

  constexpr size_t v() const { return n - m; }
  // ByteVec of a vector of COUNT elements of K.
  constexpr size_t vec_bytes(size_t count) const {
    return field.bits == 8 ? count : count / 2;
  }
  constexpr size_t terms() const { return n * (n + 1) / 2; }
  constexpr size_t p1_bytes() const {
    return vec_bytes(m) * (v() * (v() + 1) / 2);
  }
  constexpr size_t p2_bytes() const { return vec_bytes(m) * v() * m; }
  constexpr size_t p3_bytes() const {
    return vec_bytes(m) * (m * (m + 1) / 2);
  }
  constexpr size_t expanded_bytes() const { return vec_bytes(m) * terms(); }
  constexpr size_t pk_bytes() const {
    return compressed ? kSeedBytes + p3_bytes() : expanded_bytes();
  }
  constexpr size_t sig_bytes() const { return vec_bytes(n) + kSaltBytes; }
};
inline constexpr Params kIp{"uov-Ip", sigpop::kGF256, 119, 45, false};
inline constexpr Params kIpPkc{"uov-Ip-pkc", sigpop::kGF256, 119, 45, true};
inline constexpr Params kIsPkc{"uov-Is-pkc", sigpop::kGF16, 160, 64, true};
inline constexpr Params kIIIPkc{"uov-III-pkc", sigpop::kGF256, 193, 72, true};
inline constexpr Params kVPkc{"uov-V-pkc", sigpop::kGF256, 259, 96, true};

namespace host {

// AES-128-CTR under KEY from the zero counter block: the reference's
// public-input PRNG (a zero 12-byte nonce and a 32-bit big-endian block
// counter from 0, which no expansion here wraps).
inline ByteVec aes128_ctr(const uint8_t *key, size_t n) {
  ByteVec out(n), zero(n, 0);
  const uint8_t iv[16] = {0};
  std::unique_ptr<EVP_CIPHER_CTX, decltype(&EVP_CIPHER_CTX_free)> ctx(
      EVP_CIPHER_CTX_new(), EVP_CIPHER_CTX_free);
  int len = 0, tail = 0;
  if (!ctx ||
      EVP_EncryptInit_ex(ctx.get(), EVP_aes_128_ctr(), nullptr, key, iv) != 1 ||
      EVP_EncryptUpdate(ctx.get(), out.data(), &len, zero.data(), int(n)) != 1 ||
      EVP_EncryptFinal_ex(ctx.get(), out.data() + len, &tail) != 1 ||
      size_t(len + tail) != n)
    throw std::runtime_error("AES-128-CTR failed");
  return out;
}

// The expanded public key P1 || P2 || P3 of the key PK.
inline ByteVec expand_pk(const Params &p, const ByteVec &pk) {
  if (pk.size() != p.pk_bytes())
    throw StatementRefused(std::string(p.name) + ": a public key of " +
                           std::to_string(pk.size()) + " bytes");
  if (!p.compressed) return pk;
  ByteVec out = aes128_ctr(pk.data(), p.p1_bytes() + p.p2_bytes());
  out.insert(out.end(), pk.begin() + kSeedBytes, pk.end());
  return out;
}

// The index of the coefficient vector of s_i s_j, i <= j, in the expanded
// key: P1 (vinegar by vinegar, upper triangular, row-major), then P2
// (vinegar by oil), then P3 (oil by oil, upper triangular).
inline size_t term(const Params &p, size_t i, size_t j) {
  const size_t v = p.v(), o = p.m;
  if (j < v) return i * (2 * v - i + 1) / 2 + (j - i);
  const size_t p1 = v * (v + 1) / 2;
  if (i < v) return p1 + i * o + (j - v);
  const size_t a = i - v, b = j - v;
  return p1 + v * o + a * (2 * o - a + 1) / 2 + (b - a);
}

// Element E of the vector V of elements of K.
inline uint8_t element(const Params &p, const uint8_t *v, size_t e) {
  if (p.field.bits == 8) return v[e];
  return (e & 1) ? uint8_t(v[e >> 1] >> 4) : uint8_t(v[e >> 1] & 0xf);
}

// The public map of the expanded key at the signature's vector: M elements
// of K, as the reference's bytes (the host's check of a fixture).
inline ByteVec public_map(const Params &p, const ByteVec &expanded,
                        const ByteVec &sig) {
  std::vector<uint8_t> y(p.m, 0);
  const size_t mb = p.vec_bytes(p.m);
  for (size_t i = 0; i < p.n; ++i)
    for (size_t j = i; j < p.n; ++j) {
      const uint8_t z = p.field.mul(element(p, sig.data(), i),
                                    element(p, sig.data(), j));
      const uint8_t *c = &expanded[term(p, i, j) * mb];
      for (size_t k = 0; k < p.m; ++k)
        y[k] ^= p.field.mul(element(p, c, k), z);
    }
  ByteVec out(mb, 0);
  for (size_t k = 0; k < p.m; ++k) {
    if (p.field.bits == 8) {
      out[k] = y[k];
    } else {
      out[k >> 1] |= uint8_t(y[k] << (4 * (k & 1)));
    }
  }
  return out;
}

// The reference verifier: whether P(s) = SHAKE256(MSG || salt).
inline bool verify(const Params &p, const ByteVec &pk, const ByteVec &msg,
                   const ByteVec &sig) {
  if (sig.size() != p.sig_bytes() || pk.size() != p.pk_bytes()) return false;
  ByteVec in = msg;
  in.insert(in.end(), sig.end() - kSaltBytes, sig.end());
  const ByteVec t = sigpop::shake256(in, p.vec_bytes(p.m));
  return public_map(p, expand_pk(p, pk), sig) == t;
}

}  // namespace host

// The proof of possession at the parameter set P of the proof system, for
// the UOV parameters SET, with the message public (exactly MSG_BYTES bytes)
// or hidden (at most MSG_BYTES bytes).
template <class P>
struct Pop {
  using F = typename P::HashField;
  using E = typename F::Elt;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Assignment = typename Sys::Assignment;

  Params set;
  Message mode;
  size_t msg_bytes;
  HashEnv<P> env;
  sigpop::Embedding<F> k;
  size_t groups;
  lib::message::Layout layout;  // of X = m || salt, hidden messages
  Sys sys;
  Ref<F, Bytes, Public> pk;
  Ref<F, Bit, Public> msg;         // public messages
  Ref<F, Bit, Committed> vec;      // the signature's vector, [8 vec_bytes]
  Ref<F, Bit, Committed> salt;     // public messages
  Ref<F, Bit, Committed> x, flags; // hidden messages

  Pop(const Params &params, Message message, size_t bytes)
      : set(params),
        mode(message),
        msg_bytes(bytes),
        k(env.hf, params.field),
        groups((params.m + k.width - 1) / k.width),
        sys(std::string("gh-sigpop-") + params.name + "-" +
            sigpop::message_name(message) + "-v1") {
    using namespace lib::keccak;
    const F &f = env.hf;
    const Params p = set;
    auto &h = sys.domain(sigpop::hash_profile<P>(env), "H");
    const size_t n = p.n, m = p.m, bits = p.field.bits;

    pk = h.pub_bytes("pk", p.pk_bytes());
    vec = h.priv(Bit{}, "sig.vector", Shape{n, bits});

    // The packed coefficients, [G N, N]: row (g, i) holds C^g_{ij} for
    // j >= i and zeros before.
    const size_t width = k.width, G = groups;
    const sigpop::Embedding<F> emb = k;
    const F *pf = &f;
    const auto matrix =
        h.pub(Field{}, "pk.packed", Shape{G * n, n}, depends_on(pk),
              computes("uov-packed-map", {n, m, bits, p.compressed, width}),
              [p, emb, pf, G](const ByteVec &key) {
                const F &f = *pf;
                const ByteVec expanded = host::expand_pk(p, key);
                const size_t n = p.n, mb = p.vec_bytes(p.m);
                std::vector<E> out(G * n * n, f.zero());
                for (size_t i = 0; i < n; ++i)
                  for (size_t j = i; j < n; ++j) {
                    const uint8_t *c = &expanded[host::term(p, i, j) * mb];
                    for (size_t e = 0; e < p.m; ++e) {
                      const size_t g = e / emb.width;
                      f.add(out[(g * n + i) * n + j],
                            emb.packed(f, e % emb.width,
                                       host::element(p, c, e)));
                    }
                  }
                return out;
              })
            .cache();

    // s_i in F, the linear forms and the products.
    const auto s = Expr<F, Bit>(vec).from_digits(k.root);
    std::vector<size_t> rep(G * n);
    for (size_t r = 0; r < rep.size(); ++r) rep[r] = r % n;
    const auto forms = h.priv("map.forms", ops::RowDot(matrix)(s));
    const auto products = h.priv("map.products", forms * s.reindex(rep));
    const auto image = Expr<F>(products).reshape(Shape{G, n}).sum(1);

    // t = SHAKE256(m || salt), the first M elements of K.
    const size_t tb = p.vec_bytes(m);
    const auto keccak = keccak_batch(h, "keccak");
    Expr<F, Bit> t;
    if (mode == Message::kPublic) {
      salt = h.priv(Bit{}, "sig.salt", 8 * kSaltBytes);
      if (msg_bytes > 0) {
        msg = h.pub(Bit{}, "msg", 8 * msg_bytes);
        t = shake256(keccak, "target", sponge_input(msg, salt), tb).out;
      } else {
        t = shake256(keccak, "target", sponge_input(salt), tb).out;
      }
    } else {
      layout = lib::message::shake256_layout(0, msg_bytes + kSaltBytes);
      x = h.priv(Bit{}, "x", 8 * layout.part);
      flags = h.priv(Bit{}, "x.in_message", layout.part);
      t = shake256_varlen(keccak, "target", sponge_input(x), flags, tb,
                          kSaltBytes, msg_bytes + kSaltBytes);
    }
    // The packed target: element e of K at x^(e mod d) of group e / d.
    const auto te = t.reshape(Shape{m, bits}).from_digits(k.root);
    for (size_t g = 0; g < G; ++g) {
      const size_t lo = g * width, hi = std::min(lo + width, m);
      assert_zero(image[g] - te.slice(lo, hi).from_digits(f.of_scalar_field(2)),
                  "map.image" + std::to_string(g));
    }
  }

  Assignment statement(const ByteVec &key, const ByteVec &message) const {
    Assignment st;
    st.set(pk, key);
    if (mode == Message::kPublic && msg_bytes > 0) {
      if (message.size() != msg_bytes)
        throw std::runtime_error("uov: the public message's length");
      st.set(msg, sigpop::byte_bits(env.hf, message));
    }
    return st;
  }
  Assignment witness(const ByteVec &message, const ByteVec &sig) const {
    if (sig.size() != set.sig_bytes())
      throw std::runtime_error("uov: the signature's length");
    const F &f = env.hf;
    Assignment w;
    const ByteVec v(sig.begin(), sig.end() - kSaltBytes);
    const ByteVec sl(sig.end() - kSaltBytes, sig.end());
    w.set(vec, sigpop::byte_bits(f, v));
    if (mode == Message::kPublic) {
      w.set(salt, sigpop::byte_bits(f, sl));
    } else {
      if (message.size() > msg_bytes)
        throw std::runtime_error("uov: a message beyond the maximum");
      ByteVec in = message;
      in.insert(in.end(), sl.begin(), sl.end());
      w.set(x, sigpop::byte_bits(f, lib::message::shake256_part(layout, in)));
      w.set(flags, lib::message::length_flags(f, layout.part, in.size()));
    }
    return w;
  }
};

}  // namespace proofs::gordiehowe::examples::uov

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_UOV_UOV_H_
