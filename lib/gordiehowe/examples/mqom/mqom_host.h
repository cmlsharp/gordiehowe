// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: MQOM v3's parameters and verifier on the host (specification
// version 3.0, Algorithm 4; the reference Verify_default of sign.c), for
// the correlated-tree sets over F = GF(16) whose extension field is K =
// GF(256), free of the proof system's headers.
//
// Fields. K = GF(2)[xi] / (xi^8 + xi^4 + xi^3 + xi + 1), the AES field, an
// element a byte. F = GF(2)[rho] / (rho^4 + rho + 1) is embedded by rho ->
// xi^7 + xi^6 + xi^5 (lift). A vector over F is packed two elements a
// byte, low nibble first.
//
// Keys. pk = mseed_eq (32 bytes) || y (m^ = n / 2 elements of K). Equation
// i < m^ has the seed SHAKE128(00 || mseed_eq || i as two bytes), whose
// AES-128 counter stream (block c is the encryption of the little-endian
// counter c) is the rows of the lower-triangular matrix A_i over K, row j
// of j + 1 elements, then the vector b_i of n elements.
//
// A signature is sig_id (32) || salt (16) || nonce (4) || tau chunks, chunk
// e being
//
//   path_e (log2 N seeds, the leaf's sibling first) || out_ls_com_e (32)
//   || Delta_e (n / 2 - 16 bytes) || alpha1_e (eta elements of K).
//
// With Enc = AES-128, the tweaked salt T(sel, v) = the salt with its last
// two bytes replaced by sel + 4 v (little-endian), psi(l || r) = (l + r ||
// l) on halves of a seed, and Hash_d(x) = SHAKE128(d || x) of 32 bytes, the
// verifier
//
//  1. derives the grinding material (g0, g1, k0, k1) = SHAKE128(05 ||
//     sig_id) of 12, 12, 16 and 16 bytes, sets the top two bits of the last
//     byte of k0 to 10 and of k1 to 11, encrypts c_j = Enc(k_j, g_j ||
//     nonce) and rejects unless the first w - 1 bits of c0 + c1 are zero;
//  2. derives i*_e = (bytes 2 e, 2 e + 1 of SHAKE128(06 || sig_id || nonce
//     || c0 || c1), little-endian) mod N;
//  3. per repetition e rebuilds the GGM tree of N leaves from the path: the
//     node at heap index k (root 1, leaves N .. 2 N - 1) off the path from
//     the root to leaf N + i*_e whose parent k / 2 is off that path too is
//     derived, node[2 q] = Enc(T(2, e + 64 j), node[q]) + psi(node[q]) for
//     q at depth j >= 1, node[2 q + 1] = node[2 q] + node[q]; the siblings
//     of the path's nodes are the signature's;
//  4. commits every opened leaf s, ls_com = Enc(T(0, e), s) + psi(s) ||
//     Enc(T(1, e), s) + psi(s), takes the hidden leaf's commitment from
//     the signature, and expands s to exp = s || B_1 + B_0 || B_2 + B_0
//     with B_t = Enc(T(3, e + 64 t), s): the first n / 2 bytes are xbar in
//     F^n, the rest ubar in K^eta;
//  5. evaluates the committed lines at r = omega_{i*}, omega_i = i xor (i
//     >> 1) (the Gray code of i as an element of K):
//       x_eval = r (Delta + sum_i xbar_i) + sum_i omega_i xbar_i,
//       u_eval = r sum_i ubar_i + sum_i omega_i ubar_i,
//     the sums over the opened leaves and Delta the chunk's bytes after 16
//     zero bytes (the reference folds by Gray-code buckets; the sums are
//     what it computes, see fold below);
//  6. com1_e = Hash_7(e || salt || ls_com_0 .. ls_com_{N-1} || Delta_e);
//  7. Gamma_e = SHAKE128(08 || com1_e) as eta rows of m^ elements,
//     vz_i = x_eval^T A_i x_eval + r b_i^T x_eval + y_i r^2,
//     alpha0_e = u_eval + Gamma_e vz + r alpha1_e;
//  8. accepts when sig_id = Hash_4(Hash_2(pk || com1 || Hash_1((alpha0_e ||
//     alpha1_e)_e)) || Hash_3(msg)).
//
// Every byte string of the right length parses: there is no noncanonical
// encoding to reject.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MQOM_MQOM_HOST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MQOM_MQOM_HOST_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/host.h"

namespace proofs::gordiehowe::examples::mqom {

using sigpop::ByteVec;
using Block = sigpop::aes::Block;

constexpr size_t kSeedBytes = 16;    // lambda / 8
constexpr size_t kDigestBytes = 32;  // 2 lambda / 8
constexpr size_t kNonceBytes = 4;
constexpr size_t kGrindBytes = 2 * (kSeedBytes - kNonceBytes) + 2 * kSeedBytes;

// The hash calls' domain bytes and the tweaked salt's selectors.
enum : uint8_t {
  kHashSeedEq = 0,
  kHashCom2 = 1,
  kHashPresig = 2,
  kHashMessage = 3,
  kHashSigId = 4,
  kHashGrinding = 5,
  kHashChallenge = 6,
  kHashCom1 = 7,
  kHashGamma = 8,
};
enum : uint8_t {
  kSelCommit0 = 0,
  kSelCommit1 = 1,
  kSelTree = 2,
  kSelExpand = 3
};

// A correlated-tree parameter set with lambda = 128, F = GF(16) and K =
// GF(256): n unknowns and equations, tau repetitions of trees of 2^log_n
// leaves, and w bits of grinding.
struct Params {
  const char* name;
  size_t n, tau, log_n, w;

  constexpr size_t leaves() const { return size_t{1} << log_n; }
  constexpr size_t mhat() const { return n / 2; }
  constexpr size_t eta() const { return kSeedBytes; }
  constexpr size_t x_bytes() const { return n / 2; }
  constexpr size_t delta_bytes() const { return x_bytes() - kSeedBytes; }
  // The expansion of a leaf: xbar then ubar.
  constexpr size_t exp_bytes() const { return x_bytes() + eta(); }
  // Its cipher blocks: block 0 masks the others.
  constexpr size_t exp_blocks() const {
    return (exp_bytes() + kSeedBytes - 1) / kSeedBytes;
  }
  constexpr size_t pk_bytes() const { return 2 * kSeedBytes + mhat(); }
  constexpr size_t path_bytes() const { return log_n * kSeedBytes; }
  constexpr size_t chunk_bytes() const {
    return path_bytes() + kDigestBytes + delta_bytes() + eta();
  }
  constexpr size_t sig_bytes() const {
    return kDigestBytes + kSeedBytes + kNonceBytes + tau * chunk_bytes();
  }
  // The elements of K of one equation's stream: the triangle, then b.
  constexpr size_t eq_elements() const { return n * (n + 1) / 2 + n; }
  constexpr size_t gamma_bytes() const { return eta() * mhat(); }
  constexpr size_t challenge_bytes() const { return 2 * tau; }
};
inline constexpr Params kL1Gf16FastCt{"mqom-L1-gf16-fast-ct", 64, 17, 8, 9};

namespace host {

inline constexpr sigpop::SmallField kK = sigpop::kGF256;

// The embedding of F in K: rho -> xi^7 + xi^6 + xi^5.
constexpr uint8_t lift(uint8_t a) {
  return uint8_t((a & 1) ^ (((a >> 1) & 1) * 0xe0) ^ (((a >> 2) & 1) * 0x5d) ^
                 (((a >> 3) & 1) * 0xb0));
}
// Element E of the packed vector V over F, low nibble first.
inline uint8_t nibble(const uint8_t* v, size_t e) {
  return (e & 1) ? uint8_t(v[e >> 1] >> 4) : uint8_t(v[e >> 1] & 0xf);
}
// omega_i, the evaluation point of leaf i.
constexpr uint8_t omega(size_t i) { return uint8_t(i ^ (i >> 1)); }

// SHAKE128(D || parts...) of OUT bytes.
inline ByteVec hash(uint8_t d, std::initializer_list<const ByteVec*> parts,
                    size_t out = kDigestBytes) {
  ByteVec in{d};
  for (const ByteVec* p : parts) in.insert(in.end(), p->begin(), p->end());
  return sigpop::shake128(in, out);
}

// The salt tweaked by the selector SEL and the index V.
inline Block tweaked_salt(const uint8_t* salt, uint8_t sel, uint32_t v) {
  Block t;
  for (size_t i = 0; i < kSeedBytes; ++i) t[i] = salt[i];
  const uint32_t tweak = uint32_t(sel) + 4 * v;
  t[kSeedBytes - 2] = uint8_t(tweak);
  t[kSeedBytes - 1] = uint8_t(tweak >> 8);
  return t;
}
// psi: (l || r) -> (l + r || l).
inline Block psi(const Block& s) {
  Block o;
  for (size_t i = 0; i < 8; ++i) {
    o[i] = s[i] ^ s[8 + i];
    o[8 + i] = s[i];
  }
  return o;
}
inline Block xored(Block a, const Block& b) {
  for (size_t i = 0; i < kSeedBytes; ++i) a[i] ^= b[i];
  return a;
}
using RoundKeys = std::array<Block, 11>;
// Enc(key, s) + psi(s).
inline Block enc_ff(const RoundKeys& rk, const Block& s) {
  return xored(sigpop::aes::encrypt(rk, s), psi(s));
}

// The public system: a[(i n + j) n + k] is entry (j, k) of A_i (zero above
// the diagonal) and b[i n + j] is entry j of b_i.
struct Equations {
  ByteVec a, b;
};
inline Equations expand_equations(const Params& p, const ByteVec& pk) {
  if (pk.size() != p.pk_bytes())
    throw std::invalid_argument("mqom: the public key's length");
  const size_t n = p.n, mh = p.mhat();
  Equations eq{ByteVec(mh * n * n, 0), ByteVec(mh * n, 0)};
  const size_t blocks = (p.eq_elements() + kSeedBytes - 1) / kSeedBytes;
  ByteVec stream(blocks * kSeedBytes);
  for (size_t i = 0; i < mh; ++i) {
    ByteVec in{kHashSeedEq};
    in.insert(in.end(), pk.begin(), pk.begin() + 2 * kSeedBytes);
    in.push_back(uint8_t(i));
    in.push_back(uint8_t(i >> 8));
    const ByteVec seed = sigpop::shake128(in, kSeedBytes);
    Block key;
    for (size_t q = 0; q < kSeedBytes; ++q) key[q] = seed[q];
    const RoundKeys rk = sigpop::aes::expand(key);
    for (size_t c = 0; c < blocks; ++c) {
      Block ctr{};
      for (size_t q = 0; q < 4; ++q) ctr[q] = uint8_t(uint32_t(c) >> (8 * q));
      const Block out = sigpop::aes::encrypt(rk, ctr);
      for (size_t q = 0; q < kSeedBytes; ++q)
        stream[kSeedBytes * c + q] = out[q];
    }
    size_t at = 0;
    for (size_t j = 0; j < n; ++j)
      for (size_t k = 0; k <= j; ++k) eq.a[(i * n + j) * n + k] = stream[at++];
    for (size_t j = 0; j < n; ++j) eq.b[i * n + j] = stream[at++];
  }
  return eq;
}

// SHAKE128(03 || MSG), the message's digest.
inline ByteVec message_digest(const ByteVec& msg) {
  return hash(kHashMessage, {&msg});
}

// What the verifier computes on the way, for the proof's witness.
struct Transcript {
  ByteVec sig_id, salt, nonce;
  ByteVec grinding;  // g0 || g1 || k0 || k1 as hashed
  Block c0, c1;
  std::vector<size_t> i_star;
  // Per repetition: the tree's nodes by heap index (2 N seeds; index 0, the
  // root and the hidden path are zero), the leaves' commitments, the
  // chunk's Delta and alpha1, and the recomputed values.
  std::vector<std::vector<Block>> nodes;
  std::vector<ByteVec> ls_com, delta, alpha1, com1, x_eval, u_eval, alpha0;
  ByteVec com2, presig, msg_digest, sig_id_check;
};

// The grinding ciphertexts of SIG_ID and NONCE: the hashed material, the
// two keys with their selector bits and the two plaintexts.
struct Grinding {
  ByteVec material;
  Block k0, k1, p0, p1, c0, c1;
};
inline Grinding grind(const ByteVec& sig_id, const ByteVec& nonce) {
  Grinding g;
  g.material = hash(kHashGrinding, {&sig_id}, kGrindBytes);
  const size_t gb = kSeedBytes - kNonceBytes;
  for (size_t i = 0; i < kSeedBytes; ++i) {
    g.p0[i] = i < gb ? g.material[i] : nonce[i - gb];
    g.p1[i] = i < gb ? g.material[gb + i] : nonce[i - gb];
    g.k0[i] = g.material[2 * gb + i];
    g.k1[i] = g.material[2 * gb + kSeedBytes + i];
  }
  g.k0[kSeedBytes - 1] = uint8_t((g.k0[kSeedBytes - 1] & 0x3f) | 0x80);
  g.k1[kSeedBytes - 1] = uint8_t((g.k1[kSeedBytes - 1] & 0x3f) | 0xc0);
  g.c0 = sigpop::aes::encrypt(sigpop::aes::expand(g.k0), g.p0);
  g.c1 = sigpop::aes::encrypt(sigpop::aes::expand(g.k1), g.p1);
  return g;
}

// Steps 1 to 6 on the signature SIG alone: the head, the grinding
// ciphertexts, the challenge, and per repetition the tree, the leaves'
// commitments, the evaluations and com1. False when the length is wrong.
// The grinding predicate is not checked here (grinding_passes).
inline bool open(const Params& p, const ByteVec& sig, Transcript* out) {
  if (sig.size() != p.sig_bytes()) return false;
  const size_t n = p.n, eta = p.eta(), N = p.leaves();
  Transcript& t = *out;
  t = Transcript{};
  t.sig_id.assign(sig.begin(), sig.begin() + kDigestBytes);
  t.salt.assign(sig.begin() + kDigestBytes,
                sig.begin() + kDigestBytes + kSeedBytes);
  t.nonce.assign(sig.begin() + kDigestBytes + kSeedBytes,
                 sig.begin() + kDigestBytes + kSeedBytes + kNonceBytes);
  const uint8_t* opening = sig.data() + kDigestBytes + kSeedBytes + kNonceBytes;

  const Grinding g = grind(t.sig_id, t.nonce);
  t.grinding = g.material;
  t.c0 = g.c0;
  t.c1 = g.c1;
  {
    const ByteVec c0(g.c0.begin(), g.c0.end()), c1(g.c1.begin(), g.c1.end());
    const ByteVec ch = hash(kHashChallenge, {&t.sig_id, &t.nonce, &c0, &c1},
                            p.challenge_bytes());
    for (size_t e = 0; e < p.tau; ++e)
      t.i_star.push_back((size_t(ch[2 * e]) | size_t(ch[2 * e + 1]) << 8) &
                         (N - 1));
  }

  for (size_t e = 0; e < p.tau; ++e) {
    const uint8_t* chunk = opening + e * p.chunk_bytes();
    const uint8_t* out_com = chunk + p.path_bytes();
    const uint8_t* delta = out_com + kDigestBytes;
    const uint8_t* alpha1 = delta + p.delta_bytes();
    const size_t hidden = N + t.i_star[e];

    // The tree: the path's siblings, then every node below an opened one.
    std::vector<Block> node(2 * N, Block{});
    std::vector<bool> known(2 * N, false);
    for (size_t j = 0, k = hidden; j < p.log_n; ++j, k >>= 1) {
      for (size_t q = 0; q < kSeedBytes; ++q)
        node[k ^ 1][q] = chunk[j * kSeedBytes + q];
      known[k ^ 1] = true;
    }
    for (size_t j = 1; j < p.log_n; ++j) {
      const RoundKeys rk = sigpop::aes::expand(
          tweaked_salt(t.salt.data(), kSelTree, uint32_t(e + 64 * j)));
      for (size_t k = size_t{1} << j; k < (size_t{2} << j); ++k) {
        if (!known[k]) continue;
        node[2 * k] = enc_ff(rk, node[k]);
        node[2 * k + 1] = xored(node[2 * k], node[k]);
        known[2 * k] = known[2 * k + 1] = true;
      }
    }

    // The leaves: commitments, expansions, and the two sums of the fold.
    const RoundKeys c0k = sigpop::aes::expand(
        tweaked_salt(t.salt.data(), kSelCommit0, uint32_t(e)));
    const RoundKeys c1k = sigpop::aes::expand(
        tweaked_salt(t.salt.data(), kSelCommit1, uint32_t(e)));
    std::vector<RoundKeys> xk;
    for (size_t b = 0; b < p.exp_blocks(); ++b)
      xk.push_back(sigpop::aes::expand(
          tweaked_salt(t.salt.data(), kSelExpand, uint32_t(e + 64 * b))));
    ByteVec ls_com(N * kDigestBytes);
    // sum_i exp_i as bytes, and sum_i omega_i exp_i as elements of K.
    ByteVec plain(p.exp_bytes(), 0), wx(n, 0), wu(eta, 0);
    for (size_t i = 0; i < N; ++i) {
      uint8_t* com = &ls_com[i * kDigestBytes];
      if (N + i == hidden) {
        for (size_t q = 0; q < kDigestBytes; ++q) com[q] = out_com[q];
        continue;
      }
      const Block& s = node[N + i];
      const Block a = enc_ff(c0k, s), b = enc_ff(c1k, s);
      for (size_t q = 0; q < kSeedBytes; ++q) {
        com[q] = a[q];
        com[kSeedBytes + q] = b[q];
      }
      ByteVec exp(s.begin(), s.end());
      const Block b0 = sigpop::aes::encrypt(xk[0], s);
      for (size_t blk = 1; blk < p.exp_blocks(); ++blk) {
        const Block bt = xored(sigpop::aes::encrypt(xk[blk], s), b0);
        exp.insert(exp.end(), bt.begin(), bt.end());
      }
      exp.resize(p.exp_bytes());
      const uint8_t w = omega(i);
      for (size_t q = 0; q < p.exp_bytes(); ++q) plain[q] ^= exp[q];
      for (size_t c = 0; c < n; ++c)
        wx[c] ^= kK.mul(w, lift(nibble(exp.data(), c)));
      for (size_t c = 0; c < eta; ++c) wu[c] ^= kK.mul(w, exp[p.x_bytes() + c]);
    }
    // The line's evaluations at r.
    const uint8_t r = omega(t.i_star[e]);
    ByteVec vx(n), vu(eta);
    for (size_t c = 0; c < n; ++c) {
      uint8_t sum = nibble(plain.data(), c);
      if (c >= 2 * kSeedBytes) sum ^= nibble(delta, c - 2 * kSeedBytes);
      vx[c] = wx[c] ^ kK.mul(r, lift(sum));
    }
    for (size_t c = 0; c < eta; ++c)
      vu[c] = wu[c] ^ kK.mul(r, plain[p.x_bytes() + c]);

    ByteVec in{kHashCom1, uint8_t(e)};
    in.insert(in.end(), t.salt.begin(), t.salt.end());
    in.insert(in.end(), ls_com.begin(), ls_com.end());
    in.insert(in.end(), delta, delta + p.delta_bytes());
    t.com1.push_back(sigpop::shake128(in, kDigestBytes));
    t.nodes.push_back(std::move(node));
    t.ls_com.push_back(std::move(ls_com));
    t.delta.emplace_back(delta, delta + p.delta_bytes());
    t.alpha1.emplace_back(alpha1, alpha1 + eta);
    t.x_eval.push_back(std::move(vx));
    t.u_eval.push_back(std::move(vu));
  }
  return true;
}
// Step 1's predicate: the first w - 1 bits of c0 + c1 are zero.
inline bool grinding_passes(const Params& p, const Transcript& t) {
  for (size_t bit = 0; bit + 1 < p.w; ++bit)
    if (((t.c0[bit / 8] ^ t.c1[bit / 8]) >> (bit % 8)) & 1) return false;
  return true;
}

// The verifier. With OUT, the transcript is written when the lengths are
// right, whatever the verdict.
inline bool verify(const Params& p, const ByteVec& pk, const ByteVec& msg,
                   const ByteVec& sig, Transcript* out = nullptr) {
  Transcript t;
  if (pk.size() != p.pk_bytes() || !open(p, sig, &t)) return false;
  const size_t n = p.n, mh = p.mhat(), eta = p.eta();
  t.msg_digest = message_digest(msg);
  const Equations eq = expand_equations(p, pk);
  const uint8_t* y = pk.data() + 2 * kSeedBytes;
  ByteVec com1_all, alphas;
  for (size_t e = 0; e < p.tau; ++e) {
    // alpha0 = u_eval + Gamma vz + r alpha1.
    const ByteVec &vx = t.x_eval[e], &vu = t.u_eval[e], &alpha1 = t.alpha1[e];
    const ByteVec gamma = hash(kHashGamma, {&t.com1[e]}, p.gamma_bytes());
    const uint8_t r = omega(t.i_star[e]), r2 = kK.mul(r, r);
    ByteVec vz(mh);
    for (size_t i = 0; i < mh; ++i) {
      uint8_t acc = kK.mul(y[i], r2);
      for (size_t j = 0; j < n; ++j) {
        uint8_t row = kK.mul(r, eq.b[i * n + j]);
        for (size_t k = 0; k <= j; ++k)
          row ^= kK.mul(eq.a[(i * n + j) * n + k], vx[k]);
        acc ^= kK.mul(row, vx[j]);
      }
      vz[i] = acc;
    }
    ByteVec alpha0(eta);
    for (size_t i = 0; i < eta; ++i) {
      uint8_t acc = vu[i] ^ kK.mul(r, alpha1[i]);
      for (size_t j = 0; j < mh; ++j) acc ^= kK.mul(gamma[i * mh + j], vz[j]);
      alpha0[i] = acc;
    }
    com1_all.insert(com1_all.end(), t.com1[e].begin(), t.com1[e].end());
    alphas.insert(alphas.end(), alpha0.begin(), alpha0.end());
    alphas.insert(alphas.end(), alpha1.begin(), alpha1.end());
    t.alpha0.push_back(std::move(alpha0));
  }
  t.com2 = hash(kHashCom2, {&alphas});
  t.presig = hash(kHashPresig, {&pk, &com1_all, &t.com2});
  t.sig_id_check = hash(kHashSigId, {&t.presig, &t.msg_digest});
  const bool ok = grinding_passes(p, t) && t.sig_id_check == t.sig_id;
  if (out != nullptr) *out = std::move(t);
  return ok;
}

}  // namespace host

}  // namespace proofs::gordiehowe::examples::mqom

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MQOM_MQOM_HOST_H_
