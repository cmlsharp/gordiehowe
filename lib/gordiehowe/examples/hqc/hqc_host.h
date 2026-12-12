// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: HQC-KEM's parameters and deterministic encapsulation on the
// host (specification v5.1 of 2026; the reference implementation v5.1.0,
// hqc_kem_encaps_internal and hqc_pke_encrypt), free of the proof system's
// headers.
//
// A vector of F_2^n is a polynomial of F_2[X] / (X^n - 1), bit i its
// coefficient of X^i, packed least significant bit first. With the
// encapsulation key ek = seed || s, h the first n bits of SHAKE256(seed),
// a message m of k bytes and a salt,
//
//   (K, theta) = SHA3-512(SHA3-256(ek || 01) || m || salt || 00),
//   stream     = SHAKE256(theta), 12 w bytes: r2's, e's, r1's 4 w each,
//   u = r1 + h r2,   v = Encode(m) + Truncate(s r2 + e),
//   ciphertext = u || v || salt,
//
// where r2, e and r1 have weight w with the supports that
// vect_generate_random_support2 computes from 4 w stream bytes each:
//   support[i] = i + ((rand32_i (n - i)) >> 32) for i < w, then for
//   i = w - 2 down to 0, support[i] = i when support[i] equals a later one.
// Encode is the Reed-Solomon code over GF(2^8) (the AES polynomial)
// followed by the first-order Reed-Muller code of length 128 repeated
// n2 / 128 times; it is linear over F_2. Truncate keeps the first n1 n2
// bits. Decapsulation re-encrypts and compares, so a ciphertext
// decapsulates to K exactly when some m makes these equations hold (up to
// the decryption failure rate): encaps() is the relation the proof states.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_HQC_HQC_HOST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_HQC_HQC_HOST_H_

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/host.h"

namespace proofs::gordiehowe::examples::hqc {

using sigpop::ByteVec;

constexpr size_t kSeedBytes = 32;
constexpr size_t kSaltBytes = 16;
constexpr size_t kKeyBytes = 32;

// The Reed-Solomon generator polynomials, constant term first.
inline constexpr uint8_t kRs1[] = {74,  81,  224, 114, 221, 115, 110, 88,
                                   91,  151, 139, 151, 84,  184, 21,  242,
                                   97,  199, 87,  113, 104, 184, 197, 111,
                                   89,  81,  156, 71,  128, 217, 1};
inline constexpr uint8_t kRs3[] = {56,  180, 145, 30,  131, 105, 28,  60,  107,
                                   33,  206, 184, 155, 249, 153, 231, 112, 11,
                                   231, 1,   144, 201, 71,  62,  8,   150, 142,
                                   246, 33,  214, 26,  150, 1};
inline constexpr uint8_t kRs5[] = {
    35,  203, 35,  52,  165, 121, 125, 73,  136, 42,  235, 82,  232, 122, 67,
    98,  51,  188, 230, 82,  164, 117, 103, 184, 209, 218, 244, 181, 122, 10,
    25,  138, 216, 182, 225, 145, 100, 244, 5,   142, 213, 238, 15,  150, 59,
    28,  244, 222, 252, 85,  125, 59,  52,  215, 180, 34,  173, 208, 1};

// An HQC parameter set: n, the Reed-Solomon length n1 and dimension k (the
// message's bytes), the repeated Reed-Muller length n2, and the weight w of
// r1, r2 and e.
struct Params {
  const char *name;
  size_t n, n1, n2, k, w;
  const uint8_t *rs;

  constexpr size_t n_bytes() const { return (n + 7) / 8; }
  constexpr size_t n1n2() const { return n1 * n2; }
  constexpr size_t v_bytes() const { return n1n2() / 8; }
  constexpr size_t ek_bytes() const { return kSeedBytes + n_bytes(); }
  constexpr size_t ct_bytes() const {
    return n_bytes() + v_bytes() + kSaltBytes;
  }
  constexpr size_t statement_bytes() const { return ek_bytes() + ct_bytes(); }
  constexpr size_t stream_bytes() const { return 12 * w; }
};
inline constexpr Params kHqc1{"hqc-1", 17669, 46, 384, 16, 76, kRs1};
inline constexpr Params kHqc3{"hqc-3", 35851, 56, 640, 24, 114, kRs3};
inline constexpr Params kHqc5{"hqc-5", 57637, 90, 640, 32, 150, kRs5};

namespace host {

inline bool bit(const ByteVec &v, size_t i) { return (v[i >> 3] >> (i & 7)) & 1; }
inline void flip(ByteVec &v, size_t i) { v[i >> 3] ^= uint8_t(1u << (i & 7)); }

// Whether the n-bit vector in the bytes V has zero padding bits.
inline bool padded(const Params &p, const uint8_t *v) {
  const unsigned used = unsigned(p.n & 7);
  return used == 0 || (v[p.n_bytes() - 1] >> used) == 0;
}

// h: the first n bits of SHAKE256(seed).
inline ByteVec h_vector(const Params &p, const uint8_t *seed) {
  ByteVec h = sigpop::shake256(ByteVec(seed, seed + kSeedBytes), p.n_bytes());
  if (p.n & 7) h.back() &= uint8_t((1u << (p.n & 7)) - 1);
  return h;
}
inline ByteVec hash_ek(const ByteVec &ek) {
  ByteVec in = ek;
  in.push_back(1);
  return sigpop::sha3_256(in);
}
// K || theta.
inline ByteVec hash_g(const ByteVec &hek, const ByteVec &m,
                      const ByteVec &salt) {
  ByteVec in = hek;
  in.insert(in.end(), m.begin(), m.end());
  in.insert(in.end(), salt.begin(), salt.end());
  in.push_back(0);
  return sigpop::sha3_512(in);
}

// The support of weight w from 4 w stream bytes.
inline std::vector<uint32_t> support(const Params &p, const uint8_t *rand) {
  std::vector<uint32_t> s(p.w);
  for (size_t i = 0; i < p.w; ++i) {
    const uint64_t r = uint64_t(rand[4 * i]) | uint64_t(rand[4 * i + 1]) << 8 |
                       uint64_t(rand[4 * i + 2]) << 16 |
                       uint64_t(rand[4 * i + 3]) << 24;
    s[i] = uint32_t(i + ((r * (p.n - i)) >> 32));
  }
  for (size_t i = p.w - 1; i-- > 0;) {
    bool found = false;
    for (size_t j = i + 1; j < p.w; ++j) found = found || s[j] == s[i];
    if (found) s[i] = uint32_t(i);
  }
  return s;
}
inline ByteVec dense(const Params &p, const std::vector<uint32_t> &s) {
  ByteVec v(p.n_bytes(), 0);
  for (uint32_t x : s) flip(v, x);
  return v;
}

// The Reed-Solomon code word of the message M: n1 - k parity bytes, then
// the message.
inline ByteVec rs_encode(const Params &p, const ByteVec &m) {
  const size_t par = p.n1 - p.k;
  ByteVec cdw(p.n1, 0);
  for (size_t i = 0; i < p.k; ++i) {
    const uint8_t gate = m[p.k - 1 - i] ^ cdw[par - 1];
    for (size_t t = par - 1; t; --t)
      cdw[t] = cdw[t - 1] ^ sigpop::kGF256.mul(gate, p.rs[t]);
    cdw[0] = sigpop::kGF256.mul(gate, p.rs[0]);
  }
  for (size_t i = 0; i < p.k; ++i) cdw[par + i] = m[i];
  return cdw;
}
// The Reed-Muller code word of a byte: 128 bits in four little-endian
// 32-bit words.
inline void rm_encode(uint8_t msg, uint8_t out[16]) {
  auto mask = [&](unsigned b) { return uint32_t(-int32_t((msg >> b) & 1)); };
  uint32_t w[4];
  uint32_t first = mask(7);
  first ^= mask(0) & 0x55555555u;
  first ^= mask(1) & 0x33333333u;
  first ^= mask(2) & 0x0f0f0f0fu;
  first ^= mask(3) & 0xff00ff00u;
  first ^= mask(4) & 0xffff0000u;
  w[0] = first;
  first ^= mask(5);
  w[1] = first;
  first ^= mask(6);
  w[3] = first;
  first ^= mask(5);
  w[2] = first;
  for (unsigned j = 0; j < 4; ++j)
    for (unsigned b = 0; b < 4; ++b) out[4 * j + b] = uint8_t(w[j] >> (8 * b));
}
// Encode(M): n1 n2 bits.
inline ByteVec encode(const Params &p, const ByteVec &m) {
  const ByteVec cdw = rs_encode(p, m);
  const size_t mult = p.n2 / 128;
  ByteVec out(p.v_bytes(), 0);
  for (size_t i = 0; i < p.n1; ++i) {
    uint8_t word[16];
    rm_encode(cdw[i], word);
    for (size_t c = 0; c < mult; ++c)
      std::copy(word, word + 16, out.begin() + (i * mult + c) * 16);
  }
  return out;
}

// A S for the dense A (n bits) and the support S: the product modulo
// X^n - 1 (n bits) and, in QUOTIENT, the polynomial Q with
// A(X) S(X) = product + Q(X) (X^n - 1) over F_2[X] (n bits).
inline ByteVec cyclic_product(const Params &p, const ByteVec &a,
                              const std::vector<uint32_t> &s,
                              ByteVec *quotient = nullptr) {
  ByteVec out(p.n_bytes(), 0);
  if (quotient) quotient->assign(p.n_bytes(), 0);
  for (size_t j = 0; j < p.n; ++j) {
    if (!bit(a, j)) continue;
    for (uint32_t x : s) {
      size_t at = j + x;
      if (at >= p.n) {
        at -= p.n;
        if (quotient) flip(*quotient, at);
      }
      flip(out, at);
    }
  }
  return out;
}

// Everything deterministic encapsulation computes.
struct Trace {
  ByteVec key, theta, stream;
  std::vector<uint32_t> s_r2, s_e, s_r1;
  ByteVec r2, e, r1;       // dense, n bits
  ByteVec q_u, q_v;        // the quotients of h r2 and s r2, n bits
  ByteVec w;               // s r2 + e, n bits
  ByteVec ct;
};
// Encapsulation of M under EK with SALT. Throws std::invalid_argument on a
// malformed key.
inline Trace encaps(const Params &p, const ByteVec &ek, const ByteVec &m,
                    const ByteVec &salt) {
  if (ek.size() != p.ek_bytes() || !padded(p, ek.data() + kSeedBytes))
    throw std::invalid_argument(std::string(p.name) +
                                ": a malformed encapsulation key");
  if (m.size() != p.k || salt.size() != kSaltBytes)
    throw std::invalid_argument(std::string(p.name) + ": message or salt size");
  Trace t;
  const ByteVec g = hash_g(hash_ek(ek), m, salt);
  t.key.assign(g.begin(), g.begin() + kKeyBytes);
  t.theta.assign(g.begin() + kKeyBytes, g.end());
  t.stream = sigpop::shake256(t.theta, p.stream_bytes());
  t.s_r2 = support(p, t.stream.data());
  t.s_e = support(p, t.stream.data() + 4 * p.w);
  t.s_r1 = support(p, t.stream.data() + 8 * p.w);
  t.r2 = dense(p, t.s_r2);
  t.e = dense(p, t.s_e);
  t.r1 = dense(p, t.s_r1);
  const ByteVec h = h_vector(p, ek.data());
  const ByteVec s(ek.begin() + kSeedBytes, ek.end());
  ByteVec u = cyclic_product(p, h, t.s_r2, &t.q_u);
  for (size_t i = 0; i < u.size(); ++i) u[i] ^= t.r1[i];
  t.w = cyclic_product(p, s, t.s_r2, &t.q_v);
  for (size_t i = 0; i < t.w.size(); ++i) t.w[i] ^= t.e[i];
  ByteVec v = encode(p, m);
  for (size_t i = 0; i < v.size(); ++i) v[i] ^= t.w[i];
  t.ct = u;
  t.ct.insert(t.ct.end(), v.begin(), v.end());
  t.ct.insert(t.ct.end(), salt.begin(), salt.end());
  return t;
}

// Whether the statement STMT = ek || ciphertext is the encapsulation of M,
// and, with KEY, of that shared key.
inline bool verify(const Params &p, const ByteVec &stmt, const ByteVec *key,
                   const ByteVec &m) {
  if (stmt.size() != p.statement_bytes() || m.size() != p.k) return false;
  const ByteVec ek(stmt.begin(), stmt.begin() + p.ek_bytes());
  const ByteVec ct(stmt.begin() + p.ek_bytes(), stmt.end());
  const ByteVec salt(ct.end() - kSaltBytes, ct.end());
  try {
    const Trace t = encaps(p, ek, m, salt);
    return t.ct == ct && (key == nullptr || t.key == *key);
  } catch (const std::invalid_argument &) {
    return false;
  }
}

}  // namespace host

}  // namespace proofs::gordiehowe::examples::hqc

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_HQC_HQC_HOST_H_
