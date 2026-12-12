// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: MAYO's parameters and verifier on the host (round-3
// specification, Algorithms 6 and 8; the reference mayo_verify_epk), free
// of the proof system's headers.
//
// R = F_16[z] / f(z) holds the vectors of m elements of F_16: element a is
// the coefficient of z^a. A signature is k vectors s_0, ..., s_{k-1} of n
// elements of F_16, packed low nibble first, then a salt. With
//
//   digest = SHAKE256(M),  hash = SHAKE256(digest || salt, m/2 + 32),
//   t = hash[0 : m/2],  key = hash[m/2 : m/2 + 16],  iv = the next 16,
//   lambda_r = element r of R of the keystream whose block j is
//              AES-128(key, iv xor j), j big-endian in the last four bytes,
//
// and u_ij in R the vector of the bilinear forms of the public matrices,
//
//   u_ii[a] = s_i^T P_a s_i,   u_ij[a] = s_i^T P_a s_j + s_j^T P_a s_i,
//
// the verifier accepts when
//
//   sum_{i <= j} z^{e(i,j)} u_ij + sum_i z^{e(0,i)} sum_r s_i[r] lambda_r = t
//
// in R, for the whipping schedule e (label l is the exponent of the pair at
// position l of the schedule's table).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MAYO_MAYO_HOST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MAYO_MAYO_HOST_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/host.h"

namespace proofs::gordiehowe::examples::mayo {

using sigpop::ByteVec;

constexpr size_t kSeedBytes = 16;
constexpr size_t kLambdaSeedBytes = 32;

// The whipping schedules: (row, column) of label l at entries 2l, 2l + 1,
// row >= column.
inline constexpr uint8_t kWhip5[] = {1, 1, 3, 2, 4, 1, 2, 0, 3, 0,
                                     4, 2, 4, 0, 4, 4, 2, 2, 4, 3,
                                     3, 1, 0, 0, 3, 3, 1, 0, 2, 1};
inline constexpr uint8_t kWhip10[] = {
    5, 1, 6, 4, 8, 5, 8, 8, 9, 2, 8, 0, 1, 1, 2, 0, 7, 2, 9, 7, 0, 0, 6,
    1, 6, 0, 5, 5, 7, 1, 3, 3, 3, 2, 7, 5, 9, 4, 4, 1, 7, 6, 8, 2, 4, 4,
    8, 3, 5, 0, 1, 0, 5, 3, 9, 0, 9, 9, 8, 7, 5, 2, 9, 8, 7, 0, 5, 4, 9,
    3, 7, 4, 6, 6, 8, 1, 7, 7, 4, 3, 4, 0, 8, 4, 4, 2, 9, 6, 3, 0, 2, 1,
    6, 5, 9, 5, 6, 3, 8, 6, 3, 1, 2, 2, 9, 1, 6, 2, 7, 3};
inline constexpr uint8_t kWhip11[] = {
    5,  4, 9,  6, 10, 8, 8,  5,  4,  0, 4,  3, 2,  2, 5,  0, 10, 5, 9,
    8,  7, 3,  3, 1,  9, 1,  1,  0,  7, 0,  3, 2,  6, 2,  10, 6, 3, 3,
    5,  1, 10, 1, 5,  3, 5,  5,  10, 4, 9,  3, 8,  8, 7,  7,  6, 5, 6,
    3,  7, 4,  8, 6,  10, 3, 3,  0,  10, 10, 7, 2,  0, 0,  8,  1, 6, 6,
    4,  4, 2,  0, 6,  0, 10, 7,  2,  1, 8,  0, 8,  2, 7,  6,  9, 2, 5,
    2,  9, 5,  7, 1,  10, 2, 8,  3,  8, 7,  9, 9,  8, 4,  1,  1, 6, 4,
    4,  2, 6,  1, 9,  7, 9,  4,  7,  5, 9,  0, 4,  1, 10, 0,  10, 9};
inline constexpr uint8_t kWhip12[] = {
    5,  0, 9,  5,  7,  4, 11, 9,  8,  4, 6,  3, 6,  4,  1,  1,  10, 3,  9,  1,
    7,  2, 10, 2,  7,  0, 11, 10, 6,  6, 11, 1, 4,  3,  9,  3,  7,  3,  11, 2,
    9,  0, 10, 5,  6,  5, 8,  5,  4,  0, 6,  0, 3,  2,  5,  4,  9,  9,  7,  6,
    1,  0, 6,  1,  11, 0, 8,  8,  9,  2, 8,  1, 10, 8,  2,  1,  11, 4,  10, 7,
    8,  2, 4,  4,  8,  3, 4,  1,  8,  6, 5,  2, 10, 9,  7,  1,  11, 5,  7,  5,
    10, 10, 9, 4,  2,  0, 3,  0,  6,  2, 3,  1, 11, 7,  10, 0,  7,  7,  9,  7,
    5,  3, 3,  3,  0,  0, 5,  5,  2,  2, 9,  6, 11, 11, 8,  7,  10, 4,  10, 1,
    5,  1, 8,  0,  11, 6, 9,  8,  11, 8, 11, 3, 4,  2,  10, 6};

// A MAYO parameter set. f(z) = z^m + tail[3] z^3 + tail[2] z^2 + tail[1] z
// + tail[0].
struct Params {
  const char *name;
  size_t n, m, o, k;
  size_t salt_bytes, digest_bytes;
  std::array<uint8_t, 4> tail;
  const uint8_t *whip;

  constexpr size_t v() const { return n - o; }
  constexpr size_t m_bytes() const { return m / 2; }
  constexpr size_t pairs() const { return k * (k + 1) / 2; }
  constexpr size_t p1_bytes() const { return m_bytes() * (v() * (v() + 1) / 2); }
  constexpr size_t p2_bytes() const { return m_bytes() * v() * o; }
  constexpr size_t p3_bytes() const { return m_bytes() * (o * (o + 1) / 2); }
  constexpr size_t pk_bytes() const { return kSeedBytes + p3_bytes(); }
  constexpr size_t vec_bytes() const { return (n * k + 1) / 2; }
  constexpr size_t sig_bytes() const { return vec_bytes() + salt_bytes; }
  constexpr size_t hash_bytes() const { return m_bytes() + kLambdaSeedBytes; }
  constexpr size_t lambda_bytes() const { return n * m_bytes(); }
  constexpr size_t lambda_blocks() const { return (lambda_bytes() + 15) / 16; }
  // The exponent of the pair {i, j}.
  constexpr size_t exponent(size_t i, size_t j) const {
    const size_t hi = i > j ? i : j, lo = i > j ? j : i;
    for (size_t l = 0; l < pairs(); ++l)
      if (whip[2 * l] == hi && whip[2 * l + 1] == lo) return l;
    return pairs();
  }
};
inline constexpr Params kMayo1{"mayo-1", 88, 80, 8, 10, 24, 32,
                               {2, 0, 4, 2}, kWhip10};
inline constexpr Params kMayo2{"mayo-2", 86, 64, 13, 5, 24, 32,
                               {8, 0, 2, 8}, kWhip5};
inline constexpr Params kMayo3{"mayo-3", 118, 108, 10, 11, 32, 48,
                               {8, 0, 1, 7}, kWhip11};
inline constexpr Params kMayo5{"mayo-5", 154, 142, 12, 12, 40, 64,
                               {4, 0, 8, 1}, kWhip12};

namespace host {

inline constexpr sigpop::SmallField kF = sigpop::kGF16;

// Nibble E of the packed vector V, low nibble first.
inline uint8_t nibble(const uint8_t *v, size_t e) {
  return (e & 1) ? uint8_t(v[e >> 1] >> 4) : uint8_t(v[e >> 1] & 0xf);
}

// An element of R: m nibbles.
using Poly = std::vector<uint8_t>;

// X z mod f, in place.
inline void times_z(const Params &p, Poly &x) {
  const uint8_t top = x[p.m - 1];
  for (size_t a = p.m - 1; a > 0; --a) x[a] = x[a - 1];
  x[0] = 0;
  for (size_t j = 0; j < 4; ++j) x[j] ^= kF.mul(top, p.tail[j]);
}
// The m by m matrix of multiplication by z^E on R: column a is z^(E + a)
// mod f, as [b][a].
inline std::vector<Poly> power_matrix(const Params &p, size_t e) {
  Poly col(p.m, 0);
  col[0] = 1;
  for (size_t i = 0; i < e; ++i) times_z(p, col);
  std::vector<Poly> mat(p.m, Poly(p.m, 0));
  for (size_t a = 0; a < p.m; ++a) {
    for (size_t b = 0; b < p.m; ++b) mat[b][a] = col[b];
    times_z(p, col);
  }
  return mat;
}

// The expanded public key P1 || P2 || P3 of the key PK: P1 and P2 from
// AES-128-CTR under the seed with a zero counter block.
inline ByteVec expand_pk(const Params &p, const ByteVec &pk) {
  if (pk.size() != p.pk_bytes())
    throw std::invalid_argument(std::string(p.name) + ": a public key of " +
                                std::to_string(pk.size()) + " bytes");
  ByteVec out = sigpop::aes128_ctr(pk.data(), p.p1_bytes() + p.p2_bytes());
  out.insert(out.end(), pk.begin() + kSeedBytes, pk.end());
  return out;
}
// The index of the coefficient vector of the entry (P, Q), P <= Q, of the
// upper triangular n by n matrices (P1 P2; 0 P3): P1 row-major, then P2,
// then P3.
inline size_t term(const Params &p, size_t r, size_t c) {
  const size_t v = p.v(), o = p.o;
  if (c < v) return r * (2 * v - r + 1) / 2 + (c - r);
  const size_t p1 = v * (v + 1) / 2;
  if (r < v) return p1 + r * o + (c - v);
  const size_t a = r - v, b = c - v;
  return p1 + v * o + a * (2 * o - a + 1) / 2 + (b - a);
}

// What the verifier derives from the message digest and the salt.
struct Derived {
  ByteVec hash;    // m/2 + 32 bytes
  ByteVec lambda;  // n m/2 bytes: element r of R at bytes [r m/2, (r+1) m/2)
};
inline ByteVec message_digest(const Params &p, const ByteVec &msg) {
  return sigpop::shake256(msg, p.digest_bytes);
}
inline Derived derive(const Params &p, const ByteVec &digest,
                      const ByteVec &salt) {
  Derived d;
  ByteVec in = digest;
  in.insert(in.end(), salt.begin(), salt.end());
  d.hash = sigpop::shake256(in, p.hash_bytes());
  sigpop::aes::Block key, iv;
  for (size_t i = 0; i < 16; ++i) {
    key[i] = d.hash[p.m_bytes() + i];
    iv[i] = d.hash[p.m_bytes() + 16 + i];
  }
  const auto rk = sigpop::aes::expand(key);
  for (size_t j = 0; j < p.lambda_blocks(); ++j) {
    sigpop::aes::Block in_block = iv;
    for (size_t b = 0; b < 4; ++b)
      in_block[12 + b] ^= uint8_t(uint32_t(j) >> (8 * (3 - b)));
    const auto out = sigpop::aes::encrypt(rk, in_block);
    d.lambda.insert(d.lambda.end(), out.begin(), out.end());
  }
  d.lambda.resize(p.lambda_bytes());
  return d;
}

// The reference verifier.
inline bool verify(const Params &p, const ByteVec &pk, const ByteVec &msg,
                   const ByteVec &sig) {
  if (sig.size() != p.sig_bytes() || pk.size() != p.pk_bytes()) return false;
  const size_t n = p.n, m = p.m, k = p.k, mb = p.m_bytes();
  const ByteVec epk = expand_pk(p, pk);
  const ByteVec salt(sig.begin() + p.vec_bytes(), sig.end());
  const Derived d = derive(p, message_digest(p, msg), salt);
  std::vector<uint8_t> s(k * n);
  for (size_t e = 0; e < k * n; ++e) s[e] = nibble(sig.data(), e);

  // u[i][j], i <= j.
  std::vector<Poly> u(k * k, Poly(m, 0));
  for (size_t i = 0; i < k; ++i)
    for (size_t j = i; j < k; ++j) {
      Poly &acc = u[i * k + j];
      for (size_t r = 0; r < n; ++r)
        for (size_t c = r; c < n; ++c) {
          uint8_t w = kF.mul(s[i * n + r], s[j * n + c]);
          if (i != j) w ^= kF.mul(s[j * n + r], s[i * n + c]);
          if (w == 0) continue;
          const uint8_t *coef = &epk[term(p, r, c) * mb];
          for (size_t a = 0; a < m; ++a) acc[a] ^= kF.mul(nibble(coef, a), w);
        }
    }
  // The linear term rides on the pairs {0, i}.
  for (size_t i = 0; i < k; ++i)
    for (size_t r = 0; r < n; ++r) {
      const uint8_t w = s[i * n + r];
      const uint8_t *lam = &d.lambda[r * mb];
      for (size_t a = 0; a < m; ++a)
        u[0 * k + i][a] ^= kF.mul(nibble(lam, a), w);
    }
  // Horner over the labels from the highest down.
  Poly y(m, 0);
  for (size_t l = p.pairs(); l-- > 0;) {
    times_z(p, y);
    const size_t hi = p.whip[2 * l], lo = p.whip[2 * l + 1];
    for (size_t a = 0; a < m; ++a) y[a] ^= u[lo * k + hi][a];
  }
  for (size_t a = 0; a < m; ++a)
    if (y[a] != nibble(d.hash.data(), a)) return false;
  return true;
}

}  // namespace host

}  // namespace proofs::gordiehowe::examples::mayo

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MAYO_MAYO_HOST_H_
