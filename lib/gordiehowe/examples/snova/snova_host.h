// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: SNOVA's parameters and verifier on the host (version 3
// specification, Algorithms 7, 8, 12 and 19 to 21; the reference
// pk_expand and verify of snova_ref.c at q = 16 with asymmetric public
// matrices and the fixed A, B and q), free of the proof system's headers.
//
// A signature is n = v + o matrices X_0, ..., X_{n-1} of l rows and r
// columns over F_16, entry (k, u) of X_i at element (i l + k) r + u, packed
// low nibble first, then a 16-byte salt. With S the fixed l by l matrix,
// W_a[i] = S^a X_i, the m1 public matrices P[m] of n by n blocks of l by l,
// and for mi < o and alpha < l r + 2 r the fixed A (r by r), B (r by l) and
// vectors q1, q2 of l elements,
//
//   T[m][a][b] = sum_i W_a[i]^T (sum_j P[m][i][j] W_b[j])          (r by r)
//   Y[mi] = sum_alpha A (sum_{a,b} q1[a] q2[b] T[(mi + alpha) mod m1][a][b]) B
//
// and the verifier accepts when the o l r elements Y[mi][i1][j1], at
// element (mi r + i1) l + j1, are those of
// SHAKE256(SHAKE256(pk, 48) || SHAKE256(M, 64) || salt).
//
// Each Y element is a quadratic form in the n l r elements of the
// signature. coefficient() gives its matrices in the form the relation
// packs:
//
//   Y[mi][i1][j1] = sum_alpha sum_{u,v} A[i1][u] B[v][j1]
//       sum_{i,j,k,k'} X_i[k][u] X_j[k'][v] (Q1^T P[m'][i][j] Q2)[k][k'],
//
// with Q1 = sum_a q1[a] S^a, Q2 = sum_b q2[b] S^b and m' = (mi + alpha)
// mod m1.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SNOVA_SNOVA_HOST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SNOVA_SNOVA_HOST_H_

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/host.h"

namespace proofs::gordiehowe::examples::snova {

using sigpop::ByteVec;

constexpr size_t kSeedBytes = 16;
constexpr size_t kSaltBytes = 16;
constexpr size_t kDigestBytes = 64;
constexpr size_t kPkHashBytes = 48;

// A SNOVA parameter set with q = 16 and l > 2 (the recommended sets):
// asymmetric public matrices, the fixed A, B, q of the seed "SNOVA_ABQ",
// and the key expansion by SHAKE128 in counter mode or by AES-128-CTR.
struct Params {
  const char *name;
  size_t v, o, l, r, m1;
  bool aes;

  constexpr size_t n() const { return v + o; }
  constexpr size_t lr() const { return l * r; }
  constexpr size_t alpha() const { return l * r + 2 * r; }
  // The signature's elements and the equations.
  constexpr size_t vars() const { return n() * lr(); }
  constexpr size_t eqs() const { return o * lr(); }
  constexpr size_t p22_elements() const { return m1 * o * o * l * l; }
  constexpr size_t pk_bytes() const {
    return kSeedBytes + (p22_elements() + 1) / 2;
  }
  constexpr size_t vec_bytes() const { return (vars() + 1) / 2; }
  constexpr size_t sig_bytes() const { return vec_bytes() + kSaltBytes; }
  constexpr size_t hash_bytes() const { return (eqs() + 1) / 2; }
  constexpr size_t gen_elements() const {
    return m1 * (v * v + 2 * v * o) * l * l;
  }
  constexpr size_t abq_elements() const {
    return o * alpha() * (r * r + lr() + 2 * l);
  }
};
inline constexpr Params kIK{"snova-I-K", 29, 3, 4, 8, 5, false};
inline constexpr Params kIB{"snova-I-B", 27, 4, 4, 6, 5, false};
inline constexpr Params kIS{"snova-I-S", 27, 5, 4, 4, 5, false};
inline constexpr Params kIBAes{"snova-I-B-aes", 27, 4, 4, 6, 5, true};
inline constexpr Params kIIIB{"snova-III-B", 38, 5, 4, 6, 7, false};
inline constexpr Params kVB{"snova-V-B", 40, 5, 5, 6, 6, false};

namespace host {

inline constexpr sigpop::SmallField kF = sigpop::kGF16;
using Gf = std::vector<uint8_t>;

inline uint8_t nibble(const uint8_t *v, size_t e) {
  return (e & 1) ? uint8_t(v[e >> 1] >> 4) : uint8_t(v[e >> 1] & 0xf);
}
// The first COUNT elements of BYTES, low nibble first (the reference's
// convert_bytes_to_GF and, on canonical input, expand_gf).
inline Gf elements(const uint8_t *bytes, size_t count) {
  Gf out(count);
  for (size_t e = 0; e < count; ++e) out[e] = nibble(bytes, e);
  return out;
}

// C = A B for A of AR by AC and B of AC by BC.
inline Gf mat_mul(const Gf &a, const Gf &b, size_t ar, size_t ac, size_t bc) {
  Gf c(ar * bc, 0);
  for (size_t i = 0; i < ar; ++i)
    for (size_t k = 0; k < ac; ++k) {
      const uint8_t x = a[i * ac + k];
      if (x == 0) continue;
      for (size_t j = 0; j < bc; ++j) c[i * bc + j] ^= kF.mul(x, b[k * bc + j]);
    }
  return c;
}
// Whether the square matrix A of side D is singular.
inline bool singular(Gf a, size_t d) {
  auto inv = [](uint8_t x) {
    uint8_t y = 1;
    for (unsigned e = 0; e < 14; ++e) y = kF.mul(y, x);  // x^14 = 1 / x
    return y;
  };
  for (size_t c = 0; c < d; ++c) {
    size_t p = c;
    while (p < d && a[p * d + c] == 0) ++p;
    if (p == d) return true;
    for (size_t j = 0; j < d; ++j) std::swap(a[c * d + j], a[p * d + j]);
    const uint8_t s = inv(a[c * d + c]);
    for (size_t i = c + 1; i < d; ++i) {
      const uint8_t f = kF.mul(a[i * d + c], s);
      if (f == 0) continue;
      for (size_t j = c; j < d; ++j) a[i * d + j] ^= kF.mul(f, a[c * d + j]);
    }
  }
  return false;
}

// The powers S^0 .. S^(l-1) of the fixed matrix S (S[i][j] = 8 - (i + j),
// with the last entry 9 when l = 5), as [a][i l + j].
inline std::vector<Gf> s_powers(const Params &p) {
  const size_t l = p.l;
  std::vector<Gf> s(l, Gf(l * l, 0));
  for (size_t i = 0; i < l; ++i) s[0][i * l + i] = 1;
  if (l > 1) {
    for (size_t i = 0; i < l; ++i)
      for (size_t j = 0; j < l; ++j) s[1][i * l + j] = uint8_t(8 - (i + j));
    if (l == 5) s[1][l * l - 1] = 9;
    for (size_t a = 2; a < l; ++a) s[a] = mat_mul(s[1], s[a - 1], l, l, l);
  }
  return s;
}

// The fixed A, B, q1 and q2: per (mi, alpha), A of r by r, B of r by l,
// q1 and q2 of l elements. A square l by l matrix among them that is
// singular is repaired by adding multiples of S (the reference's
// be_invertible_by_add_aS, which adds f S for f = 1, 2, ... in turn until
// the sum is invertible).
struct Abq {
  Gf a, b, q1, q2;
};
inline Abq fixed_abq(const Params &p) {
  const size_t count = p.abq_elements(), slots = p.o * p.alpha();
  const size_t l = p.l, r = p.r;
  const std::string seed = "SNOVA_ABQ";
  const ByteVec bytes = sigpop::shake256(ByteVec(seed.begin(), seed.end()), count);
  const Gf all = elements(bytes.data(), count);
  Abq out;
  out.a.assign(all.begin(), all.begin() + slots * r * r);
  out.b.assign(all.begin() + slots * r * r,
               all.begin() + slots * (r * r + l * r));
  out.q1.assign(all.begin() + slots * (r * r + l * r),
                all.begin() + slots * (r * r + l * r + l));
  out.q2.assign(all.begin() + slots * (r * r + l * r + l), all.end());
  if (r == l) {
    const Gf s1 = s_powers(p)[1];
    auto repair = [&](Gf &mats) {
      for (size_t idx = 0; idx < slots; ++idx) {
        Gf m(mats.begin() + idx * l * l, mats.begin() + (idx + 1) * l * l);
        if (singular(m, l)) {
          for (uint8_t f1 = 1; f1 < 16; ++f1) {
            for (size_t i = 0; i < l * l; ++i) m[i] ^= kF.mul(f1, s1[i]);
            if (!singular(m, l)) break;
          }
        }
        std::copy(m.begin(), m.end(), mats.begin() + idx * l * l);
      }
    };
    repair(out.a);
    repair(out.b);
  }
  return out;
}

// The key's public expansion: SHAKE128 in counter mode (block b is the
// first 168 bytes of SHAKE128(seed || b), b in eight little-endian bytes),
// or AES-128-CTR under the seed from the zero counter block.
inline ByteVec expand_seed(const Params &p, const uint8_t *seed, size_t n) {
  if (p.aes) return sigpop::aes128_ctr(seed, n);
  ByteVec out;
  for (uint64_t block = 0; out.size() < n; ++block) {
    ByteVec in(seed, seed + kSeedBytes);
    for (unsigned i = 0; i < 8; ++i) in.push_back(uint8_t(block >> (8 * i)));
    const ByteVec part = sigpop::shake128(in, std::min<size_t>(168, n - out.size()));
    out.insert(out.end(), part.begin(), part.end());
  }
  return out;
}

// The expanded key: P[m][i][j] of l by l at ((m n + i) n + j) l^2, and
// SHAKE256(pk, 48). Throws std::invalid_argument on a malformed key.
struct Expanded {
  Gf p;
  ByteVec pk_hash;
};
inline Expanded expand_pk(const Params &p, const ByteVec &pk) {
  if (pk.size() != p.pk_bytes())
    throw std::invalid_argument(std::string(p.name) + ": a public key of " +
                                std::to_string(pk.size()) + " bytes");
  // The reference's expand_gf refuses a nonzero unused nibble.
  if ((p.p22_elements() & 1) && (pk.back() & 0xf0))
    throw std::invalid_argument(std::string(p.name) +
                                ": a noncanonical public key");
  const size_t n = p.n(), v = p.v, o = p.o, l2 = p.l * p.l, m1 = p.m1;
  const Gf p22 = elements(pk.data() + kSeedBytes, p.p22_elements());
  const ByteVec gen_bytes = expand_seed(p, pk.data(), (p.gen_elements() + 1) / 2);
  const Gf gen = elements(gen_bytes.data(), p.gen_elements());
  const uint8_t *p11 = gen.data();
  const uint8_t *p12 = p11 + m1 * v * v * l2;
  const uint8_t *p21 = p11 + m1 * v * n * l2;
  Expanded out;
  out.pk_hash = sigpop::shake256(pk, kPkHashBytes);
  out.p.assign(m1 * n * n * l2, 0);
  for (size_t m = 0; m < m1; ++m)
    for (size_t i = 0; i < n; ++i)
      for (size_t j = 0; j < n; ++j) {
        const uint8_t *src;
        if (i < v && j < v) {
          src = p11 + ((m * v + i) * v + j) * l2;
        } else if (i < v) {
          src = p12 + ((m * v + i) * o + (j - v)) * l2;
        } else if (j < v) {
          src = p21 + ((m * o + (i - v)) * v + j) * l2;
        } else {
          src = p22.data() + ((m * o + (i - v)) * o + (j - v)) * l2;
        }
        std::copy(src, src + l2, out.p.begin() + ((m * n + i) * n + j) * l2);
      }
  return out;
}

// The target: the o l r elements of SHAKE256(pk_hash || digest || salt).
inline ByteVec target(const Params &p, const ByteVec &pk_hash,
                      const ByteVec &digest, const ByteVec &salt) {
  ByteVec in = pk_hash;
  in.insert(in.end(), digest.begin(), digest.end());
  in.insert(in.end(), salt.begin(), salt.end());
  return sigpop::shake256(in, p.hash_bytes());
}
inline ByteVec message_digest(const ByteVec &msg) {
  return sigpop::shake256(msg, kDigestBytes);
}

// The reference verifier.
inline bool verify(const Params &p, const ByteVec &pk, const ByteVec &msg,
                   const ByteVec &sig) {
  if (sig.size() != p.sig_bytes()) return false;
  if ((p.vars() & 1) && (sig[p.vec_bytes() - 1] & 0xf0)) return false;
  Expanded ex;
  try {
    ex = expand_pk(p, pk);
  } catch (const std::invalid_argument &) {
    return false;
  }
  const size_t n = p.n(), l = p.l, r = p.r, lr = p.lr(), m1 = p.m1, o = p.o;
  const Abq abq = fixed_abq(p);
  const auto s = s_powers(p);
  const Gf x = elements(sig.data(), p.vars());
  // W_a[i] = S^a X_i, l by r.
  std::vector<Gf> w(l * n);
  for (size_t a = 0; a < l; ++a)
    for (size_t i = 0; i < n; ++i)
      w[a * n + i] =
          mat_mul(s[a], Gf(x.begin() + i * lr, x.begin() + (i + 1) * lr), l, l, r);
  // T[m][a][b], r by r.
  std::vector<Gf> t(m1 * l * l, Gf(r * r, 0));
  for (size_t m = 0; m < m1; ++m)
    for (size_t b = 0; b < l; ++b)
      for (size_t i = 0; i < n; ++i) {
        Gf t0(lr, 0);
        for (size_t j = 0; j < n; ++j) {
          const Gf blk(ex.p.begin() + ((m * n + i) * n + j) * l * l,
                       ex.p.begin() + ((m * n + i) * n + j + 1) * l * l);
          const Gf part = mat_mul(blk, w[b * n + j], l, l, r);
          for (size_t e = 0; e < lr; ++e) t0[e] ^= part[e];
        }
        for (size_t a = 0; a < l; ++a) {
          const Gf &wa = w[a * n + i];
          Gf &acc = t[(m * l + a) * l + b];
          for (size_t u = 0; u < r; ++u)
            for (size_t vv = 0; vv < r; ++vv)
              for (size_t k = 0; k < l; ++k)
                acc[u * r + vv] ^= kF.mul(wa[k * r + u], t0[k * r + vv]);
        }
      }
  Gf y(p.eqs(), 0);
  for (size_t mi = 0; mi < o; ++mi)
    for (size_t al = 0; al < p.alpha(); ++al) {
      const size_t slot = mi * p.alpha() + al, mp = (mi + al) % m1;
      Gf mid(r * r, 0);
      for (size_t a = 0; a < l; ++a)
        for (size_t b = 0; b < l; ++b) {
          const uint8_t c =
              kF.mul(abq.q1[slot * l + a], abq.q2[slot * l + b]);
          if (c == 0) continue;
          const Gf &tt = t[(mp * l + a) * l + b];
          for (size_t e = 0; e < r * r; ++e) mid[e] ^= kF.mul(c, tt[e]);
        }
      const Gf am(abq.a.begin() + slot * r * r,
                  abq.a.begin() + (slot + 1) * r * r);
      const Gf bm(abq.b.begin() + slot * lr, abq.b.begin() + (slot + 1) * lr);
      const Gf out = mat_mul(am, mat_mul(mid, bm, r, r, l), r, r, l);
      for (size_t e = 0; e < lr; ++e) y[mi * lr + e] ^= out[e];
    }
  const ByteVec salt(sig.end() - kSaltBytes, sig.end());
  const ByteVec h = target(p, ex.pk_hash, message_digest(msg), salt);
  for (size_t e = 0; e < p.eqs(); ++e)
    if (y[e] != nibble(h.data(), e)) return false;
  return true;
}

}  // namespace host

}  // namespace proofs::gordiehowe::examples::snova

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SNOVA_SNOVA_HOST_H_
