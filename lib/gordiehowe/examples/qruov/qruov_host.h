// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: QR-UOV's parameters and verifier on the host (round-3
// specification, Algorithms 3 and 7 to 11; the reference qruov_verify and
// crypto_sign_open at q = 127), free of the proof system's headers.
//
// F_{q^l} = F_q[x] / (x^l - fc x^fe - fc0). A signature is a salt and n
// elements of F_q, seven bits each, least significant first, in one bit
// string padded with zero bits to whole bytes. Read l at a time they are N
// = n / l elements of F_{q^l}: V of vinegar and M of oil. The verifier
// rejects an element equal to q, nonzero padding bits, and a vector whose
// first nonzero element exceeds (q - 1) / 2. For each equation e < m it
// expands the symmetric V by V matrix P1 and the V by M matrix P2 over
// F_{q^l} from the key's seed (stream 2 e and 2 e + 1 of the PRG, through
// the rejection sampling of Algorithm 10) and reads the symmetric M by M
// matrix P3 from the key, and accepts when
//
//   [x^(fe - 1)] (v^T P1 v + 2 v^T P2 o + o^T P3 o) = t_e,
//
// t = RejSamp(SHAKE256(SHAKE256(seed || M, 64) || salt, tau_m)).
//
// quadratic_form() gives equation e as an n by n symmetric matrix Q over
// F_q with the left side equal to s^T Q s.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_QRUOV_QRUOV_HOST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_QRUOV_QRUOV_HOST_H_

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/host.h"

namespace proofs::gordiehowe::examples::qruov {

using sigpop::ByteVec;

constexpr unsigned kQ = 127;
constexpr unsigned kQBits = 7;
constexpr size_t kSeedBytes = 16;
constexpr size_t kMuBytes = 64;
// The key's P3 is packed in chunks of this many equations, each chunk
// padded to whole bytes.
constexpr size_t kP3ChunkEqs = 8;

// A QR-UOV parameter set at q = 127.
struct Params {
  const char *name;
  size_t l, v, m;
  unsigned fc, fc0, fe;
  size_t salt_bytes;
  size_t tau_n1, tau_n2, tau_m;
  bool aes;  // the public PRG: AES-128-CTR, or SHAKE128

  constexpr size_t n() const { return v + m; }
  constexpr size_t N() const { return n() / l; }
  constexpr size_t V() const { return v / l; }
  constexpr size_t M() const { return m / l; }
  constexpr size_t n1() const { return l * V() * (V() + 1) / 2; }
  constexpr size_t n2() const { return l * V() * M(); }
  constexpr size_t p3_eq() const { return l * M() * (M() + 1) / 2; }
  static constexpr size_t packed(size_t count) {
    return (kQBits * count + 7) / 8;
  }
  constexpr size_t p3_bytes() const {
    const size_t full = m / kP3ChunkEqs, rest = m % kP3ChunkEqs;
    return full * packed(kP3ChunkEqs * p3_eq()) + packed(rest * p3_eq());
  }
  constexpr size_t pk_bytes() const { return kSeedBytes + p3_bytes(); }
  constexpr size_t vec_bytes() const { return packed(n()); }
  constexpr size_t sig_bytes() const { return salt_bytes + vec_bytes(); }
  // The coefficient of the quadratic form that the hash is compared with.
  constexpr size_t perm0() const { return fe - 1; }
};
inline constexpr Params k1L3Aes{"qruov-1-l3-aes", 3, 156, 54, 1, 1, 1,
                                16, 4267, 2916, 82, true};
inline constexpr Params k1L3AesRej{"qruov-1-l3-aes-rej", 3, 156, 54, 1, 1, 1,
                                   16, 4267, 2916, 82, true};
inline constexpr Params k1L3Shake{"qruov-1-l3-shake", 3, 156, 54, 1, 1, 1,
                                  16, 4267, 2916, 82, false};
inline constexpr Params k1L10Aes{"qruov-1-l10-aes", 10, 540, 60, 2, 1, 3,
                                 16, 15135, 3357, 89, true};
inline constexpr Params k3L3Aes{"qruov-3-l3-aes", 3, 228, 78, 1, 1, 1,
                                24, 9020, 6123, 120, true};
inline constexpr Params k5L3Aes{"qruov-5-l3-aes", 3, 306, 105, 1, 1, 1,
                                32, 16144, 11018, 162, true};

namespace host {

using Fq = std::vector<uint8_t>;

// COUNT elements of seven bits from the packed bytes SRC (the reference's
// load_fq): element i is bits [7 i, 7 i + 7) of the byte string, least
// significant first.
inline Fq unpack(const uint8_t *src, size_t count) {
  Fq out(count);
  for (size_t i = 0; i < count; ++i) {
    unsigned v = 0;
    for (unsigned b = 0; b < kQBits; ++b) {
      const size_t at = kQBits * i + b;
      v |= unsigned((src[at >> 3] >> (at & 7)) & 1) << b;
    }
    out[i] = uint8_t(v);
  }
  return out;
}
// Whether the packing of COUNT elements at SRC is canonical: zero padding
// bits and no element equal to q (load_fq_checked).
inline bool canonical(const uint8_t *src, size_t count) {
  const unsigned used = unsigned((kQBits * count) & 7);
  if (used != 0 && (src[Params::packed(count) - 1] >> used) != 0) return false;
  for (uint8_t x : unpack(src, count))
    if (x == kQ) return false;
  return true;
}

// Algorithm 10 on the TAU bytes BUF, in place: the first LENGTH entries
// are the sample.
inline void rejection_sample(uint8_t *buf, size_t tau, size_t length) {
  for (size_t i = 0; i < tau; ++i) buf[i] &= kQ;
  size_t aux = length;
  while (aux < tau && buf[aux] == kQ) ++aux;
  for (size_t i = 0; i < length; ++i) {
    if (buf[i] != kQ) continue;
    if (aux < tau) {
      buf[i] = buf[aux++];
      while (aux < tau && buf[aux] == kQ) ++aux;
    } else {
      buf[i] = 0;
    }
  }
}

// Stream INDEX of the public PRG, LEN bytes: SHAKE128(seed || INDEX), or
// AES-128-CTR under the seed with INDEX in bytes 6 and 7 of the counter
// block, both big-endian.
inline ByteVec prg(const Params &p, const uint8_t *seed, uint16_t index,
                   size_t len) {
  if (p.aes) {
    uint8_t iv[16] = {0};
    iv[6] = uint8_t(index >> 8);
    iv[7] = uint8_t(index);
    return sigpop::aes128_ctr(seed, iv, len);
  }
  ByteVec in(seed, seed + kSeedBytes);
  in.push_back(uint8_t(index >> 8));
  in.push_back(uint8_t(index));
  return sigpop::shake128(in, len);
}

// Equation E's matrices over F_{q^l}: P1 as the full symmetric [V][V][l],
// P2 as [V][M][l].
struct Blocks {
  Fq p1, p2;
};
inline Blocks expand_equation(const Params &p, const uint8_t *seed, size_t e) {
  const size_t l = p.l, V = p.V();
  ByteVec a = prg(p, seed, uint16_t(2 * e), p.tau_n1);
  rejection_sample(a.data(), p.tau_n1, p.n1());
  Blocks out;
  out.p1.assign(V * V * l, 0);
  size_t at = 0;
  for (size_t i = 0; i < V; ++i)
    for (size_t j = i; j < V; ++j) {
      std::copy(a.begin() + at, a.begin() + at + l,
                out.p1.begin() + (i * V + j) * l);
      std::copy(a.begin() + at, a.begin() + at + l,
                out.p1.begin() + (j * V + i) * l);
      at += l;
    }
  ByteVec b = prg(p, seed, uint16_t(2 * e + 1), p.tau_n2);
  rejection_sample(b.data(), p.tau_n2, p.n2());
  out.p2.assign(b.begin(), b.begin() + p.n2());
  return out;
}
// The key's P3: equation e's upper triangle, [M (M + 1) / 2][l] row-major,
// at e p3_eq(). Throws std::invalid_argument on a noncanonical key.
inline Fq load_p3(const Params &p, const ByteVec &pk) {
  if (pk.size() != p.pk_bytes())
    throw std::invalid_argument(std::string(p.name) + ": a public key of " +
                                std::to_string(pk.size()) + " bytes");
  Fq out;
  size_t offset = kSeedBytes;
  for (size_t base = 0; base < p.m; base += kP3ChunkEqs) {
    const size_t eqs = std::min(kP3ChunkEqs, p.m - base);
    const size_t count = eqs * p.p3_eq();
    if (!canonical(pk.data() + offset, count))
      throw std::invalid_argument(std::string(p.name) +
                                  ": a noncanonical public key");
    const Fq part = unpack(pk.data() + offset, count);
    out.insert(out.end(), part.begin(), part.end());
    offset += Params::packed(count);
  }
  return out;
}

// Equation E as the symmetric n by n matrix Q over F_q, [a n + b], with
// [x^perm0](v^T P1 v + 2 v^T P2 o + o^T P3 o) = s^T Q s: entry ((A, k),
// (B, k')) is sum_c P[A][B]_c R[k + k' + c], R[d] the coefficient of
// x^perm0 in x^d mod f, for the symmetric N by N matrix P = (P1 P2; P2^T
// P3) over F_{q^l}.
inline Fq quadratic_form(const Params &p, const Blocks &blk, const uint8_t *p3,
                         size_t e) {
  const size_t l = p.l, V = p.V(), M = p.M(), N = p.N(), n = p.n();
  // R[d], d <= 3 l - 3.
  std::vector<uint8_t> r(3 * l - 2, 0);
  {
    std::vector<uint32_t> pw(l, 0);
    pw[0] = 1;
    for (size_t d = 0; d < r.size(); ++d) {
      r[d] = uint8_t(pw[p.perm0()] % kQ);
      const uint32_t top = pw[l - 1];
      for (size_t i = l - 1; i > 0; --i) pw[i] = pw[i - 1];
      pw[0] = (p.fc0 * top) % kQ;
      pw[p.fe] = (pw[p.fe] + p.fc * top) % kQ;
    }
  }
  // The upper triangle of P3's equation e as a symmetric block lookup.
  std::vector<size_t> tri(M * M);
  {
    size_t at = 0;
    for (size_t i = 0; i < M; ++i)
      for (size_t j = i; j < M; ++j) tri[i * M + j] = tri[j * M + i] = at++;
  }
  const uint8_t *p3e = p3 + e * p.p3_eq();
  Fq q(n * n, 0);
  for (size_t A = 0; A < N; ++A)
    for (size_t B = 0; B < N; ++B) {
      const uint8_t *g;
      if (A < V && B < V) {
        g = &blk.p1[(A * V + B) * l];
      } else if (A < V) {
        g = &blk.p2[(A * M + (B - V)) * l];
      } else if (B < V) {
        g = &blk.p2[(B * M + (A - V)) * l];
      } else {
        g = p3e + tri[(A - V) * M + (B - V)] * l;
      }
      for (size_t k = 0; k < l; ++k)
        for (size_t kk = 0; kk < l; ++kk) {
          uint32_t acc = 0;
          for (size_t c = 0; c < l; ++c) acc += uint32_t(g[c]) * r[k + kk + c];
          q[(A * l + k) * n + B * l + kk] = uint8_t(acc % kQ);
        }
    }
  return q;
}

inline ByteVec mu(const Params &, const ByteVec &pk, const ByteVec &msg) {
  ByteVec in(pk.begin(), pk.begin() + kSeedBytes);
  in.insert(in.end(), msg.begin(), msg.end());
  return sigpop::shake256(in, kMuBytes);
}
// The hash stream SHAKE256(mu || salt), tau_m bytes, and the target t.
inline ByteVec hash_stream(const Params &p, const ByteVec &mu_bytes,
                           const ByteVec &salt) {
  ByteVec in = mu_bytes;
  in.insert(in.end(), salt.begin(), salt.end());
  return sigpop::shake256(in, p.tau_m);
}
inline Fq target(const Params &p, ByteVec stream) {
  rejection_sample(stream.data(), p.tau_m, p.m);
  return Fq(stream.begin(), stream.begin() + p.m);
}

// Whether the signature's vector is canonical: no element q, zero padding,
// and its first nonzero element at most (q - 1) / 2.
inline bool canonical_vector(const Params &p, const uint8_t *vec) {
  if (!canonical(vec, p.n())) return false;
  for (uint8_t x : unpack(vec, p.n()))
    if (x != 0) return x <= (kQ - 1) / 2;
  return true;
}

// The reference verifier (crypto_sign_open on sig || M).
inline bool verify(const Params &p, const ByteVec &pk, const ByteVec &msg,
                   const ByteVec &sig) {
  if (sig.size() != p.sig_bytes() || pk.size() != p.pk_bytes()) return false;
  const uint8_t *vec = sig.data() + p.salt_bytes;
  if (!canonical_vector(p, vec)) return false;
  Fq p3;
  try {
    p3 = load_p3(p, pk);
  } catch (const std::invalid_argument &) {
    return false;
  }
  const Fq s = unpack(vec, p.n());
  const ByteVec salt(sig.begin(), sig.begin() + p.salt_bytes);
  const Fq t = target(p, hash_stream(p, mu(p, pk, msg), salt));
  const size_t n = p.n();
  for (size_t e = 0; e < p.m; ++e) {
    const Fq q =
        quadratic_form(p, expand_equation(p, pk.data(), e), p3.data(), e);
    uint64_t acc = 0;
    for (size_t a = 0; a < n; ++a) {
      uint32_t row = 0;
      for (size_t b = 0; b < n; ++b) row += uint32_t(q[a * n + b]) * s[b];
      acc += uint64_t(row) * s[a];
    }
    if (acc % kQ != t[e]) return false;
  }
  return true;
}

}  // namespace host

}  // namespace proofs::gordiehowe::examples::qruov

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_QRUOV_QRUOV_HOST_H_
