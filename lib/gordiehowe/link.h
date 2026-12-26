// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the arithmetic of the cross-field link in the exponent
// (compiler/mac.h's link; CompileProfile::exponent_link), which takes the
// place of the MAC equality between a binary domain H over GF(2^m), m =
// 128 or 256, and an odd domain A over a field K_A = F_p^d (d = 1: a prime
// field).
//
// A's GKR ends in one input claim <w, X> + pads = known. The n_s shared
// bits s are inputs of A's circuit that A does not commit; H commits them.
// A commits one cell R, uniform in K_A, and H commits the canonical bits of
// R's d coordinates (n_m bits each, n_m the bit width of p) and one-time-pad
// bits. After A's sumcheck, on A's GKR branch:
//
//   eta      challenge, nonzero in K_A
//   mu       the prover's message, mu = eta <w_s, s> + R
//   alpha_t  rescaled case only: two challenges, nonzero in F_p, of one
//            challenge point
//   c        the prover's message, T q bits in ceil(T q / 8) bytes: bit
//            q t + j is bit j of the quotient k_t xor pad bit q t + j
//
// and then the sumcheck of the link's circuit in H (T product trees), a
// second GKR instance of H whose rows join H's before H's opening.
//
// With M = 2^m - 1 the order of GF(2^m)^*, g an element of order M
// (Powers), n = n_s + n_m the data leaves of one tree and K = 2^q >= n,
// there are two cases, by the shape alone (shape_of):
//
// EXACT, when K p < M: T = d trees, one per coordinate c of K_A over F_p,
// no rescaling. With x_c the canonical integer of coordinate c,
//   A_c,i = (eta w_i)_c    for a shared bit i,
//   A_c,r = 2^r            for bit r of R's coordinate c,
//   C_c   = mu_c,
// the honest values satisfy sum_i A_c,i b_i = C_c + k_c p over the integers
// with 0 <= k_c < K. The product check of tree c holds iff M divides D_c =
// sum_i A_c,i b_i - C_c - k_c p, and -K p < D_c < K p < M, so D_c = 0: the
// relation holds over the integers, hence modulo p in every coordinate,
// with no error.
//
// RESCALED, when K p >= M, for a prime field (d = 1): T = 2 trees over the
// same leaves, each under its own rescaling alpha_t,
//   A_t,i = canonical(alpha_t eta w_i),  A_t,r = canonical(alpha_t 2^r),
//   C_t   = canonical(alpha_t mu).
// For a false claim at most 2 floor(K p / M) + 1 residues mod p are
// multiples of M in range, so both trees pass for at most (2 floor(K p /
// M) + 1)^2 of the (p - 1)^2 pairs of rescalings (conversion_count).
//
// A shape that is in neither case (an extension field with K p >= M) is no
// link (shape_error).
//
// In GF(2^m), per tree t,
//
//   prod_i (1 + b_i (g^(A_t,i) - 1)) prod_j (1 + k_t,j (Q^(2^j) - 1)) = g^(C_t)
//
// with Q = g^(-p). The leaf constants g^(A_t,i) - 1, the quotient leaves'
// constant parts and the targets are public inputs of the link's circuit
// that both parties compute from A's transcript (encode). A's input row
// becomes
//
//   eta <w_u, u> + eta <w_pads, pads> - R = eta known - mu
//
// over its committed cells u.
//
// eta: with R_A the cell of A and R_H the element of K_A whose coordinates
// are the integers of H's bits modulo p, the two checks give eta (<w, X> +
// pads - known) = R_A - R_H, whose two sides are fixed before eta: 1 /
// (|K_A| - 1). No hardness assumption enters.
//
// Zero knowledge: (R, pad bits) -> (mu, c) is a bijection for every
// witness and every challenge, R is uniform in K_A and the pad bits are
// uniform, and no other constraint reads R, its bits or the pad bits. The
// quotients are computed with the same instructions for every witness
// (quotients).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LINK_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LINK_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/ct.h"
#include "gordiehowe/subfield.h"
#include "gordiehowe/wide_int.h"

namespace proofs::gordiehowe::link {

// The trees of a rescaled link: one per rescaling.
inline constexpr size_t kRescalings = 2;

// 2^m - 1.
inline WideUint group_order(size_t m) {
  return WideUint::pow2(unsigned(m)) - WideUint(1);
}

// The shape of a link: SHARED bits; an odd field of COORDS coordinates over
// F_p, MASK_BITS the bit width of p; TREES product trees of SHARED +
// MASK_BITS data leaves and QBITS quotient leaves each, 2^QBITS at or above
// the data leaves; EXACT, whether the relation in the exponent is an
// integer identity (no rescaling); GROUP_BITS the binary field's m; STRIDE
// the bits from one coordinate to the next in the odd field's
// serialization (coordinate_stride).
struct Shape {
  size_t shared = 0, mask_bits = 0, coords = 1, trees = 0, qbits = 0;
  bool exact = false;
  size_t group_bits = 0, stride = 0;
  // The runtime file's fields (state_io.h).
  template <class A>
  void fields(A &a) {
    a(shared, mask_bits, coords, trees, qbits, exact, group_bits, stride);
  }
  size_t leaves() const { return shared + mask_bits; }
  // One tree's public values: a constant per data leaf, a constant per
  // quotient leaf, the target.
  size_t tree_publics() const { return leaves() + qbits + 1; }
  size_t publics() const { return trees * tree_publics(); }
  size_t pad_bits() const { return trees * qbits; }
  size_t advice_bytes() const { return (pad_bits() + 7) / 8; }
  // The bits of the mask: MASK_BITS per coordinate.
  size_t mask_total() const { return coords * mask_bits; }
  // The first of tree T's MASK_BITS mask bits: its coordinate's when
  // exact, the one coordinate's otherwise.
  size_t mask_begin(size_t t) const { return exact ? t * mask_bits : 0; }
  // The rescalings drawn: none when exact.
  size_t rescalings() const { return exact ? 0 : kRescalings; }
};

// The shape of a link of SHARED bits between GF(2^GROUP_BITS) and a field
// of COORDS coordinates over F_p, serialized STRIDE bits apart (0: the
// coordinates' bits rounded up to bytes): exact when 2^q p < 2^m - 1.
inline Shape shape_of(size_t shared, const WideUint &p, size_t coords,
                      size_t group_bits, size_t stride = 0) {
  Shape s;
  s.shared = shared;
  s.mask_bits = p.bit_width();
  s.coords = coords;
  s.group_bits = group_bits;
  s.stride = stride != 0 ? stride : 8 * ((s.mask_bits + 7) / 8);
  while ((size_t(1) << s.qbits) < s.leaves()) ++s.qbits;
  s.exact = (p << unsigned(s.qbits)) < group_order(group_bits);
  s.trees = s.exact ? coords : kRescalings;
  return s;
}
// Why SH is no link, or "": the rescaled case is a prime field's.
inline std::string shape_error(const Shape &sh) {
  if (sh.group_bits != 128 && sh.group_bits != 256)
    return "the binary field is GF(2^128) or GF(2^256)";
  if (sh.stride < sh.mask_bits)
    return "the odd field's coordinates are serialized " +
           std::to_string(sh.stride) + " bits apart, fewer than the " +
           std::to_string(sh.mask_bits) + " bits of its characteristic";
  if (!sh.exact && sh.coords != 1)
    return "an extension field of characteristic p with 2^" +
           std::to_string(sh.qbits) + " p >= 2^" +
           std::to_string(sh.group_bits) +
           " - 1: neither the exact case (K p < 2^m - 1) nor the rescaled "
           "case (a prime field)";
  return "";
}

// The F_p coordinates of the odd field F (subfield.h's field_degree), and
// the bits from one coordinate to the next in its serialization
// (to_bytes_field), each coordinate a canonical little-endian integer: a
// field with packed coefficients names their width (kCoefficientBits);
// the others serialize their coordinates in whole bytes, kBytes / degree
// each.
template <class F>
constexpr size_t coordinates() {
  return field_degree<F>();
}
template <class F>
constexpr size_t coordinate_stride() {
  if constexpr (requires { F::kCoefficientBits; }) {
    return F::kCoefficientBits;
  } else {
    return 8 * (F::kBytes / field_degree<F>());
  }
}
// The shape of a link of SHARED bits between the binary field FH and the
// odd field FA of characteristic P.
template <class FH, class FA>
Shape shape_of_fields(size_t shared, const WideUint &p) {
  return shape_of(shared, p, coordinates<FA>(), FH::kBits,
                  coordinate_stride<FA>());
}

// The canonical integers of X's coordinates over F_p, STRIDE bits apart in
// X's serialization.
template <class F>
std::vector<WideUint> canonical(const F &f, const typename F::Elt &x,
                                size_t stride) {
  uint8_t b[F::kBytes];
  f.to_bytes_field(b, x);
  std::vector<WideUint> out(coordinates<F>());
  for (size_t c = 0; c < out.size(); ++c)
    for (size_t i = 0; i < stride; ++i) {
      const size_t at = c * stride + i;
      if (at >= 8 * F::kBytes) break;
      const uint64_t bit = (b[at / 8] >> (at % 8)) & 1;
      out[c].set_limb(i / 64, out[c].limb(i / 64) | (bit << (i % 64)));
    }
  return out;
}

// The number of pairs of rescalings for which a false claim passes both
// trees of a rescaled link with quotients below 2^QBITS over the
// characteristic P, in a group of order 2^M_BITS - 1: (2 floor(K p / M) +
// 1)^2, of the (p - 1)^2 pairs.
inline WideUint conversion_count(const WideUint &p, size_t qbits,
                                 size_t m_bits) {
  const WideUint m =
      WideUint(2) * ((p << unsigned(qbits)) / group_order(m_bits)) +
      WideUint(1);
  return m * m;
}

// The prime factors of 2^M_BITS - 1 (M_BITS = 128 or 256), increasing:
// those of 2^128 - 1, and for 256 those of 2^128 + 1 = 59649589127497217 x
// 5704689200685129054721 as well.
inline std::vector<WideUint> group_order_factors(size_t m_bits) {
  static const uint64_t small[] = {3,     5,      17,      257,           641,
                                   65537, 274177, 6700417, 67280421310721};
  std::vector<WideUint> out;
  for (uint64_t f : small) out.push_back(WideUint(f));
  if (m_bits == 256) {
    const WideUint f7 = WideUint::pow2(128) + WideUint(1);
    const WideUint a = WideUint(uint64_t{59649589127497217ull});
    const WideUint b = f7 / a;
    if (a * b != f7) throw std::logic_error("link: the factors of 2^128 + 1");
    out.push_back(a);
    out.push_back(b);
  }
  return out;
}

// A step of a Pratt certificate (V. Pratt, "Every prime has a succinct
// certificate", SIAM J. Comput. 4(3), 1975): the prime P, a witness A of
// multiplicative order P - 1 modulo P, and the prime factors of P - 1 with
// multiplicity. In a certificate (pratt_certificate) every factor other
// than 2 is the prime of an earlier step.
struct PrattStep {
  WideUint p, a;
  std::vector<WideUint> factors;
};

// A^E mod P.
inline WideUint pow_mod(WideUint a, const WideUint &e, const WideUint &p) {
  WideUint out(1);
  a = a % p;
  for (unsigned i = e.bit_width(); i-- > 0;) {
    out = out * out % p;
    if ((e.limb(i / 64) >> (i % 64)) & 1) out = out * a % p;
  }
  return out % p;
}

// The prime factors of N (2 <= N < 2^127), increasing, with multiplicity,
// by trial division.
inline std::vector<WideUint> trial_factors(const WideUint &n0) {
  if (n0.bit_width() > 127) throw std::logic_error("link: a factor past 2^127");
  using U = unsigned __int128;
  U n = (U(n0.limb(1)) << 64) | U(n0.limb(0));
  std::vector<WideUint> out;
  auto wide = [](U x) {
    WideUint w(uint64_t(x >> 64));
    return (w << 64u) + WideUint(uint64_t(x));
  };
  for (U d = 2; d * d <= n; d += d == 2 ? 1 : 2)
    while (n % d == 0) {
      out.push_back(wide(d));
      n /= d;
    }
  if (n > 1) out.push_back(wide(n));
  return out;
}

// The Pratt certificate of the odd primes PRIMES: a step per prime that
// some step needs (each prime, the odd prime factors of its P - 1, and so
// on), each after the steps of the factors of its P - 1, each prime once.
// The witness is the least A >= 2 of order P - 1.
inline std::vector<PrattStep> pratt_certificate(const std::vector<WideUint> &primes) {
  std::vector<PrattStep> out;
  std::function<void(const WideUint &)> add = [&](const WideUint &p) {
    if (p == WideUint(2)) return;
    for (const PrattStep &s : out)
      if (s.p == p) return;
    PrattStep st;
    st.p = p;
    st.factors = trial_factors(p - WideUint(1));
    for (const WideUint &q : st.factors) add(q);
    for (WideUint a(2);; a = a + WideUint(1)) {
      if (!(a < p)) throw std::logic_error("link: no Pratt witness of " + p.str());
      bool ok = pow_mod(a, p - WideUint(1), p) == WideUint(1);
      for (const WideUint &q : st.factors)
        ok = ok && !(pow_mod(a, (p - WideUint(1)) / q, p) == WideUint(1));
      if (ok) {
        st.a = a;
        break;
      }
    }
    out.push_back(std::move(st));
  };
  for (const WideUint &p : primes) add(p);
  return out;
}

// Whether CERT certifies every one of PRIMES (the check a Pratt
// certificate's reader makes): per step, its factors' product is P - 1,
// each factor is 2 or an earlier step's prime, A^(P-1) = 1 and A^((P-1)/q)
// != 1 mod P for each factor q; and each of PRIMES is a step's prime.
inline bool pratt_ok(const std::vector<PrattStep> &cert, const std::vector<WideUint> &primes) {
  std::vector<WideUint> seen;
  auto known = [&](const WideUint &q) {
    if (q == WideUint(2)) return true;
    for (const WideUint &x : seen)
      if (x == q) return true;
    return false;
  };
  for (const PrattStep &s : cert) {
    if (!(WideUint(2) < s.p)) return false;
    WideUint prod(1);
    for (const WideUint &q : s.factors) {
      if (!known(q)) return false;
      prod = prod * q;
    }
    if (!(prod == s.p - WideUint(1))) return false;
    if (!(pow_mod(s.a, s.p - WideUint(1), s.p) == WideUint(1))) return false;
    for (const WideUint &q : s.factors)
      if (pow_mod(s.a, (s.p - WideUint(1)) / q, s.p) == WideUint(1)) return false;
    seen.push_back(s.p);
  }
  for (const WideUint &p : primes)
    if (!known(p) || p == WideUint(2)) return false;
  return true;
}

// The Pratt certificate of the prime factors of 2^M_BITS - 1
// (group_order_factors), computed once per size.
inline const std::vector<PrattStep> &group_order_certificate(size_t m_bits) {
  if (m_bits == 128) {
    static const std::vector<PrattStep> c = pratt_certificate(group_order_factors(128));
    return c;
  }
  if (m_bits == 256) {
    static const std::vector<PrattStep> c = pratt_certificate(group_order_factors(256));
    return c;
  }
  throw std::logic_error("link: the group is GF(2^128)^* or GF(2^256)^*");
}

// The powers of a generator g of GF(2^m)^* (m = FH::kBits, 128 or 256), by
// a table per byte of the exponent, and Q = g^(-p). g is the element x when
// x has order 2^m - 1, and otherwise the first element of that order in a
// fixed sequence (a seeded generator's): the order is checked against the
// prime factors of 2^m - 1.
template <class FH>
class Powers {
 public:
  using HE = typename FH::Elt;
  static constexpr size_t kM = FH::kBits;
  static constexpr size_t kTables = kM / 8;
  // P: the odd field's characteristic.
  Powers(const FH &fh, const WideUint &p) : fh_(fh), table_(kTables * 256) {
    static_assert(kM == 128 || kM == 256,
                  "the link's group is GF(2^128)^* or GF(2^256)^*");
    const WideUint m = group_order(kM);
    // The cofactors M / f of the prime factors f of 2^m - 1.
    std::vector<WideUint> cofactors;
    for (const WideUint &f : group_order_factors(kM))
      cofactors.push_back(m / f);
    std::mt19937_64 seq(0x676f72646965ull);
    HE g = fh.of_scalar_field(0b10);
    for (size_t tries = 0;; ++tries) {
      if (tries == 1000)
        throw std::logic_error("link: no generator of the binary field's "
                               "multiplicative group found");
      if (tries > 0) {
        uint8_t bytes[FH::kBytes];
        for (auto &x : bytes) x = uint8_t(seq());
        const auto e = fh.of_bytes_field(bytes);
        if (!e) continue;
        g = *e;
      }
      fill(g);
      bool primitive = !(g == fh.zero());
      for (const WideUint &e : cofactors)
        primitive = primitive && !(pow(e) == fh.one());
      if (primitive) break;
    }
    // Q = g^(M - (p mod M)).
    q_ = pow(m - (p % m));
  }
  // g^E for any E: E is reduced modulo 2^m - 1 by folding its m-bit digits.
  // E is a public value.
  HE pow(WideUint e) const {
    const WideUint m = group_order(kM);
    while (e > m) e = (e & m) + (e >> unsigned(kM));
    HE out = fh_.one();
    bool first = true;
    for (size_t k = 0; k < kTables; ++k) {
      const size_t byte = (e.limb(k / 8) >> (8 * (k % 8))) & 0xff;
      if (byte == 0) continue;
      out = first ? table_[k * 256 + byte]
                  : fh_.mulf(out, table_[k * 256 + byte]);
      first = false;
    }
    return out;
  }
  const HE &quotient_base() const { return q_; }
  const HE &generator() const { return table_[1]; }

 private:
  // The tables of G: table_[256 k + v] = G^(v 2^(8 k)).
  void fill(const HE &g) {
    HE base = g;
    for (size_t k = 0; k < kTables; ++k) {
      HE *t = &table_[k * 256];
      t[0] = fh_.one();
      for (size_t v = 1; v < 256; ++v) t[v] = fh_.mulf(t[v - 1], base);
      base = fh_.mulf(t[255], base);
    }
  }
  const FH &fh_;
  std::vector<HE> table_;
  HE q_;
};

// Q^(2^j) - 1 for j < QBITS: the quotient leaves' coefficients, constants
// of the link's circuit.
template <class FH>
std::vector<typename FH::Elt> quotient_coefficients(const FH &fh,
                                                    const Powers<FH> &pw,
                                                    size_t qbits) {
  std::vector<typename FH::Elt> out(qbits);
  typename FH::Elt b = pw.quotient_base();
  for (size_t j = 0; j < qbits; ++j) {
    out[j] = fh.subf(b, fh.one());
    b = fh.mulf(b, b);
  }
  return out;
}

// The exponents of the trees: per tree, A_i per data leaf (the shared bits,
// then the tree's mask bits) and the target C, for the shared bits'
// weights WT (eta w_i), the message MU and, in the rescaled case, the
// rescalings ALPHA (unread when exact).
struct TreeExponents {
  std::vector<WideUint> a;
  WideUint c;
};
template <class FA>
std::vector<TreeExponents> tree_exponents(
    const FA &fa, const Shape &sh, const typename FA::Elt *alpha,
    const std::vector<typename FA::Elt> &wt, const typename FA::Elt &mu) {
  const size_t w = sh.stride;
  std::vector<TreeExponents> out(sh.trees);
  for (auto &t : out) t.a.reserve(sh.leaves());
  if (sh.exact) {
    for (size_t i = 0; i < sh.shared; ++i) {
      const auto x = canonical(fa, wt[i], w);
      for (size_t c = 0; c < sh.trees; ++c) out[c].a.push_back(x[c]);
    }
    const auto m = canonical(fa, mu, w);
    for (size_t c = 0; c < sh.trees; ++c) {
      for (size_t r = 0; r < sh.mask_bits; ++r)
        out[c].a.push_back(WideUint::pow2(unsigned(r)));
      out[c].c = m[c];
    }
    return out;
  }
  for (size_t t = 0; t < sh.trees; ++t) {
    for (size_t i = 0; i < sh.shared; ++i)
      out[t].a.push_back(canonical(fa, fa.mulf(alpha[t], wt[i]), w)[0]);
    typename FA::Elt d = alpha[t];
    for (size_t r = 0; r < sh.mask_bits; ++r) {
      out[t].a.push_back(canonical(fa, d, w)[0]);
      d = fa.addf(d, d);
    }
    out[t].c = canonical(fa, fa.mulf(alpha[t], mu), w)[0];
  }
  return out;
}

// The link's public values in H (Shape::publics), tree after tree: per
// data leaf g^(A_i) - 1, per quotient leaf j the constant part 1 +
// c_j (Q^(2^j) - 1) for the masked quotient bit c_j, and the target
// g^C. ADVICE holds the masked quotient bits (Shape::advice_bytes).
template <class FA, class FH>
std::vector<typename FH::Elt> encode(const FA &fa, const FH &fh,
                                     const Powers<FH> &pw, const Shape &sh,
                                     const typename FA::Elt *alpha,
                                     const std::vector<typename FA::Elt> &wt,
                                     const typename FA::Elt &mu,
                                     const std::vector<uint8_t> &advice) {
  std::vector<typename FH::Elt> out;
  out.reserve(sh.publics());
  const auto qc = quotient_coefficients(fh, pw, sh.qbits);
  const auto ex = tree_exponents(fa, sh, alpha, wt, mu);
  for (size_t t = 0; t < sh.trees; ++t) {
    for (const auto &a : ex[t].a) out.push_back(fh.subf(pw.pow(a), fh.one()));
    for (size_t j = 0; j < sh.qbits; ++j) {
      const size_t bit = sh.qbits * t + j;
      const bool c = (advice[bit / 8] >> (bit % 8)) & 1;
      out.push_back(c ? fh.addf(fh.one(), qc[j]) : fh.one());
    }
    out.push_back(pw.pow(ex[t].c));
  }
  return out;
}

// The quotients k_t = floor(sum_i A_t,i b_i / p) of the trees, each cut to
// QBITS bits, for the bits SHARED_BITS (0 or 1 per shared bit) and
// MASK_BITS (Shape::mask_total), with the same instructions for every bit
// vector: masked additions and a restoring division by the public p. For
// honest values the sum is C_t + k_t p with C_t < p, so k_t is the quotient
// of the relation.
template <class FA>
std::vector<uint64_t> quotients(const FA &fa, const Shape &sh,
                                const WideUint &p,
                                const typename FA::Elt *alpha,
                                const std::vector<typename FA::Elt> &wt,
                                const typename FA::Elt &mu,
                                const std::vector<uint64_t> &shared_bits,
                                const std::vector<uint64_t> &mask_bits) {
  std::vector<uint64_t> k(sh.trees, 0);
  // The sum is below 2^QBITS p.
  const unsigned width = p.bit_width() + unsigned(sh.qbits);
  const auto ex = tree_exponents(fa, sh, alpha, wt, mu);
  for (size_t t = 0; t < sh.trees; ++t) {
    WideUint s;
    for (size_t i = 0; i < sh.shared; ++i)
      s = s + (ex[t].a[i] & ct::mask_wide(shared_bits[i]));
    for (size_t r = 0; r < sh.mask_bits; ++r)
      s = s + (ex[t].a[sh.shared + r] &
               ct::mask_wide(mask_bits[sh.mask_begin(t) + r]));
    const auto qr = ct::divmod(s, p, width);
    k[t] = qr.q.limb(0) & ((uint64_t(1) << sh.qbits) - 1);
  }
  return k;
}

// The masked quotient bits: bit QBITS t + j is bit j of K[t] xor PAD[QBITS
// t + j], packed least significant first.
inline std::vector<uint8_t> mask_quotients(const Shape &sh,
                                           const std::vector<uint64_t> &k,
                                           const std::vector<uint64_t> &pad) {
  std::vector<uint8_t> out(sh.advice_bytes(), 0);
  for (size_t t = 0; t < sh.trees; ++t)
    for (size_t j = 0; j < sh.qbits; ++j) {
      const size_t bit = sh.qbits * t + j;
      const uint64_t c = ((k[t] >> j) ^ pad[bit]) & 1;
      out[bit / 8] = uint8_t(out[bit / 8] | (c << (bit % 8)));
    }
  return out;
}

// Whether ADVICE is a canonical message: its length, and no bit set at or
// above Shape::pad_bits.
inline bool canonical_advice(const Shape &sh,
                             const std::vector<uint8_t> &advice) {
  if (advice.size() != sh.advice_bytes()) return false;
  for (size_t bit = sh.pad_bits(); bit < 8 * advice.size(); ++bit)
    if ((advice[bit / 8] >> (bit % 8)) & 1) return false;
  return true;
}

// What link_tree built for one tree, for the link circuit's GKR
// certificate (emit_export.h's linkTree family): the leaves' nodes in order
// (the data leaves, then the quotient leaves), per inner node of the
// product its kids (indices into the leaves, then the inner nodes in
// creation order) and its node, and the node assert_eq returned.
struct TreeLog {
  struct Prod {
    size_t l = 0, r = 0, out = 0;
  };
  std::vector<size_t> leaves;
  std::vector<Prod> prods;
  size_t z = SIZE_MAX;
};

// The link's circuit in H over the Logic object LC: the product checks. X:
// the shared bits' wires; MASK: the mask bits' wires (Shape::mask_total);
// PAD: the one-time-pad bits' wires (Shape::pad_bits); PUB: the public
// values' wires (encode's layout); QC: the quotient leaves' coefficients
// (quotient_coefficients). LOGS, when given, receives per tree what it
// built (TreeLog; LC's wires are then node ids): the product is then built
// by the same midpoint recursion as Logic::mul, left kid first, so
// recording changes no gate.
template <class LC, class W, class HE>
void link_tree(const LC &lc, const Shape &sh, const W &x, const W &mask,
               const W &pad, const W &pub, const std::vector<HE> &qc,
               std::vector<TreeLog> *logs = nullptr) {
  if (logs != nullptr) logs->assign(sh.trees, TreeLog{});
  for (size_t t = 0; t < sh.trees; ++t) {
    const size_t at = t * sh.tree_publics();
    const size_t nl = sh.leaves() + sh.qbits;
    const auto leaf = [&](size_t i) {
      if (i < sh.leaves()) {
        // 1 + b (g^A - 1).
        const auto b =
            i < sh.shared ? x[i] : mask[sh.mask_begin(t) + i - sh.shared];
        return lc.add(lc.konst(1), lc.mul(pub[at + i], b));
      }
      // 1 + (c xor o) (Q_j - 1) = (1 + c (Q_j - 1)) + o (Q_j - 1).
      const size_t j = i - sh.leaves();
      return lc.add(pub[at + i], lc.mul(qc[j], pad[sh.qbits * t + j]));
    };
    if (logs == nullptr) {
      const auto prod = lc.mul(0, nl, leaf);
      lc.assert_eq(prod, pub[at + nl]);
      continue;
    }
    TreeLog &g = (*logs)[t];
    // Logic::mul over [i0, i1): the node and its index in the record.
    std::function<std::pair<size_t, size_t>(size_t, size_t)> prod =
        [&](size_t i0, size_t i1) -> std::pair<size_t, size_t> {
      if (i1 == i0 + 1) {
        g.leaves.push_back(leaf(i0));
        return {g.leaves.back(), i0};
      }
      const size_t im = i0 + (i1 - i0) / 2;
      const auto l = prod(i0, im);
      const auto r = prod(im, i1);
      const size_t out = lc.mul(l.first, r.first);
      g.prods.push_back({l.second, r.second, out});
      return {out, nl + g.prods.size() - 1};
    };
    const auto root = prod(0, nl);
    g.z = lc.assert_eq(root.first, pub[at + nl]);
  }
}

}  // namespace proofs::gordiehowe::link

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LINK_H_
