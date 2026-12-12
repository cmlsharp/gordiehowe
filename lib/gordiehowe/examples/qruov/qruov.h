// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: possession of a QR-UOV signature (round-3 specification,
// Algorithm 3; the verifier of qruov_host.h) at q = 127, in two domains.
//
// Domain H, binary, hashes: mu = SHAKE256(seed || M) (a public computation
// when M is public, a sponge call of private length otherwise), the stream
// SHAKE256(mu || salt) with the private salt, and the rejection sampling of
// Algorithm 10, which turns the stream's tau bytes into the m elements of
// the target t. Rejection sampling keeps the low seven bits v_j of every
// byte and replaces each of the first m that equals q by the next unused
// value different from q among the last T = tau - m, or by 0 when none is
// left. With e_j = [v_j = q]:
//   tail.rank   [T][T], row p one-hot at the number of accepted values
//               among the tail's first p;
//   tail.values c_k = the k-th accepted tail value, 0 when there are fewer;
//   head.rank   [m][T + 1], row j one-hot at the number of rejected values
//               among the head's first j, capped at T (none left);
//   pick_j = c_{rank_j} (0 at the cap), t_j = e_j ? pick_j : v_j.
// The ranks are advice fixed by their recurrences; everything is of degree
// at most 2 in committed bits except e (an AND of seven).
//
// Domain A, the parameter set's Goldilocks extension F over the prime
// field F_p, checks the algebra over the integers. The signature's n
// elements are committed as their seven bits each (the signature's own bit
// string), so s_a = sum 2^k b_{a,k} is an integer in [0, 127]. The
// verifier's parser is three predicates: no element equals q (the product
// of an element's bits is 0); the padding bits are absent from the witness
// (the reference requires them zero); and the first nonzero element is at
// most (q - 1) / 2, by prefix flags z_a = [s_0 .. s_{a-1} are all zero]
// and z_a (1 - [s_a = 0]) b_{a,6} = 0.
//
// Equation e is s^T Q_e s = t_e (mod q) for the symmetric matrix Q_e over
// [0, q) (qruov_host.h's quadratic_form). With d = [F : F_p] and a basis
// beta of F over F_p, d equations are packed into one of F and factored by
// the left variable, as in uov.h:
//
//   sum_a s_a (sum_b C^g_{a,b} s_b) = sum_{j<d} beta_j (t_e + q z_e),
//   C^g = sum_j beta_j Q_{g d + j},  e = g d + j,
//
// with a committed quotient z_e below 2^30. Each F_p coordinate of the left
// side is the integer s^T Q_e s, at most n^2 126^3 < 2^37, and of the right
// side t_e + q z_e < 2^37, both below p, so equality in F is equality of
// integers and gives the congruence. The n G linear forms and products are
// committed. t crosses from H to A as bits under the MAC.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_QRUOV_QRUOV_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_QRUOV_QRUOV_H_

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/qruov/qruov_host.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sigpop/aes.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/message.h"
#include "gordiehowe/lib/message_builders.h"
#include "gordiehowe/ops/operators.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::qruov {

using sigpop::Message;

// X, [P], repeated W times along a new trailing axis: [P, W].
template <class F, class T>
Expr<F, T> spread(const Expr<F, T> &x, size_t w) {
  const size_t n = x.size();
  std::vector<size_t> idx(n * w);
  for (size_t i = 0; i < idx.size(); ++i) idx[i] = i / w;
  return Expr<F, T>(x.flat().reindex(idx).reshape({n, w}));
}

// The proof of possession at the parameter set P of the proof system, for
// the QR-UOV parameters SET, with the message public (exactly MSG_BYTES
// bytes) or hidden (at most MSG_BYTES bytes).
template <class P>
struct Pop {
  using Env = HashArithEnv<P, typename P::EmulatedField>;
  using HF = typename P::HashField;
  using AF = typename Env::AF;
  using HE = typename HF::Elt;
  using AE = typename AF::Elt;
  using Sys = typename Env::Sys;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<HF, Bit>;
  static constexpr size_t kD = ExtensionTraits<AF>::degree;

  Params set;
  Message mode;
  size_t msg_bytes;
  Env env;
  size_t groups;
  lib::message::Layout layout;  // hidden messages
  Sys sys;
  Ref<HF, Bytes, Public> pk;
  Ref<HF, Bytes, Public> msg;        // public messages
  Ref<HF, Bit, Committed> salt;
  Ref<HF, Bit, Committed> x, flags;  // hidden messages
  Ref<AF, Bit, Committed> vec;       // the signature's elements, [n, 7]

  Pop(const Params &params, Message message, size_t bytes)
      : set(params),
        mode(message),
        msg_bytes(bytes),
        groups((params.m + kD - 1) / kD),
        sys(std::string("gh-sigpop-") + params.name + "-" +
            sigpop::message_name(message) + "-v1") {
    using namespace lib::keccak;
    const HF *ph = &env.hf;
    const AF *pa = &env.af;
    const AF &af = env.af;
    const Params p = set;
    const size_t n = p.n(), m = p.m, tau = p.tau_m, T = tau - m, G = groups;
    auto &h = sys.domain(sigpop::hash_profile<P>(env), "H");
    auto &A = sys.domain(domain_profile<P>(env.af, env.rsa.factory(),
                                           P::kFormat.lattice_emulated.odd),
                         "A");

    // ---------------------------------------------------------- domain H
    pk = h.pub_bytes("pk", p.pk_bytes());
    salt = h.priv(Bit{}, "sig.salt", 8 * p.salt_bytes);
    const auto keccak = keccak_batch(h, "keccak");
    Bits mu_bits;
    if (mode == Message::kPublic) {
      msg = h.pub_bytes("msg", msg_bytes);
      mu_bits = h.pub(Bit{}, "mu", 8 * kMuBytes, depends_on(pk, msg),
                      computes("qruov-mu", {kMuBytes}),
                      [ph, p](const std::vector<uint8_t> &keyb,
                              const std::vector<uint8_t> &mb) {
                        return sigpop::byte_bits(*ph, host::mu(p, keyb, mb));
                      });
    } else {
      const auto seed =
          h.pub(Bit{}, "pk.seed", 8 * kSeedBytes, depends_on(pk),
                computes("prefix", {kSeedBytes}),
                [ph](const std::vector<uint8_t> &keyb) {
                  return sigpop::byte_bits(
                      *ph, sigpop::ByteVec(keyb.begin(),
                                           keyb.begin() + kSeedBytes));
                });
      layout = lib::message::shake256_layout(kSeedBytes, msg_bytes);
      x = h.priv(Bit{}, "msg", 8 * layout.part);
      flags = h.priv(Bit{}, "msg.in_message", layout.buffer());
      mu_bits = lib::message::shake256_message(
          keccak, "mu", layout, sponge_input(seed, x), flags, kMuBytes);
    }
    const auto stream =
        shake256(keccak, "hash", sponge_input(mu_bits, salt), tau);

    // Rejection sampling.
    const Bits v = Bits(stream.out).reshape({tau, 8}).slice(0, 7, 1);
    const auto e = h.priv("rej.is_q", v.all(1));  // [tau]
    const Bits eh = Bits(e).slice(0, m), et = Bits(e).slice(m, tau);
    const Bits vh = v.slice(0, m, 0), vt = v.slice(m, tau, 0);
    const Bits at = ~et;  // accepted tail values
    auto zeros = [&](Shape s) {
      return h.constant(Bit{}, std::vector<uint64_t>(s.size(), 0), s);
    };
    auto unit = [&](size_t w) {  // 1 at index 0, [1, w]
      std::vector<uint64_t> b(w, 0);
      b[0] = 1;
      return h.constant(Bit{}, b, Shape{1, w});
    };
    // The low seven bits of stream byte I, as a byte.
    auto low7 = [ph](const std::vector<HE> &bits, size_t i) {
      unsigned b = 0;
      for (unsigned k = 0; k < kQBits; ++k)
        b |= unsigned(bits[8 * i + k] == ph->one()) << k;
      return b;
    };
    // tail.rank: row p + 1 is row p shifted up by one when tail value p is
    // accepted.
    const auto tr = h.priv(
        Bit{}, "rej.tail.rank", Shape{T, T}, depends_on(stream.out),
        [ph, low7, m, T](const std::vector<HE> &bits) {
          std::vector<HE> out(T * T, ph->zero());
          size_t rank = 0;
          for (size_t q = 0; q < T; ++q) {
            if (rank < T) out[q * T + rank] = ph->one();
            rank += low7(bits, m + q) != kQ;
          }
          return out;
        });
    const Bits trb = Bits(tr);
    {
      assert_zero(trb.slice(0, 1, 0) + unit(T), "rej.tail.rank.first");
      const Bits prev = trb.slice(0, T - 1, 0);
      const Bits shifted =
          zeros(Shape{T - 1, 1}).concat(prev.slice(0, T - 1, 1), 1);
      assert_zero(trb.slice(1, T, 0) + prev +
                      (spread(Bits(at.slice(0, T - 1)), T) & (prev + shifted)),
                  "rej.tail.rank.step");
    }
    // tail.values: c_k = sum_p accepted_p rank_p[k] v_p.
    const auto sel = h.priv("rej.tail.select", spread(at, T) & trb);  // [T, T]
    std::vector<size_t> sel_idx(T * T * 7), vt_idx(T * T * 7);
    for (size_t q = 0; q < T; ++q)
      for (size_t k = 0; k < T; ++k)
        for (size_t b = 0; b < 7; ++b) {
          sel_idx[(q * T + k) * 7 + b] = q * T + k;
          vt_idx[(q * T + k) * 7 + b] = q * 7 + b;
        }
    const auto c = h.priv(
        "rej.tail.values",
        Bits((Bits(sel).flat().reindex(sel_idx) & vt.flat().reindex(vt_idx))
                 .reshape({T, T, 7})
                 .sum(0)));  // [T, 7]
    // head.rank: row j + 1 is row j shifted up by one when head value j is
    // rejected; index T absorbs.
    const auto hr = h.priv(
        Bit{}, "rej.head.rank", Shape{m, T + 1}, depends_on(stream.out),
        [ph, low7, m, T](const std::vector<HE> &bits) {
          std::vector<HE> out(m * (T + 1), ph->zero());
          size_t rank = 0;
          for (size_t j = 0; j < m; ++j) {
            out[j * (T + 1) + std::min(rank, T)] = ph->one();
            rank += low7(bits, j) == kQ;
          }
          return out;
        });
    const Bits hrb = Bits(hr);
    {
      assert_zero(hrb.slice(0, 1, 0) + unit(T + 1), "rej.head.rank.first");
      const Bits prev = hrb.slice(0, m - 1, 0);  // [m - 1, T + 1]
      const Bits shifted =
          zeros(Shape{m - 1, 1}).concat(prev.slice(0, T, 1), 1);
      // Index k < T moves to k + 1; index T receives T - 1 and stays.
      const Bits delta = Bits(prev.slice(0, T, 1) + shifted.slice(0, T, 1))
                             .concat(shifted.slice(T, T + 1, 1), 1);
      assert_zero(hrb.slice(1, m, 0) + prev +
                      (spread(Bits(eh.slice(0, m - 1)), T + 1) & delta),
                  "rej.head.rank.step");
    }
    // pick_j = sum_{k < T} rank_j[k] c_k, and the target.
    std::vector<size_t> hr_idx(m * T * 7), c_idx(m * T * 7);
    for (size_t j = 0; j < m; ++j)
      for (size_t k = 0; k < T; ++k)
        for (size_t b = 0; b < 7; ++b) {
          hr_idx[(j * T + k) * 7 + b] = j * (T + 1) + k;
          c_idx[(j * T + k) * 7 + b] = k * 7 + b;
        }
    const auto pick = h.priv(
        "rej.pick",
        Bits((hrb.flat().reindex(hr_idx) & Bits(c).flat().reindex(c_idx))
                 .reshape({m, T, 7})
                 .sum(1)));  // [m, 7]
    const auto target =
        h.priv("target", vh + (spread(eh, 7) & (vh + Bits(pick))));  // [m, 7]

    // ---------------------------------------------------------- domain A
    vec = A.priv(Bit{}, "sig.bits", Shape{n, 7});
    const Expr<AF> b = Expr<AF>(vec);  // [n, 7]
    const AE one = af.one();
    auto consts = [&](size_t count, const AE &val, Shape s) {
      return A.constant(std::vector<AE>(count, val), std::move(s));
    };
    // No element is q.
    assert_zero(b.prod(1), "sig.not_q");
    // The first nonzero element is at most (q - 1) / 2.
    const auto bit_of = [pa](const AE &x) { return x == pa->one(); };
    const auto iz = A.priv(
        Bit{}, "sig.zero", Shape{n}, depends_on(vec),
        [pa, n, bit_of](const std::vector<AE> &bits) {
          std::vector<AE> out(n);
          for (size_t a = 0; a < n; ++a) {
            bool zero = true;
            for (size_t k = 0; k < 7; ++k) zero = zero && !bit_of(bits[7 * a + k]);
            out[a] = zero ? pa->one() : pa->zero();
          }
          return out;
        });
    const auto zc = A.priv(
        Bit{}, "sig.prefix_zero", Shape{n}, depends_on(vec),
        [pa, n, bit_of](const std::vector<AE> &bits) {
          std::vector<AE> out(n);
          bool all = true;
          for (size_t a = 0; a < n; ++a) {
            out[a] = all ? pa->one() : pa->zero();
            for (size_t k = 0; k < 7; ++k) all = all && !bit_of(bits[7 * a + k]);
          }
          return out;
        });
    const Expr<AF> ize = Expr<AF>(iz), zce = Expr<AF>(zc);
    assert_zero(ize - (consts(n * 7, one, Shape{n, 7}) - b).prod(1),
                "sig.zero.def");
    assert_zero(zce.slice(0, 1) - consts(1, one, Shape{1}),
                "sig.prefix_zero.first");
    assert_zero(zce.slice(1, n) - zce.slice(0, n - 1) * ize.slice(0, n - 1),
                "sig.prefix_zero.step");
    assert_zero(zce * (consts(n, one, Shape{n}) - ize) * b.slice(6, 7, 1).flat(),
                "sig.canonical");

    // C^g, [G n, n].
    const auto &basis = ExtensionBasis<AF>::get(af);
    std::vector<AE> beta(basis.beta.begin(), basis.beta.end());
    const auto matrix =
        A.pub(Field{}, "pk.packed", Shape{G * n, n}, depends_on(pk),
              computes("qruov-packed-map",
                       {p.l, p.v, p.m, p.fc, p.fc0, p.fe, p.aes, kD}),
              [p, pa, G, beta](const std::vector<uint8_t> &keyb) {
                const AF &f = *pa;
                const size_t n = p.n();
                host::Fq p3;
                try {
                  p3 = host::load_p3(p, keyb);
                } catch (const std::invalid_argument &e) {
                  throw StatementRefused(e.what());
                }
                // beta_j times each element of [0, q).
                std::vector<AE> scaled(kD * kQ);
                for (size_t j = 0; j < kD; ++j)
                  for (unsigned c = 0; c < kQ; ++c)
                    scaled[j * kQ + c] = f.mulf(beta[j], f.of_scalar(c));
                std::vector<AE> out(G * n * n, f.zero());
                for (size_t e = 0; e < p.m; ++e) {
                  const host::Fq q = host::quadratic_form(
                      p, host::expand_equation(p, keyb.data(), e), p3.data(), e);
                  const size_t g = e / kD, j = e % kD;
                  AE *dst = &out[g * n * n];
                  for (size_t i = 0; i < n * n; ++i)
                    f.add(dst[i], scaled[j * kQ + q[i]]);
                }
                return out;
              })
            .cache();

    // s, the linear forms and the products.
    const Expr<AF> s = Expr<AF>(vec.from_digits(2));  // [n]
    const auto forms = A.priv("map.forms", ops::RowDot(matrix)(s));
    std::vector<size_t> rep(G * n);
    for (size_t r = 0; r < rep.size(); ++r) rep[r] = r % n;
    const auto products = A.priv("map.products", forms * s.reindex(rep));
    const auto image = Expr<AF>(products).reshape(Shape{G, n}).sum(1);

    // The target in A, and the quotients.
    const auto t_a = target.to(A, "target");  // Bit [m 7]
    const auto zq = A.priv(
        Subfield{}, "map.quotient", Shape{m}, depends_on(products, t_a),
        [pa, n, m, G, bit_of](const std::vector<AE> &prod,
                              const std::vector<AE> &tbits) {
          const AF &f = *pa;
          const auto &eb = ExtensionBasis<AF>::get(f);
          std::vector<AE> out(m, f.zero());
          uint64_t ok = 1;
          for (size_t g = 0; g < G; ++g) {
            AE sum = f.zero();
            for (size_t a = 0; a < n; ++a) f.add(sum, prod[g * n + a]);
            for (size_t j = 0; j < kD && g * kD + j < m; ++j) {
              const size_t e = g * kD + j;
              const AE coord =
                  ExtensionBasis<AF>::trace(f.mulf(eb.dual[j], sum), f);
              const NatInt value = nat_of_ct(f, coord, ok);
              unsigned t = 0;
              for (unsigned k = 0; k < 7; ++k)
                t |= unsigned(bit_of(tbits[7 * e + k])) << k;
              // An honest value is t + q z; a dishonest one fails below.
              out[e] = elt_of_nat(f, (value - t) / kQ);
            }
          }
          if (!ok) throw std::runtime_error("qruov: a product outside F_p");
          return out;
        });
    assert_range(zq, Bound(1) << 30, "map.quotient.range");
    const Expr<AF> rhs =
        Expr<AF>(Expr<AF, Bit>(t_a).reshape({m, 7}).from_digits(2)) +
        Expr<AF>(zq) * consts(m, af.of_scalar(kQ), Shape{m});  // [m]
    for (size_t g = 0; g < G; ++g) {
      const size_t lo = g * kD, hi = std::min(lo + kD, m);
      const auto weights = A.constant(
          std::vector<AE>(beta.begin(), beta.begin() + (hi - lo)),
          Shape{hi - lo});
      assert_zero(image[g] - (rhs.slice(lo, hi) * weights).sum(),
                  "map.image" + std::to_string(g));
    }
  }

  Assignment statement(const sigpop::ByteVec &key,
                       const sigpop::ByteVec &message) const {
    Assignment st;
    st.set(pk, key);
    if (mode == Message::kPublic) {
      if (message.size() != msg_bytes)
        throw std::runtime_error("qruov: the public message's length");
      st.set(msg, message);
    }
    return st;
  }
  Assignment witness(const sigpop::ByteVec &message,
                     const sigpop::ByteVec &sig) const {
    if (sig.size() != set.sig_bytes())
      throw std::runtime_error("qruov: the signature's length");
    const HF &hf = env.hf;
    const AF &af = env.af;
    Assignment w;
    w.set(salt, sigpop::byte_bits(
                    hf, sigpop::ByteVec(sig.begin(),
                                        sig.begin() + set.salt_bytes)));
    // The n elements' bits are the first 7 n bits of the packed vector. The
    // rest of its last byte is padding, which the verifier requires zero
    // and the relation does not hold: a signature with nonzero padding has
    // no witness.
    const unsigned used = unsigned((kQBits * set.n()) & 7);
    if (used != 0 && (sig.back() >> used) != 0)
      throw std::runtime_error("qruov: nonzero padding bits");
    std::vector<AE> bits(7 * set.n());
    for (size_t i = 0; i < bits.size(); ++i)
      bits[i] = (sig[set.salt_bytes + (i >> 3)] >> (i & 7)) & 1 ? af.one()
                                                                : af.zero();
    w.set(vec, bits);
    if (mode == Message::kHidden) {
      if (message.size() > msg_bytes)
        throw std::runtime_error("qruov: a message beyond the maximum");
      w.set(x, sigpop::byte_bits(
                   hf, lib::message::shake256_part(layout, message)));
      w.set(flags, lib::message::length_flags(hf, layout.buffer(),
                                              layout.head + message.size()));
    }
    return w;
  }
};

}  // namespace proofs::gordiehowe::examples::qruov

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_QRUOV_QRUOV_H_
