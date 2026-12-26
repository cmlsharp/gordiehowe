// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the MAC equality.
//
// The assert_same_bits calls between one binary domain H and one odd domain A
// whose operands share a phase lower to one MAC: the members' sides are
// concatenated (X_H, X_A, in declaration order), and H hosts the MAC
// whichever order the arguments come in:
//
//   B     pad of H (Field, 1)              phase 0
//   B_A   pad_copy(A, polynomial_bits(B))  phase 0, Bit w
//   beta  challenge in H
//   r     public: r[c] = beta^(c+1)
//   U     late priv value of H masked by B: U = sum_c X_H[c] r[c]; message T
//   bits  public: CoefficientBits{mac_basis} of T in A, Bit
//
// with the H predicate U = sum_c chunk_c(X_H) r_c, chunk_c the field element
// of chunk c's bits in the polynomial basis: an equality, affine in the
// committed bits once beta (and so each r_c) is public, with U read as its
// message minus its pad, which placement realizes on the linear test (its
// coefficients read the challenge). The A side is the tail
// assert_mod(B_A + sum_c MACConv(r_c)(X_A,c), bits(T), 2) (mod.h), whose
// units are the blind (below 2) and the chunks (each below convMax): one
// group (the accumulator acc = B_A + MACConv(r)(X_A) with a balanced
// radix chosen from acc_max) while acc_max fits below p, otherwise groups of
// chunks with parity bits and quotient digits, the blind entering the
// final sum. The accumulators come from popcounts
// (mac_integer_accumulators, grouped).
//
// Under CompileProfile::mac_modular_tail the A side is the tail by modular
// masking instead (tail_modular), when A's characteristic admits it; a MAC
// it does not admit, and every MAC between two odd domains, keeps the tail
// above.
//
// Between two odd domains A and B no domain hosts the MAC (mac_odd): its
// key, tag and pad are values of the binary field the compile profile
// names (CompileProfile::odd_mac_field_bits: GF(2^128) or GF(2^256)),
// which the program does not list and no domain commits.
// The pad's polynomial bits are copied into both domains, the prover sends
// the masked tag T, and each odd side is the A side above, so both sides'
// tags equal T.
//
// The per-chunk MAC ablation (CompileProfile::unsound_per_chunk_mac, a
// measurement control) lowers the binary/odd MAC to Longfellow's per-chunk
// MAC instead (per_chunk_mac below).
//
// Under CompileProfile::exponent_link the sides of an equality between a
// binary domain over GF(2^128) or GF(2^256) and an odd domain that the link
// can take (linkable below) are no MAC's: they lower to the link in the
// exponent (link below; link.h), in which the odd domain does not commit
// the shared bits. The other sides keep the MAC.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_MAC_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_MAC_H_

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <type_traits>
#include <vector>

#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"
#include "gordiehowe/core.h"
#include "gordiehowe/domain.h"
#include "gordiehowe/mac_tail.h"
#include "gordiehowe/compiler/derivation.h"
#include "gordiehowe/compiler/mod.h"
#include "gordiehowe/ops/operators.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::compiler {

// The MAC's A accumulators acc[b] = SUMS[b] + BLIND[b] as elements of FA,
// each checked below FA's characteristic P before conversion: of_scalar
// would reduce a larger one modulo P (a native F_q field) and the honest
// accumulator would be wrong. A violation is one std::runtime_error, raised
// after the conversion (ct.h).
template <class FA>
std::vector<typename FA::Elt> mac_accumulator_elements(
    const FA &fa, Bound p, const std::vector<uint64_t> &sums,
    const std::vector<typename FA::Elt> &blind) {
  std::vector<typename FA::Elt> a(sums.size());
  check(blind.size() >= sums.size(), "mac.acc: blind bits");
  uint64_t ok = 1;
  // A p beyond 128 bits (F_p256) exceeds every 64-bit sum (a public
  // choice).
  const bool wide = !p.fits128();
  const NatInt pn = nat_modulus(p);
  for (size_t i = 0; i < sums.size(); ++i) {
    const NatInt v = NatInt(sums[i]) + ct::bit_of(fa, blind[i]);
    const uint64_t below = wide ? 1 : ct::lt128(v, pn);
    ok &= below;
    // A value at or above p converts as 0 (of_scalar may refuse it).
    a[i] = elt_of_nat(fa, v & ct::mask128(below));
  }
  if (!ok)
    throw std::runtime_error("mac.acc: an accumulator is not below the "
                             "characteristic " +
                             bound_str(p) + " of the odd domain");
  return a;
}

// The grouped accumulators: for each chunk range [a, e) of GROUPS, the
// integer sums reduce(sum_{c in [a, e)} X_c * R_c) of 0/1 inputs
// (mac_integer_accumulators over the range), as elements of FA, each
// checked below FA's characteristic P. A violation is one
// std::runtime_error, raised after every group (ct.h).
template <class MF, class FA>
std::vector<typename FA::Elt> mac_grouped_accumulator_elements(
    const FA &fa, Bound p, const std::vector<uint8_t> &x,
    const std::vector<typename MF::Elt> &r, const std::vector<size_t> &taps,
    const std::vector<std::pair<size_t, size_t>> &groups) {
  constexpr size_t w = MF::kBits;
  std::vector<typename FA::Elt> out;
  out.reserve(groups.size() * w);
  uint64_t ok = 1;
  const bool wide = !p.fits128();
  const NatInt pn = nat_modulus(p);
  for (const auto &[a, e] : groups) {
    const std::vector<uint8_t> xg(x.begin() + long(a * w),
                                  x.begin() + long(e * w));
    const std::vector<typename MF::Elt> rg(r.begin() + long(a),
                                           r.begin() + long(e));
    const auto sum = ops::mac_integer_accumulators<MF>(xg, rg, taps);
    for (size_t i = 0; i < w; ++i) {
      const uint64_t below = wide ? 1 : ct::lt128(NatInt(sum[i]), pn);
      ok &= below;
      out.push_back(elt_of_nat(fa, NatInt(sum[i]) & ct::mask128(below)));
    }
  }
  if (!ok)
    throw std::runtime_error("mac.acc: a group's accumulator is not below "
                             "the characteristic " +
                             bound_str(p) + " of the odd domain");
  return out;
}

// The MAC's integer side reads each accumulator coefficient, at most the
// width W, as its centered representative, and the congruence mod 2 holds
// only if that is the coefficient itself: W <= (p - 1)/2, so FA's
// characteristic must exceed 2W. FA is always odd (E1 puts the binary domain
// on H, which takes no integer reading), and a characteristic above 2^128
// (F_p256) exceeds every width. WHAT names the equality, DOMAIN FA's domain.
template <class FA>
void mac_require_centered(const FA &fa, size_t w, const std::string &what,
                          const std::string &domain) {
  if (characteristic_above(fa, Bound(2 * w))) return;
  fail(what + ": the characteristic " + bound_str(field_characteristic(fa)) +
       " of the odd domain " + domain + " is not above 2w = " +
       std::to_string(2 * w) + "; the MAC needs p > 2w so that each "
       "accumulator coefficient (at most w) is its own centered "
       "representative");
}

// The reduction table of Logic::gf2k_mul for the field of width W whose
// x^W is the sum of x^tap over TAPS: entry i lists the coefficients of the
// product polynomial (degree at most 2W - 2) whose sum mod 2 is the
// coefficient of x^i of the reduced product, ascending: i itself and every
// k >= W with x^i in the support of x^k mod phi (ops::mac_reduction).
// Longfellow's Logic::gf2_128_mul table at GF(2^128).
inline std::vector<std::vector<uint16_t>> per_chunk_mac_reduction(
    size_t w, const std::vector<size_t> &taps) {
  const auto red = ops::mac_reduction(w, taps);
  std::vector<std::vector<uint16_t>> m(w);
  for (size_t i = 0; i < w; ++i) m[i].push_back(uint16_t(i));
  for (size_t k = w; k <= 2 * w - 2; ++k)
    for (size_t b : red[k - w]) m[b].push_back(uint16_t(k));
  return m;
}

// The MAC lowerings' closures as data (recipes.h's RecipeFn): each kind's
// make builds the closure its declaration wraps, at the compile and at a
// runtime file's load alike.
namespace mac_recipes {

// x^i in the polynomial basis of FH, i < FH::kBits.
template <class FH>
std::vector<typename FH::Elt> poly_basis(const FH &fh) {
  std::vector<typename FH::Elt> xp(FH::kBits);
  xp[0] = fh.one();
  for (size_t i = 1; i < FH::kBits; ++i)
    xp[i] = fh.mulf(xp[i - 1], fh.of_scalar_field(0b10));
  return xp;
}

// The chunk keys as drawn (independent keys).
template <class FH>
struct ChunkKeys {
  struct Params {
    template <class A>
    void fields(A &) {}
  };
  static auto make(const Params &, const FH &, const RecipeEnv &) {
    return [](const std::vector<typename FH::Elt> &bb) { return bb; };
  }
};

// The powers r_c = beta^(c + 1), c < NCH.
template <class FH>
struct ChunkPowers {
  struct Params {
    size_t nch = 0;
    template <class A>
    void fields(A &a) {
      a(nch);
    }
  };
  static auto make(const Params &p, const FH &fh, const RecipeEnv &) {
    const FH *ph = &fh;
    const size_t nch = p.nch;
    return [ph, nch](const std::vector<typename FH::Elt> &bb) {
      std::vector<typename FH::Elt> r(nch);
      typename FH::Elt a = bb[0];
      for (auto &v : r) {
        v = a;
        a = ph->mulf(a, bb[0]);
      }
      return r;
    };
  }
};

// The binary MAC's value U = sum_c r_c chunk_c(X_H), chunk_c = sum_i x^i
// X_H[c][i].
template <class FH>
struct Value {
  using HE = typename FH::Elt;
  struct Params {
    template <class A>
    void fields(A &) {}
  };
  static auto make(const Params &, const FH &fh, const RecipeEnv &) {
    const FH *ph = &fh;
    const std::vector<HE> xp = poly_basis(fh);
    return [ph, xp](const Tensor<HE> &chunks, const Tensor<HE> &r) {
      HE u = ph->zero();
      for (size_t c = 0; c < r.size(); ++c) {
        const auto bits = chunks.row(c);
        HE chunk = ph->zero();
        for (size_t i = 0; i < bits.size(); ++i)
          ph->add(chunk, ct::select(ct::mask(ct::bit_of(*ph, bits[i])), xp[i],
                                    ph->zero()));
        ph->add(u, ph->mulf(chunk, r[c]));
      }
      return std::vector<HE>{u};
    };
  }
};

// The per-chunk ablation's tags V_c = (beta + a_c) chunk_c(X_H).
template <class FH>
struct Tag {
  using HE = typename FH::Elt;
  struct Params {
    template <class A>
    void fields(A &) {}
  };
  static auto make(const Params &, const FH &fh, const RecipeEnv &) {
    const FH *ph = &fh;
    const std::vector<HE> xp = poly_basis(fh);
    return [ph, xp](const Tensor<HE> &chunks, const Tensor<HE> &k,
                    const Tensor<HE> &bb) {
      std::vector<HE> out(k.size());
      for (size_t c = 0; c < k.size(); ++c) {
        const auto bits = chunks.row(c);
        HE chunk = ph->zero();
        for (size_t i = 0; i < bits.size(); ++i)
          ph->add(chunk, ct::select(ct::mask(ct::bit_of(*ph, bits[i])), xp[i],
                                    ph->zero()));
        out[c] = ph->mulf(ph->addf(bb[0], k[c]), chunk);
      }
      return out;
    };
  }
};

// The polynomial coefficients of each element of FH, W per element, as 0/1
// elements of FA (CoefficientBits).
template <class FA, class FH>
struct CoefficientBits {
  struct Params {
    size_t w = 0;
    template <class A>
    void fields(A &a) {
      a(w);
    }
  };
  static auto make(const Params &p, const FA &fa, const RecipeEnv &) {
    const FA *pa = &fa;
    const size_t w = p.w;
    return [pa, w](const std::vector<typename FH::Elt> &t) {
      std::vector<typename FA::Elt> out(t.size() * w);
      for (size_t c = 0; c < t.size(); ++c)
        for (size_t i = 0; i < w; ++i)
          out[c * w + i] = t[c][i] ? pa->one() : pa->zero();
      return out;
    };
  }
};

// The odd MAC's value U = sum_c r_c chunk_c(X_A) in the MAC field MF, X_A
// of LEN bits of FA (node XA).
template <class MF, class FA>
struct OddValue {
  using ME = typename MF::Elt;
  using AE = typename FA::Elt;
  struct Params {
    size_t len = 0, xa = 0;
    template <class A>
    void fields(A &a) {
      a(len, xa);
    }
  };
  static auto make(const Params &p, const MF &mf, const RecipeEnv &env) {
    const MF *pm = &mf;
    const FA *pa = &env.field<FA>(p.xa);
    const std::vector<ME> xp = poly_basis(mf);
    const size_t len = p.len, w = MF::kBits;
    return [pm, pa, xp, len, w](const std::vector<AE> &x,
                                const std::vector<ME> &r) {
      ME u = pm->zero();
      for (size_t c = 0; c < r.size(); ++c) {
        ME chunk = pm->zero();
        for (size_t i = 0; i < w && c * w + i < len; ++i)
          pm->add(chunk, ct::select(ct::mask(ct::bit_of(*pa, x[c * w + i])),
                                    xp[i], pm->zero()));
        pm->add(u, pm->mulf(chunk, r[c]));
      }
      return std::vector<ME>{u};
    };
  }
};

// The modular tail's s_i = u_i - T_i + c_i per tag bit (mac_tail.h), with
// no branch on a witness value: a cell that is no integer below 2 Qbar (a
// test's changed cell) reads as 0, and a negative s as 0. LEN bits of
// X_A over NCH chunks; R the powers' node (its field FH).
template <class FA, class FH>
struct TailSums {
  struct Params {
    size_t len = 0, nch = 0, r = 0;
    uint64_t qbar = 0;
    template <class A>
    void fields(A &a) {
      a(len, nch, r, qbar);
    }
  };
  static auto sums(const Params &q, const FA &fa, const RecipeEnv &env) {
    const FA *pa = &fa;
    const Bound p = field_characteristic(fa);
    const size_t len = q.len, nch = q.nch, w = FH::kBits;
    const uint64_t qbar = q.qbar;
    const auto taps = ops::mac_taps(env.field<FH>(q.r));
    return [pa, p, len, nch, w, taps, qbar](
               const std::vector<typename FA::Elt> &x,
               const std::vector<typename FH::Elt> &r,
               const std::vector<typename FA::Elt> &c,
               const std::vector<typename FA::Elt> &t) {
      std::vector<uint8_t> xx(nch * w, 0);
      for (size_t i = 0; i < len; ++i) xx[i] = uint8_t(ct::bit_of(*pa, x[i]));
      const auto u = ops::mac_integer_accumulators<FH>(xx, r, taps, p);
      std::vector<uint64_t> out(w);
      for (size_t i = 0; i < w; ++i) {
        uint64_t ok = 1;
        const NatInt cn = nat_of_ct(*pa, c[i], ok);
        const uint64_t small = ct::lt128(cn, NatInt(2 * qbar));
        const uint64_t ci = uint64_t(cn) & ct::mask(small);
        const uint64_t v = u[i] + ci;
        out[i] = v - (ct::bit_of(*pa, t[i]) & ct::nonzero(v));
      }
      return out;
    };
  }
};
// The tail's quotients m_i = (s_i / 2) mod Qbar.
template <class FA, class FH>
struct TailQuotient {
  using Params = typename TailSums<FA, FH>::Params;
  static auto make(const Params &q, const FA &fa, const RecipeEnv &env) {
    const FA *pa = &fa;
    const uint64_t qbar = q.qbar;
    auto sums = TailSums<FA, FH>::sums(q, fa, env);
    return [pa, sums, qbar](const std::vector<typename FA::Elt> &x,
                            const std::vector<typename FH::Elt> &r,
                            const std::vector<typename FA::Elt> &c,
                            const std::vector<typename FA::Elt> &t) {
      std::vector<typename FA::Elt> out;
      for (uint64_t v : sums(x, r, c, t))
        out.push_back(pa->of_scalar(mac_tail_split(v, qbar).m));
      return out;
    };
  }
};
// The tail's carries floor((s_i / 2) / Qbar).
template <class FA, class FH>
struct TailCarry {
  using Params = typename TailSums<FA, FH>::Params;
  static auto make(const Params &q, const FA &fa, const RecipeEnv &env) {
    const FA *pa = &fa;
    const uint64_t qbar = q.qbar;
    auto sums = TailSums<FA, FH>::sums(q, fa, env);
    return [pa, sums, qbar](const std::vector<typename FA::Elt> &x,
                            const std::vector<typename FH::Elt> &r,
                            const std::vector<typename FA::Elt> &c,
                            const std::vector<typename FA::Elt> &t) {
      std::vector<typename FA::Elt> out;
      for (uint64_t v : sums(x, r, c, t))
        out.push_back(ct::bit_elt(*pa, mac_tail_split(v, qbar).carry));
      return out;
    };
  }
};

// The published tail's accumulators over every unit: the blind plus the
// popcount accumulators of LEN bits of X_A over NCH chunks (R the powers'
// node).
template <class FA, class FH>
struct TailAccumulators {
  struct Params {
    size_t len = 0, nch = 0, r = 0;
    template <class A>
    void fields(A &a) {
      a(len, nch, r);
    }
  };
  static auto make(const Params &q, const FA &fa, const RecipeEnv &env) {
    const FA *pa = &fa;
    const Bound p = field_characteristic(fa);
    const size_t len = q.len, nch = q.nch, w = FH::kBits;
    const auto taps = ops::mac_taps(env.field<FH>(q.r));
    return [pa, p, len, nch, w, taps](const std::vector<typename FA::Elt> &x,
                                      const std::vector<typename FH::Elt> &r,
                                      const std::vector<typename FA::Elt> &bl) {
      std::vector<uint8_t> xx(nch * w, 0);
      for (size_t i = 0; i < len; ++i) xx[i] = uint8_t(ct::bit_of(*pa, x[i]));
      const auto sum = ops::mac_integer_accumulators<FH>(xx, r, taps, p);
      return mac_accumulator_elements(*pa, p, sum, bl);
    };
  }
};
// The same over the chunk ranges CHUNKS, without the blind.
template <class FA, class FH>
struct TailGroupAccumulators {
  struct Params {
    size_t len = 0, nch = 0, r = 0;
    std::vector<std::pair<size_t, size_t>> chunks;
    template <class A>
    void fields(A &a) {
      a(len, nch, r, chunks);
    }
  };
  static auto make(const Params &q, const FA &fa, const RecipeEnv &env) {
    const FA *pa = &fa;
    const Bound p = field_characteristic(fa);
    const size_t len = q.len, nch = q.nch, w = FH::kBits;
    const auto taps = ops::mac_taps(env.field<FH>(q.r));
    const auto chunks = q.chunks;
    return [pa, p, len, nch, w, taps, chunks](
               const std::vector<typename FA::Elt> &x,
               const std::vector<typename FH::Elt> &r) {
      std::vector<uint8_t> xx(nch * w, 0);
      for (size_t i = 0; i < len; ++i) xx[i] = uint8_t(ct::bit_of(*pa, x[i]));
      return mac_grouped_accumulator_elements<FH>(*pa, p, xx, r, taps, chunks);
    };
  }
};

// The link in the exponent's spec (LinkSpec) in its domain of field FA,
// to the binary domain of field FH in a system of field set S: NAME, the
// shape SH over F_P, the shared values INPUTS, the mask MASK (a key pad of
// FA) and the one-time pad OTP (a key pad of FH, whose field the spec's
// publication reads).
template <class S, class FA, class FH>
struct Link final
    : RecipeKind<FA, Link<S, FA, FH>, LinkRecipeBase<FA>> {
  using AE = typename FA::Elt;
  using HE = typename FH::Elt;
  std::string name;
  link::Shape sh;
  Bound p = 0;
  std::vector<size_t> inputs;
  size_t mask = 0, otp = 0;
  template <class A>
  void io(A &a) {
    a(name, sh, p, inputs, mask, otp);
  }
  std::shared_ptr<const LinkSpec<FA>> spec(
      const RecipeEnv &env) const override {
    auto spec = std::make_shared<LinkSpec<FA>>();
    spec->name = name;
    spec->shape = sh;
    spec->p = p;
    spec->inputs = inputs;
    spec->mask = mask;
    const FH *ph = &env.field<FH>(otp);
    const FA *pa = this->f;
    const auto powers = std::make_shared<link::Powers<FH>>(*ph, p);
    const size_t otp_id = otp;
    const link::Shape shape = sh;
    spec->pad_bits = [ph, otp_id](const ValueReader &v) {
      const auto &o = v.template get<FH>(otp_id);
      std::vector<uint64_t> out(o.size());
      for (size_t i = 0; i < o.size(); ++i) out[i] = ct::bit_of(*ph, o[i]);
      return out;
    };
    spec->publish = [ph, pa, powers, shape](
                        void *run, void *ts, const AE *alpha,
                        const std::vector<AE> &wt, const AE &mu,
                        const std::vector<uint8_t> &advice) {
      auto *lr = static_cast<LinkRun<S> *>(run);
      const std::vector<HE> pub =
          link::encode(*pa, *ph, *powers, shape, alpha, wt, mu, advice);
      return lr->tree(*static_cast<typename LinkRun<S>::Transcript *>(ts),
                      &pub);
    };
    spec->recipe = this->shared_from_this();
    return spec;
  }
};

}  // namespace mac_recipes

template <class S>
class EqualityLoweringImpl : Lowering {
 public:
  // MEMBERS: the (x, y) node pairs of the equalities this lowering merges
  // into one MAC (X, Y's own first).
  template <class F1, class F2>
  static void run(ConstraintSystemBuilder<S> &b, Ref<F1> x, Ref<F2> y,
                  const std::vector<std::pair<size_t, size_t>> &members,
                  size_t index) {
    const auto &N = b.system().graph().nodes;
    const Node &nx = N.at(x.id), &ny = N.at(y.id);
    const std::string what =
        "assert_same_bits(" + nx.name + ", " + ny.name + ")";
    if (nx.domain < 0 && ny.domain < 0)
      fail(what + ": both sides are public values");
    if (nx.n != ny.n)
      fail(what + ": lengths " + std::to_string(nx.n) + " and " +
           std::to_string(ny.n) + " differ");
    // One domain (a public side belongs to the other's domain).
    if (nx.domain < 0 || ny.domain < 0 || nx.domain == ny.domain)
      fail(what + ": the two sides lie in different fields of one domain");
    const auto &D = b.system().domains();
    const std::string d1 = D.at(nx.domain)->name, d2 = D.at(ny.domain)->name;
    // E1: orientation. H is the binary domain, A the odd one.
    if constexpr (!F1::kCharacteristicTwo && !F2::kCharacteristicTwo) {
      // Two odd domains: the MAC over the profile's binary field, which no
      // domain hosts (mac_odd).
      std::vector<Ref<F1>> xs;
      std::vector<Ref<F2>> ys;
      std::vector<std::string> names;
      auto &d1t = typed<F1>(b, nx.domain);
      auto &d2t = typed<F2>(b, ny.domain);
      for (const auto &[u, v] : members) {
        const bool fwd = N.at(u).domain == nx.domain;
        const size_t a = fwd ? u : v, c = fwd ? v : u;
        xs.push_back(ref_of(d1t, a));
        ys.push_back(ref_of(d2t, c));
        names.push_back("assert_same_bits(" + N.at(u).name + ", " +
                        N.at(v).name + ")");
        if (N.at(a).n != N.at(c).n)
          fail(names.back() + ": lengths " + std::to_string(N.at(a).n) +
               " and " + std::to_string(N.at(c).n) + " differ");
      }
      mac_odd(b, xs, ys, names, index);
    } else if constexpr (F1::kCharacteristicTwo && F2::kCharacteristicTwo) {
      fail(what + ": domains " + d1 + " (characteristic 2) and " + d2 +
           " (characteristic 2); the MAC equality needs one binary and one "
           "odd-characteristic domain; binary/binary equality is not "
           "implemented");
    } else {
      // The members' sides, X's domain first.
      std::vector<Ref<F1>> xs;
      std::vector<Ref<F2>> ys;
      std::vector<std::string> names;
      auto &d1t = typed<F1>(b, nx.domain);
      auto &d2t = typed<F2>(b, ny.domain);
      for (const auto &[u, v] : members) {
        const bool fwd = N.at(u).domain == nx.domain;
        const size_t a = fwd ? u : v, c = fwd ? v : u;
        xs.push_back(ref_of(d1t, a));
        ys.push_back(ref_of(d2t, c));
        names.push_back("assert_same_bits(" + N.at(u).name + ", " +
                        N.at(v).name + ")");
        if (N.at(a).n != N.at(c).n)
          fail(names.back() + ": lengths " + std::to_string(N.at(a).n) +
               " and " + std::to_string(N.at(c).n) + " differ");
      }
      if constexpr (F1::kCharacteristicTwo)
        mac(b, xs, ys, names, index);
      else
        mac(b, ys, xs, names, index);
    }
  }

 private:
  template <class F>
  static std::string characteristic(const F &f) {
    try {
      return bound_str(field_characteristic(f));
    } catch (const CompileError &) {
      return "p > 2^128";
    }
  }

  template <class F>
  static Domain<F> &typed(ConstraintSystemBuilder<S> &b, int d) {
    auto *t = dynamic_cast<Domain<F> *>(
        b.system().domains().at(d).get());
    if (t == nullptr) fail("assert_same_bits: a domain of another field");
    return *t;
  }

  // Whether an affine row reads node ID of domain D: no value only a
  // circuit reads, directly or through the domain's derived and bound
  // views.
  template <class F>
  static bool affine_readable(const Domain<F> &d, const NodeList &N,
                              size_t id) {
    if (d.circuit_only(id)) return false;
    const Node &n = N.at(id);
    if (n.domain != d.index) return true;
    const auto b = d.bindings().find(id);
    const Lin<F> *e = b != d.bindings().end() ? &b->second
                      : n.kind == Kind::kDerived ? &d.lin(id)
                                                 : nullptr;
    if (e == nullptr) return true;
    for (const auto &t : e->terms)
      if (!affine_readable(d, N, t.node)) return false;
    return true;
  }

  // ivl (leaf of NODE) 0 1 for a Bit operand of the MAC (its own source,
  // or a joined side's masked parts), the fact the MAC lemma reads.
  static size_t bit_ivl(Deriv &dv, const Graph &g, size_t node,
                        std::map<size_t, size_t> &done) {
    IvlWhy w;
    w.kind = IvlWhy::kBit;
    const std::map<size_t, IvlWhy> why{{node, w}};
    return dv.ivl_expr(ivl_premises(dv, g, {node}, why, done), dx::leaf(node),
                       SignedInt(0), SignedInt(1));
  }

  // The members' sides as one value: the side itself for one member, a
  // concatenation view named NM otherwise.
  template <class F>
  static Ref<F> joined(const std::vector<Ref<F>> &xs, const std::string &nm) {
    if (xs.size() == 1) return xs[0];
    ViewSource src;
    for (const auto &x : xs) src.push(x.id, 0, x.n, 1);
    return xs[0].view_of(src, {src.size()}).named(nm);
  }

  // Why the link in the exponent cannot take the side XA of the odd domain
  // A, or "": the link takes whole private Bit values of A (advice or
  // private inputs, each once) that no constraint needing a cell reads
  // (Domain::link_obstacle).
  template <class FA>
  static std::string link_refusal(const Domain<FA> &A,
                                  const NodeList &N,
                                  const std::vector<size_t> &phase, size_t id,
                                  const std::vector<size_t> &taken) {
    const Node &na = N.at(id);
    if (na.type.base != Base::kBit) return "it is no Bit value";
    if ((na.kind != Kind::kAdvice && na.kind != Kind::kPrivateInput) ||
        na.domain != A.index)
      return "it is no whole private value of domain " + A.name;
    if (phase.at(id) != 0) return "it is committed after a challenge";
    for (size_t x : taken)
      if (x == id) return "it is linked already";
    return A.link_obstacle(id);
  }

  // E5: the MAC's side ID in the odd domain A carries a Boolean constraint
  // of the system (Domain::boolean_obstacle), or a CompileError naming the
  // value. Both tails prove the equality only for a side whose entries are
  // 0 or 1: with X_H = 0 and X_A = (2, 0, ..., 0) the accumulators move by
  // twice a 0/1 matrix column, which the quotient absorbs at every key, so
  // nothing but the side's own Boolean checks rejects it. Every tracked
  // application's side is a private Bit value or a wiring of some.
  // CompileProfile::test_mac_unchecked_bits (tests only) leaves the
  // requirement out.
  template <class FA>
  static void require_boolean(ConstraintSystemBuilder<S> &b,
                              const Domain<FA> &A, size_t id,
                              const std::string &what) {
    if (b.profile().test_mac_unchecked_bits) return;
    const std::string why = A.boolean_obstacle(id);
    if (why.empty()) return;
    fail(what + ": the side '" + b.system().graph().nodes.at(id).name +
         "' of the odd domain " + A.name + " has no Boolean constraint: " +
         why + "; the MAC equality proves equal bits only for a side the "
         "system constrains to 0 or 1 (a private Bit value, a derive(Bit{}) "
         "value, or a wiring of such values)");
  }

  // The equality of the sides XH in the binary domain H and XA in A, one
  // pair per member equality (WHAT names them): the MAC, or under
  // CompileProfile::exponent_link the link in the exponent for the sides it
  // can take and the MAC for the others.
  template <class FH, class FA>
  static void mac(ConstraintSystemBuilder<S> &b, const std::vector<Ref<FH>> &xhs,
                  const std::vector<Ref<FA>> &xas,
                  const std::vector<std::string> &whats, size_t index) {
    if (!b.profile().exponent_link) {
      mac_only(b, xhs, xas, whats, index);
      return;
    }
    auto &s = b.system();
    const auto &N = s.graph().nodes;
    auto &H = typed<FH>(b, N.at(xhs[0].id).domain);
    auto &A = typed<FA>(b, N.at(xas[0].id).domain);
    if constexpr (FH::kCharacteristicTwo && !FA::kCharacteristicTwo &&
                  (FH::kBits == 128 || FH::kBits == 256)) {
      std::vector<Ref<FH>> lh, mh;
      std::vector<Ref<FA>> la, ma;
      std::vector<std::string> lw, mw;
      std::vector<size_t> taken;
      size_t linked_bits = 0, kept_bits = 0;
      auto &sum = b.summary();
      const std::vector<size_t> phase = b.phases();
      for (size_t k = 0; k < xhs.size(); ++k) {
        const std::string why = link_refusal(A, N, phase, xas[k].id, taken);
        if (why.empty()) {
          lh.push_back(xhs[k]);
          la.push_back(xas[k]);
          lw.push_back(whats[k]);
          taken.push_back(xas[k].id);
          linked_bits += N.at(xas[k].id).n;
          continue;
        }
        mh.push_back(xhs[k]);
        ma.push_back(xas[k]);
        mw.push_back(whats[k]);
        kept_bits += N.at(xas[k].id).n;
        sum.report.push_back("link: " + whats[k] + " keeps the MAC: '" +
                             N.at(xas[k].id).name + "': " + why);
      }
      sum.report.push_back(
          "link: " + std::to_string(linked_bits) + " of " +
          std::to_string(linked_bits + kept_bits) + " equal bits between " +
          H.name + " and " + A.name + " leave " + A.name +
          "'s commitment (the link in the exponent); " +
          std::to_string(kept_bits) + " keep the MAC");
      if (!la.empty()) {
        std::string what = lw[0];
        for (size_t k = 1; k < lw.size(); ++k) what += ", " + lw[k];
        link(b, H, A, lh, la, lw, what, index);
      }
      if (!ma.empty()) mac_only(b, mh, ma, mw, index);
    } else {
      fail(whats[0] + ": the link in the exponent "
           "(CompileProfile::exponent_link) is between GF(2^128) or "
           "GF(2^256) and an odd field");
    }
  }

  // The MAC equality, the sides XH in the binary domain H and XA in A, one
  // pair per member equality (WHAT names them).
  //
  // Preconditions on the sides. Both have type Bit (E2).
  //
  // X_A is a vector over {0, 1}: required here (E5, require_boolean). The
  // side is a private Bit value, a derive(Bit{}) value or a wiring of such
  // values, each of which the odd domain constrains by x (x - 1) = 0 (the
  // Boolean group of its cells, the circuit check of a derived or late
  // Bit); a bit_from_unchecked value is refused by name.
  //
  // X_H is a vector over GF(2): assumed, not checked here. The H predicate
  // is the field equation T - B = sum_c r_c chunk_c(X_H), which says
  // nothing about bits for a coordinate of X_H outside GF(2). A Bit cell,
  // a GF(2) pad and a bit view of the binary domain are bits by their
  // storage (bit packing, compiler/packing.h), and a late Bit by the check
  // on its view. A bit_from_unchecked value of H is accepted, and its
  // membership in GF(2) is then the caller's argument: the ML-DSA
  // challenge's support and sign bits (examples/mldsa/sample_in_ball.h)
  // are the expressions c + theta (c^2 + c) and c^2 + c of a GF(2^16) cell
  // c, theta of order 3. Both lie in GF(2) if and only if c is in GF(4),
  // and they are the (support, sign) of a coefficient 0, 1 or -1 if and
  // only if c is in {0, 1, theta}. c is in {0, 1, theta} whenever
  // SampleInBall's memory check holds: its multiset equation has the
  // initial value 0, the written units (1 or theta, an affine constraint
  // on a bit of H) and the values read on one side, and the values read
  // and the cells c on the other, so a c outside {0, 1, theta} has no
  // match. For those sides the precondition therefore holds up to the
  // error of that memory check, and with no error term of the MAC's.
  template <class FH, class FA>
  static void mac_only(ConstraintSystemBuilder<S> &b,
                       const std::vector<Ref<FH>> &xhs,
                       const std::vector<Ref<FA>> &xas,
                       const std::vector<std::string> &whats, size_t index) {
    using HE = typename FH::Elt;
    using AE = typename FA::Elt;
    auto &s = b.system();
    const auto &N = s.graph().nodes;
    auto &H = typed<FH>(b, N.at(xhs[0].id).domain);
    auto &A = typed<FA>(b, N.at(xas[0].id).domain);
    const FH &fh = H.field();
    const FA &fa = A.field();
    std::string what = whats[0];
    for (size_t k = 1; k < whats.size(); ++k) what += ", " + whats[k];
    // E2: Bit values; E4: no bit view on the A side; E5: the A side has a
    // Boolean constraint.
    for (size_t k = 0; k < xhs.size(); ++k) {
      for (size_t id : {xhs[k].id, xas[k].id})
        if (N.at(id).type.base != Base::kBit)
          fail(whats[k] + ": '" + N.at(id).name + "' has type " +
               type_name(N.at(id).type) + "; the MAC equality compares Bit "
               "values (cells or bit views)");
      if (N.at(xas[k].id).kind == Kind::kBitView)
        fail(whats[k] + ": '" + N.at(xas[k].id).name + "' of the odd domain " +
             A.name + " is a bit view; the MAC's A rows read cells or "
             "derived views");
      require_boolean(b, A, xas[k].id, whats[k]);
    }
    // E3: the MAC basis of H's field.
    const size_t w = FH::kBits;
    const MacBasis *basis = nullptr;
    for (const auto &mb : b.profile().mac_bases)
      if (mb.w == w) basis = &mb;
    if (basis == nullptr)
      fail(what + ": the compile profile names no MAC basis of width " +
           std::to_string(w) + " (the bits of domain " + H.name + ")");
    {
      const auto taps = ops::mac_taps(fh);
      std::vector<size_t> want(basis->taps.begin(), basis->taps.end());
      std::sort(want.begin(), want.end());
      if (taps != want)
        fail(what + ": x^" + std::to_string(w) + " in the field of domain " +
             H.name + " differs from the profile's MAC basis");
    }
    const std::string pre = index == 0 ? "mac" : "mac" + std::to_string(index);
    const Ref<FH> xh = joined(xhs, pre + ".xh");
    const Ref<FA> xa = joined(xas, pre + ".xa");
    if (b.profile().unsound_per_chunk_mac) {
      per_chunk_mac(b, H, A, xh, xa, *basis, whats, pre);
      return;
    }
    const size_t len = xh.n;
    const size_t nch = (len + w - 1) / w;
    // The accumulators are checked below p.
    const Bound p = field_characteristic(fa);
    const uint64_t conv_max = ops::mac_conv_max(fh);
    const Bound acc_max = ops::mac_acc_max(fh, nch);
    // p > 2w, so that each accumulator coefficient is its own centered
    // representative (lem:core-mod). acc_max < p and the groups' bounds
    // imply it only through convMax >= 2w, a property of the basis.
    mac_require_centered(fa, w, what, A.name);
    // The tail: by modular masking (tail_modular) under the profile's
    // flag when the characteristic admits it (mac_tail_fits: p >= 4 Qbar +
    // acc_max - 1, which the parity argument needs, and Qbar within two
    // bytes); the published tail otherwise.
    const uint64_t acc_max_n = ops::mac_acc_max(fh, nch);
    const bool modular =
        b.profile().mac_modular_tail && mac_tail_fits(p, acc_max_n);
    const uint64_t qbar = mac_tail_modulus(acc_max_n);

    auto B = pad(s, H, Field{}, 1);
    // The published tail's blind copy, or the modular tail's cells c = B +
    // 2 rho: either is committed in phase 0, before beta.
    auto B_A = modular
                   ? pad_copy(A, pre + ".cells", B,
                              PadMap<FH, FA>::masked_bits(
                                  fa, uint32_t(qbar),
                                  A.prime == Space::kField
                                      ? Type{Base::kField}
                                      : Type{Base::kSubfield}))
                   : pad_copy(A, pre + ".blind", B,
                              PadMap<FH, FA>::polynomial_bits(fa));
    // Tests X_H, X_A, B and B_A (inferred from the rows below: B as the
    // pad of U).
    // The key form. The chunk keys r_c are the powers beta^(c+1) of one
    // challenge element, or, in a format with independent keys
    // (CompileProfile::independent_mac_keys), nch independent challenge
    // elements drawn at the same point.
    //
    // Soundness of independent keys: X_H, X_A, the pad B and its cells in A
    // are committed before the keys; the two sides' checks give d + sum_c
    // r_c (chunk_c(X_H) - chunk_c(X_A)) = 0 in H's field, with d the
    // difference of B and the element A's copy of it fixes (the blind
    // copy's bits, or the modular tail's cells' parities), a constant
    // committed before the keys that need not be zero. For X_H != X_A some
    // chunk difference is nonzero, so the left side is an affine form in
    // the independent uniform r_c with a nonzero coefficient, which
    // vanishes at exactly |K|^(nch - 1) of the |K|^nch key vectors:
    // probability 1 / |K|, in place of nch / |K| for the polynomial of
    // degree nch in one beta.
    //
    // Zero knowledge is the powers' argument word for word, which reads
    // the keys as arbitrary public values: the tag T = U + B is uniform by
    // the one-time pad B whatever the keys; in the modular tail each
    // quotient m = ((u - T + c) / 2) mod Qbar is uniform by its rho, which
    // is uniform in [0, Qbar) and independent of the rest, for every value
    // of the accumulation u in [0, acc_max - 1], and acc_max - 1 = nch
    // convMax bounds u for every key vector (the chunks times the basis'
    // largest convolution, not a property of powers); the carries are late
    // Bits under pads of their own. The prover computes nothing more: the
    // keys enter one affine sum on each side.
    // A MAC of one chunk has one key under either form: it keeps the
    // powers' form (the one key itself), so the flag changes no system
    // whose MACs have one chunk.
    const bool independent = b.profile().independent_mac_keys && nch > 1;
    b.records().mac_keys.push_back(
        PlanRecords::MacKeys{pre, H.name, nch, independent});
    auto beta = independent ? s[H].challenge(pre + ".beta", Field{}, nch)
                            : s[H].challenge(pre + ".beta");
    realization(H, beta);
    const FH *ph = &fh;
    const FA *pa = &fa;
    auto r = independent
                 ? s[H].pub(Field{}, pre + ".powers", nch, depends_on(beta),
                            computes("chunk_keys", {nch}),
                            recipe_fn<mac_recipes::ChunkKeys<FH>>({}))
                 : s[H].pub(Field{}, pre + ".powers", nch, depends_on(beta),
                            computes("chunk_powers", {nch}),
                            recipe_fn<mac_recipes::ChunkPowers<FH>>({nch}));
    if (independent) {
      b.summary().report.push_back(
          "MAC " + pre + ": " + std::to_string(nch) +
          " independent chunk keys: the key round is charged 1 (the "
          "powers of one key: " + std::to_string(nch) + ")");
      put_str(b.summary().descr, pre);
      put_str(b.summary().descr, "independent-keys");
    }
    // x^i in the polynomial basis.
    std::vector<HE> xp(w);
    xp[0] = fh.one();
    for (size_t i = 1; i < w; ++i) xp[i] = fh.mulf(xp[i - 1], fh.of_scalar_field(0b10));
    // X_H as chunks: [nch][w], the last chunk zero-extended.
    const Ref<FH> X =
        (len == nch * w ? xh : xh.zero_extend(nch * w)).reshape({nch, w});
    auto U = priv(H, Field{}, pre + ".value", 1, depends_on(X, r),
                  recipe_fn<mac_recipes::Value<FH>>({}), masked_by(B));
    auto T = public_message(s, U);
    Computes cb{"CoefficientBits", {}};
    put_u64(cb.params, basis->w);
    put_u64(cb.params, basis->taps.size());
    for (unsigned t : basis->taps) put_u64(cb.params, t);
    auto bitsT = s[A].pub(Bit{}, pre + ".target_bits", w, depends_on(T), cb,
                          recipe_fn<mac_recipes::CoefficientBits<FA, FH>>({w}));
    // U = sum_c r_c chunk_c(X_H), chunk_c = sum_i x^i X_H[c][i]: affine in
    // the bits, the coefficients r_c x^i public after beta, so placement
    // puts it on the linear test. When X_H reads a value only a circuit
    // reads (a hash output computed in the circuit), the compiler's own
    // circuit states it: the same predicate placed in the circuit is
    // slower on the post-quantum mDL.
    const bool h_affine = affine_readable(H, N, X.id);
    if (h_affine) {
      const Expr<FH> chunks = Expr<FH>(X).from_digits(xp[1]);
      const Expr<FH> mac_sum = (Expr<FH>(r) * chunks).sum();
      add_predicate(H, pre + ".H",
                    expr_internal::binary(ExprOp::kAdd, Expr<FH>(U).node,
                                          expr_internal::scale(mac_sum.node,
                                                               fh.mone()),
                                          "mac"),
                    std::make_shared<Placement>(Placement::kAuto));
    } else {
      gkr(s, pre + ".H", depends_on(X, r, U),
          [xp](const auto &lc, const auto &chunks, const auto &r,
               const auto &u, FamilyLog *log) {
            std::optional<size_t> sum;
            for (size_t c = 0; c < r.size(); ++c) {
              const auto bits = chunks.row(c);
              std::optional<size_t> chunk;
              for (size_t i = 0; i < bits.size(); ++i) {
                const size_t t = lc.mul(xp[i], bits[i]);
                chunk = chunk ? lc.add(*chunk, t) : t;
              }
              if (log != nullptr) log->chunks.push_back(*chunk);
              const size_t t = lc.mul(*chunk, r[c]);
              sum = sum ? lc.add(*sum, t) : t;
            }
            const size_t z = lc.assert_eq(u[0], *sum);
            if (log != nullptr) log->z = z;
          });
    }
    std::vector<PlanRecords::Mac::Group> groups;
    ModularParts parts;
    if (modular)
      parts = tail_modular(b, A, pre, xa, Ref<FH>(r), Ref<FA>(B_A), bitsT,
                           nch, acc_max_n);
    else
      groups =
          tail(b, A, pre, xa, Ref<FH>(r), Ref<FA>(B_A), bitsT, nch, conv_max);

    // The MAC's record, whatever its tail.
    auto record = [&]() {
      PlanRecords::Mac rec;
      rec.name = pre;
      rec.tag_domain = H.name;
      rec.acc_domain = A.name;
      rec.challenge = s.graph().nodes.at(beta.id).name;
      rec.width = w;
      rec.nch = nch;
      rec.taps = ops::mac_taps(fh);
      rec.conv_max = conv_max;
      rec.acc_max = acc_max;
      rec.xh = xh.id;
      rec.xa = xa.id;
      rec.tag = U.id;
      rec.pad = B.id;
      rec.blind = B_A.id;
      rec.key = beta.id;
      rec.powers = r.id;
      (h_affine ? rec.h_predicate : rec.h_circuit) = pre + ".H";
      if (whats.size() > 1) rec.members = whats;
      return rec;
    };
    // Summary.
    auto &sum = b.summary();
    if (modular) {
      sum.report.push_back(
          "MAC " + pre + ": " + std::to_string(whats.size()) +
          (whats.size() == 1 ? " equality, " : " equalities, ") + what +
          "; H = " + H.name + ", A = " + A.name + ", w = " +
          std::to_string(w) + ", nch = " + std::to_string(nch) +
          ", convMax = " + std::to_string(conv_max) + ", acc_max = " +
          bound_str(acc_max) + "; modular tail '" + pre + "': Qbar = " +
          std::to_string(qbar) + ", p >= 4 Qbar + acc_max - 1 = " +
          std::to_string(mac_tail_min_characteristic(acc_max_n)) + "; " +
          std::to_string(w) + " cells '" + pre + ".cells', quotients '" +
          pre + ".quotient' of 2 bytes, carries '" + pre +
          ".carry' (late Bits), " + std::to_string(w) + " affine rows '" +
          pre + ".A'");
      put_str(sum.descr, pre);
      put_str(sum.descr, "modular-tail");
      put_u64(sum.descr, xhs.size());
      for (size_t k = 0; k < xhs.size(); ++k) {
        put_u64(sum.descr, xhs[k].id);
        put_u64(sum.descr, xas[k].id);
      }
      put_u64(sum.descr, basis->w);
      for (unsigned t : basis->taps) put_u64(sum.descr, t);
      put_u64(sum.descr, nch);
      put_bound(sum.descr, acc_max);
      put_u64(sum.descr, qbar);
      // r_c = beta^(c+1), c < nch: the binding event has degree nch (the
      // key round's error is the published tail's; the quotient's message
      // adds no round). Independent keys: 1.
      b.records().charges.push_back(
          {s.graph().nodes.at(beta.id).name, Bound(independent ? 1 : nch)});
      PlanRecords::Mac rec = record();
      rec.modular = true;
      // The frontends' shape names of the published tail's parts name this
      // tail's (source_metadata.h).
      modular_tail_shape_names(b.records().source_metadata.shapes, pre);
      rec.quotient = parts.quotient;
      rec.quotient_message = parts.quotient_message;
      rec.carry = parts.carry;
      rec.rows = parts.rows;
      rec.rows_lhs = parts.rows_lhs;
      rec.rows_rhs = parts.rows_rhs;
      // The cross equal's derivation: the MAC lemma, from the tail's rows
      // and the H predicate (none when the compiler's circuit states H),
      // with X_A's bits. The cells are under no check and have no fact.
      {
        Deriv dv(pre + ".equal", A.name);
        std::map<size_t, size_t> done;
        dv.in_domain(A.name);
        const size_t iy = bit_ivl(dv, s.graph(), xa.id, done);
        dv.in_domain("");
        dv.mac({rec.rows}, rec.h_predicate, {iy});
        dv.commit(b.records());
      }
      b.records().macs.push_back(rec);
      return;
    }
    if (b.profile().mac_modular_tail)
      sum.report.push_back(
          "MAC " + pre + ": the published tail (the modular tail needs p >= "
          "4 Qbar + acc_max - 1 = " +
          std::to_string(mac_tail_min_characteristic(acc_max_n)) +
          " and Qbar = " + std::to_string(qbar) + " <= 2^16; p = " +
          bound_str(p) + ")");
    std::string line = "MAC " + pre + ": " + std::to_string(whats.size()) +
                       (whats.size() == 1 ? " equality, " : " equalities, ") +
                       what + "; H = " + H.name + ", A = " + A.name + ", w = " +
                       std::to_string(w) + ", nch = " + std::to_string(nch) +
                       ", convMax = " + std::to_string(conv_max) +
                       ", acc_max = " + bound_str(acc_max) +
                       (acc_max < p ? " < p" : " >= p (grouped)") +
                       "; tail assert_mod '" + pre + "'";
    sum.report.push_back(line);
    put_str(sum.descr, pre);
    put_u64(sum.descr, xhs.size());
    for (size_t k = 0; k < xhs.size(); ++k) {
      put_u64(sum.descr, xhs[k].id);
      put_u64(sum.descr, xas[k].id);
    }
    put_u64(sum.descr, basis->w);
    for (unsigned t : basis->taps) put_u64(sum.descr, t);
    put_u64(sum.descr, nch);
    put_bound(sum.descr, acc_max);
    PlanRecords::Mac rec = record();
    rec.tail = pre;
    rec.groups = groups;
    // The cross equal's derivation: the MAC lemma, from its tail and its
    // H predicate (none when the compiler's circuit states H).
    {
      Deriv dv(pre + ".equal", A.name);
      std::map<size_t, size_t> done;
      dv.in_domain(A.name);
      const size_t iy = bit_ivl(dv, s.graph(), xa.id, done);
      const size_t ib = bit_ivl(dv, s.graph(), B_A.id, done);
      dv.in_domain("");
      dv.mac({rec.tail}, rec.h_predicate, {iy, ib});
      dv.commit(b.records());
    }
    b.records().macs.push_back(rec);
    // r_c = beta^(c+1), c < nch: the binding event has degree nch.
    // Independent keys: 1.
    b.records().charges.push_back(
        {rec.challenge, Bound(independent ? 1 : nch)});
  }

  // The link in the exponent (CompileProfile::exponent_link; link.h) in
  // place of the MAC, between the sides XHS of the binary domain H over
  // GF(2^m), m = 128 or 256, and XAS of the odd domain A over F_p^d:
  //
  //   X_A     A's sides, whole phase-0 Bit values: inputs of A's circuit
  //           that A does not commit (LinkSpec::inputs), with no Boolean
  //           check in A; an affine row cannot read them
  //   R       key pad of A (Field, 1): uniform in A's field, one committed
  //           cell, read by A's input row alone
  //   R_H     pad_copy(H, canonical_bits(R)): the canonical bits of R's d
  //           coordinates, Bit
  //   O       key pad of H (Bit, T q): the quotients' one-time pad
  //   circuit the T product checks over X_H, R_H, O and the public values
  //           (link::link_tree): a second GKR instance of H (LinkTree),
  //           whose public values are a function of A's GKR transcript and
  //           the link's messages; A's step computes them after its
  //           sumcheck and runs H's step on the same branch (LinkSpec::
  //           publish, LinkRun::tree)
  //
  // The case is the shape's (link::shape_of): exact, with T = d trees and no
  // rescaling, when 2^q p < 2^m - 1; rescaled, with T = 2, for a prime
  // field otherwise; neither is a compile error naming the link. R, R_H and
  // O are committed in phase 0, before every challenge, and no constraint
  // reads them (the compiled domains check it). The rounds are A's (eta,
  // the rescalings when there are some) and the circuit's sumcheck rounds
  // in H; no phase challenge is drawn.
  template <class FH, class FA>
  static void link(ConstraintSystemBuilder<S> &b, Domain<FH> &H, Domain<FA> &A,
                   const std::vector<Ref<FH>> &xhs,
                   const std::vector<Ref<FA>> &xas,
                   const std::vector<std::string> &whats,
                   const std::string &what, size_t index) {
    auto &s = b.system();
    const auto &N = s.graph().nodes;
    const FH &fh = H.field();
    const FA &fa = A.field();
    const std::string pre =
        index == 0 ? "link" : "link" + std::to_string(index);
    if (!b.records().links.empty())
      fail(what + ": a system has one link in the exponent");
    auto lr = std::make_shared<mac_recipes::Link<S, FA, FH>>();
    lr->f = &fa;
    auto tree = std::make_shared<LinkTree<FH>>();
    lr->name = pre;
    tree->name = pre + ".H";
    size_t shared = 0;
    for (size_t k = 0; k < xas.size(); ++k) {
      const Node &na = N.at(xas[k].id), &nh = N.at(xhs[k].id);
      if (nh.type.base != Base::kBit || nh.n != na.n)
        fail(whats[k] + ": '" + nh.name + "' of domain " + H.name +
             " is no Bit value of '" + na.name + "''s length");
      lr->inputs.push_back(xas[k].id);
      tree->x.push_back(xhs[k].id);
      shared += na.n;
    }
    const Bound p = field_characteristic(fa);
    const link::Shape sh = link::shape_of_fields<FH, FA>(shared, p);
    if (const std::string err = link::shape_error(sh); !err.empty())
      fail(what + ": the link in the exponent '" + pre + "' between " +
           H.name + " and " + A.name + ": " + err);
    lr->sh = sh;
    lr->p = p;
    auto R = key_pad(s, A, pre + ".mask", Type{Base::kField}, 1);
    auto R_H = pad_copy(H, pre + ".mask_bits", R,
                        PadMap<FA, FH>::canonical_bits(fa, fh, sh.mask_bits,
                                                       sh.coords, sh.stride));
    auto O = key_pad(s, H, pre + ".otp", Type{Base::kBit}, sh.pad_bits());
    lr->mask = R.id;
    lr->otp = O.id;
    const link::Powers<FH> powers(fh, p);
    tree->shape = sh;
    tree->mask = R_H.id;
    tree->otp = O.id;
    tree->qc = link::quotient_coefficients(fh, powers, sh.qbits);
    const auto spec = lr->spec(RecipeEnv{&s.graph(), SIZE_MAX});
    // The cross equal's derivation: the link lemma.
    {
      Deriv dv(pre + ".equal", H.name);
      dv.link();
      dv.commit(b.records());
    }
    link_spec(A, spec);
    link_tree(H, std::shared_ptr<const LinkTree<FH>>(tree));
    PlanRecords::Link rec;
    rec.name = pre;
    rec.a_domain = size_t(A.index);
    rec.h_domain = size_t(H.index);
    rec.shared = shared;
    rec.trees = sh.trees;
    rec.exact = sh.exact;
    for (size_t k = 0; k < xas.size(); ++k) {
      rec.xh.push_back(xhs[k].id);
      rec.xa.push_back(xas[k].id);
    }
    rec.mask = R.id;
    rec.mask_bits = R_H.id;
    rec.otp = O.id;
    rec.bits = sh.mask_bits;
    rec.coords = sh.coords;
    rec.qbits = sh.qbits;
    rec.group_bits = sh.group_bits;
    rec.stride = sh.stride;
    {
      uint8_t gb[FH::kBytes];
      fh.to_bytes_field(gb, powers.generator());
      WideUint g;
      for (size_t i = 0; i < FH::kBytes; ++i)
        g.set_limb(i / 8, g.limb(i / 8) | (uint64_t(gb[i]) << (8 * (i % 8))));
      rec.generator = g.str();
    }
    for (const WideUint &f : link::group_order_factors(FH::kBits))
      rec.order_factors.push_back(f.str());
    for (const link::PrattStep &st : link::group_order_certificate(FH::kBits)) {
      PlanRecords::Link::Pratt x{st.p.str(), st.a.str(), {}};
      for (const WideUint &q : st.factors) x.factors.push_back(q.str());
      rec.order_primes.push_back(std::move(x));
    }
    b.records().links.push_back(rec);

    auto &sum = b.summary();
    sum.report.push_back(
        "link " + pre + " (in the exponent, " +
        (sh.exact ? "exact" : "rescaled") + "): " +
        std::to_string(whats.size()) +
        (whats.size() == 1 ? " equality, " : " equalities, ") + what +
        "; H = " + H.name + ", A = " + A.name + "; " + std::to_string(shared) +
        " shared bits leave A's commitment, mask '" + pre + ".mask' (1 cell of "
        "A), its " + std::to_string(sh.mask_total()) + " bits '" + pre +
        ".mask_bits' and " + std::to_string(sh.pad_bits()) +
        " pad bits '" + pre + ".otp' in H; " + std::to_string(sh.trees) +
        " trees of " + std::to_string(sh.leaves() + sh.qbits) +
        " leaves, quotients below 2^" + std::to_string(sh.qbits) +
        (sh.exact ? std::string("; 2^q p < 2^m - 1: no rescaling and no "
                                "conversion round")
                  : "; conversion pairs " +
                        link::conversion_count(p, sh.qbits, FH::kBits).str() +
                        " of (p - 1)^2"));
    put_str(sum.descr, pre);
    put_str(sum.descr, "exponent-link");
    put_u64(sum.descr, xhs.size());
    for (size_t k = 0; k < xhs.size(); ++k) {
      put_u64(sum.descr, xhs[k].id);
      put_u64(sum.descr, xas[k].id);
    }
    for (size_t x : {sh.shared, sh.mask_bits, sh.coords, sh.trees, sh.qbits,
                     size_t(sh.exact ? 1 : 0), sh.group_bits, sh.stride})
      put_u64(sum.descr, x);
  }

  // The per-chunk MAC ablation (CompileProfile::unsound_per_chunk_mac), a
  // measurement control: Longfellow's MAC (longfellow-baselines
  // lib/circuits/mac/mac_circuit.h: MACGF2 in the binary circuit, MAC in
  // the odd one) in place of the polynomial MAC, between the sides XH of
  // the binary domain H and XA of the odd domain A. With w = FH::kBits and
  // each side split into nch chunks of w bits (the last zero-extended),
  // chunk_c(X) = sum_i x^i X[c][i]:
  //
  //   a      key shares, nch elements of H: a key pad (Lowering::key_pad),
  //          committed in phase 0, uniform from the prover's random engine
  //          (MACReference::sample)
  //   a_A    the polynomial-basis bits of a in A, Bit nch w, a pad copy
  //   beta   the verifier's key share, a challenge of H
  //   kbits  public: beta's polynomial-basis bits in A, Bit w
  //   V      late value of H, V_c = (beta + a_c) chunk_c(X_H), masked by a
  //          zero pad, so its message T, the tags, is sent in the clear
  //   tbits  public: the tags' polynomial-basis bits in A, Bit [nch][w]
  //
  // H's circuit checks V_c = (beta + a_c) chunk_c(X_H), a field product
  // (MACGF2::verify_mac). A's circuit checks tbits_c = (kbits xor a_A,c)
  // X_A,c in GF(2^w) (MAC::assert_mac): Logic::gf2k_mul, Karatsuba on bit
  // vectors and then reduction modulo the field polynomial. Both checks
  // are GKR circuits. The emulated product has degree 2 in committed bits
  // at each AND and grows at each XOR, so no affine row or batch states
  // it, and quadratic triples would commit a cell per AND and per XOR; the
  // circuit commits only the key bits.
  //
  // a, a_A, X_H, X_A and V's pad are fixed before beta, so for
  // chunk_c(X_H) != chunk_c(X_A) both checks hold for at most one beta:
  // the charge is nch, as the polynomial MAC's. A zero chunk has the tag
  // zero, so the tags reveal which chunks are zero: the system is not
  // zero-knowledge.
  template <class FH, class FA>
  static void per_chunk_mac(ConstraintSystemBuilder<S> &b, Domain<FH> &H,
                            Domain<FA> &A, Ref<FH> xh, Ref<FA> xa,
                            const MacBasis &basis,
                            const std::vector<std::string> &whats,
                            const std::string &pre) {
    using HE = typename FH::Elt;
    using AE = typename FA::Elt;
    auto &s = b.system();
    const FH &fh = H.field();
    const FA &fa = A.field();
    std::string what = whats[0];
    for (size_t k = 1; k < whats.size(); ++k) what += ", " + whats[k];
    const size_t w = FH::kBits, len = xh.n;
    const size_t nch = (len + w - 1) / w;
    const FH *ph = &fh;
    const FA *pa = &fa;
    // The sides as chunks: [nch][w], the last chunk zero-extended.
    const Ref<FH> X =
        (len == nch * w ? xh : xh.zero_extend(nch * w)).reshape({nch, w});
    const Ref<FA> XA =
        (len == nch * w ? xa : xa.zero_extend(nch * w)).reshape({nch, w});

    // The prover's key shares, one per chunk: a key pad, which the core
    // draws with the other pads from the prover's random engine, and its
    // polynomial bits in A.
    auto a = key_pad(s, H, pre + ".key_share", Field{}, nch);
    auto a_A = pad_copy(A, pre + ".key_share_bits", a,
                        PadMap<FH, FA>::polynomial_bits(fa));
    // Tests X_H, X_A, a, a_A and V's pad (inferred from the circuits).
    auto beta = s[H].challenge(pre + ".beta");
    realization(H, beta);
    Computes cb{"CoefficientBits", {}};
    put_u64(cb.params, basis.w);
    put_u64(cb.params, basis.taps.size());
    for (unsigned t : basis.taps) put_u64(cb.params, t);
    auto kbits = s[A].pub(Bit{}, pre + ".beta_bits", w, depends_on(beta), cb,
                          recipe_fn<mac_recipes::CoefficientBits<FA, FH>>({w}));
    // x^i in the polynomial basis.
    std::vector<HE> xp(w);
    xp[0] = fh.one();
    for (size_t i = 1; i < w; ++i)
      xp[i] = fh.mulf(xp[i - 1], fh.of_scalar_field(0b10));
    // The tags, sent in the clear (a zero pad).
    auto Z = zero_pad(s, H, Field{}, nch);
    auto V = priv(H, Field{}, pre + ".tag", nch, depends_on(X, a, beta),
                  recipe_fn<mac_recipes::Tag<FH>>({}), masked_by(Z));
    auto T = public_message(s, V);
    auto tbits = s[A].pub(Bit{}, pre + ".target_bits", Shape{nch, w},
                          depends_on(T), cb,
                          recipe_fn<mac_recipes::CoefficientBits<FA, FH>>({w}));

    // H: V_c = (beta + a_c) chunk_c(X_H).
    gkr(s, pre + ".H", depends_on(X, a, beta, V),
        [xp](const auto &lc, const auto &chunks, const auto &k,
             const auto &bb, const auto &v) {
          for (size_t c = 0; c < k.size(); ++c) {
            const auto bits = chunks.row(c);
            std::optional<size_t> chunk;
            for (size_t i = 0; i < bits.size(); ++i) {
              const size_t t = lc.mul(xp[i], bits[i]);
              chunk = chunk ? lc.add(*chunk, t) : t;
            }
            const size_t key = lc.add(bb[0], k[c]);
            lc.assert_eq(v[c], lc.mul(key, *chunk));
          }
        });

    // A: tbits_c = (kbits xor a_A,c) X_A,c in GF(2^w).
    const auto taps = ops::mac_taps(fh);
    const auto red = per_chunk_mac_reduction(w, taps);
    gkr(s, pre + ".A", depends_on(XA, a_A, kbits, tbits),
        [w, nch, red](const auto &lc, const auto &x, const auto &ka,
                      const auto &kb, const auto &t) {
          using L = std::decay_t<decltype(lc)>;
          using BitW = typename L::BitW;
          for (size_t c = 0; c < nch; ++c) {
            const auto xr = x.row(c);
            const auto tr = t.row(c);
            std::vector<BitW> key(w), xx(w), prod(w);
            for (size_t j = 0; j < w; ++j) {
              key[j] =
                  lc.lxor(BitW(kb[j], lc.f_), BitW(ka[c * w + j], lc.f_));
              xx[j] = BitW(xr[j], lc.f_);
            }
            lc.gf2k_mul(prod.data(), key.data(), xx.data(), red.data(), w);
            for (size_t j = 0; j < w; ++j)
              lc.assert_eq(lc.eval(prod[j]), tr[j]);
          }
        });

    // Summary.
    auto &sum = b.summary();
    sum.report.push_back(
        "MAC " + pre + " (per-chunk ablation, not zero-knowledge): " +
        std::to_string(whats.size()) +
        (whats.size() == 1 ? " equality, " : " equalities, ") + what +
        "; H = " + H.name + ", A = " + A.name + ", w = " + std::to_string(w) +
        ", nch = " + std::to_string(nch) + "; key shares '" + pre +
        ".key_share', tags '" + pre + ".tag' in the clear; circuits '" + pre +
        ".H' (field product) and '" + pre +
        ".A' (Karatsuba product and reduction)");
    put_str(sum.descr, pre);
    put_str(sum.descr, "per-chunk");
    put_u64(sum.descr, whats.size());
    put_u64(sum.descr, xh.id);
    put_u64(sum.descr, xa.id);
    put_u64(sum.descr, basis.w);
    for (unsigned t : basis.taps) put_u64(sum.descr, t);
    put_u64(sum.descr, nch);
    // Each chunk's tags agree for unequal chunks at one beta: nch events.
    b.records().charges.push_back(
        {s.graph().nodes.at(beta.id).name, Bound(nch)});
  }

  // The MAC field object of type MF, the process's (process_field): the
  // odd MAC's key, tag and pad are values of MF, which no domain hosts.
  template <class MF>
  static const MF &mac_field() { return *process_field<MF>(); }

  // The MAC equality between two odd domains A and B, the sides XAS in A
  // and XBS in B, one pair per member equality (WHATS names them). The MAC
  // field M is the compile profile's (CompileProfile::odd_mac_bits), whose
  // width must have a MAC basis in the profile; no domain commits its
  // values.
  // With a pad P uniform in M, whose polynomial bits both domains copy
  // (P_A, P_B, committed in phase 0):
  //   beta   challenge in M; r_c = beta^(c+1)
  //   U      late value of M masked by P, U = sum_c chunk_c(X_A) r_c; its
  //          message T = U + P
  //   A, B   each the binary path's odd side (tail):
  //          bits(T) = P_D + sum_c MACConv(r_c)(X_D,c) mod 2, the popcount
  //          accumulators reduced mod 2
  // Both sides' tags equal T. P_A and P_B are fixed before beta, so for
  // X_A != X_B both hold for at most nch values of beta (the charge, as in
  // the binary path), and T is uniform because P is.
  template <class FA, class FB>
  static void mac_odd(ConstraintSystemBuilder<S> &b,
                      const std::vector<Ref<FA>> &xas,
                      const std::vector<Ref<FB>> &xbs,
                      const std::vector<std::string> &whats, size_t index) {
    if (b.profile().unsound_per_chunk_mac)
      fail(whats[0] + ": the per-chunk MAC ablation "
           "(CompileProfile::unsound_per_chunk_mac) lowers equalities "
           "between a binary and an odd domain only; this one is between "
           "two odd domains");
    const size_t w = b.profile().odd_mac_bits();
    if (w != 128 && w != 256)
      fail(whats[0] + ": an equality between two odd domains takes its MAC "
           "field from the compile profile, whose odd_mac_field_bits is " +
           std::to_string(w) + "; the MAC fields are GF(2^128) and "
           "GF(2^256)");
    const MacBasis *basis = nullptr;
    for (const auto &mb : b.profile().mac_bases)
      if (mb.w == w) basis = &mb;
    if (basis == nullptr)
      fail(whats[0] + ": an equality between two odd domains takes its MAC "
           "field from the compile profile, GF(2^" + std::to_string(w) +
           ") for profile '" + b.profile().name + "', which names no MAC "
           "basis of width " + std::to_string(w));
    if (w == 128)
      mac_odd_field<GF2_128<>>(b, *basis, xas, xbs, whats, index);
    else
      mac_odd_field<GF2_256<>>(b, *basis, xas, xbs, whats, index);
  }

  // mac_odd_in over MF, a field of S's field set (internal::WithMacFields
  // adds it to every set of two odd fields or more).
  template <class MF, class FA, class FB>
  static void mac_odd_field(ConstraintSystemBuilder<S> &b,
                            const MacBasis &basis,
                            const std::vector<Ref<FA>> &xas,
                            const std::vector<Ref<FB>> &xbs,
                            const std::vector<std::string> &whats,
                            size_t index) {
    if constexpr (S::template kContains<MF>)
      mac_odd_in<MF>(b, basis, xas, xbs, whats, index);
    else
      fail(whats[0] + ": the MAC field is not in the system's field set");
  }

  template <class MF, class FA, class FB>
  static void mac_odd_in(ConstraintSystemBuilder<S> &b, const MacBasis &basis,
                         const std::vector<Ref<FA>> &xas,
                         const std::vector<Ref<FB>> &xbs,
                         const std::vector<std::string> &whats,
                         size_t index) {
    using ME = typename MF::Elt;
    using AE = typename FA::Elt;
    using BE = typename FB::Elt;
    auto &s = b.system();
    const auto &N = s.graph().nodes;
    auto &A = typed<FA>(b, N.at(xas[0].id).domain);
    auto &B = typed<FB>(b, N.at(xbs[0].id).domain);
    const MF &mf = mac_field<MF>();
    const FA &fa = A.field();
    const FB &fb = B.field();
    std::string what = whats[0];
    for (size_t k = 1; k < whats.size(); ++k) what += ", " + whats[k];
    // Bit values; affine rows read both sides, so neither is a bit view;
    // each side has a Boolean constraint in its domain (E5).
    for (size_t k = 0; k < xas.size(); ++k) {
      for (size_t id : {xas[k].id, xbs[k].id}) {
        if (N.at(id).type.base != Base::kBit)
          fail(whats[k] + ": '" + N.at(id).name + "' has type " +
               type_name(N.at(id).type) + "; the MAC equality compares Bit "
               "values (cells or bit views)");
        if (N.at(id).kind == Kind::kBitView)
          fail(whats[k] + ": '" + N.at(id).name + "' is a bit view; the "
               "MAC's odd rows read cells or derived views");
      }
      require_boolean(b, A, xas[k].id, whats[k]);
      require_boolean(b, B, xbs[k].id, whats[k]);
    }
    {
      const auto taps = ops::mac_taps(mf);
      std::vector<size_t> want(basis.taps.begin(), basis.taps.end());
      std::sort(want.begin(), want.end());
      if (taps != want)
        fail(what + ": x^" + std::to_string(MF::kBits) + " in the MAC field "
             "differs from the profile's MAC basis");
    }
    const std::string pre = index == 0 ? "mac" : "mac" + std::to_string(index);
    const Ref<FA> xa = joined(xas, pre + ".xa");
    const Ref<FB> xb = joined(xbs, pre + ".xb");
    const size_t w = MF::kBits, len = xa.n;
    const size_t nch = (len + w - 1) / w;
    const uint64_t conv_max = ops::mac_conv_max(mf);
    const Bound acc_max = ops::mac_acc_max(mf, nch);
    // p > 2w on both odd sides, so that each accumulator coefficient is its
    // own centered representative (lem:core-mod), as in mac.
    mac_require_centered(fa, w, what, A.name);
    mac_require_centered(fb, w, what, B.name);

    Domain<MF> &M = bare_field(s, mf);
    auto P = pad(s, M, Field{}, 1);
    auto P_A = pad_copy(A, pre + ".blind:" + A.name, P,
                        PadMap<MF, FA>::polynomial_bits(fa));
    auto P_B = pad_copy(B, pre + ".blind:" + B.name, P,
                        PadMap<MF, FB>::polynomial_bits(fb));
    // Tests both sides and both blinds (inferred from the odd rows).
    auto beta = challenge(s, mf, pre + ".beta");
    realization(M, beta);
    const MF *pm = &mf;
    auto r = pub(s, mf, Field{}, pre + ".powers", nch, depends_on(beta),
                 computes("chunk_powers", {nch}),
                 recipe_fn<mac_recipes::ChunkPowers<MF>>({nch}));
    // x^i in the polynomial basis.
    std::vector<ME> xp(w);
    xp[0] = mf.one();
    for (size_t i = 1; i < w; ++i)
      xp[i] = mf.mulf(xp[i - 1], mf.of_scalar_field(0b10));
    const FA *pa = &fa;
    const FB *pb = &fb;
    auto U = priv(M, Field{}, pre + ".value", 1, depends_on(xa, r),
                  recipe_fn<mac_recipes::OddValue<MF, FA>>({len, xa.id}),
                  masked_by(P));
    auto T = public_message(s, U);
    Computes cb{"CoefficientBits", {}};
    put_u64(cb.params, basis.w);
    put_u64(cb.params, basis.taps.size());
    for (unsigned t : basis.taps) put_u64(cb.params, t);
    auto bits_a = s[A].pub(Bit{}, pre + ".target_bits:" + A.name, w,
                           depends_on(T), cb,
                           recipe_fn<mac_recipes::CoefficientBits<FA, MF>>({w}));
    auto bits_b = s[B].pub(Bit{}, pre + ".target_bits:" + B.name, w,
                           depends_on(T), cb,
                           recipe_fn<mac_recipes::CoefficientBits<FB, MF>>({w}));
    const std::string pre_a = pre + "." + A.name, pre_b = pre + "." + B.name;
    const auto groups_a = tail(b, A, pre_a, xa, Ref<MF>(r), Ref<FA>(P_A),
                               bits_a, nch, conv_max);
    const auto groups_b = tail(b, B, pre_b, xb, Ref<MF>(r), Ref<FB>(P_B),
                               bits_b, nch, conv_max);

    // Summary.
    auto &sum = b.summary();
    sum.report.push_back(
        "MAC " + pre + ": " + std::to_string(whats.size()) +
        (whats.size() == 1 ? " equality, " : " equalities, ") + what +
        "; two odd domains A = " + A.name + ", B = " + B.name +
        ", MAC field of w = " + std::to_string(w) + " bits (no domain), nch = " +
        std::to_string(nch) + ", convMax = " + std::to_string(conv_max) +
        ", acc_max = " + bound_str(acc_max) + "; tails assert_mod '" + pre_a +
        "', '" + pre_b + "'");
    put_str(sum.descr, pre);
    put_str(sum.descr, "odd");
    put_u64(sum.descr, xas.size());
    for (size_t k = 0; k < xas.size(); ++k) {
      put_u64(sum.descr, xas[k].id);
      put_u64(sum.descr, xbs[k].id);
    }
    put_u64(sum.descr, basis.w);
    for (unsigned t : basis.taps) put_u64(sum.descr, t);
    put_u64(sum.descr, nch);
    put_bound(sum.descr, acc_max);
    // One record per odd side, A's first, both under beta; no domain hosts
    // the tag, its pad, the key or the powers. Each record's xa is its
    // side and its blind the side's copy of the pad.
    const std::string challenge_name = N.at(beta.id).name;
    auto record = [&](const std::string &dom, const std::string &tl,
                      const std::vector<PlanRecords::Mac::Group> &groups,
                      size_t side, size_t blind) {
      PlanRecords::Mac rec;
      rec.name = pre;
      rec.tag_domain = "";
      rec.acc_domain = dom;
      rec.xa = side;
      rec.tag = U.id;
      rec.pad = P.id;
      rec.blind = blind;
      rec.key = beta.id;
      rec.powers = r.id;
      rec.challenge = challenge_name;
      rec.width = w;
      rec.nch = nch;
      rec.taps = ops::mac_taps(mf);
      rec.conv_max = conv_max;
      rec.acc_max = acc_max;
      rec.tail = tl;
      rec.groups = groups;
      if (whats.size() > 1) rec.members = whats;
      b.records().macs.push_back(rec);
    };
    record(A.name, pre_a, groups_a, xa.id, P_A.id);
    record(B.name, pre_b, groups_b, xb.id, P_B.id);
    // The cross equal's derivation: the two-tail MAC lemma, from both
    // tails.
    {
      Deriv dv(pre + ".equal", A.name);
      std::map<size_t, size_t> done;
      const size_t ix = bit_ivl(dv, b.system().graph(), xa.id, done);
      const size_t ibx = bit_ivl(dv, b.system().graph(), P_A.id, done);
      std::map<size_t, size_t> done_b;
      dv.in_domain(B.name);
      const size_t iy = bit_ivl(dv, b.system().graph(), xb.id, done_b);
      const size_t ib = bit_ivl(dv, b.system().graph(), P_B.id, done_b);
      dv.in_domain("");
      dv.mac({pre_a, pre_b}, "", {ix, ibx, iy, ib});
      dv.commit(b.records());
    }
    // r_c = beta^(c+1), c < nch: the binding event has degree nch.
    b.records().charges.push_back({challenge_name, Bound(nch)});
  }

  // The MAC's A side by modular masking (CompileProfile::mac_modular_tail;
  // mac_tail.h), for a MAC over NCH chunks whose accumulators u =
  // sum_c MACConv(r_c)(X_A,c) are below ACC_MAX, with Qbar =
  // mac_tail_modulus(ACC_MAX) and CELLS the phase-0 cells c_i = B_i +
  // 2 rho_i (PadMap::masked_bits of the tag's pad: B its bit, rho_i fresh
  // and uniform in [0, Qbar)), one per tag bit i:
  //
  //   m      late value, sent in the clear as an integer below Qbar in two
  //          bytes (a zero pad with a range: the verifier's reader rejects
  //          Qbar or more): m_i = ((u_i - T_i + c_i) / 2) mod Qbar
  //   M      its public message
  //   carry  late Bit (its pad the stock one, uniform over the prime
  //          subfield and fresh per tag bit; the core's Boolean check on
  //          its view): carry_i = floor(((u_i - T_i + c_i) / 2) / Qbar)
  //   rows   2 Qbar carry_i = u_i - T_i + c_i - 2 M_i, affine in the cells,
  //          the chunk bits and the carry once beta, T and M are public
  //
  // The key, the tag, the quotients and the carries' messages belong to
  // the phase after beta, which the transcript absorbs before the linear
  // test's and the GKR reduction's first challenge (system.h: every late
  // message precedes the domains' reductions). The rows with the Boolean
  // checks say (u_i - T_i + c_i - 2 M_i) / (2 Qbar) is 0 or 1, which for
  // p >= 4 Qbar + acc_max - 1 fixes the parity of u_i - T_i by c_i alone
  // (mac_tail.h), so the binding polynomial is the published tail's with
  // the cells' parities for the blind copy: the key round's error stays
  // nch / 2^w. The argument needs X_A in {0, 1}: the chunk entries keep
  // their Boolean checks, which mac_only requires them to have (E5).
  // T and m are uniform for every witness: T is masked by B and m_i by
  // rho_i in Z_Qbar, and each carry by its own pad.
  // Returns the tail's parts for the MAC's record (PlanRecords::Mac).
  struct ModularParts {
    size_t quotient = SIZE_MAX, quotient_message = SIZE_MAX, carry = SIZE_MAX;
    std::string rows;
    std::shared_ptr<const void> rows_lhs, rows_rhs;
  };
  template <class FA, class FH, class TB, class PB>
  static ModularParts tail_modular(ConstraintSystemBuilder<S> &b,
                                   Domain<FA> &A, const std::string &pre,
                                   Ref<FA> xa, Ref<FH> r, Ref<FA> cells,
                                   Ref<FA, TB, PB> bitsT, size_t nch,
                                   uint64_t acc_max) {
    using HE = typename FH::Elt;
    using AE = typename FA::Elt;
    auto &s = b.system();
    const FA &fa = A.field();
    const FA *pa = &fa;
    const size_t w = FH::kBits, len = xa.n;
    const Bound p = field_characteristic(fa);
    const uint64_t qbar = mac_tail_modulus(acc_max);
    check(mac_tail_fits(p, acc_max), "mac: the modular tail's condition");
    const auto taps = ops::mac_taps(*r.f);
    // The quotients and carries from s_i = u_i - T_i + c_i per tag bit
    // (mac_recipes::TailSums).
    const typename mac_recipes::TailSums<FA, FH>::Params tq{len, nch, r.id,
                                                            qbar};
    // The quotients, in the prime field: a Field value where the domain's
    // field is prime (it has no proper subfield), a Subfield value
    // otherwise.
    ModularParts parts;
    auto message = [&](auto type) {
      auto Z = range_message_pad(s, A, type, w, uint32_t(qbar));
      auto m = priv(A, type, pre + ".quotient", w,
                    depends_on(xa, r, cells, bitsT),
                    recipe_fn<mac_recipes::TailQuotient<FA, FH>>(tq),
                    masked_by(Z));
      const Ref<FA> M(public_message(s, m));
      parts.quotient = m.id;
      parts.quotient_message = M.id;
      return Lin<FA>(M);
    };
    const Lin<FA> M =
        A.prime == Space::kField ? message(Field{}) : message(Subfield{});
    auto carry = priv(A, Bit{}, pre + ".carry", w,
                      depends_on(xa, r, cells, bitsT),
                      recipe_fn<mac_recipes::TailCarry<FA, FH>>(tq));
    const Lin<FA> xin = len == nch * w ? Lin<FA>(xa)
                                       : ZeroExtend(fa, len, nch * w)(xa);
    // 2 Qbar carry - (u - T + c - 2 M) = 0, from the three parts the
    // record's sides are: u = MACConv(r)(X_A) on the left, 2 Qbar carry and
    // bits(T) - cells + 2 M on the right. The row the domain checks and the
    // sides the export states are built from these alone, so they are one
    // relation.
    const Lin<FA> lhs = ops::MACConv(fa, r)(xin);
    const Lin<FA> rhs_carry =
        fa.of_scalar(2 * qbar) * Lin<FA>(Ref<FA>(carry));
    const Lin<FA> rhs_rest =
        Lin<FA>(Ref<FA>(bitsT)) - Lin<FA>(cells) + fa.of_scalar(2) * M;
    Lin<FA> row = rhs_carry - lhs + rhs_rest;
    // Tests only: the rows of the listed tag bits left out.
    const auto &dropped = b.profile().test_mac_tail_dropped_rows;
    if (!dropped.empty()) {
      std::vector<size_t> kept;
      for (size_t i = 0; i < w; ++i)
        if (std::find(dropped.begin(), dropped.end(), i) == dropped.end())
          kept.push_back(i);
      if (kept.empty()) return parts;
      row = Gather(fa, kept, w)(row);
    } else {
      // The rows as the record states them: MACConv(r)(X_A) = 2 Qbar carry
      // + bits(T) - cells + 2 M.
      parts.rows_lhs = std::make_shared<const Lin<FA>>(lhs);
      parts.rows_rhs = std::make_shared<const Lin<FA>>(rhs_carry + rhs_rest);
    }
    parts.carry = carry.id;
    parts.rows = pre + ".A";
    A.affine(pre + ".A", row);
    return parts;
  }

  // The MAC's A side: assert_mod(B_A + sum_c MACConv(r_c)(X_A,c), bits(T),
  // 2), unit 0 the blind and unit 1 + c chunk c. A range of chunks is one
  // MACConv over the slice of r and the chunk rows of X_A (the whole left
  // side for the range of every unit); the accumulators are the popcounts
  // over the units' chunks.
  // Returns the groups the lowering formed (chunks and bound), for the
  // plan export; none in the one-group form.
  template <class FA, class FH, class TB, class PB>
  static std::vector<PlanRecords::Mac::Group> tail(
      ConstraintSystemBuilder<S> &b, Domain<FA> &A,
                   const std::string &pre, Ref<FA> xa, Ref<FH> r,
                   Ref<FA> B_A, Ref<FA, TB, PB> bitsT, size_t nch,
                   uint64_t conv_max) {
    using HE = typename FH::Elt;
    using AE = typename FA::Elt;
    const FA &fa = A.field();
    const size_t w = FH::kBits, len = xa.n;
    const Bound p = field_characteristic(fa);
    const FA *pa = &fa;
    const auto taps = ops::mac_taps(*r.f);
    ModSpec<FA, S> sp;
    sp.name = pre;
    sp.m = 2;
    sp.rhs = Lin<FA>(Ref<FA>(bitsT));
    sp.acc_name = pre + ".acc";
    sp.acc_row = pre + ".A";
    sp.unit_max.assign(nch + 1, conv_max);
    sp.unit_max[0] = 1;
    sp.sum = [&fa, xa, r, B_A, len, nch, w, pre](size_t a, size_t e) -> Lin<FA> {
      if (a == 0 && e == 1) return Lin<FA>(B_A);
      if (a == 0 && e == nch + 1) {
        const Lin<FA> xin = len == nch * w ? Lin<FA>(xa)
                                           : ZeroExtend(fa, len, nch * w)(xa);
        return B_A + ops::MACConv(fa, r)(xin);
      }
      check(a >= 1, "mac: a chunk range without the blind starts at unit 1");
      const std::string at =
          "[" + std::to_string(a - 1) + "," + std::to_string(e - 1) + ")";
      const Ref<FA> xg = (len == nch * w ? xa : xa.zero_extend(nch * w))
                             .reshape({nch, w})
                             .slice(a - 1, e - 1)
                             .named(pre + ".chunks" + at);
      return ops::MACConv(
          fa, r.slice(a - 1, e - 1).named(pre + ".powers" + at))(xg);
    };
    auto groups = std::make_shared<std::vector<PlanRecords::Mac::Group>>();
    const std::vector<Bound> um = sp.unit_max;
    sp.accumulate = [pa, p, len, nch, w, taps, xa, r, B_A, groups, um](
                        Domain<FA> &d, const std::string &nm,
                        const typename ModSpec<FA, S>::Ranges &ranges,
                        const Shape &shape) -> Ref<FA> {
      if (ranges.size() == 1 && ranges[0].first == 0) {
        // The whole left side: the blind and every chunk.
        return priv(d, Subfield{}, nm, shape, depends_on(xa, r, B_A),
                    recipe_fn<mac_recipes::TailAccumulators<FA, FH>>(
                        {len, nch, r.id}));
      }
      std::vector<std::pair<size_t, size_t>> chunks;
      for (const auto &[a, e] : ranges) {
        chunks.push_back({a - 1, e - 1});
        Bound bound = 0;
        for (size_t u = a; u < e; ++u) bound = bound_add(bound, um.at(u));
        groups->push_back({a - 1, e - a, bound});
      }
      return priv(d, Subfield{}, nm, shape, depends_on(xa, r),
                  recipe_fn<mac_recipes::TailGroupAccumulators<FA, FH>>(
                      {len, nch, r.id, chunks}));
    };
    lower_mod(A, b, std::move(sp));
    return *groups;
  }
};

template <class S, class F1, class F2>
void lower_equality(ConstraintSystemBuilder<S> &b, Ref<F1> x, Ref<F2> y,
                    const std::vector<std::pair<size_t, size_t>> &members,
                    size_t index) {
  EqualityLoweringImpl<S>::run(b, x, y, members, index);
}

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_MAC_H_
