// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: quadratic constraints modulo p = 3 2^324 - 1 and over Z
// (r1cs.h's Tape) in a Goldilocks-extension domain A.
//
// Committed first (phase 0): every wire as L digits, each range-checked
// below 2^w (r1cs.h's Radix; one lookup per digit in a table of 2^w rows),
// and the bits (GordieHowe Bits). A public wire is committed like any
// other, after the private ones, and its digits are stated equal to the
// public computation's. Then:
//
//   1. challenge words lambda, three Goldilocks elements per slot on
//      v2 and four on v2q. Commit their range-checked parts. Recompose
//      each word and check its canonical form as below, then pack its
//      parts into base-2^w digits (r1cs::Multiplier).
//   2. committed per group: the quotient's digits Q (below 2^w) and the
//      carries K' = K + S (in [0, 2 S]);
//   3. a challenge rho of the field, at which each group's identity
//        sum_j lambda_j(X) D_j(X) - (Q(X) - M(X)) P(X) = (X - 2^w) (K'(X) - S(X))
//      is tested (r1cs.h's file comment; no Q, M, P for groups over Z).
//
// Soundness. Fix the phase-0 commitment, and with it every
// e_j = sum_t A_t B_t - C in Z of every constraint.
//   (a) The words' digits are determined by the words. With hi and lo the
//       integers of a word's high and low halves, the digits'
//       integer v = 2^32 hi + lo is below 2^64 and congruent to the word;
//       (hi - (2^32 - 1)) t = 1 - u and u lo = 0 give lo = 0 when
//       hi = 2^32 - 1, that is v <= 2^64 - 2^32 = p_G - 1, so v is the
//       word's canonical integer.
//   (b) If a group holds a constraint with e_j != 0 (mod p), respectively
//       e_j != 0, then sum_j lambda_j e_j = 0 (mod p), respectively = 0,
//       for at most one value of lambda_j given the others. The
//       concatenated digits encode the words injectively in [0, p).
//       For independent uniform Goldilocks draws the probability is
//       at most 1/p_G^3 (v2) or 1/p_G^4 (v2q), below the respective
//       2^-123 and 2^-251 targets. One false group suffices.
//   (c) The identity of a group is a polynomial identity over the base
//       field of degree at most GroupClass::degree in X. Every group is
//       tested at the one point rho, and a cheating prover needs all of
//       them to hold there, so the error is that of one false identity:
//       at most degree / |F|, whatever the number of groups. The
//       compiler charges Plan::challenge_degree. When a single
//       evaluation exceeds the profile's target, register_amplifier
//       allows a second independent draw after the same commitments.
//       Testing at both gives error at most (degree / |F|)^2.
//
// The challenges of this gadget, in order: lambda (3 N or 4 N base-field words
// for N constraint slots per group, after the wires and the bits; read at
// degree 1 by the predicate that ties the words to their digits) and rho
// (one field element, after the multipliers' digits, the quotients and the
// carries; read at degree at most Plan::challenge_degree by the
// identities). Range lookups and crossings use the compiler's own
// challenges.
//   (d) An identity that holds over the base field holds over Z: every
//       coefficient of the difference of its sides is an integer of
//       absolute value at most GroupClass::bound < p_G given the range
//       checks (r1cs.h). At X = 2^w it says sum_j lambda_j e_j =
//       (Q - M) p, respectively = 0.
// So every constraint holds, except with the probabilities of (b) and (c)
// and the errors of the range lookups and the commitment.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_EMULATED_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_EMULATED_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sqisign/r1cs.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::sqisign {

// The quadratic and quartic Goldilocks extensions serve the classical
// and post-quantum profiles, respectively.
template <class AF>
inline constexpr size_t kMultiplierWords = [] {
  static_assert(std::is_same_v<AF, Fp64G2> || std::is_same_v<AF, Fp64G4>);
  return std::is_same_v<AF, Fp64G4> ? 4 : 3;
}();

// The honest prover's late advice of one proof, computed once for the
// quotients and the carries of both group classes.
struct LateCache {
  std::mutex mu;
  uint64_t fingerprint = 0;
  bool valid = false;
  std::vector<uint64_t> q[2], k[2];
};

template <class AF>
struct Emulated {
  using AE = typename AF::Elt;
  using Val = Expr<AF>;
  using Ints = std::vector<NatInt>;

  std::shared_ptr<const r1cs::Tape> tape;
  std::shared_ptr<const r1cs::Plan> plan;
  Ref<AF, Subfield<>, Committed> digits;  // [wires][L]
  Ref<AF, Bit, Committed> bits;           // [bits]
  // The identities' challenge rho, the predicates that read it, and the
  // declaration of a copy under a fresh rho (register_amplifier).
  size_t rho_id = SIZE_MAX;
  SystemCore::AmplifierPredicates amplifier_own;
  std::function<std::vector<size_t>(unsigned)> again;

  // rho^0 .. rho^(count-1) from the squares SQ (sq[k] = rho^(2^k)), each
  // of its own degree in rho.
  static Val powers(const Domain<AF> &A, const std::vector<Val> &sq,
                    size_t count) {
    Val p = A.constant(std::vector<AE>{A.field().one()}, Shape{1});
    size_t have = 1, k = 0;
    while (2 * have <= count) {
      p = p.concat(p * sq[k]);
      have *= 2;
      ++k;
    }
    if (have == count) return p;
    return p.concat(powers(A, sq, count - have) * sq[k]);
  }

  // Declares the wires and the bits in A and states the tape's
  // constraints. NAME prefixes every value and predicate. PUB holds the
  // public wires' digits ([pubs][L]), when the tape has any.
  Emulated(Domain<AF> &A, std::shared_ptr<const r1cs::Tape> tp,
           std::shared_ptr<const r1cs::Plan> pl, const std::string &name,
           const Ref<AF, Subfield<>, Public> *pub = nullptr)
      : tape(std::move(tp)), plan(std::move(pl)) {
    using namespace r1cs;
    const AF &f = A.field();
    const size_t W = tape->wires, NB = std::max<size_t>(tape->bits, 1);
    const size_t NP = tape->pubs;
    if ((NP != 0) != (pub != nullptr))
      throw std::logic_error("sqisign: the public wires and their digits");
    const Radix rx = tape->radix;
    const size_t L = rx.L;
    const unsigned kDigitBits = rx.w;
    const uint64_t kBase = rx.base();
    const uint64_t kPTop = rx.p_top;
    const size_t kPDegree = rx.p_degree;
    auto elt = [&f](int64_t x) {
      return x >= 0 ? f.of_scalar(uint64_t(x))
                    : f.negf(f.of_scalar(uint64_t(-x)));
    };
    auto consts = [&](const std::vector<AE> &v) {
      return A.constant(v, Shape{v.size()});
    };

    // The private wires, then the public ones.
    digits = A.priv(Subfield{}, name + ".wires", Shape{W + NP, L});
    if (pub != nullptr) {
      std::vector<size_t> at(NP * L);
      for (size_t i = 0; i < at.size(); ++i) at[i] = W * L + i;
      assert_zero(Val(digits).flat().reindex(at) - Val(*pub).flat(),
                  name + ".wires.public")
          .pin(Placement::kCircuit);
    }
    assert_range(digits, Bound(kBase), name + ".wires.range")
        .max_table(Bound(kBase));
    bits = A.priv(Bit{}, name + ".bits", Shape{NB});

    // The ties: digit i of the wire is sum_k 2^k bit[first + 16 i + k].
    if (!tape->ties.empty()) {
      const size_t T = tape->ties.size();
      std::vector<size_t> di(T * L), bi(T * L * kDigitBits);
      std::vector<AE> pw2(T * L * kDigitBits);
      for (size_t t = 0; t < T; ++t)
        for (size_t i = 0; i < L; ++i) {
          di[t * L + i] = size_t(tape->ties[t].wire) * L + i;
          for (size_t k = 0; k < kDigitBits; ++k) {
            const size_t at = (t * L + i) * kDigitBits + k;
            bi[at] = tape->ties[t].first_bit + i * kDigitBits + k;
            pw2[at] = f.of_scalar(uint64_t{1} << k);
          }
        }
      assert_zero(Val(digits).flat().reindex(di) -
                      (Val(bits).reindex(bi) *
                       A.constant(pw2, Shape{pw2.size()}))
                          .reshape({T * L, kDigitBits})
                          .sum(1),
                  name + ".ties")
          .pin(Placement::kCircuit);
    }

    // ------------------------------------------------ the multipliers
    size_t N = 0;
    for (const GroupClass &g : plan->cls)
      if (g.groups != 0) N = std::max(N, g.N);
    if (N == 0) return;
    const auto &m = plan->multiplier;
    if (m.words != kMultiplierWords<AF>)
      throw std::logic_error("sqisign: wrong multiplier plan for the profile");
    const size_t words = m.words * N;
    const auto lam = A.challenge(name + ".lambda", Subfield{}, words,
                                 depends_on(digits, bits));
    const size_t n = m.parts.size();
    const auto ld = A.priv(
        Subfield{}, name + ".lambda.digits", Shape{words, n}, depends_on(lam),
        [words, n, m](const Ints &c) {
          Ints out(words * n);
          for (size_t i = 0; i < words; ++i)
            for (size_t k = 0; k < n; ++k) {
              const auto &p = m.parts[k];
              out[i * n + k] = (uint64_t(c[i]) >> p.bit) &
                               ((uint64_t{1} << p.width) - 1);
            }
          return out;
        });
    {
      std::vector<AE> weight(n), chi(n, f.zero()), clo(n, f.zero());
      for (size_t k = 0; k < n; ++k) {
        const auto &p = m.parts[k];
        assert_range(Val(ld).slice(k, k + 1, 1), Bound(1u << p.width),
                     name + ".lambda.range." + std::to_string(k));
        weight[k] = f.of_scalar(uint64_t{1} << p.bit);
        (p.bit < 32 ? clo : chi)[k] = f.of_scalar(uint64_t{1} << (p.bit % 32));
      }
      assert_zero((Val(ld) * consts(weight)).sum(1) - Val(lam),
                  name + ".lambda.digits.value");
      const Val hi = (Val(ld) * consts(chi)).sum(1);
      const Val lo = (Val(ld) * consts(clo)).sum(1);
      const uint64_t top = 0xffffffffull;
      auto high = [m, n](const Ints &d, size_t i) {
        uint64_t h = 0;
        for (size_t k = 0; k < n; ++k)
          if (m.parts[k].bit >= 32)
            h |= uint64_t(d[i * n + k]) << (m.parts[k].bit - 32);
        return h;
      };
      const auto inv = A.priv(
          Subfield{}, name + ".lambda.high.inverse", Shape{words},
          depends_on(ld), [words, high, top](const Ints &d) {
            // (hi - top)^-1 modulo the Goldilocks prime, 0 for hi = top.
            const unsigned __int128 p = kGoldilocks;
            Ints out(words);
            for (size_t i = 0; i < words; ++i) {
              const uint64_t h = high(d, i);
              unsigned __int128 x = (p + h - top) % p, r = 1;
              unsigned __int128 e = p - 2;
              while (e != 0) {
                if (e & 1) r = mulmod(r, x, p);
                x = mulmod(x, x, p);
                e >>= 1;
              }
              out[i] = h == top ? 0 : NatInt(r);
            }
            return out;
          });
      const auto is_top = A.priv(Subfield{}, name + ".lambda.high.top",
                                 Shape{words}, depends_on(ld),
                                 [words, high, top](const Ints &d) {
                                   Ints out(words);
                                   for (size_t i = 0; i < words; ++i)
                                     out[i] = high(d, i) == top ? 1 : 0;
                                   return out;
                                 });
      const Val ones = consts(std::vector<AE>(words, f.one()));
      const Val tops = consts(std::vector<AE>(words, f.of_scalar(top)));
      assert_zero((hi - tops) * Val(inv) - (ones - Val(is_top)),
                  name + ".lambda.canonical.high");
      assert_zero(Val(is_top) * lo, name + ".lambda.canonical.low");
    }

    // ------------------------------------- quotients and carries (late)
    std::array<Ref<AF, Subfield<>, Committed>, 2> Q, K;
    const auto cache = std::make_shared<LateCache>();
    const auto tp2 = tape;
    const auto pl2 = plan;
    // The late advice of class KIND: WHICH = 0 the quotients, 1 the
    // carries.
    auto late = [cache, tp2, pl2, W, NB, N, L](int kind, int which) {
      return [cache, tp2, pl2, W, NB, N, L, kind, which](
                 const Ints &dg, const Ints &bt, const Ints &ldig) {
        uint64_t fp = 1469598103934665603ull;
        auto mix = [&fp](uint64_t x) { fp = (fp ^ x) * 1099511628211ull; };
        for (const NatInt &x : dg) mix(uint64_t(x));
        for (const NatInt &x : bt) mix(uint64_t(x));
        for (const NatInt &x : ldig) mix(uint64_t(x));
        std::lock_guard<std::mutex> lock(cache->mu);
        if (!cache->valid || cache->fingerprint != fp) {
          r1cs::Values v;
          v.digits.resize(W * L);
          for (size_t i = 0; i < v.digits.size(); ++i)
            v.digits[i] = uint32_t(dg[i]);
          v.pub_digits.resize(dg.size() - W * L);
          for (size_t i = 0; i < v.pub_digits.size(); ++i)
            v.pub_digits[i] = uint32_t(dg[W * L + i]);
          v.bits.resize(NB);
          for (size_t i = 0; i < NB; ++i) v.bits[i] = uint8_t(bt[i]);
          const auto &m = pl2->multiplier;
          std::vector<uint64_t> lambda(N * m.digits());
          for (size_t i = 0; i < ldig.size(); ++i) {
            const auto &p = m.parts[i % m.parts.size()];
            lambda[(i / m.parts.size()) * m.per_word + p.digit] +=
                uint64_t(ldig[i]) << p.shift;
          }
          for (int c = 0; c < 2; ++c)
            r1cs::late_advice(*tp2, *pl2, pl2->cls[c], v, lambda, cache->q[c],
                              cache->k[c], false);
          cache->fingerprint = fp;
          cache->valid = true;
        }
        const auto &src = which == 0 ? cache->q[kind] : cache->k[kind];
        return Ints(src.begin(), src.end());
      };
    };

    // ------------------------------------------------- the evaluations
    size_t top_power = std::max(L + plan->max_shift, m.digits());
    top_power = std::max(top_power, kPDegree + 1);
    for (const GroupClass &g : plan->cls)
      if (g.groups != 0) top_power = std::max({top_power, g.nq, g.nk, size_t(2)});
    for (int c = 0; c < 2; ++c) {
      const GroupClass &g = plan->cls[c];
      if (g.groups == 0) continue;
      const std::string cn = name + (c == 0 ? ".mod" : ".int");
      auto advice = [&](const std::string &nm, Shape shape, int which) {
        return A.priv(Subfield{}, nm, std::move(shape),
                      depends_on(digits, bits, ld), late(c, which));
      };
      if (g.nq != 0) {
        Q[c] = advice(cn + ".quotient", Shape{g.groups, g.nq}, 0);
        assert_range(Q[c], Bound(kBase), cn + ".quotient.range");
      }
      K[c] = advice(cn + ".carry", Shape{g.groups, g.nk}, 1);
      // Some N in (2 carry_bound, carry_max]: carry_max keeps the identity
      // below p (r1cs.h), and the slack lets the compiler choose one-sided
      // digits instead of two-sided ones (half the digits, all late).
      assert_range(K[c], Bound(2 * g.carry_bound + 1),
                   MaxBound{Bound(g.carry_max)}, cn + ".carry.range");
    }

    // The identities at a challenge rho named NAME.rho SUFFIX (the first
    // draw has no suffix): every group's identity tested at rho. Returns
    // rho's id. The compiler may draw rho a second time to meet the
    // domain's per-round target (the amplifier registered below), which
    // declares these predicates again under a fresh challenge, so the
    // function captures what it reads by value.
    Domain<AF> *const Ap = &A;
    const AF *const fp = &f;
    const auto dg = digits;
    const auto bt = bits;
    const auto plan_v = plan;
    auto identities = [Ap, fp, dg, bt, ld, Q, K, plan_v, W, NP, NB, N, L, kBase,
                       kPTop, kPDegree, top_power,
                       name](const std::string &suffix) -> size_t {
      using namespace r1cs;
      Domain<AF> &A = *Ap;
      const AF &f = *fp;
      const auto digits = dg;
      const auto bits = bt;
      const auto &plan = plan_v;
      auto elt = [&f](int64_t x) {
        return x >= 0 ? f.of_scalar(uint64_t(x))
                      : f.negf(f.of_scalar(uint64_t(-x)));
      };
      auto consts = [&](const std::vector<AE> &v) {
        return A.constant(v, Shape{v.size()});
      };
        const auto rho = A.challenge(name + ".rho" + suffix, depends_on(ld));
        std::vector<Val> sq;
        sq.push_back(Val(rho));
        while ((size_t{1} << sq.size()) <= top_power)
          sq.push_back(sq.back() * sq.back());
        const Val pw = powers(A, sq, top_power);

        // The variables' evaluations: wires (private, then public), bits, 1, 0.
        const Val V = (Val(digits) * pw.slice(0, L)).sum(1);
        const size_t one_slot = W + NP + NB, zero_slot = W + NP + NB + 1;
        const Val vars = V.concat(Val(bits)).concat(consts({f.one(), f.zero()}));
        auto var_slot = [&](const Var &v) {
          switch (v.kind()) {
            case Kind::kOne:
              return one_slot;
            case Kind::kWire:
              return size_t(v.index());
            case Kind::kPub:
              return W + size_t(v.index());
            default:
              return W + NP + size_t(v.index());
          }
        };
        // The nodes: one variable reads its slot; the others are sums of
        // coefficient times variable (times a power of rho for a shift),
        // built per class of (terms rounded up to a power of two, shifted).
        struct NodeClass {
          size_t arity = 0;
          bool shifted = false;
          std::vector<uint32_t> members;
        };
        std::map<std::pair<size_t, bool>, NodeClass> classes;
        std::vector<size_t> node_slot(plan->nodes.size(), zero_slot);
        for (size_t i = 1; i < plan->nodes.size(); ++i) {
          const Lc &a = plan->nodes[i];
          if (a.is_var()) {
            node_slot[i] = var_slot(a.terms()[0].v);
            continue;
          }
          size_t arity = 1;
          while (arity < a.size()) arity *= 2;
          bool shifted = false;
          for (const Term &t : a.terms()) shifted = shifted || t.shift != 0;
          NodeClass &nc = classes[{arity, shifted}];
          nc.arity = arity;
          nc.shifted = shifted;
          nc.members.push_back(uint32_t(i));
        }
        Val all = vars;
        size_t next = zero_slot + 1;
        for (const auto &[key, nc] : classes) {
          const size_t n = nc.members.size();
          Val sum;
          for (size_t j = 0; j < nc.arity; ++j) {
            std::vector<AE> coef(n, f.zero());
            std::vector<size_t> idx(n, zero_slot), sh(n, 0);
            for (size_t m = 0; m < n; ++m) {
              const Lc &a = plan->nodes[nc.members[m]];
              if (j >= a.size()) continue;
              coef[m] = elt(a.terms()[j].coeff);
              idx[m] = var_slot(a.terms()[j].v);
              sh[m] = a.terms()[j].shift;
            }
            Val term = consts(coef) * vars.reindex(idx);
            if (nc.shifted) term = term * pw.reindex(sh);
            sum = j == 0 ? term : sum + term;
          }
          for (size_t m = 0; m < n; ++m) node_slot[nc.members[m]] = next + m;
          next += n;
          all = all.concat(sum);
        }
        auto slots = [&](const std::vector<uint32_t> &nodes) {
          std::vector<size_t> out(nodes.size());
          for (size_t i = 0; i < nodes.size(); ++i) out[i] = node_slot[nodes[i]];
          return out;
        };

        // The multipliers at rho, and their negatives: [2 N].
        const auto &m = plan->multiplier;
        std::vector<size_t> exps;
        std::vector<AE> scales;
        for (size_t i = 0; i < m.words; ++i)
          for (const auto &p : m.parts) {
            exps.push_back(i * m.per_word + p.digit);
            scales.push_back(f.of_scalar(uint64_t{1} << p.shift));
          }
        const Val lamv = (Val(ld).reshape({N, exps.size()}) *
                          (pw.reindex(exps) * consts(scales))).sum(1);
        const Val lams =
            lamv.concat(lamv * consts(std::vector<AE>(N, elt(-1))));
        // A class's multiplier index refers to its own N.
        for (int c = 0; c < 2; ++c) {
          const GroupClass &g = plan->cls[c];
          if (g.groups == 0) continue;
          const std::string cn = name + (c == 0 ? ".mod" : ".int");
          auto mult = [&](const std::vector<uint32_t> &m) {
            std::vector<size_t> out(m.size());
            for (size_t i = 0; i < m.size(); ++i)
              out[i] = m[i] < g.N ? m[i] : N + (m[i] - g.N);
            return out;
          };
          const Val prods = (all.reindex(slots(g.prod_a)) *
                             all.reindex(slots(g.prod_b)) *
                             lams.reindex(mult(g.prod_mult)))
                                .reshape({g.groups, g.S})
                                .sum(1);
          const Val outs =
              (all.reindex(slots(g.out_node)) * lams.reindex(mult(g.out_mult)))
                  .reshape({g.groups, g.N})
                  .sum(1);
          Val lhs = prods - outs;
          if (g.nq != 0) {
            std::vector<AE> md(g.nq);
            for (size_t i = 0; i < g.nq; ++i) md[i] = f.of_scalar(g.m_digits[i]);
            const Val qv = (Val(Q[c]) * pw.slice(0, g.nq)).sum(1);
            const Val mv = (consts(md) * pw.slice(0, g.nq)).sum();
            const Val pv = pw.slice(kPDegree, kPDegree + 1) *
                               consts({f.of_scalar(kPTop)}) -
                           consts({f.one()});
            lhs = lhs - (qv - mv) * pv;
          }
          const Val kv =
              (Val(K[c]) * pw.slice(0, g.nk)).sum(1) -
              pw.slice(0, g.nk).sum() * consts({f.of_scalar(g.carry_bound)});
          const Val xb = pw.slice(1, 2) - consts({f.of_scalar(kBase)});
          assert_zero(lhs - xb * kv, cn + ".identity" + suffix)
              .pin(Placement::kCircuit);
        }
      return rho.id;
    };
    const size_t first = A.predicates().size();
    rho_id = identities("");
    amplifier_own = {A.index, first, A.predicates().size()};
    again = [identities](unsigned copy) {
      return std::vector<size_t>{identities("#" + std::to_string(copy))};
    };
  }

  // Registers the identities' second draw of rho with SYS (the round
  // target's pass draws it when the domain's target asks for it).
  template <class Sys>
  void register_amplifier(Sys &sys, const std::string &name) const {
    if (again) sys.amplifier(name, {rho_id}, amplifier_own, again);
  }

  static unsigned __int128 mulmod(unsigned __int128 a, unsigned __int128 b,
                                  unsigned __int128 p) {
    // a, b below 2^64: the product fits 128 bits.
    return (a * b) % p;
  }

  // Sets the wires' digits and the bits of an assignment.
  template <class Assignment>
  void assign(Assignment &w, const AF &f, const r1cs::Values &v) const {
    if (v.digits.size() != tape->wires * tape->radix.L ||
        v.bits.size() != tape->bits ||
        v.pub_digits.size() != tape->pubs * tape->radix.L)
      throw std::runtime_error("sqisign: an assignment of another tape");
    std::vector<AE> d;
    d.reserve(v.digits.size() + v.pub_digits.size());
    for (uint32_t x : v.digits) d.push_back(f.of_scalar(x));
    for (uint32_t x : v.pub_digits) d.push_back(f.of_scalar(x));
    w.set(digits, d);
    std::vector<AE> b(std::max<size_t>(v.bits.size(), 1), f.zero());
    for (size_t i = 0; i < v.bits.size(); ++i)
      b[i] = v.bits[i] ? f.one() : f.zero();
    w.set(bits, b);
  }
};

}  // namespace proofs::gordiehowe::examples::sqisign

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_EMULATED_H_
