// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the link in the exponent (CompileProfile::
// exponent_link; link.h, compiler/mac.h's link) on a system of two domains,
// for any binary field GF(2^128) or GF(2^256) and any odd field, in either
// case of the link (exact, or rescaled). The system (LinkTwo): N Bit cells
// of the binary domain H with two committed expressions of them; Bit
// advice of the odd domain A copying them, with the products x_i x_(i+3) (a
// circuit constraint) and the integer of the bits (an affine predicate);
// and one equality between the two.
//
// The checks, each a function of the system:
//   expect_shape     no MAC value is declared; the mask is a key pad of A,
//                    its bits a pad copy in H and the one-time pad a key pad
//                    of H, all of phase 0, and the system draws no phase
//                    challenge; A's own rounds list eta (1 over |K| - 1)
//                    and, in the rescaled case alone, the conversion round;
//                    H's list the link circuit's sumcheck rounds; the proof
//                    has no late byte, A's section holds the link's
//                    messages and H's the link circuit's; A commits neither
//                    the linked bits nor a Boolean check of them, and its
//                    affine predicate over them is a circuit constraint;
//                    one seed gives one proof on this thread and on the
//                    pool, which both verify; a proof's layout is the
//                    system's (proof_layout_testing.h)
//   expect_mac       the same system without the flag keeps the MAC
//   expect_cheaters  rejected: a bit of A that differs from H's; a bit of
//                    the mask's copy in H that differs from A's cell
//   expect_messages  rejected: mu changed; each tree's quotient with a bit
//                    flipped (the quotient out of range or wrong); quotient
//                    bits beyond the message's (the reader)
//   expect_bytes     rejected: every byte of the link's messages flipped;
//                    bytes of the link circuit's sumcheck messages flipped;
//                    bytes across H's section
//   expect_arithmetic  link.h alone: the quotients of random instances
//                    satisfy the integer relation in every tree, and the
//                    product checks hold in the binary field for them and
//                    fail for another quotient
//   expect_export    the plan and program exports take the system: the
//                    program's one cross equal is realized by the link
//                    (its mask and one-time pad key pads, the mask's bits
//                    their canonical bits, X_A of no node with the link as
//                    its type source, derived by the link step); A's
//                    circuit reads X_A as a linked block; the link circuit
//                    is H's second circuit, one entry per tree over the
//                    link's public values, the cross equal's x (X_H), the
//                    mask's bits and the one-time pad, and H's own circuit
//                    holds its pads; the V2 records hold the link's step on
//                    A and the link circuit's sumcheck on H. With
//                    GH_LINK_EXPORT_DUMP set, the plan and the program's
//                    text are written to files under that prefix
//   export_fixture   the full export (examples::write_plan: every module,
//                    the GKR certificates of H, HLink and A among them)
//                    into GH_V2_EXPORT_DIR's SUB/, or a temporary
//                    directory; formal's Lean test fixtures of the link

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_GORDIEHOWE_LINK_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_GORDIEHOWE_LINK_TESTING_H_

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <functional>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include "gordiehowe/compiler/emit_export.h"
#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/plan_program.h"
#include "gordiehowe/compiler/v2_export.h"
#include "gordiehowe/examples/shared/program_testing.h"
#include "gordiehowe/examples/shared/proof_layout_testing.h"
#include "gordiehowe/link.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/proof_bytes.h"
#include "gordiehowe/system.h"
#include "gordiehowe/tests/scratch_dir.h"
#include "gordiehowe/threads_testing.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::link_testing {

constexpr size_t kNone = SIZE_MAX;

template <class C>
size_t node_named(const C &c, const std::string &name) {
  for (size_t id = 0; id < c.nodes().size(); ++id)
    if (c.nodes()[id].name == name) return id;
  return kNone;
}

template <class Prep>
bool rejects(const Prep &prep, const std::vector<uint8_t> &proof,
             bool multithreaded = false) {
  try {
    return !prep.verify(proof, nullptr, multithreaded);
  } catch (const std::runtime_error &) {
    return true;
  }
}

// The system of two domains over the fields FH and FA of the system type
// SysT, with the domains' profiles HP and AP and the compile profile CP
// (its exponent_link decides the equality's form).
template <class SysT, class HFT, class AFT>
struct LinkTwo {
  using Sys = SysT;
  using HF = HFT;
  using AF = AFT;
  using HV = std::vector<typename HF::Elt>;
  using AV = std::vector<typename AF::Elt>;
  using E = Expr<AF>;
  const HF &fh;
  const AF &fa;
  Sys cs{"gh-link-two"};
  Ref<HF, Bit, Committed> xh;
  Ref<AF, Bit, Committed> xa;
  size_t len;
  std::unique_ptr<typename Sys::Compiled> c;
  template <class HP, class AP>
  LinkTwo(const HF &hf, const AF &af, const HP &hp, const AP &ap, size_t n,
          const CompileProfile &cp)
      : fh(hf), fa(af), len(n) {
    auto &H = cs.domain(hp, "H");
    auto &A = cs.domain(ap, "A");
    xh = H.priv(Bit{}, "xh", n);
    H.priv("lin", xh + xh.rotate(1, 0));
    H.priv("quad", xh & xh.rotate(3, 0));
    const AF *pa = &fa;
    const HF *ph = &fh;
    xa = A.priv(Bit{}, "xa", n, depends_on(xh), [pa, ph](const HV &b) {
      AV out;
      for (const auto &x : b)
        out.push_back(x == ph->one() ? pa->one() : pa->zero());
      return out;
    });
    std::vector<size_t> shifted(n);
    for (size_t i = 0; i < n; ++i) shifted[i] = (i + 3) % n;
    auto prod = A.priv(Bit{}, "prod", n, depends_on(xa), [pa, n](const AV &x) {
      AV out(n);
      for (size_t i = 0; i < n; ++i) out[i] = pa->mulf(x[i], x[(i + 3) % n]);
      return out;
    });
    assert_zero(E(xa) * E(xa.reindex(shifted)) - E(prod));
    auto sum = A.priv(Subfield{}, "sum", 1, depends_on(xa), [pa](const AV &x) {
      typename AF::Elt s = pa->zero();
      for (size_t i = x.size(); i-- > 0;) s = pa->addf(pa->addf(s, s), x[i]);
      return AV{s};
    });
    assert_zero(E(sum) - E(xa.from_digits(2)));
    assert_same_bits(xh, xa);
    c = compile(cs, cp);
  }
  typename Sys::Assignment witness() const {
    HV v;
    for (size_t i = 0; i < len; ++i)
      v.push_back((i * 37) % 5 < 2 ? fh.one() : fh.zero());
    typename Sys::Assignment w;
    w.set(xh, v);
    return w;
  }
  // The link's shape.
  link::Shape shape() const {
    return link::shape_of_fields<HF, AF>(len, field_characteristic(fa));
  }
};

template <class M>
std::vector<uint8_t> prove(const M &m, ProofBytes *pb, bool multi = false) {
  const auto prep = m.c->prepare({});
  typename M::Sys::ProveOptions opt;
  opt.multithreaded = multi;
  opt.serial_commitments = true;
  opt.proof_bytes = pb;
  threads_testing::SeededEngine rng(7);
  return prep.prove(m.witness(), rng, opt);
}

// Whether M rejects the proof of a prover whose options OPT (a value
// tamper, a link tamper) make it cheat; a prover that cannot form the
// proof counts as rejected when MAY_THROW.
template <class M>
bool cheater_rejected(const M &m, typename M::Sys::ProveOptions opt,
                      bool may_throw = false) {
  const auto prep = m.c->prepare({});
  SecureRandomEngine rng;
  opt.require_satisfied = false;
  opt.tamper_unchecked = true;
  std::vector<uint8_t> bad;
  try {
    bad = prep.prove(m.witness(), rng, opt);
  } catch (const std::runtime_error &) {
    return may_throw;
  }
  return rejects(prep, bad) && rejects(prep, bad, /*multithreaded=*/true);
}

// M: the system with the link; OFF: the same system with the MAC.
template <class M>
void expect_shape(const M &m, const M &off) {
  using AF = typename M::AF;
  using HF = typename M::HF;
  const auto &c = *m.c;
  const link::Shape sh = m.shape();
  EXPECT_EQ(link::shape_error(sh), "");
  const size_t mask = node_named(c, "link.mask");
  const size_t bits = node_named(c, "link.mask_bits");
  const size_t otp = node_named(c, "link.otp");
  ASSERT_NE(mask, kNone);
  ASSERT_NE(bits, kNone);
  ASSERT_NE(otp, kNone);
  for (const char *gone : {"mac.beta", "mac.value", "mac.cells", "mac.blind",
                           "mac.quotient", "mac.carry", "link.publics"})
    EXPECT_EQ(node_named(c, gone), kNone) << gone;
  // The zero-knowledge layout: the mask is one key pad of A, its bits a
  // pad copy in H, the quotients' pad a key pad of H; every one a phase-0
  // cell, committed before every challenge, and the system has no phase.
  EXPECT_EQ(c.nodes()[mask].kind, Kind::kPad);
  EXPECT_TRUE(c.nodes()[mask].key_pad);
  EXPECT_EQ(c.nodes()[mask].n, 1u);
  EXPECT_EQ(c.nodes()[mask].domain, 1);
  EXPECT_EQ(c.nodes()[bits].kind, Kind::kPadCopy);
  EXPECT_EQ(c.nodes()[bits].n, sh.mask_total());
  EXPECT_EQ(c.nodes()[bits].domain, 0);
  EXPECT_EQ(c.nodes()[bits].type.base, Base::kBit);
  EXPECT_EQ(c.nodes()[otp].kind, Kind::kPad);
  EXPECT_TRUE(c.nodes()[otp].key_pad);
  EXPECT_EQ(c.nodes()[otp].n, sh.pad_bits());
  EXPECT_EQ(c.nodes()[otp].domain, 0);
  EXPECT_EQ(c.phases(), 0u);
  EXPECT_TRUE(c.messages().empty());
  const std::string report = c.report();
  EXPECT_NE(report.find(std::string("link link (in the exponent, ") +
                        (sh.exact ? "exact" : "rescaled")),
            std::string::npos)
      << report;
  EXPECT_NE(report.find("link_inputs=" + std::to_string(m.len)),
            std::string::npos)
      << report;
  EXPECT_NE(report.find(std::to_string(m.len) + " of " +
                        std::to_string(m.len) + " equal bits"),
            std::string::npos)
      << report;
  // A places no Boolean check of the linked bits (prod's alone).
  EXPECT_NE(report.find("Boolean checks n=" + std::to_string(m.len)),
            std::string::npos)
      << report;
  // The rounds of A: eta, and the conversion round in the rescaled case
  // alone; no phase round.
  const DomainPlan a = c.compiled_domain(1).plan();
  const DomainPlan h = c.compiled_domain(0).plan();
  size_t eta = 0, conv = 0;
  for (const auto &x : a.own_rounds) {
    EXPECT_NE(x.name.rfind("phase", 0), 0u) << x.name;
    EXPECT_NE(x.name.rfind("link.gkr", 0), 0u) << x.name;
    if (x.name == "link.eta") {
      ++eta;
      EXPECT_EQ(x.count, 1u);
      EXPECT_EQ(x.num, 0u);
      EXPECT_EQ(x.nonzero, 1u);
    }
    if (x.name == "link.conversion") {
      ++conv;
      EXPECT_EQ(x.count, 1u);
      EXPECT_EQ(x.nonzero, 0u);
      EXPECT_GT(x.num, 0u);
    }
  }
  EXPECT_EQ(eta, 1u);
  EXPECT_EQ(conv, sh.exact ? 0u : 1u);
  // The rounds of H: the link circuit's sumcheck, none of the link's own.
  size_t terminals = 0, tree_rounds = 0, weights = 0, alpha = 0;
  for (const auto &x : h.own_rounds) {
    EXPECT_NE(x.name, "link.eta");
    EXPECT_NE(x.name, "link.conversion");
    EXPECT_NE(x.name.rfind("phase", 0), 0u) << x.name;
    if (x.name == "link.gkr.terminal") {
      terminals += x.count;
      EXPECT_EQ(x.nonzero, 2u);
    }
    if (x.name == "link.gkr.round") {
      tree_rounds += x.count;
      EXPECT_EQ(x.num, 2u);
    }
    if (x.name == "link.gkr.weights") weights += x.count;
    if (x.name == "link.gkr.alpha") alpha += x.count;
  }
  EXPECT_GT(terminals, 0u);
  EXPECT_GT(tree_rounds, terminals);
  EXPECT_EQ(weights, 1u);
  EXPECT_EQ(alpha, 1u);
  // A commits prod, sum, the mask and its GKR pads: no linked bit, and
  // none of the MAC's cells. Its affine predicate over the linked bits has
  // no row: it is a circuit constraint (with the MAC it is an affine row).
  const DomainPlan a_off = off.c->compiled_domain(1).plan();
  EXPECT_LT(a.nw, a_off.nw);
  EXPECT_TRUE(a.affine_rows.empty());
  EXPECT_FALSE(a_off.affine_rows.empty());
  ProofBytes pb;
  const std::vector<uint8_t> proof = prove(m, &pb);
  EXPECT_EQ(pb.late_total(), 0u);
  EXPECT_EQ(pb.domains.at(0).link, 0u);
  EXPECT_EQ(pb.domains.at(1).link, AF::kBytes + sh.advice_bytes());
  EXPECT_EQ(pb.domains.at(1).link_gkr, 0u);
  // Per layer of the link circuit 2 logw + 3 messages.
  EXPECT_EQ(pb.domains.at(0).link_gkr,
            HF::kBytes * (2 * tree_rounds + 3 * terminals));
  std::printf("EXPONENT_LINK n=%zu trees=%zu exact=%d proof=%zu link=%zu "
              "link_gkr=%zu\n",
              m.len, sh.trees, int(sh.exact), proof.size(),
              pb.domains.at(1).link, pb.domains.at(0).link_gkr);
  const auto prep = c.prepare({});
  EXPECT_TRUE(prep.verify(proof));
  EXPECT_TRUE(prep.verify(proof, nullptr, /*multithreaded=*/true));
  EXPECT_TRUE(proof == prove(m, nullptr, /*multi=*/true))
      << "serial and pool proofs";
  // The proof's layout is the system's (proof_layout.h).
  examples::expect_proof_layout(c, prep, m.witness(),
                                typename M::Sys::ProveOptions{});
}

template <class M>
void expect_mac(const M &off) {
  EXPECT_EQ(node_named(*off.c, "link.mask"), kNone);
  EXPECT_NE(node_named(*off.c, "mac.beta"), kNone);
  EXPECT_EQ(off.c->report().find("in the exponent"), std::string::npos);
  ProofBytes pb;
  const auto proof = prove(off, &pb);
  EXPECT_EQ(pb.domains.at(1).link, 0u);
  EXPECT_EQ(pb.domains.at(0).link_gkr, 0u);
  EXPECT_TRUE(off.c->prepare({}).verify(proof));
}

template <class M>
void expect_cheaters(const M &m) {
  using Value = typename M::Sys::Assignment::Value;
  using AV = typename M::AV;
  using HV = typename M::HV;
  const link::Shape sh = m.shape();
  const size_t bits = node_named(*m.c, "link.mask_bits");
  ASSERT_NE(bits, kNone);
  // The honest prover of the test seam is accepted.
  {
    typename M::Sys::ProveOptions opt;
    opt.tamper = [](size_t, Value &) {};
    EXPECT_FALSE(cheater_rejected(m, opt));
  }
  // A bit of A that differs from H's: A's own constraints hold (its
  // generators read the changed bits).
  for (const size_t at : {size_t(0), size_t(41), m.len - 1}) {
    typename M::Sys::ProveOptions opt;
    opt.tamper = [&m, at](size_t id, Value &v) {
      if (id != m.xa.id) return;
      auto &x = std::get<AV>(v);
      x[at] = x[at] == m.fa.one() ? m.fa.zero() : m.fa.one();
    };
    EXPECT_TRUE(cheater_rejected(m, opt)) << "bit " << at;
  }
  // A linked input of A that is no bit while H's is one: X_A[at] = X_H[at]
  // + 2, at an entry whose neighbours in A's product constraint are 0, so
  // that every constraint of A holds on the changed input (A commits no
  // cell for a linked input and makes no Boolean check of it). The prover
  // forms the proof (its link step sends mu = eta <w_s, X_H> + R, which
  // H's product trees accept), and the verifier rejects it: A's sumcheck
  // ends in the input claim of the changed input, and A's input row takes
  // the linked inputs through mu, that is, as H's committed bits.
  {
    const std::vector<uint8_t> xb = [&m] {
      std::vector<uint8_t> b(m.len);
      for (size_t i = 0; i < m.len; ++i) b[i] = (i * 37) % 5 < 2 ? 1 : 0;
      return b;
    }();
    size_t tried = 0;
    for (size_t at = 0; at < m.len && tried < 4; ++at) {
      if (xb[(at + 3) % m.len] != 0 || xb[(at + m.len - 3) % m.len] != 0)
        continue;
      ++tried;
      typename M::Sys::ProveOptions opt;
      bool threw = false;
      opt.tamper = [&m, at](size_t id, Value &v) {
        if (id != m.xa.id) return;
        m.fa.add(std::get<AV>(v)[at], m.fa.of_scalar(2));
      };
      const auto prep = m.c->prepare({});
      SecureRandomEngine rng;
      opt.require_satisfied = false;
      opt.tamper_unchecked = true;
      std::vector<uint8_t> bad;
      try {
        bad = prep.prove(m.witness(), rng, opt);
      } catch (const std::runtime_error &e) {
        threw = true;
        ADD_FAILURE() << "non-Boolean linked input " << at
                      << ": the prover formed no proof: " << e.what();
      }
      if (threw) continue;
      EXPECT_TRUE(rejects(prep, bad))
          << "non-Boolean linked input " << at << " (H's bit "
          << int(xb[at]) << ") ACCEPTED";
      EXPECT_TRUE(rejects(prep, bad, /*multithreaded=*/true))
          << "non-Boolean linked input " << at << " ACCEPTED on the pool";
    }
    EXPECT_EQ(tried, 4u);
  }
  // A bit of the mask's copy in H that differs from A's cell: the lowest
  // bit of the first and of the last coordinate, and the highest bit but
  // one of the mask.
  for (const size_t at : {size_t(0), sh.mask_total() - sh.mask_bits,
                          sh.mask_total() - 2}) {
    typename M::Sys::ProveOptions opt;
    opt.tamper = [&m, bits, at](size_t id, Value &v) {
      if (id != bits) return;
      auto &x = std::get<HV>(v);
      x[at] = x[at] == m.fh.one() ? m.fh.zero() : m.fh.one();
    };
    EXPECT_TRUE(cheater_rejected(m, opt)) << "mask bit " << at;
  }
}

template <class M>
void expect_messages(const M &m) {
  const link::Shape sh = m.shape();
  // The honest prover through the link's seam is accepted.
  {
    typename M::Sys::ProveOptions opt;
    opt.link_tamper = [](std::vector<uint8_t> &, std::vector<uint8_t> &) {};
    EXPECT_FALSE(cheater_rejected(m, opt));
  }
  // mu changed (its low byte; the element stays canonical).
  {
    typename M::Sys::ProveOptions opt;
    opt.link_tamper = [](std::vector<uint8_t> &mu, std::vector<uint8_t> &a) {
      if (a.empty()) mu[0] ^= 1;
    };
    EXPECT_TRUE(cheater_rejected(m, opt)) << "mu";
  }
  // Each tree's quotient with one bit flipped: another quotient, in or out
  // of the honest range.
  for (size_t t = 0; t < sh.trees; ++t)
    for (const size_t j : {size_t(0), sh.qbits / 2, sh.qbits - 1}) {
      typename M::Sys::ProveOptions opt;
      const size_t bit = sh.qbits * t + j;
      opt.link_tamper = [bit](std::vector<uint8_t> &,
                              std::vector<uint8_t> &a) {
        if (!a.empty()) a[bit / 8] ^= uint8_t(1 << (bit % 8));
      };
      EXPECT_TRUE(cheater_rejected(m, opt)) << "tree " << t << " bit " << j;
    }
  // Quotient bits beyond the message's: the reader refuses them.
  for (size_t bit = sh.pad_bits(); bit < 8 * sh.advice_bytes(); ++bit) {
    typename M::Sys::ProveOptions opt;
    opt.link_tamper = [bit](std::vector<uint8_t> &, std::vector<uint8_t> &a) {
      if (!a.empty()) a[bit / 8] ^= uint8_t(1 << (bit % 8));
    };
    EXPECT_TRUE(cheater_rejected(m, opt)) << "bit " << bit;
  }
}

template <class M>
void expect_bytes(const M &m) {
  ProofBytes pb;
  const std::vector<uint8_t> proof = prove(m, &pb);
  const auto prep = m.c->prepare({});
  ASSERT_TRUE(prep.verify(proof));
  // The link's messages, in A's section after its batches'.
  const size_t h0 = pb.seed + pb.grind_total() + pb.late_total();
  const size_t at = h0 + pb.domains.at(0).total() + pb.domains.at(1).batch;
  const size_t n = pb.domains.at(1).link;
  ASSERT_GT(n, 0u);
  for (size_t i = 0; i < n; ++i)
    for (const uint8_t flip : {uint8_t(1), uint8_t(0x80)}) {
      auto bad = proof;
      bad[at + i] ^= flip;
      EXPECT_TRUE(rejects(prep, bad)) << "link byte " << i;
    }
  // The link circuit's sumcheck messages, in H's section after its
  // batches': a byte in every 7.
  const size_t g0 = h0 + pb.domains.at(0).batch;
  const size_t gn = pb.domains.at(0).link_gkr;
  ASSERT_GT(gn, 0u);
  size_t flipped = 0;
  for (size_t i = 0; i < gn; i += 7) {
    auto bad = proof;
    bad[g0 + i] ^= 1;
    EXPECT_TRUE(rejects(prep, bad)) << "link circuit byte " << i;
    ++flipped;
  }
  EXPECT_GT(flipped, 20u);
  // The binary domain's section: a byte in every 61.
  flipped = 0;
  for (size_t i = h0; i < h0 + pb.domains.at(0).total(); i += 61) {
    auto bad = proof;
    bad[i] ^= 1;
    EXPECT_TRUE(rejects(prep, bad)) << "H byte " << i - h0;
    ++flipped;
  }
  EXPECT_GT(flipped, 50u);
}

// The arithmetic alone: random weights, bits, mask and challenges.
template <class HF, class AF>
void expect_arithmetic(const HF &fh, const AF &fa) {
  using AE = typename AF::Elt;
  using HE = typename HF::Elt;
  const WideUint p = field_characteristic(fa);
  const link::Powers<HF> pw(fh, p);
  // The generator's order is 2^m - 1: g^(2^m - 1) = 1 and Q g^p = 1.
  EXPECT_TRUE(pw.pow(link::group_order(HF::kBits)) == fh.one());
  EXPECT_TRUE(fh.mulf(pw.quotient_base(), pw.pow(p)) == fh.one());
  SecureRandomEngine rng;
  for (const size_t shared : {size_t(1), size_t(96), size_t(768)}) {
    const link::Shape sh = link::shape_of_fields<HF, AF>(shared, p);
    ASSERT_EQ(link::shape_error(sh), "");
    const auto qc = link::quotient_coefficients(fh, pw, sh.qbits);
    std::vector<AE> wt(shared);
    for (auto &x : wt) x = rng.elt(fa);
    const AE R = rng.elt(fa);
    std::vector<AE> alpha;
    for (size_t t = 0; t < sh.rescalings(); ++t) {
      AE a = rng.elt(fa);
      while (a == fa.zero()) a = rng.elt(fa);
      alpha.push_back(a);
    }
    std::vector<uint64_t> bits(shared), mask(sh.mask_total());
    AE mu = R;
    for (size_t i = 0; i < shared; ++i) {
      uint8_t b;
      rng.bytes(&b, 1);
      bits[i] = b & 1;
      if (bits[i]) fa.add(mu, wt[i]);
    }
    const auto rn = link::canonical(fa, R, sh.stride);
    ASSERT_EQ(rn.size(), sh.coords);
    for (size_t c = 0; c < sh.coords; ++c)
      for (size_t r = 0; r < sh.mask_bits; ++r)
        mask[c * sh.mask_bits + r] = (rn[c].limb(r / 64) >> (r % 64)) & 1;
    const auto k =
        link::quotients(fa, sh, p, alpha.data(), wt, mu, bits, mask);
    const auto ex = link::tree_exponents(fa, sh, alpha.data(), wt, mu);
    ASSERT_EQ(ex.size(), sh.trees);
    for (size_t t = 0; t < sh.trees; ++t) {
      // The leaves' bits of tree t.
      std::vector<uint64_t> leaf(bits);
      for (size_t r = 0; r < sh.mask_bits; ++r)
        leaf.push_back(mask[sh.mask_begin(t) + r]);
      ASSERT_EQ(ex[t].a.size(), sh.leaves());
      // sum_i A_i b_i = C + k p over the integers.
      WideUint s;
      for (size_t i = 0; i < sh.leaves(); ++i)
        if (leaf[i]) s = s + ex[t].a[i];
      EXPECT_TRUE(s == ex[t].c + WideUint(k[t]) * p)
          << shared << " tree " << t;
      EXPECT_LT(k[t], uint64_t(1) << sh.qbits);
      // The product check with the quotient K: prod g^(A_i b_i) Q^K = g^C.
      const auto holds = [&](uint64_t kk) {
        HE prod = fh.one();
        for (size_t i = 0; i < sh.leaves(); ++i)
          if (leaf[i]) prod = fh.mulf(prod, pw.pow(ex[t].a[i]));
        for (size_t j = 0; j < sh.qbits; ++j)
          if ((kk >> j) & 1) prod = fh.mulf(prod, fh.addf(qc[j], fh.one()));
        return prod == pw.pow(ex[t].c);
      };
      EXPECT_TRUE(holds(k[t]));
      EXPECT_FALSE(holds(k[t] ^ 1));
      if (sh.qbits > 1) EXPECT_FALSE(holds(k[t] ^ (uint64_t(1) << (sh.qbits - 1))));
    }
    // The public values: per tree its leaves' constants, the quotient
    // leaves' and the target.
    const std::vector<uint8_t> advice(sh.advice_bytes(), 0);
    EXPECT_EQ(link::encode(fa, fh, pw, sh, alpha.data(), wt, mu, advice).size(),
              sh.publics());
  }
}

// The exports of the linked system CS, whose odd domain is A_DOMAIN and
// binary domain H_DOMAIN (expect_export above).
template <class CS>
void expect_export(const CS &cs, size_t h_domain, size_t a_domain,
                   const compiler::ExportMeta &meta) {
  for (const auto &g : cs.program().unmodeled) ADD_FAILURE() << g;
  EXPECT_EQ(compiler::v2_system_unsupported(cs), "");
  std::string plan, text, why;
  try {
    plan = compiler::export_lean_plan(cs, meta);
    text = compiler::build_program(cs, meta).text;
  } catch (const std::exception &e) {
    why = e.what();
  }
  ASSERT_EQ(why, "");
  if (const char *dump = std::getenv("GH_LINK_EXPORT_DUMP")) {
    for (const auto &[suffix, body] :
         {std::pair<const char *, const std::string *>{".plan.lean", &plan},
          {".program.lean", &text}}) {
      std::FILE *f = std::fopen((std::string(dump) + suffix).c_str(), "w");
      if (f == nullptr) continue;
      std::fwrite(body->data(), 1, body->size(), f);
      std::fclose(f);
    }
  }
  const ir::Program &P = cs.program();
  // The link's cross equal, the program's only cross equal.
  size_t pid = kNone;
  for (size_t i = 0; i < P.predicates.size(); ++i)
    if (P.predicates[i].body == ir::Predicate::kCross) {
      EXPECT_EQ(pid, kNone) << "a second cross equal";
      pid = i;
    }
  ASSERT_NE(pid, kNone);
  const ir::Predicate &q = P.predicates[pid];
  ASSERT_TRUE(q.link.has_value());
  const ir::LinkRealization &l = *q.link;
  EXPECT_EQ(q.domain, ir::Id(h_domain));
  EXPECT_EQ(q.dy, ir::Id(a_domain));
  const ir::Value &R = P.values.at(l.mask), &RH = P.values.at(l.mask_bits),
                  &O = P.values.at(l.otp);
  EXPECT_EQ(R.kind, ir::Value::kKeyPad);
  EXPECT_EQ(R.domain, ir::Id(a_domain));
  EXPECT_EQ(R.type, ir::VType::kField);
  EXPECT_EQ(RH.kind, ir::Value::kPadCopy);
  EXPECT_EQ(RH.ref, l.mask);
  EXPECT_EQ(RH.pad_map, ir::Value::PadMap::kCanonicalBits);
  EXPECT_EQ(RH.size(), l.coords * l.bits);
  EXPECT_EQ(O.kind, ir::Value::kKeyPad);
  EXPECT_EQ(O.domain, ir::Id(h_domain));
  EXPECT_EQ(O.type, ir::VType::kBit);
  EXPECT_EQ(O.size(), l.trees * l.qbits);
  for (ir::Id v : {l.mask, l.mask_bits, l.otp}) EXPECT_EQ(P.values[v].owner, ir::Id(pid));
  // X_A: A's linked inputs, of no node, typed by the link.
  size_t linked = 0;
  std::set<ir::Id> xa;
  const ir::Circuit *ca = nullptr, *ch = nullptr, *cl = nullptr;
  for (size_t c = 0; c < P.circuits.size(); ++c) {
    const ir::Circuit &C = P.circuits[c];
    if (C.domain == ir::Id(a_domain) && ca == nullptr) ca = &C;
    if (C.domain == ir::Id(h_domain)) (ch == nullptr ? ch : cl) = &C;
  }
  ASSERT_TRUE(ca != nullptr && ch != nullptr && cl != nullptr);
  EXPECT_EQ(l.circuit, ir::Id(cl - P.circuits.data()));
  for (const auto &b : ca->inputs) {
    if (b.kind != ir::InputBlock::kLinked) continue;
    const ir::Value &x = P.values.at(b.value);
    EXPECT_EQ(x.kind, ir::Value::kPriv);
    EXPECT_TRUE(x.node.empty()) << x.name;
    EXPECT_EQ(x.type_source, ir::Value::TypeSource::kPred);
    EXPECT_EQ(x.type_pred, ir::Id(pid));
    linked += b.n;
    xa.insert(b.value);
  }
  EXPECT_EQ(linked, l.shared);
  const size_t xa_values = xa.size();
  // H's circuit holds the link circuit's pads in a block of their own.
  size_t pads = 0;
  for (const auto &b : ch->inputs)
    if (b.kind == ir::InputBlock::kLinkPads) {
      EXPECT_EQ(b.value, ir::Id(pid));
      pads += b.n;
    }
  EXPECT_EQ(pads, cs.compiled_domain(h_domain).plan().link.pads);
  // The link circuit: a tree per entry, the publics, X_H, R_H and O.
  ASSERT_EQ(cl->entries.size(), l.trees);
  for (size_t t = 0; t < l.trees; ++t) {
    EXPECT_EQ(cl->entries[t].real.kind, ir::RealRef::kLinkTree);
    EXPECT_EQ(cl->entries[t].real.a, ir::Id(pid));
    EXPECT_EQ(cl->entries[t].real.b, ir::Id(t));
  }
  ASSERT_EQ(cl->inputs.size(), 4u);
  EXPECT_EQ(cl->inputs[0].real.kind, ir::RealRef::kLinkPublics);
  EXPECT_EQ(cl->inputs[0].n, l.trees * (l.shared + l.bits + l.qbits + 1));
  EXPECT_EQ(cl->inputs[1].kind, ir::InputBlock::kLinkShared);
  EXPECT_EQ(cl->inputs[1].value, ir::Id(pid));
  EXPECT_EQ(cl->inputs[1].n, l.shared);
  EXPECT_EQ(cl->inputs[2].value, l.mask_bits);
  EXPECT_EQ(cl->inputs[3].value, l.otp);
  EXPECT_EQ(cl->inputs[3].at + cl->inputs[3].n, cl->input_count);
  // The generator's order certificate: the factors of 2^m - 1 and their
  // Pratt certificate (link::group_order_certificate), and the
  // completion's generators of the four values and the cross equal's step.
  {
    const auto &fs = link::group_order_factors(l.group_bits);
    ASSERT_EQ(l.order_factors.size(), fs.size());
    for (size_t i = 0; i < fs.size(); ++i) EXPECT_EQ(l.order_factors[i], fs[i].str());
    const auto &c = link::group_order_certificate(l.group_bits);
    ASSERT_EQ(l.order_primes.size(), c.size());
    for (size_t i = 0; i < c.size(); ++i) {
      EXPECT_EQ(l.order_primes[i].p, c[i].p.str());
      EXPECT_EQ(l.order_primes[i].a, c[i].a.str());
      EXPECT_EQ(l.order_primes[i].factors.size(), c[i].factors.size());
    }
  }
  {
    using CG = ir::Certificates::Gen;
    const ir::Certificates cc = compiler::export_certificates(cs);
    EXPECT_EQ(cc.gens.at(l.mask).kind, CG::kKeyPad);
    EXPECT_EQ(cc.gens.at(l.otp).kind, CG::kKeyPad);
    EXPECT_EQ(cc.gens.at(l.mask_bits).kind, CG::kCanonicalBits);
    EXPECT_EQ(cc.gens.at(l.mask).a, pid);
    size_t linked = 0;
    size_t gl = 0;
    for (const auto &g : cc.gens) gl += g.kind == CG::kLinked && g.a == pid;
    EXPECT_EQ(gl, xa_values);
    ASSERT_EQ(cc.comp_derivs.at(pid).size(), 1u);
    EXPECT_EQ(cc.comp_derivs[pid][0].kind, ir::Certificates::CStep::kLink);
  }
  // The cross equal's derivation is the link step.
  const ir::Certificates certs = compiler::export_certificates(cs);
  ASSERT_EQ(certs.derivations.at(pid).size(), 1u);
  EXPECT_EQ(certs.derivations[pid][0].rule, ir::DStep::kLink);
  // The V2 records.
  const V2DomainRecord ra = cs.compiled_domain(a_domain).v2_record();
  const V2DomainRecord rh = cs.compiled_domain(h_domain).v2_record();
  EXPECT_TRUE(ra.link.on && !rh.link.on);
  EXPECT_EQ(ra.link.rescaled, !l.exact);
  EXPECT_EQ(ra.link.advice_bytes, (l.trees * l.qbits + 7) / 8);
  EXPECT_TRUE(rh.link_single.on && !ra.link_single.on);
  EXPECT_EQ(rh.link_single.layers.size(), cl->layers);
}

// The GKR export of the linked system CS's link circuit, a circuit of
// binary domain H_DOMAIN: one export named <H>Link with an entry per tree,
// each a linkTree record the C++ mirror of the Lean check accepts; a
// record with a leaf, a kid, a block or the assertion changed is refused.
template <class S>
void expect_link_gkr(const BasicCompiledSystem<S> &cs, size_t h_domain,
                     const compiler::ExportMeta &meta) {
  const std::string name = cs.domain(h_domain).name + "Link";
  const size_t trees = cs.compiled_domain(h_domain).plan().link.trees;
  S::dispatch(cs.domain(h_domain).field_id, [&](auto tag) {
    using F = typename decltype(tag)::type;
    using T = compiler::emit_export_internal::EmitTable<F>;
    auto run = [&](std::function<void(T &)> edit) {
      std::vector<std::string> err;
      compiler::EmitOptions o;
      o.errors = &err;
      o.mutate = [&](void *t, const std::string &n) {
        if (n == name && edit) edit(*static_cast<T *>(t));
      };
      auto out = compiler::emit_tables(cs, meta, o);
      return std::make_pair(std::move(out), std::move(err));
    };
    {
      const auto [out, err] = run(nullptr);
      for (const auto &e : err) ADD_FAILURE() << e;
      const compiler::EmitExport *lx = nullptr;
      for (const auto &x : out)
        if (x.name == name) lx = &x;
      ASSERT_NE(lx, nullptr) << "no export of " << name;
      EXPECT_EQ(lx->domain, cs.domain(h_domain).name);
      EXPECT_EQ(lx->entries, trees);
      EXPECT_EQ(lx->nodes, 0u);
      EXPECT_FALSE(lx->ghc.empty());
      EXPECT_EQ(lx->modules.size(), 1u);
      EXPECT_EQ(lx->modules[0].first, "GKR/" + name + ".lean");
    }
    auto refused = [&](std::function<void(T &)> edit) {
      return !run(std::move(edit)).second.empty();
    };
    // A leaf's node, an inner node's kid, an input block, the tree's leaf
    // count, the assertion: each a record the check refuses.
    EXPECT_TRUE(refused([](T &t) {
      std::swap(t.blocks[0].tree.leaves[0], t.blocks[0].tree.leaves[1]);
    }));
    EXPECT_TRUE(refused([](T &t) {
      auto &x = t.blocks[0].tree.prods.back();
      std::swap(x.l, x.r);
    }));
    EXPECT_TRUE(refused([](T &t) { t.blocks[0].tree.prods.pop_back(); }));
    EXPECT_TRUE(refused([](T &t) { t.blocks[0].tree.leaves.pop_back(); }));
    EXPECT_TRUE(refused([](T &t) { std::swap(t.blocks[0].fam.mask_bits, t.blocks[0].fam.otp); }));
    EXPECT_TRUE(refused([](T &t) { t.blocks[0].fam.shared = t.blocks[0].fam.pub; }));
    if (trees > 1) {
      EXPECT_TRUE(refused([](T &t) { std::swap(t.blocks[0].tree, t.blocks[1].tree); }));
    }
  });
}

// The full export of the linked system CS under META into GH_V2_EXPORT_DIR's
// SUB/ (export_fixture above), its GKR certificates of H, HLink and A
// written.
template <class CS>
void export_fixture(const CS &cs, compiler::ExportMeta meta, const std::string &sub) {
  // The commit and run recorded: GH_V2_EXPORT_COMMIT's and GH_V2_EXPORT_RUN's, as
  // scripts/export_application.py sets them, else META's.
  for (auto [name, field] : {std::pair{"GH_V2_EXPORT_COMMIT", &meta.cpp_commit},
                             std::pair{"GH_V2_EXPORT_RUN", &meta.run_id}})
    if (const char *x = std::getenv(name); x != nullptr && *x != 0) *field = x;
  const char *e = std::getenv("GH_V2_EXPORT_DIR");
  const std::string root =
      (e != nullptr && *e != 0 ? std::string(e) : scratch_dir() + "gh_v2_export") +
      "/" + sub;
  std::string path, why;
  try {
    path = examples::write_plan(cs, root, meta);
  } catch (const std::exception &ex) {
    why = ex.what();
  }
  ASSERT_EQ(why, "");
  const std::string gkr = std::filesystem::path(path).parent_path().string() + "/GKR/";
  for (const char *f : {"H.ghc", "HLink.ghc", "A.ghc"})
    EXPECT_TRUE(std::filesystem::exists(gkr + f)) << gkr + f;
}

}  // namespace proofs::gordiehowe::link_testing

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_GORDIEHOWE_LINK_TESTING_H_
