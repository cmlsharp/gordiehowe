// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the front end of the V2 parameters
// (params/param_sets.h's ProofFormat::single_hand and ::product_free), on
// the ECDSA mDL (1
// attribute; V2Params), the ML-DSA-44 proofs of possession (emulated and
// native) and the Falcon-512 proof of possession (emulated), at V2Params
// and V2QParams, each as its bench builds it, and on small systems of one
// and two domains.
//   - GKR is the single-hand sumcheck at the V2 parameters and the two-hand
//     one at the published ones: per domain with a circuit, 2 S + 3 L sent
//     elements and 2 S + 4 L pads for L layers of S rounds in all, against
//     4 S + 2 L and 4 S + 3 L; the proof's GKR bytes are those elements;
//   - no domain has a quadratic constraint (nq = 0, no triple): its
//     tableau's rows are the batching round's masks, the rows u and m and
//     the witness rows, without operand rows; each batch of degree D >= 2
//     sends D - 1 elements more than its skip values, rounds and terminal
//     values (the linear terminal's d_k), and a domain with squaring chains
//     sends one Frobenius response after its stages' measurements;
//   - one seed gives one proof, single-threaded and on the pool, accepted
//     by both verifiers;
//   - a proof with a byte changed in each of a domain's GKR messages
//     sampled across its layers, with a GKR element removed or added, is
//     rejected;
//   - a batch's zerocheck with any one of its messages replaced by another
//     (the linear terminal's d and the bit phase's among them) is rejected;
//   - a prover whose squaring chain has a wrong square, or whose Frobenius
//     response is another element, is rejected;
//   - a prover that commits a wrong value (a product bit of H that is no
//     product, a copied bit of A that differs from H's) and proves without
//     its own checks is rejected, at both parameter sets;
//   - the linear terminal at degrees 2 to 5 (compiler/field_skip.h): an
//     honest terminal row holds on the pads, and one with a coefficient
//     d_k or a terminal value changed, the challenge taken as zero, or a
//     witness off the relation does not; a domain with batches of degree 3
//     and 4 has no product constraint, its honest proof is accepted, and
//     one with any zerocheck message replaced or a wrong committed value is
//     rejected.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include "gordiehowe/compiler/field_skip.h"
#include "gordiehowe/examples/falcon/falcon_emulated_fixture.h"
#include "gordiehowe/examples/mdoc/mdoc_fixture.h"
#include "gordiehowe/examples/mldsa/mldsa_emulated_fixture.h"
#include "gordiehowe/examples/mldsa/mldsa_native_fixture.h"
#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/proof_bytes.h"
#include "gordiehowe/tests/gordiehowe_proof_format_test.h"
#include "gordiehowe/threads_testing.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"
#include "random/transcript.h"

namespace proofs::gordiehowe::examples {
namespace {

using format_testing::rejects;
using param_sets::QROMParams;
using param_sets::ROMParams;
using param_sets::V2Params;
using param_sets::V2QParams;

static_assert(!ROMParams::kFormat.single_hand);
static_assert(!QROMParams::kFormat.single_hand);
static_assert(V2Params::kFormat.single_hand);
static_assert(V2QParams::kFormat.single_hand);
static_assert(!ROMParams::kFormat.product_free);
static_assert(!QROMParams::kFormat.product_free);
static_assert(V2Params::kFormat.product_free);
static_assert(V2QParams::kFormat.product_free);

// The GKR shape of each domain of the system C compiled at a V2 parameter
// set (SINGLE) or at a published one.
template <class C>
void expect_gkr_shape(const C &c, bool single) {
  for (size_t d = 0; d < c.num_domains(); ++d) {
    SCOPED_TRACE("domain " + c.domain(d).name);
    const DomainPlan p = c.compiled_domain(d).plan();
    EXPECT_EQ(p.single_hand, single && p.gkr);
    if (!p.gkr) {
      EXPECT_EQ(p.gkr_messages, 0u);
      EXPECT_EQ(p.gkr_pads, 0u);
      continue;
    }
    if (single) {
      EXPECT_EQ(p.gkr_messages, 2 * p.gkr_rounds + 3 * p.layers);
      EXPECT_EQ(p.gkr_pads, 2 * p.gkr_rounds + 4 * p.layers);
      // Every output and every assertion has a weight of its own.
      EXPECT_GT(p.gkr_weights, 0u);
    } else {
      EXPECT_EQ(p.gkr_messages, 2 * p.gkr_rounds + 2 * p.layers);
      EXPECT_EQ(p.gkr_pads, 2 * p.gkr_rounds + 3 * p.layers);
      EXPECT_EQ(p.gkr_weights, 0u);
    }
  }
}

// Each domain of the V2 system C has no quadratic constraint: no triple,
// and a tableau of the batching round's mask rows, the rows u and m and the
// witness rows alone.
template <class C>
void expect_product_free(const C &c) {
  for (size_t d = 0; d < c.num_domains(); ++d) {
    SCOPED_TRACE("domain " + c.domain(d).name);
    const DomainPlan p = c.compiled_domain(d).plan();
    EXPECT_TRUE(p.product_free);
    EXPECT_EQ(p.nq, 0u);
    EXPECT_EQ(p.quad_triples, 0u);
    ASSERT_TRUE(p.polynomial);
    ASSERT_GT(p.k, p.t);
    const size_t w = p.k - p.t;
    EXPECT_EQ(p.nrow,
              p.ldt_reps + 2 + (p.nw + w - 1) / w);
    size_t chain = 0, below_root = 0;
    for (const auto &nd : p.tree) {
      chain += nd.chain_cells;
      if (nd.routed > 0) below_root += nd.revealed;
    }
    EXPECT_EQ(p.frobenius, chain > 0);
    EXPECT_EQ(p.stage_messages, below_root + (chain > 0 ? 1 : 0));
    for (const auto &b : p.batches) EXPECT_TRUE(b.linear_terminal) << b.name;
  }
}

// The elements batch B sends: the skip values, D per round, the linear
// terminal's D - 1 coefficients d_k for a relation of degree D >= 2 at the
// V2 parameters (LINEAR), the terminal values and two per round of its bit
// phase.
inline size_t batch_messages(const DomainPlan::Batch &b, bool linear) {
  return (b.degree - 1) * (b.width - 1) + b.degree * b.rounds +
         (linear && b.degree >= 2 ? b.degree - 1 : 0) + b.arity +
         2 * b.bit_phase;
}

// One application's compiled system at a published parameter set (PUB) and
// at its V2 sibling (V2), with the V2 statement and witness.
template <class C, class A>
void expect_front_end(const std::string &config, const C &pub, const C &v2,
                      const A &st, const A &w) {
  expect_gkr_shape(pub, false);
  expect_gkr_shape(v2, true);
  expect_product_free(v2);
  for (size_t d = 0; d < pub.num_domains(); ++d) {
    const DomainPlan q = pub.compiled_domain(d).plan();
    EXPECT_FALSE(q.product_free);
    EXPECT_FALSE(q.frobenius);
  }
  const auto prep = v2.prepare(st);
  std::vector<std::vector<uint8_t>> proofs;
  ProofBytes pb;
  for (const bool multi : {false, true}) {
    typename C::ProveOptions opt;
    opt.multithreaded = multi;
    opt.serial_commitments = true;
    opt.proof_bytes = &pb;
    threads_testing::SeededEngine rng(7);
    proofs.push_back(prep.prove(w, rng, opt));
  }
  const std::vector<uint8_t> &proof = proofs[0];
  EXPECT_TRUE(proofs[0] == proofs[1]) << "serial and pool proofs";
  for (const bool multi : {false, true})
    EXPECT_TRUE(prep.verify(proof, nullptr, multi));
  ASSERT_EQ(pb.domains.size(), v2.num_domains());
  std::string line = "V2_FRONT_END config=" + config;
  size_t at = pb.seed + pb.grind_total() + pb.late_total();
  for (size_t d = 0; d < v2.num_domains(); ++d) {
    SCOPED_TRACE("domain " + v2.domain(d).name);
    const DomainPlan p = v2.compiled_domain(d).plan();
    const ZkProofBytes &z = pb.domains[d].zk;
    const size_t fb = p.field_bytes;
    EXPECT_EQ(z.sumcheck, p.gkr_messages * fb);
    EXPECT_EQ(z.packed_m, p.stage_messages * fb);
    size_t batch = 0;
    for (const auto &b : p.batches) batch += batch_messages(b, true);
    EXPECT_EQ(pb.domains[d].batch, batch * fb);
    line += " " + v2.domain(d).name + "_layers=" + std::to_string(p.layers) +
            " " + v2.domain(d).name + "_rounds=" +
            std::to_string(p.gkr_rounds) + " " + v2.domain(d).name +
            "_weights=" + std::to_string(p.gkr_weights) + " " +
            v2.domain(d).name + "_nq=" + std::to_string(p.nq);
    // The GKR messages: a byte changed in the first and the last three and
    // in every seventeenth between; an element removed, and one added.
    const size_t gkr = at + pb.domains[d].batch + z.root;
    const size_t n = p.gkr_messages;
    for (size_t i = 0; i < n; ++i) {
      if (i >= 3 && i + 3 < n && i % 17 != 0) continue;
      auto bad = proof;
      bad[gkr + i * fb + (i % fb)] ^= 0x01;
      EXPECT_TRUE(rejects(prep, bad)) << "GKR message " << i;
    }
    if (n > 0) {
      auto bad = proof;
      bad.erase(bad.begin() + long(gkr), bad.begin() + long(gkr + fb));
      EXPECT_TRUE(rejects(prep, bad));
      bad = proof;
      bad.insert(bad.begin() + long(gkr), fb, 0);
      EXPECT_TRUE(rejects(prep, bad));
    }
    at += pb.domains[d].total();
  }
  std::printf("%s bytes=%zu\n", line.c_str(), proof.size());
  // Each batch's zerocheck with one message replaced by another (the
  // messages a prover absorbs, so its seal is its own transcript's).
  for (size_t d = 0; d < v2.num_domains(); ++d) {
    const DomainPlan p = v2.compiled_domain(d).plan();
    for (size_t b = 0; b < p.batches.size(); ++b) {
      const size_t n = batch_messages(p.batches[b], true);
      for (size_t i = 0; i < n; ++i) {
        // Every message of a short zerocheck; of a long one the first
        // twelve, the last twelve and every fifth between.
        if (n > 40 && i >= 12 && i + 12 < n && i % 5 != 0) continue;
        typename C::ProveOptions opt;
        bool changed = false;
        opt.batch_tamper = [&](size_t dd, size_t bb, auto &m) {
          if (dd != d || bb != b) return;
          std::visit(
              [&](auto &v) {
                // A bit-phase message arrives as zero and its change is
                // added to it: the first skip value serves when the
                // neighbour is equal.
                if (v.size() != n) return;
                size_t j = (i + 1) % n;
                if (v[i] == v[j]) j = 0;
                if (v[i] == v[j]) return;
                v[i] = v[j];
                changed = true;
              },
              m);
        };
        SecureRandomEngine rng;
        const std::vector<uint8_t> bad = prep.prove(w, rng, opt);
        EXPECT_TRUE(changed) << "batch " << p.batches[b].name;
        EXPECT_TRUE(rejects(prep, bad))
            << "batch " << p.batches[b].name << " message " << i;
      }
    }
  }
}

TEST(V2FrontEnd, EcdsaMdl) {
  namespace m = mdoc::full;
  const m::Instance x = m::instance_of(m::bench_case(3, 1));
  const m::Built rom = m::build_list_radius<ROMParams>(1);
  const m::Built v2 = m::build_list_radius<V2Params>(1);
  expect_front_end("mdoc", *rom.c, *v2.c, v2.sys->statement(x.statement),
                   v2.sys->witness(x.data));
}

template <class PUB, class V2>
void mldsa44_emulated() {
  namespace e = mldsa::emulated;
  using S = mldsa::MLDSA44;
  const auto &ex = mldsa::support::benchmark_example<S>();
  const mldsa::support::Existing<S> old{ex};
  const auto sig = old.signature();
  e::Env<PUB> env_pub;
  e::Env<V2> env_v2;
  e::MLDSAEmulatedSystem<PUB, S> pub(env_pub, ex.msg.size(), ex.ctx.size());
  e::MLDSAEmulatedSystem<V2, S> v2(env_v2, ex.msg.size(), ex.ctx.size());
  expect_front_end("ml-emulated", *pub.compile(), *v2.compile(),
                   v2.statement(ex.pkey, ex.ctx), v2.witness(ex.msg, sig));
}
TEST(V2FrontEnd, MlDsa44Emulated) { mldsa44_emulated<ROMParams, V2Params>(); }
TEST(V2QFrontEnd, MlDsa44Emulated) {
  mldsa44_emulated<QROMParams, V2QParams>();
}

template <class PUB, class V2>
void mldsa44_native() {
  using S = mldsa::MLDSA44;
  const auto &ex = mldsa::support::benchmark_example<S>();
  const mldsa::support::Existing<S> old{ex};
  const auto sig = old.signature();
  mldsa::Env<PUB> env_pub;
  mldsa::Env<V2> env_v2;
  mldsa::MLDSANativeSystem<PUB, S> pub(env_pub, ex.msg.size(), ex.ctx.size());
  mldsa::MLDSANativeSystem<V2, S> v2(env_v2, ex.msg.size(), ex.ctx.size());
  expect_front_end("ml-native", *pub.compile(), *v2.compile(),
                   v2.statement(ex.pkey, ex.ctx), v2.witness(ex.msg, sig));
}
TEST(V2FrontEnd, MlDsa44Native) { mldsa44_native<ROMParams, V2Params>(); }
TEST(V2QFrontEnd, MlDsa44Native) { mldsa44_native<QROMParams, V2QParams>(); }

template <class PUB, class V2>
void falcon512_emulated() {
  namespace e = falcon::emulated;
  using S = falcon::Falcon512;
  const e::Instance in = e::bench_instance<S>();
  e::Env<PUB> env_pub;
  e::Env<V2> env_v2;
  e::FalconEmulatedSystem<PUB, S> pub(env_pub, in.msg.size());
  e::FalconEmulatedSystem<V2, S> v2(env_v2, in.msg.size());
  expect_front_end("fn-emulated", *pub.compile(), *v2.compile(),
                   v2.statement(in.hhat),
                   v2.witness(in.nonce, in.msg, in.s2));
}
TEST(V2FrontEnd, Falcon512Emulated) {
  falcon512_emulated<ROMParams, V2Params>();
}
TEST(V2QFrontEnd, Falcon512Emulated) {
  falcon512_emulated<QROMParams, V2QParams>();
}

// One domain H over P's hash field: N Bit cells, a committed sum and a
// committed product of them (QUAD).
template <class P>
struct One {
  using Env = examples::HashEnv<P>;
  using HF = typename Env::HF;
  using Sys = ConstraintSystem<typename P::ProtocolHash, HF>;
  using HV = std::vector<typename HF::Elt>;
  Env env;
  Sys cs{"gh-front-end-one"};
  Ref<HF, Bit, Committed> xh, quad;
  size_t len;
  std::unique_ptr<typename Sys::Compiled> c;
  explicit One(size_t n) : len(n) {
    auto &H = cs.domain(examples::published_profile<P>(env.hf, env.rsh), "H");
    xh = H.priv(Bit{}, "xh", n);
    H.priv("lin", xh + xh.rotate(1, 0));
    quad = H.priv("quad", xh & xh.rotate(3, 0));
    c = compile(cs, examples::mac_profile<P>("gh-front-end-test"));
  }
  typename Sys::Assignment witness() const {
    HV v;
    for (size_t i = 0; i < len; ++i)
      v.push_back((i * 37) % 5 < 2 ? env.hf.one() : env.hf.zero());
    typename Sys::Assignment w;
    w.set(xh, v);
    return w;
  }
};

// The system M at a V2 parameter set: an honest proof is accepted, and the
// proof of a prover whose value ID is changed by CHANGE, made without the
// prover's own checks, is rejected.
template <class M, class Change>
void expect_cheater_rejected(const M &m, size_t id, Change &&change) {
  const auto prep = m.c->prepare({});
  SecureRandomEngine rng;
  ASSERT_TRUE(prep.verify(prep.prove(m.witness(), rng)));
  typename M::Sys::ProveOptions opt;
  opt.require_satisfied = false;
  bool changed = false;
  opt.tamper = [&](size_t x, typename M::Sys::Assignment::Value &v) {
    if (x != id) return;
    change(v);
    changed = true;
  };
  for (const bool multi : {false, true}) {
    opt.multithreaded = multi;
    const std::vector<uint8_t> bad = prep.prove(m.witness(), rng, opt);
    EXPECT_TRUE(changed);
    EXPECT_TRUE(rejects(prep, bad, multi));
  }
}

template <class P>
void one_domain() {
  const One<P> m(96);
  expect_gkr_shape(*m.c, true);
  expect_product_free(*m.c);
  // The squaring chains of the bit stage: a wrong square (the first
  // relation's, which is a mask's twist, and the second's, which no row
  // but the Frobenius response's reads); a response that is another
  // element, which the first response row rejects; and a committed square
  // of the mask that is no square, which only the second response row
  // rejects (both rows are linear rows of the opening test).
  {
    ASSERT_TRUE(m.c->compiled_domain(0).plan().frobenius);
    auto &hooks = m.c->compiled_domain(0).tree_test_hooks();
    const auto prep = m.c->prepare({});
    SecureRandomEngine rng;
    for (const size_t rel : {size_t(0), size_t(1), size_t(60)}) {
      hooks.wrong_chain = rel;
      const std::vector<uint8_t> bad = prep.prove(m.witness(), rng);
      hooks.wrong_chain = SIZE_MAX;
      EXPECT_TRUE(rejects(prep, bad)) << "chain relation " << rel;
    }
    hooks.wrong_response = true;
    const std::vector<uint8_t> bad = prep.prove(m.witness(), rng);
    hooks.wrong_response = false;
    EXPECT_TRUE(rejects(prep, bad));
    hooks.wrong_square = true;
    for (const bool multi : {false, true}) {
      typename One<P>::Sys::ProveOptions opt;
      opt.multithreaded = multi;
      const std::vector<uint8_t> sq = prep.prove(m.witness(), rng, opt);
      EXPECT_TRUE(rejects(prep, sq, multi)) << "multithreaded " << multi;
    }
    hooks.wrong_square = false;
    EXPECT_TRUE(prep.verify(prep.prove(m.witness(), rng)));
  }
  using HV = typename One<P>::HV;
  const auto &f = m.env.hf;
  // A product bit that is no product of its operands, at two positions.
  for (const size_t at : {size_t(5), size_t(64)})
    expect_cheater_rejected(m, m.quad.id, [&](auto &v) {
      auto &x = std::get<HV>(v);
      x[at] = x[at] == f.one() ? f.zero() : f.one();
    });
}
TEST(V2FrontEnd, OneDomainCheaters) { one_domain<V2Params>(); }
TEST(V2QFrontEnd, OneDomainCheaters) { one_domain<V2QParams>(); }

template <class P>
void two_domains() {
  const format_testing::TwoDomains<P> m(96);
  expect_gkr_shape(*m.c, true);
  expect_product_free(*m.c);
  using AV = typename format_testing::TwoDomains<P>::AV;
  const auto &f = m.env.af;
  // A's copy differs from H's bits in one bit, at two positions.
  for (const size_t at : {size_t(7), size_t(90)})
    expect_cheater_rejected(m, m.xa.id, [&](auto &v) {
      auto &x = std::get<AV>(v);
      x[at] = x[at] == f.one() ? f.zero() : f.one();
    });
}
TEST(V2FrontEnd, TwoDomainsCheaters) { two_domains<V2Params>(); }
TEST(V2QFrontEnd, TwoDomainsCheaters) { two_domains<V2QParams>(); }


// The rounds a V2 domain is charged besides the opening test's
// (DomainPlan::own_rounds), recomputed here from the plan's shape: the
// batches round by round (per batch of r zerocheck variables, degree D,
// width w and p parts: the point r + p - 1, or gamma p - 1 and r
// coordinates of 1 when drawn by coordinates; the skip D (w - 1); r rounds
// of D + 1; the linear terminal D over |K| - 1; the opening 1; 2 per
// bit-phase round), one entry per kind and numerator in the kinds' order;
// layer 0's weights 1; each later layer's first point 2;
// each sumcheck round 2; each layer's terminal 2 over |K| - 1; the last
// alpha 1; the packing combinations as one sum; the Frobenius response 1;
// then the phases, PHASES' (phase, numerator) pairs.
inline std::vector<DomainPlan::OwnRound> expected_rounds(
    const DomainPlan &p,
    const std::vector<std::pair<size_t, uint64_t>> &phases) {
  using R = DomainPlan::OwnRound;
  std::vector<R> out;
  for (const char *kind :
       {"batch.point", "batch.gamma", "batch.coordinate", "batch.skip",
        "batch.round", "batch.terminal", "batch.opening", "batch.bit"}) {
    const std::string k = kind;
    const size_t first = out.size();
    auto put = [&](size_t count, uint64_t num, uint64_t nonzero) {
      if (count == 0 || (num == 0 && nonzero == 0)) return;
      for (size_t i = first; i < out.size(); ++i)
        if (out[i].num == num && out[i].nonzero == nonzero) {
          out[i].count += count;
          return;
        }
      out.push_back(R{k, count, num, nonzero});
    };
    for (const auto &b : p.batches) {
      const uint64_t merge = b.parts.size() > 1 ? b.parts.size() - 1 : 0;
      if (k == "batch.point" && !b.coordinate_points)
        put(1, b.rounds + merge, 0);
      if (k == "batch.gamma" && b.coordinate_points) put(1, merge, 0);
      if (k == "batch.coordinate" && b.coordinate_points) put(b.rounds, 1, 0);
      if (k == "batch.skip") put(1, b.degree * (b.width - 1), 0);
      if (k == "batch.round")
        put(b.rounds, b.degree + (b.selector_free ? 0 : 1), 0);
      if (k == "batch.terminal" && b.linear_terminal) put(1, 0, b.degree);
      if (k == "batch.opening") put(1, 1, 0);
      if (k == "batch.bit") put(b.bit_phase, 2, 0);
    }
  }
  if (p.gkr && p.layers > 0) {
    out.push_back(R{"gkr.weights", 1, 1, 0});
    if (p.layers > 1) out.push_back(R{"gkr.point", p.layers - 1, 2, 0});
    if (p.gkr_rounds > 0) out.push_back(R{"gkr.round", p.gkr_rounds, 2, 0});
    out.push_back(R{"gkr.terminal", p.layers, 0, 2});
    out.push_back(R{"gkr.alpha", 1, 1, 0});
  }
  if (!p.tree.empty()) out.push_back(R{"combinations", p.tree.size(), 1, 0});
  if (p.frobenius) out.push_back(R{"frobenius", 1, 1, 0});
  for (const auto &[ph, num] : phases)
    out.push_back(R{"phase" + std::to_string(ph), 1, num, 0});
  return out;
}

inline std::string rounds_line(const std::vector<DomainPlan::OwnRound> &r) {
  std::string s;
  for (const auto &x : r)
    s += " " + x.name + ":" + std::to_string(x.count) + ":" +
         std::to_string(x.num) + ":" + std::to_string(x.nonzero);
  return s;
}

// The round lists of the small systems, by hand. One domain H of 96 Bit
// cells: a circuit of one layer of 9 rounds (its weights' point, 9 rounds
// of degree 2, one terminal, the last alpha), 3 packing edges and the
// Frobenius response; no batch and no phase challenge. Two domains: H
// also hosts the MAC key in phase 1 (one chunk of 96 bits: numerator 1),
// and A (a Goldilocks extension) has several layers, one packing edge and
// no squaring chain, so no Frobenius response.
template <class P>
void round_lists() {
  using R = DomainPlan::OwnRound;
  {
    const One<P> m(96);
    const DomainPlan p = m.c->compiled_domain(0).plan();
    std::printf("V2_ROUNDS one H%s\n", rounds_line(p.own_rounds).c_str());
    EXPECT_EQ(p.own_rounds, expected_rounds(p, {}));
    EXPECT_EQ(p.own_rounds,
              (std::vector<R>{{"gkr.weights", 1, 1, 0},
                              {"gkr.round", 9, 2, 0},
                              {"gkr.terminal", 1, 0, 2},
                              {"gkr.alpha", 1, 1, 0},
                              {"combinations", 3, 1, 0},
                              {"frobenius", 1, 1, 0}}));
    // The shape the list is computed from, as numbers.
    ASSERT_TRUE(p.gkr);
    ASSERT_TRUE(p.frobenius);
    size_t terminals = 0;
    for (const auto &x : p.own_rounds) {
      if (x.name == "gkr.round") {
        EXPECT_EQ(x.num, 2u);
        EXPECT_EQ(x.count, p.gkr_rounds);
      }
      if (x.name == "gkr.terminal") {
        EXPECT_EQ(x.num, 0u);
        EXPECT_EQ(x.nonzero, 2u);
        terminals += x.count;
      }
      EXPECT_NE(x.name, "phase1");
    }
    EXPECT_EQ(terminals, p.layers);
  }
  {
    const format_testing::TwoDomains<P> m(96);
    const DomainPlan h = m.c->compiled_domain(0).plan();
    const DomainPlan a = m.c->compiled_domain(1).plan();
    std::printf("V2_ROUNDS two H%s\n", rounds_line(h.own_rounds).c_str());
    std::printf("V2_ROUNDS two A%s\n", rounds_line(a.own_rounds).c_str());
    EXPECT_EQ(h.own_rounds, expected_rounds(h, {{1, 1}}));
    EXPECT_EQ(h.own_rounds,
              (std::vector<R>{{"gkr.weights", 1, 1, 0},
                              {"gkr.round", 9, 2, 0},
                              {"gkr.terminal", 1, 0, 2},
                              {"gkr.alpha", 1, 1, 0},
                              {"combinations", 3, 1, 0},
                              {"frobenius", 1, 1, 0},
                              {"phase1", 1, 1, 0}}));
    EXPECT_FALSE(a.frobenius);
    EXPECT_GT(a.layers, 1u);
    // A's phase challenges, when it has some, are the plan's own charges:
    // the list's other rounds are the shape's.
    std::vector<std::pair<size_t, uint64_t>> phases;
    for (const auto &x : a.own_rounds)
      if (x.name.rfind("phase", 0) == 0)
        phases.push_back({size_t(std::stoul(x.name.substr(5))), x.num});
    EXPECT_EQ(a.own_rounds, expected_rounds(a, phases));
    for (const auto &x : a.own_rounds) EXPECT_NE(x.name, "frobenius");
  }
}
TEST(V2FrontEnd, RoundLists) { round_lists<V2Params>(); }
TEST(V2QFrontEnd, RoundLists) { round_lists<V2QParams>(); }

// The published parameters' domains list no round of the V2 front end.
TEST(V2FrontEnd, PublishedRoundLists) {
  const format_testing::TwoDomains<ROMParams> m(96);
  for (size_t d = 0; d < m.c->num_domains(); ++d) {
    const DomainPlan p = m.c->compiled_domain(d).plan();
    for (const auto &x : p.own_rounds) {
      EXPECT_EQ(x.nonzero, 0u) << x.name;
      EXPECT_TRUE(x.name == "batches" || x.name == "gkr.round" ||
                  x.name == "combinations" || x.name.rfind("phase", 0) == 0)
          << x.name;
      if (x.name == "gkr.round") EXPECT_GE(x.num, 3u);
    }
  }
}

// The linear terminal's challenge (compiler/field_skip.h): the sampler
// returns the first nonzero draw, a transcript's challenges are never
// zero, an honest proof's terminal row holds on the pads, and the row of a
// prover that masks its terminal values as if the challenge were zero does
// not.
template <class P>
void linear_terminal_challenge() {
  using HF = typename P::HashField;
  using Elt = typename HF::Elt;
  using Skip = compiler::MaskedFieldSkip<HF>;
  const HF f;
  SecureRandomEngine rng;
  // Scripted draws: zeros, then an element.
  for (const size_t zeros : {size_t(0), size_t(1), size_t(5)}) {
    const Elt x = rng.elt(f);
    ASSERT_FALSE(x == f.zero());
    size_t draws = 0;
    const Elt r = Skip::first_nonzero(f, [&] {
      return draws++ < zeros ? f.zero() : x;
    });
    EXPECT_EQ(r, x);
    EXPECT_EQ(draws, zeros + 1);
  }
  // Q = a b - c on 24 instances at width 4.
  compiler::FieldRelation<HF> rel;
  rel.name = "product";
  rel.operands = 3;
  rel.monomials = {{f.one(), {0, 1}}, {f.mone(), {2}}};
  const size_t n = 24;
  std::vector<std::vector<Elt>> ops(n, std::vector<Elt>(3));
  for (auto &o : ops) {
    o[0] = rng.elt(f);
    o[1] = rng.elt(f);
    o[2] = f.mulf(o[0], o[1]);
  }
  Skip skip(f, rel, n, 4, /*linear_terminal=*/true);
  ASSERT_TRUE(skip.linear);
  std::vector<Elt> pads(skip.layout.count);
  skip.fill_pads(pads.data(), rng);
  {
    Transcript ts((uint8_t *)"linear-terminal", 15, Transcript::Seed{});
    ts.extend_point_budget_for(4096, f);
    for (size_t i = 0; i < 4096; ++i)
      EXPECT_FALSE(skip.nonzero_challenge(ts) == f.zero());
  }
  // The terminal check row (row 0 of the verifier's context) on the pads.
  auto holds = [&](const typename Skip::Proof &proof) {
    Transcript tv((uint8_t *)"linear-terminal", 15, Transcript::Seed{});
    const auto ctx = skip.rows_of(proof, tv, 0);
    Elt lhs = f.zero();
    for (const auto &t : ctx.a)
      if (t.c == 0) f.add(lhs, f.mulf(t.k, pads[t.w]));
    return lhs == ctx.b.at(0);
  };
  {
    Transcript tp((uint8_t *)"linear-terminal", 15, Transcript::Seed{});
    EXPECT_TRUE(holds(skip.prove(ops, tp, pads.data())));
  }
  {
    skip.test_zero_challenge = true;
    Transcript tp((uint8_t *)"linear-terminal", 15, Transcript::Seed{});
    const auto bad = skip.prove(ops, tp, pads.data());
    skip.test_zero_challenge = false;
    // Its terminal values are the operands' values at the point, unmasked.
    EXPECT_EQ(f.subf(f.mulf(bad.terminal[0], bad.terminal[1]),
                     bad.terminal[2]) == f.zero(),
              false)
        << "the bound operands satisfy Q only on the hypercube";
    EXPECT_FALSE(holds(bad));
  }
}
TEST(V2FrontEnd, LinearTerminalChallenge) {
  linear_terminal_challenge<V2Params>();
}
TEST(V2QFrontEnd, LinearTerminalChallenge) {
  linear_terminal_challenge<V2QParams>();
}

// The linear terminal at degree D (compiler/field_skip.h), on
//   Q = x_0 x_1 ... x_{D-1} + c x_0 x_1 + x_D
// (c a fixed element; the second monomial only from D = 3, so the middle
// coefficients mix degrees) over 40 instances at width 4: D - 1
// coefficients d_k and D - 1 masks; the terminal row holds for an honest
// proof and fails with any d_k or terminal value changed, with the
// challenge taken as zero, and for an honest prover on operands of which
// one instance is off the relation.
template <class P>
void linear_terminal_degrees() {
  using HF = typename P::HashField;
  using Elt = typename HF::Elt;
  using Skip = compiler::MaskedFieldSkip<HF>;
  const HF f;
  SecureRandomEngine rng;
  const Elt c = rng.elt(f);
  for (const unsigned D : {2u, 3u, 4u, 5u}) {
    SCOPED_TRACE("degree " + std::to_string(D));
    compiler::FieldRelation<HF> rel;
    rel.name = "degree-" + std::to_string(D);
    rel.operands = D + 1;
    std::vector<unsigned> all(D);
    for (unsigned t = 0; t < D; ++t) all[t] = t;
    rel.monomials.push_back({f.one(), all});
    if (D >= 3) rel.monomials.push_back({c, {0, 1}});
    rel.monomials.push_back({f.one(), {D}});
    const size_t n = 40;
    std::vector<std::vector<Elt>> ops(n, std::vector<Elt>(D + 1));
    // x_D := -(the other monomials), with x_D = 0 while they are summed.
    for (auto &o : ops) {
      for (unsigned t = 0; t < D; ++t) o[t] = rng.elt(f);
      o[D] = f.negf(rel.eval(f, o.data()));
      ASSERT_EQ(rel.eval(f, o.data()), f.zero());
    }
    Skip skip(f, rel, n, 4, /*linear_terminal=*/true);
    ASSERT_TRUE(skip.linear);
    ASSERT_EQ(skip.D, D);
    EXPECT_TRUE(skip.pad_quadratic.empty());
    EXPECT_EQ(skip.middles(), size_t(D - 1));
    EXPECT_EQ(skip.layout.count, skip.layout.product + (D - 1) + 1);
    EXPECT_EQ(skip.message_elts(), skip.extra() + D * skip.layout.logs +
                                       (D - 1) + skip.K);
    std::vector<Elt> pads(skip.layout.count);
    skip.fill_pads(pads.data(), rng);
    auto holds = [&](const typename Skip::Proof &proof) {
      Transcript tv((uint8_t *)"linear-terminal", 15, Transcript::Seed{});
      const auto ctx = skip.rows_of(proof, tv, 0);
      Elt lhs = f.zero();
      for (const auto &t : ctx.a)
        if (t.c == 0) f.add(lhs, f.mulf(t.k, pads[t.w]));
      return lhs == ctx.b.at(0);
    };
    auto prove = [&](const std::vector<std::vector<Elt>> &o) {
      Transcript tp((uint8_t *)"linear-terminal", 15, Transcript::Seed{});
      return skip.prove(o, tp, pads.data());
    };
    const auto good = prove(ops);
    ASSERT_EQ(good.cross.size(), size_t(D - 1));
    EXPECT_TRUE(holds(good));
    for (size_t k = 0; k < good.cross.size(); ++k) {
      auto bad = good;
      f.add(bad.cross[k], f.one());
      EXPECT_FALSE(holds(bad)) << "d_" << k + 1;
    }
    for (size_t j = 0; j < good.terminal.size(); ++j) {
      auto bad = good;
      f.add(bad.terminal[j], f.one());
      EXPECT_FALSE(holds(bad)) << "terminal value " << j;
    }
    skip.test_zero_challenge = true;
    EXPECT_FALSE(holds(prove(ops)));
    skip.test_zero_challenge = false;
    auto off = ops;
    f.add(off[17][D], f.one());
    EXPECT_FALSE(holds(prove(off)));
  }
}
TEST(V2FrontEnd, LinearTerminalDegrees) { linear_terminal_degrees<V2Params>(); }
TEST(V2QFrontEnd, LinearTerminalDegrees) {
  linear_terminal_degrees<V2QParams>();
}

// H at a V2 parameter set with GF(2^16) cells x, y, z, u, v, w and two
// predicates pinned to a field batch: x y z - w (degree 3, "cubic") and x
// y z u - v (degree 4, "quartic"); every cell 0 or 1. The witness's w
// (or v) is flipped at FLIP_W (FLIP_V) when that is below the length.
template <class P>
struct HigherDegree {
  using Env = examples::HashEnv<P>;
  using HF = typename Env::HF;
  using Sys = ConstraintSystem<typename P::ProtocolHash, HF>;
  using HV = std::vector<typename HF::Elt>;
  Env env;
  Sys cs{"gh-front-end-higher-degree"};
  Ref<HF, Subfield<>, Committed> x, y, z, u, v, w;
  size_t len;
  std::unique_ptr<typename Sys::Compiled> c;
  explicit HigherDegree(size_t n) : len(n) {
    auto &H = cs.domain(examples::published_profile<P>(env.hf, env.rsh), "H");
    x = H.priv(Subfield{}, "x", n);
    y = H.priv(Subfield{}, "y", n);
    z = H.priv(Subfield{}, "z", n);
    u = H.priv(Subfield{}, "u", n);
    v = H.priv(Subfield{}, "v", n);
    w = H.priv(Subfield{}, "w", n);
    assert_zero(x * y * z - w, "cubic").pin(Placement::kBatch);
    assert_zero(x * y * z * u - v, "quartic").pin(Placement::kBatch);
    c = compile(cs, examples::mac_profile<P>("gh-front-end-test"));
  }
  typename Sys::Assignment witness(size_t flip_w = SIZE_MAX,
                                   size_t flip_v = SIZE_MAX) const {
    const auto &f = env.hf;
    HV xv(len), yv(len), zv(len), uv(len), vv(len), wv(len);
    auto bit = [&](size_t i, size_t m) {
      return (i * 37) % m < m / 2 + 1 ? f.one() : f.zero();
    };
    for (size_t i = 0; i < len; ++i) {
      xv[i] = bit(i, 3);
      yv[i] = bit(i + 1, 5);
      zv[i] = bit(i + 2, 7);
      uv[i] = bit(i + 3, 11);
      wv[i] = f.mulf(f.mulf(xv[i], yv[i]), zv[i]);
      vv[i] = f.mulf(wv[i], uv[i]);
    }
    if (flip_w < len) wv[flip_w] = f.addf(wv[flip_w], f.one());
    if (flip_v < len) vv[flip_v] = f.addf(vv[flip_v], f.one());
    typename Sys::Assignment a;
    a.set(x, xv).set(y, yv).set(z, zv).set(u, uv).set(v, vv).set(w, wv);
    return a;
  }
};

template <class P>
void higher_degree() {
  const HigherDegree<P> m(96);
  expect_product_free(*m.c);
  const DomainPlan p = m.c->compiled_domain(0).plan();
  std::vector<size_t> degrees;
  for (const auto &b : p.batches) {
    EXPECT_TRUE(b.linear_terminal) << b.name;
    degrees.push_back(b.degree);
  }
  std::sort(degrees.begin(), degrees.end());
  EXPECT_EQ(degrees, (std::vector<size_t>{3, 4})) << m.c->report();
  const auto prep = m.c->prepare({});
  const auto w = m.witness();
  // Each zerocheck message replaced by another.
  for (size_t b = 0; b < p.batches.size(); ++b) {
    const size_t n = batch_messages(p.batches[b], true);
    for (size_t i = 0; i < n; ++i) {
      typename HigherDegree<P>::Sys::ProveOptions opt;
      bool changed = false;
      opt.batch_tamper = [&](size_t dd, size_t bb, auto &msg) {
        if (dd != 0 || bb != b) return;
        std::visit(
            [&](auto &vals) {
              if (vals.size() != n) return;
              size_t j = (i + 1) % n;
              if (vals[i] == vals[j]) j = 0;
              if (vals[i] == vals[j]) return;
              vals[i] = vals[j];
              changed = true;
            },
            msg);
      };
      SecureRandomEngine rng;
      const std::vector<uint8_t> bad = prep.prove(w, rng, opt);
      EXPECT_TRUE(changed) << "batch " << p.batches[b].name;
      EXPECT_TRUE(rejects(prep, bad))
          << "batch " << p.batches[b].name << " message " << i;
    }
  }
  // The honest proof is accepted; a witness whose product w (degree 3) or
  // v (degree 4) is wrong at one of two positions, proved without the
  // prover's own checks, is rejected.
  {
    SecureRandomEngine rng;
    ASSERT_TRUE(prep.verify(prep.prove(w, rng)));
  }
  for (const bool cubic : {true, false}) {
    for (const size_t at : {size_t(5), size_t(64)}) {
      const auto bad_w =
          cubic ? m.witness(at, SIZE_MAX) : m.witness(SIZE_MAX, at);
      typename HigherDegree<P>::Sys::ProveOptions opt;
      opt.require_satisfied = false;
      for (const bool multi : {false, true}) {
        opt.multithreaded = multi;
        SecureRandomEngine rng;
        EXPECT_TRUE(rejects(prep, prep.prove(bad_w, rng, opt), multi))
            << (cubic ? "cubic" : "quartic") << " at " << at;
      }
    }
  }
}
TEST(V2FrontEnd, HigherDegreeBatches) { higher_degree<V2Params>(); }
TEST(V2QFrontEnd, HigherDegreeBatches) { higher_degree<V2QParams>(); }

}  // namespace
}  // namespace proofs::gordiehowe::examples
