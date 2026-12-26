// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the V2 proof format's parts switched to their published form
// under the evaluation test, and the export of the supported combinations
// (compiler/v2_export.h), on the ML-DSA-44 emulated proof of possession
// (examples/shared/v2_stage_profiles.h).
//
//   Compiles     V2StageA and the profiles that add the seal, the MAC tail
//                by modular masking, drop the canonical column coding, and
//                V2Params itself compile, prove and verify; every domain
//                runs the evaluation test with no product constraint
//   Refused      the evaluation test with the two-hand GKR or with product
//                constraints fails to compile, each for the reason named
//   Record       every number of a domain's V2 record equals the
//                compiler's: the tableau's layout recomputed from (N, k, t,
//                s, the witness cells), the stream budgets from the hash's
//                digest and the points' grants, the rounds from the
//                tableau, the messages' lengths from an honest proof's
//                bytes by component
//   AssertionOrder  the assertion terms a record lists, in order, are the
//                layer's terms of coefficient zero in the order of the
//                layer's Quad, each named in the certificate's layer, and
//                are numbered as the prover's and verifier's index of the
//                circuit numbers them (SingleHand::index)
//   Export       V2StageA, V2StageASeal and V2QStageA export (plan,
//                program, derivations, certificates, GKR), the plan's text
//                holding the record's fields, each batch with the
//                selector-free claim and the linear terminal, and beside
//                the plan the modules whose text does not depend on the
//                forms (compiler/plan_proofs.h); the plan of the published
//                format has none of the record's fields
//   ExportModular  a system with the MAC tail by modular masking exports:
//                the plan's MAC record and the program's tail record,
//                range message, cells and carries
//   ExportRefused  the stage A format with the prefixed claim (the
//                measurement's GH_SELECTOR_FREE=0) is refused by the plan
//                export and by the program export, naming it, and nothing
//                is written
//
// Each case of Compiles and Refused prints one GH_V2_COMBO line. Export
// writes into the directory GH_V2_EXPORT_DIR names (one directory per
// profile, named by its id), or a temporary one, recording the commit and
// run GH_V2_EXPORT_COMMIT and GH_V2_EXPORT_RUN name.

#include "gordiehowe/examples/mldsa/mldsa_emulated_fixture.h"

#include <cmath>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <type_traits>

#include <unistd.h>

#include "gordiehowe/compiler/compiled_domain.h"
#include "gordiehowe/compiler/v2_export.h"
#include "gordiehowe/examples/shared/v2_stage_profiles.h"

namespace proofs::gordiehowe::examples::mldsa::emulated {
namespace {

template <class P>
std::string flags() {
  const auto &f = P::kFormat;
  auto b = [](bool x) { return x ? "1" : "0"; };
  return std::string("canonical=") + b(f.canonical_columns) + " seal=" +
         b(f.seal) + " polynomial=" + b(f.polynomial_test) +
         " single_hand=" + b(f.single_hand) +
         " product_free=" + b(f.product_free) + " mac_tail=" +
         b(f.mac_modular_tail) + " evaluation=" + b(f.evaluation_test);
}

template <class P>
void compiles() {
  Fixture<P, MLDSA44> f;
  ASSERT_TRUE(f.old.ok);
  size_t bytes = 0;
  bool ok = false;
  {
    auto prep = f.c->prepare(f.statement());
    SecureRandomEngine rng;
    const auto proof = prep.prove(f.witness(), rng);
    bytes = proof.size();
    ok = prep.verify(proof);
  }
  EXPECT_TRUE(ok);
  std::string doms;
  for (size_t d = 0; d < f.c->num_domains(); ++d) {
    const DomainPlan p = f.c->compiled_domain(d).plan();
    EXPECT_TRUE(p.polynomial && p.evaluation);
    EXPECT_EQ(p.nq, 0u);
    EXPECT_EQ(p.single_hand, P::kFormat.single_hand);
    doms += " " + f.c->domain(d).name + ":N=" + std::to_string(p.N) +
            ",k=" + std::to_string(p.k) + ",t=" + std::to_string(p.t) +
            ",s=" + std::to_string(p.batch_degree) + ",a=" +
            std::to_string(p.agreement) + ",rows=" + std::to_string(p.nrow) +
            ",nq=" + std::to_string(p.nq) + ",nu=" +
            std::to_string(p.eval_rounds);
  }
  std::printf("GH_V2_COMBO profile=%s %s result=ok verify=%d bytes=%zu "
              "phases=%zu%s\n",
              P::kId, flags<P>().c_str(), int(ok), bytes, f.c->phases(),
              doms.c_str());
}

template <class P>
void refused(const std::string &expect) {
  std::string why;
  try {
    Fixture<P, MLDSA44> f;
  } catch (const std::exception &e) {
    why = e.what();
  }
  std::printf("GH_V2_COMBO profile=%s %s result=refused why=%s\n", P::kId,
              flags<P>().c_str(), why.c_str());
  EXPECT_NE(why.find(expect), std::string::npos) << why;
}

TEST(V2StageCombos, StageA) { compiles<param_sets::V2StageA>(); }
TEST(V2StageCombos, StageASeal) { compiles<param_sets::V2StageASeal>(); }
TEST(V2StageCombos, StageATail) { compiles<param_sets::V2StageATail>(); }
TEST(V2StageCombos, StageANoCanon) {
  compiles<param_sets::V2StageANoCanon>();
}
TEST(V2StageCombos, FullV2) { compiles<param_sets::V2Params>(); }

TEST(V2StageCombos, TwoHandRefused) {
  refused<param_sets::V2TwoHand>(
      "the evaluation test needs a commitment without product constraints");
}
TEST(V2StageCombos, TwoHandProductsRefused) {
  refused<param_sets::V2TwoHandProducts>(
      "the evaluation test needs a commitment without product constraints");
}
TEST(V2StageCombos, SingleProductsRefused) {
  refused<param_sets::V2SingleProducts>(
      "the evaluation test needs a commitment without product constraints");
}

// ------------------------------------------------------------ the record --

size_t ceil_log2(size_t x) {
  size_t n = 0;
  while ((size_t{1} << n) < x) ++n;
  return n;
}

// log2 of the decimal natural S.
double log2_decimal(const std::string &s) {
  long double m = 0;
  for (char c : s) m = m * 10 + (c - '0');
  if (std::isfinite(m) && m > 0) return double(std::log2l(m));
  // Longer than a long double holds: the leading digits and the length.
  long double lead = 0;
  for (size_t i = 0; i < 30 && i < s.size(); ++i) lead = lead * 10 + (s[i] - '0');
  return double(std::log2l(lead) +
                (long double)(s.size() - std::min<size_t>(30, s.size())) *
                    std::log2l(10.0L));
}

// log2 of C(n, r), from lgamma.
double log2_binomial(size_t n, size_t r) {
  return double((std::lgamma((long double)n + 1) -
                 std::lgamma((long double)r + 1) -
                 std::lgamma((long double)(n - r) + 1)) /
                std::log(2.0L));
}

// Domain D's record against its plan, the layout rules and the proof's
// bytes by component: KB the field's element bytes, DIGEST the hash's.
void check_record(const V2DomainRecord &r, const DomainPlan &p,
                  const ZkProofBytes &zk, size_t kb, size_t digest,
                  bool sealed_format) {
  (void)sealed_format;
  using Point = V2DomainRecord::Point;
  using Round = V2DomainRecord::Round;
  const size_t plain = digest + 206848;
  // The evaluation test.
  const auto &e = r.eval;
  ASSERT_TRUE(e.on);
  EXPECT_EQ(e.N, p.N);
  EXPECT_EQ(e.k, p.k);
  EXPECT_EQ(e.t, p.t);
  EXPECT_EQ(e.blinding, p.r);
  EXPECT_EQ(e.blinding, e.t);
  EXPECT_EQ(e.s, p.batch_degree);
  EXPECT_EQ(e.a, p.agreement);
  EXPECT_EQ(e.a, e.k + 2 * e.s + 1);
  EXPECT_EQ(e.kappa, e.k - e.t);
  EXPECT_EQ(e.nu, ceil_log2(e.kappa));
  EXPECT_EQ(e.nu, p.eval_rounds);
  EXPECT_EQ(e.first_restricted, e.kappa != (size_t{1} << e.nu));
  EXPECT_EQ(e.first_restricted, p.eval_first_restricted);
  EXPECT_EQ(e.rows, p.nrow);
  EXPECT_EQ(e.fstar, 0u);
  EXPECT_EQ(e.mask_r, 1u);
  EXPECT_EQ(e.mask_r1, 2u);
  EXPECT_EQ(e.first_witness, 3u);
  EXPECT_EQ(e.witness_cells, p.nw);
  EXPECT_EQ(e.witness_rows, (e.witness_cells + e.kappa - 1) / e.kappa);
  EXPECT_EQ(e.rows, e.first_witness + e.witness_rows);
  EXPECT_EQ(e.prefix_cells, e.prefix_rows * e.kappa);
  EXPECT_LE(e.prefix_masks, e.prefix_cells);
  // The column round counts the prefix-row term, and the tableau has
  // prefix cells.
  EXPECT_TRUE(e.subfield_rows);
  EXPECT_GT(e.prefix_cells, 0u);
  EXPECT_LE(e.prefix_rows, e.witness_rows);
  EXPECT_EQ(e.nq, 0u);
  EXPECT_EQ(e.nq, p.nq);
  EXPECT_EQ(e.salt_bytes, p.leaf_salt_bytes);
  EXPECT_EQ(e.element_bytes, kb);
  EXPECT_EQ(e.first_sent_row, 2u);
  EXPECT_EQ(e.sent_rows, 1 + e.witness_rows);
  // The points, in order.
  const size_t nu = e.nu;
  ASSERT_EQ(e.points.size(), 4 + nu);
  const size_t batched = (2 + e.witness_rows) * (e.s + 1);
  EXPECT_EQ(e.points[0].name, "ligero.batch");
  EXPECT_EQ(e.points[0].kind, Point::kField);
  EXPECT_EQ(e.points[0].elements, batched);
  EXPECT_EQ(e.points[0].stream_bytes, plain + 4 * batched * kb);
  const size_t test = e.witness_rows + e.linear_rows;
  EXPECT_EQ(e.points[1].name, "ligero.eval.gamma");
  EXPECT_EQ(e.points[1].elements, test);
  EXPECT_EQ(e.points[1].stream_bytes, plain + 4 * test * kb);
  // The plan's extended points list the same two (DomainPlan::
  // stream_points, which the published format's Lean reads).
  for (const auto &sp : p.stream_points) {
    if (sp.name == "ligero.batch") {
      EXPECT_EQ(sp.rows, batched);
      EXPECT_EQ(sp.bytes, e.points[0].stream_bytes);
    }
    if (sp.name == "ligero.alphal") {
      EXPECT_EQ(sp.rows, test);
      EXPECT_EQ(sp.bytes, e.points[1].stream_bytes);
    }
  }
  EXPECT_EQ(e.points[2].name, "ligero.eval.rho");
  EXPECT_EQ(e.points[2].elements, 1u);
  EXPECT_EQ(e.points[2].stream_bytes, plain);
  EXPECT_EQ(e.points[3].name, "ligero.eval.round1");
  EXPECT_EQ(e.points[3].kind,
            e.first_restricted ? Point::kOutside : Point::kField);
  if (e.first_restricted)
    EXPECT_EQ(e.points[3].excluded, std::vector<uint64_t>{1});
  EXPECT_EQ(e.points[3].stream_bytes, plain);
  for (size_t j = 1; j < nu; ++j) {
    EXPECT_EQ(e.points[3 + j].name, "ligero.eval.round");
    EXPECT_EQ(e.points[3 + j].kind, Point::kField);
    EXPECT_EQ(e.points[3 + j].stream_bytes, plain);
  }
  EXPECT_EQ(e.points.back().name, "ligero.columns");
  EXPECT_EQ(e.points.back().kind, Point::kColumns);
  EXPECT_EQ(e.points.back().choose, e.t);
  EXPECT_EQ(e.points.back().of, e.N);
  // The column round's grind: its nonce's width and its test's bytes,
  // granted to the point.
  EXPECT_EQ(e.points.back().grind, p.column_grind_bits);
  EXPECT_EQ(e.points.back().nonce_bytes,
            grind_nonce_bytes(p.column_grind_bits, digest));
  EXPECT_EQ(zk.grind, e.points.back().nonce_bytes);
  EXPECT_EQ(e.points.back().stream_bytes,
            plain + grind_test_bytes(p.column_grind_bits));
  for (const auto &x : e.points) EXPECT_EQ(x.element_bytes, kb);
  // The messages, against the layout and the proof's bytes.
  ASSERT_EQ(e.messages.size(), 3 + nu);
  EXPECT_EQ(e.messages[0].elements, e.k + e.s);
  EXPECT_EQ(e.messages[1].elements, 1u);
  for (size_t j = 0; j < nu; ++j) EXPECT_EQ(e.messages[2 + j].elements, 2u);
  EXPECT_EQ(e.messages[2 + nu].elements, e.k);
  EXPECT_EQ(zk.y_ldt, e.messages[0].elements * kb);
  EXPECT_EQ(zk.y_dot, (1 + 2 * nu + e.k) * kb);
  EXPECT_EQ(zk.y_quad_0 + zk.y_quad_2, 0u);
  EXPECT_EQ(zk.nonces, e.t * e.salt_bytes);
  // The opened entries: the sent rows' at every opened column, each in
  // the subfield's bytes or the field's.
  EXPECT_GE(zk.columns, e.t * e.sent_rows * e.subfield_bytes);
  EXPECT_LE(zk.columns, e.t * e.sent_rows * e.element_bytes);
  // The rounds: the batching round, the test's own, the columns.
  ASSERT_GE(e.rounds.size(), 5u);
  const Round &mu = e.rounds.front();
  EXPECT_EQ(mu.name, "ligero.batch");
  EXPECT_EQ(mu.kind, Round::kPower);
  EXPECT_EQ(mu.power, e.s + 1);
  EXPECT_NEAR(log2_decimal(mu.num), log2_binomial(e.N, e.k + 2 * e.s + 1),
              1e-6 * log2_binomial(e.N, e.k + 2 * e.s + 1));
  ASSERT_EQ(e.rounds.size(), 2 + p.opening_rounds.size());
  size_t test_rounds = 0;
  for (size_t i = 0; i < p.opening_rounds.size(); ++i) {
    const Round &x = e.rounds[1 + i];
    EXPECT_EQ(x.kind, Round::kField);
    EXPECT_EQ(x.name, p.opening_rounds[i].name);
    EXPECT_EQ(x.count, p.opening_rounds[i].count);
    EXPECT_EQ(x.num, std::to_string(p.opening_rounds[i].num));
    EXPECT_EQ(x.nonzero, p.opening_rounds[i].nonzero);
    test_rounds += x.count;
  }
  // beta, rho and the nu sumcheck rounds.
  EXPECT_EQ(test_rounds, 2 + nu);
  const Round &col = e.rounds.back();
  EXPECT_EQ(col.name, "ligero.columns");
  EXPECT_EQ(col.kind, Round::kRatio);
  // The column round's -log2, its grind's w bits included, is the tableau
  // choice's (DomainPlan::column_bits), and at most the target.
  EXPECT_EQ(col.grind, p.column_grind_bits);
  const double col_bits =
      log2_decimal(col.den) - log2_decimal(col.num) + double(col.grind);
  EXPECT_NEAR(col_bits, p.column_bits, 1e-3);
  EXPECT_GE(col_bits, double(r.target_half) / 2);
  EXPECT_NEAR(log2_decimal(col.den), log2_binomial(e.N, e.t),
              1e-6 * log2_binomial(e.N, e.t));

  // The single-hand GKR.
  const auto &s = r.single;
  ASSERT_EQ(s.on, p.gkr);
  if (s.on) {
    EXPECT_EQ(s.layers.size(), p.layers);
    size_t pads = 0, msgs = 0, rounds = 0, weights = 0, wires = 0;
    for (size_t ly = 0; ly < s.layers.size(); ++ly) {
      const auto &l = s.layers[ly];
      pads += 2 * l.logw + 4;
      msgs += 2 * l.logw + 3;
      rounds += l.logw;
      wires += l.wires;
      EXPECT_LE(l.wires, size_t{1} << l.logw);
      EXPECT_EQ(l.outputs, ly == 0 ? s.outputs : s.layers[ly - 1].wires);
      EXPECT_EQ(l.cert_layer, s.layers.size() - 1 - ly);
      EXPECT_LE(l.assertions, l.terms);
      EXPECT_LE(l.assertion_gates, l.assertions);
      EXPECT_EQ(l.assertion_terms.size(), l.assertions);
      const size_t w = l.assertions + (ly == 0 ? l.outputs : 0);
      weights += w;
      ASSERT_EQ(l.points.size(), l.logw > 0 ? 3u : 2u);
      EXPECT_EQ(l.points.front().name, "gkr.weights");
      EXPECT_EQ(l.points.front().elements, w + (ly > 0 ? 1 : 0));
      EXPECT_EQ(l.points.front().stream_bytes, plain + 4 * (w + 1) * kb);
      if (l.logw > 0) {
        EXPECT_EQ(l.points[1].name, "gkr.round");
        EXPECT_EQ(l.points[1].count, l.logw);
        EXPECT_EQ(l.points[1].stream_bytes, plain);
      }
      EXPECT_EQ(l.points.back().name, "gkr.terminal");
      EXPECT_EQ(l.points.back().kind, Point::kOutside);
      EXPECT_EQ(l.points.back().excluded, std::vector<uint64_t>{0});
      EXPECT_EQ(l.points.back().stream_bytes, plain);
    }
    EXPECT_EQ(s.pads, pads);
    EXPECT_EQ(s.pads, p.gkr_pads);
    // The pad block lies among the committed cells, after the prefix.
    EXPECT_GE(s.pad_start, e.prefix_cells);
    EXPECT_LE(s.pad_start + s.pads, e.witness_cells);
    EXPECT_EQ(s.messages, msgs);
    EXPECT_EQ(s.messages, p.gkr_messages);
    EXPECT_EQ(rounds, p.gkr_rounds);
    EXPECT_EQ(weights, p.gkr_weights);
    EXPECT_EQ(wires, p.wires);
    EXPECT_EQ(zk.sumcheck, s.messages * kb);
    EXPECT_EQ(s.last_alpha.stream_bytes, plain);
    // The rounds the compiler charges the form (DomainPlan::own_rounds).
    size_t round_n = 0, terminal_n = 0, point_n = 0;
    for (const auto &x : r.own_rounds) {
      if (x.name == "gkr.round") round_n += x.count;
      if (x.name == "gkr.terminal") terminal_n += x.count;
      if (x.name == "gkr.weights" || x.name == "gkr.point") point_n += x.count;
    }
    EXPECT_EQ(round_n, rounds);
    EXPECT_EQ(terminal_n, s.layers.size());
    EXPECT_EQ(point_n, s.layers.size());
  }
  // The Frobenius response.
  EXPECT_EQ(r.frobenius.on, p.frobenius);
  if (r.frobenius.on) {
    EXPECT_EQ(r.frobenius.point.elements, r.frobenius.relations);
    EXPECT_EQ(r.frobenius.point.stream_bytes,
              plain + 4 * r.frobenius.relations * kb);
    for (const auto &sp : p.stream_points)
      if (sp.name == "frobenius") {
        EXPECT_EQ(sp.rows, r.frobenius.relations);
        EXPECT_EQ(sp.bytes, r.frobenius.point.stream_bytes);
      }
  }
  // The batches: the selector-free claim with the linear terminal, a
  // multilinear round charged the relation's degree.
  ASSERT_EQ(r.batches.size(), p.batches.size());
  for (size_t i = 0; i < r.batches.size(); ++i) {
    const auto &b = r.batches[i];
    SCOPED_TRACE(b.name);
    EXPECT_EQ(compiler::v2_batch_unsupported("", b), "");
    EXPECT_TRUE(b.selector_free && p.batches[i].selector_free);
    EXPECT_TRUE(b.linear_terminal);
    EXPECT_EQ(b.parts, 1u);
    EXPECT_EQ(b.top_pads, 1u);
    EXPECT_EQ(b.pads, b.skip_pads + b.round_pads + b.operands + 2 + b.bit_pads);
    size_t sent = 0;
    for (const auto &m : b.messages) sent += m.elements * m.count;
    EXPECT_EQ(sent + 1, b.pads);
    bool round = false;
    for (const auto &x : b.charges) {
      if (x.name != "batch.round") continue;
      round = true;
      EXPECT_EQ(x.num, std::to_string(b.degree));
      EXPECT_EQ(x.count, b.rounds);
    }
    EXPECT_TRUE(round);
  }
  // The target and the own rounds.
  EXPECT_EQ(r.target_num, p.round_target_num);
  EXPECT_EQ(r.target_nonzero, p.round_target_nonzero);
  EXPECT_EQ(r.target_set_num, 0u);
  EXPECT_NEAR(double(r.target_half) / 2, p.target, 1e-9);
  ASSERT_EQ(r.own_rounds.size(), p.own_rounds.size());
  for (size_t i = 0; i < p.own_rounds.size(); ++i) {
    EXPECT_EQ(r.own_rounds[i].name, p.own_rounds[i].name);
    EXPECT_EQ(r.own_rounds[i].count, p.own_rounds[i].count);
    EXPECT_EQ(r.own_rounds[i].num, std::to_string(p.own_rounds[i].num));
    EXPECT_EQ(r.own_rounds[i].nonzero, p.own_rounds[i].nonzero);
    EXPECT_EQ(r.own_rounds[i].grind, p.own_rounds[i].grind);
    // Every own round meets the target's numerator: NUM / |K| + NONZERO /
    // (|K| - 1) is at most (NUM + NONZERO + [NONZERO > 0]) / |K|, which a
    // ground phase's round divides by 2^w.
    EXPECT_LE(p.own_rounds[i].num + p.own_rounds[i].nonzero +
                  (p.own_rounds[i].nonzero > 0 ? 1 : 0),
              r.target_num << p.own_rounds[i].grind)
        << p.own_rounds[i].name;
    // The combinations are charged per point.
    if (p.own_rounds[i].name == "combinations")
      EXPECT_EQ(p.own_rounds[i].num, 1u);
  }
}

template <class P>
void record_matches() {
  using Sys = typename Env<P>::Sys;
  Fixture<P, MLDSA44> f;
  ASSERT_TRUE(f.old.ok);
  ProofBytes pb;
  {
    auto prep = f.c->prepare(f.statement());
    typename Sys::ProveOptions opt;
    opt.proof_bytes = &pb;
    SecureRandomEngine rng;
    ASSERT_TRUE(prep.verify(prep.prove(f.witness(), rng, opt)));
  }
  ASSERT_EQ(pb.domains.size(), f.c->num_domains());
  const size_t digest = P::ProtocolHash::kDigestSize;
  EXPECT_EQ(pb.seal, P::kFormat.seal ? digest : 0u);
  for (size_t d = 0; d < f.c->num_domains(); ++d) {
    SCOPED_TRACE(f.c->domain(d).name);
    const auto &cd = f.c->compiled_domain(d);
    const DomainPlan p = cd.plan();
    const V2DomainRecord r = cd.v2_record();
    // The record is a function of the compiled domain.
    EXPECT_TRUE(r == cd.v2_record());
    check_record(r, p, pb.domains[d].zk, p.field_bytes, digest,
                 P::kFormat.seal);
    for (const auto &l : r.single.layers)
      std::printf("GH_V2_LAYER profile=%s domain=%s logw=%zu wires=%zu "
                  "outputs=%zu terms=%zu assertions=%zu assertion_gates=%zu "
                  "max_gate_assertions=%zu\n",
                  P::kId, f.c->domain(d).name.c_str(), l.logw, l.wires,
                  l.outputs, l.terms, l.assertions, l.assertion_gates,
                  l.max_gate_assertions);
  }
}
TEST(V2StageCombos, RecordStageA) { record_matches<param_sets::V2StageA>(); }
TEST(V2StageCombos, RecordStageASeal) {
  record_matches<param_sets::V2StageASeal>();
}
TEST(V2StageCombos, RecordFullV2) { record_matches<param_sets::V2Params>(); }

// The assertion terms of domain D (field F, encoder RSF) in the record's
// order against the circuit's Quad, the certificate's layers and the
// sumcheck's index of the circuit.
template <class Sys, class C, class F, class RSF>
void assertion_order(const C &c, size_t d, const F &f) {
  SCOPED_TRACE(c.domain(d).name);
  const auto *cd = dynamic_cast<const compiler::CompiledDomain<F, RSF, Sys> *>(
      &c.compiled_domain(d));
  ASSERT_NE(cd, nullptr);
  const V2DomainRecord r = cd->v2_record();
  const Circuit<F> &circ = cd->circuit();
  const auto *cert =
      static_cast<const GkrCertificate<F> *>(cd->gkr_cert_data());
  ASSERT_NE(cert, nullptr);
  ASSERT_TRUE(r.single.on);
  ASSERT_EQ(r.single.layers.size(), circ.nl);
  const auto index = SingleHand<F>::index(circ, f);
  size_t total = 0;
  for (size_t ly = 0; ly < circ.nl; ++ly) {
    const auto &l = r.single.layers[ly];
    // The layer's terms of coefficient zero, in the Quad's order.
    struct T {
      uint32_t g, h0, h1;
    };
    std::vector<T> zero;
    for (const auto &ec : *circ.l[ly].quad)
      if (ec.v == f.zero())
        zero.push_back({uint32_t(ec.g), uint32_t(ec.h[0]), uint32_t(ec.h[1])});
    ASSERT_EQ(l.assertion_terms.size(), zero.size()) << ly;
    const ScheduleCert &w = cert->wires;
    const size_t depth = l.cert_layer + 1;
    ASSERT_LT(depth, w.depths());
    for (size_t i = 0; i < zero.size(); ++i) {
      const auto [g, j] = l.assertion_terms[i];
      ASSERT_EQ(g, zero[i].g) << ly << " " << i;
      ASSERT_LT(g, w.width(depth));
      const size_t wire = w.first_wire[depth] + g;
      ASSERT_LT(w.term_begin[wire] + j, w.term_begin[wire + 1]);
      const size_t t = w.term_begin[wire] + j;
      EXPECT_TRUE(cert->constants.at(w.terms[3 * t]) == f.zero());
      const uint32_t x = w.terms[3 * t + 1], y = w.terms[3 * t + 2];
      EXPECT_EQ(std::min(x, y), zero[i].h0);
      EXPECT_EQ(std::max(x, y), zero[i].h1);
    }
    // The prover's and the verifier's numbering (the weight rho[n] of the
    // term whose payload is n), on the pass both compute (its OUT the hand
    // h[0] the rounds do not bind).
    size_t seen = 0;
    for (const auto &t : index->l[ly].by_r.terms) {
      if ((t.k >> SingleHand<F>::kKindShift) != SingleHand<F>::kAssert)
        continue;
      const size_t n = t.k & SingleHand<F>::kPayload;
      ASSERT_LT(n, zero.size());
      EXPECT_EQ(t.g, zero[n].g);
      EXPECT_EQ(t.out, zero[n].h0);
      EXPECT_EQ(t.in, zero[n].h1);
      ++seen;
    }
    EXPECT_EQ(seen, zero.size());
    total += zero.size();
  }
  std::printf("GH_V2_ASSERTIONS domain=%s layers=%zu assertion_terms=%zu\n",
              c.domain(d).name.c_str(), size_t(circ.nl), total);
}

template <class P>
void assertion_order_matches() {
  using E = Env<P>;
  using Sys = typename E::Sys;
  Fixture<P, MLDSA44> f;
  ASSERT_EQ(f.c->num_domains(), 2u);
  ASSERT_EQ(f.c->domain(0).name, "A");
  assertion_order<typename Sys::Set, typename Fixture<P, MLDSA44>::T::Compiled,
                  typename E::AF,
                  std::remove_cvref_t<decltype(f.env.rsa.factory())>>(
      *f.c, 0, f.env.af);
  assertion_order<typename Sys::Set, typename Fixture<P, MLDSA44>::T::Compiled,
                  typename E::HF, typename E::RSH>(*f.c, 1, f.env.hf);
}
TEST(V2StageCombos, AssertionOrderStageA) {
  assertion_order_matches<param_sets::V2StageA>();
}
TEST(V2StageCombos, AssertionOrderFullV2) {
  assertion_order_matches<param_sets::V2Params>();
}

// ------------------------------------------------------------ the export --

std::string env_or(const char *name, const std::string &other) {
  const char *e = std::getenv(name);
  return e != nullptr && *e != 0 ? std::string(e) : other;
}

std::string slurp(const std::string &path) {
  std::ifstream in(path, std::ios::binary);
  std::stringstream s;
  s << in.rdbuf();
  return s.str();
}

// The export of the system of profile P into ROOT/<P::kId>, under the Lean
// name of the V2 parameters, with the full export of the native statement
// at P (its plan, program and proof modules), the source of its embedding
// claims, which its shapes import, placed after the system's own files (an
// export that is refused writes nothing). Returns the plan's path; USED and
// SYSTEM, when given, receive the export's metadata and its proof system's
// choices.
template <class P>
std::string export_stage(const std::string &root,
                         compiler::ExportMeta *used = nullptr,
                         compiler::SystemPlan *system = nullptr) {
  const std::string commit = env_or("GH_V2_EXPORT_COMMIT", "test");
  const std::string run = env_or("GH_V2_EXPORT_RUN", "test");
  const mldsa::support::StagedNativeExport source =
      mldsa::support::export_native_staged<P>(
          ::testing::TempDir() + "gh_v2_native_staging_" + P::kId + "_" +
              std::to_string(::getpid()),
          commit, run);
  const ir::Program &native = source.program;
  const std::string path = support::with_export_system<P>(
      [&](const auto &c, size_t msg, size_t ctx) {
        compiler::ExportMeta meta{"mldsa-emulated", P::kId, commit, run, msg,
                                  ctx};
        meta.lean_name = "MLDSA44.Emulated." + std::string(P::kLeanParamSet);
        if (used != nullptr) *used = meta;
        return write_plan(c, root + "/" + P::kId, meta,
                          {{"mldsa-native", &native}}, system);
      });
  source.place(root + "/" + P::kId);
  return path;
}

template <class P>
void exports() {
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", ::testing::TempDir() + "gh_v2_export");
  std::filesystem::remove_all(root + "/" + P::kId);
  compiler::ExportMeta meta;
  compiler::SystemPlan sp;
  const std::string path = export_stage<P>(root, &meta, &sp);
  std::printf("GH_V2_EXPORT profile=%s plan=%s\n", P::kId,
              path.substr(root.size() + 1).c_str());
  // The modules whose text does not depend on the forms, at the ML-DSA
  // frontend's interpretation (the published export's).
  check_v2_modules(root + "/" + P::kId, meta, sp, true, true);
  EXPECT_EQ(sp.interp_desc, P::ProtocolHash::kDigestSize == 32
                                ? ".two .gold2 .gf128 .targetBits"
                                : ".two .gold4 .gf256 .targetBits");
  const std::filesystem::path base =
      std::filesystem::path(path).parent_path();
  EXPECT_NE(path.find("MLDSA44/Emulated/" + std::string(P::kLeanParamSet) +
                      "/Plan.lean"),
            std::string::npos);
  // The native statement's export at P, the embedding claims' source: the
  // module set its published export has.
  const compiler::ExportMeta native{"mldsa-native", P::kId, "", "", 0, 0};
  for (const char *leaf : {"Plan", "Program", "Params", "Shapes", "ShapesCheck", "ShapeFacts",
                           "SourceRoles", "SourceRoleFacts"})
    EXPECT_TRUE(std::filesystem::exists(root + "/" + P::kId + "/" +
                                        compiler::lean_module_path(native, leaf) + ".lean"))
        << leaf;
  for (const char *file :
       {"Plan.lean", "Program.lean", "Derivs.lean", "Derivs.ghc", "Cert.ghc",
        "Structure.ghc", "GKR/A.ghc", "GKR/H.ghc", "GKR/A.cert",
        "GKR/H.cert", "GKR/A.assertion-order", "GKR/H.assertion-order"})
    EXPECT_TRUE(std::filesystem::exists(base / file)) << file;
  const std::string plan = slurp(path);
  auto count = [&](const std::string &what) {
    size_t n = 0;
    for (size_t at = plan.find(what); at != std::string::npos;
         at = plan.find(what, at + 1))
      ++n;
    return n;
  };
  // The order of the assertion weights is in files of its own, not in the
  // plan; the modules of the tableaus' Lean declarations are not written.
  EXPECT_EQ(count("assertionTerms"), 0u);
  // The GKR pads' block of each domain and the pad block of each batch.
  EXPECT_EQ(count("padStart := "), 4u);
  EXPECT_EQ(count("padInput := "), 2u);
  EXPECT_NE(slurp((base / "GKR/A.assertion-order").string())
                .find("NOT READ BY LEAN"),
            std::string::npos);
  // The honest strategy's Completion where a configuration reads the
  // figures: check_v2_modules.
  for (const char *file : {"Figures.lean", "Tableau.lean", "Tableaus.lean",
                           "V2Params.lean"})
    EXPECT_FALSE(std::filesystem::exists(base / file)) << file;
  // One record of each kind per domain.
  EXPECT_EQ(count("openingTest := .eval { "), 2u);
  EXPECT_EQ(count("subfieldRows := true"), 2u);
  EXPECT_EQ(count("subfieldRows := "), 2u);
  EXPECT_EQ(count("gkrForm := .singleHand { "), 2u);
  EXPECT_EQ(count("commitment := .productFree { "), 2u);
  // The stages' target of the emulated lattice applications
  // (v2_stage_profiles.h): 2^-113.5, and 2^-241 QROM-sized.
  static_assert(P::kFormat.lattice_emulated.hash.target_half ==
                    (P::kTargets.ligero_half == 227 ? 227 : 482) &&
                P::kFormat.lattice_emulated.odd.target_half ==
                    P::kFormat.lattice_emulated.hash.target_half);
  EXPECT_EQ(count("roundTarget := some { halfBits := " +
                  std::to_string(
                      P::kFormat.lattice_emulated.hash.target_half)),
            2u);
  EXPECT_EQ(count("nonzeroNumerator := "), 2u);
  EXPECT_EQ(count("exact := "), 0u);
  // The two batches (A.boolean and the hash kernel): the selector-free
  // claim, the linear terminal with its pads' places, the transcript and
  // the charges; a multilinear round at D / |K| = 2 / |K|.
  EXPECT_EQ(count("selectorFree := true"), 2u);
  EXPECT_EQ(count("terminal := .linear { operands := "), 2u);
  EXPECT_EQ(count("parts := 1"), 2u);
  EXPECT_EQ(count("topCells := 1"), 2u);
  EXPECT_EQ(count("bitPhaseRounds := 4"), 1u);
  EXPECT_EQ(count(".challenge { name := \"batch.terminal\""), 2u);
  EXPECT_EQ(count("charges := ["), 2u);
  EXPECT_EQ(count("point := .coordinates"), 0u);
  EXPECT_EQ(count("firstRound := .outside [1]"), 2u);
  EXPECT_EQ(count("nq := 0"), 2u);
  EXPECT_EQ(count("kind := .columns "), 2u);
  // Domain H packs bits by squaring chains: one Frobenius response.
  EXPECT_EQ(count("frobenius := some { relations := "), 1u);
  EXPECT_EQ(count("stages := 1"), 1u);
  EXPECT_EQ(count("baseDegree := 1"), 1u);
  EXPECT_EQ(count("frobenius := none"), 1u);
  // The field is `sealing`: `seal` is a command keyword of Lean.
  EXPECT_EQ(count("seal := "), 0u);
  EXPECT_EQ(count("sealing := .sealed { digestBytes := " +
                  std::to_string(P::ProtocolHash::kDigestSize)),
            P::kFormat.seal ? 1u : 0u);
  EXPECT_EQ(count("canonicalColumns := true"), 1u);
  EXPECT_EQ(count("masking := .polynomial"), 2u);
  // No host name or absolute path.
  EXPECT_EQ(count(root), 0u);
  EXPECT_EQ(count("/data/"), 0u);
  EXPECT_EQ(count("/home/"), 0u);
  // The program's batch records name the linear terminal after their pads
  // (the plan's record has the pads' places).
  const std::string program = slurp((base / "Program.lean").string());
  auto in_program = [&](const std::string &text, const std::string &what) {
    size_t n = 0;
    for (size_t at = text.find(what); at != std::string::npos;
         at = text.find(what, at + 1))
      ++n;
    return n;
  };
  EXPECT_EQ(in_program(program, ", terminal := .linear .oneMessage }"), 2u);
  EXPECT_EQ(in_program(program, "terminal := .products }") +
                in_program(program, "terminal := .linear .oneMessage }"),
            in_program(program, ", skipDomain := "));
  EXPECT_EQ(in_program(program, "bitSumcheck"), 0u);
  // The native statement's program at the profile, the source of the
  // embedding claims: the module the shapes and their kernel leaf import.
  const std::string native_module =
      compiler::lean_module_name(
          compiler::ExportMeta{"mldsa-native", P::kId, "", "", 0, 0},
          "Program");
  std::string native_file = native_module;
  std::replace(native_file.begin(), native_file.end(), '.', '/');
  const std::string native_program =
      slurp(root + "/" + P::kId + "/" + native_file + ".lean");
  EXPECT_NE(native_module.find("GordieHoweCerts.Generated.MLDSA44.Native."),
            std::string::npos);
  EXPECT_NE(native_program.find("- C++ commit: `" + meta.cpp_commit + "`"),
            std::string::npos);
  EXPECT_NE(native_program.find("def program : RealizedProgram"),
            std::string::npos)
      << native_file;
  EXPECT_EQ(in_program(native_program, root), 0u);
  // Its parameters' module beside it: every exported program has one, the
  // packing tree's edges among them.
  std::string native_params = native_file;
  native_params.replace(native_params.size() - std::string("Program").size(),
                        std::string::npos, "Params");
  const std::string params =
      slurp(root + "/" + P::kId + "/" + native_params + ".lean");
  EXPECT_NE(params.find("def params : GordieHowe.ProofParams"), std::string::npos)
      << native_params;
  EXPECT_NE(params.find("packing := [{ child := "), std::string::npos) << native_params;
  EXPECT_NE(params.find("- C++ commit: `" + meta.cpp_commit + "`"), std::string::npos);
  EXPECT_NE(slurp((base / "Shapes.lean").string())
                .find("import " + native_module + "\n"),
            std::string::npos);
}
TEST(V2StageCombos, ExportStageA) { exports<param_sets::V2StageA>(); }
TEST(V2StageCombos, ExportStageASeal) {
  exports<param_sets::V2StageASeal>();
}
TEST(V2StageCombos, ExportV2QStageA) { exports<param_sets::V2QStageA>(); }
TEST(V2StageCombos, RecordV2QStageA) {
  record_matches<param_sets::V2QStageA>();
}

// The published format's plan has none of the V2 fields.
TEST(V2StageCombos, PublishedPlanUnchanged) {
  using P = param_sets::ROMParams;
  support::with_export_system<P>([&](const auto &c, size_t msg, size_t ctx) {
    const std::string plan = compiler::export_lean_plan(
        c, compiler::ExportMeta{"mldsa-emulated", P::kId, "test", "test", msg,
                                ctx});
    for (const char *field :
         {"openingTest", "gkrForm", "commitment :=", "roundTarget", "ownRounds",
          "seal :=", "sealing :=", "canonicalColumns", "terminal :=",
          "point :=", "padStart", "baseDegree"})
      EXPECT_EQ(plan.find(field), std::string::npos) << field;
    for (size_t d = 0; d < c.num_domains(); ++d) {
      const V2DomainRecord r = c.compiled_domain(d).v2_record();
      EXPECT_FALSE(compiler::v2_format(r));
      EXPECT_FALSE(r.eval.on || r.single.on || r.frobenius.on);
    }
    // Its program's batches are of the product terminal, written on each.
    const std::string program = compiler::export_lean_program(
        c, compiler::ExportMeta{"mldsa-emulated", P::kId, "test", "test", msg,
                                ctx});
    EXPECT_NE(program.find("batches := [{ name := "), std::string::npos);
    EXPECT_EQ(program.find("terminal := .linear"), std::string::npos);
    EXPECT_NE(program.find(", merged := false, terminal := .products }"),
              std::string::npos);
    for (const ir::Batch &b : c.program().batches)
      EXPECT_FALSE(b.linear_terminal);
    return 0;
  });
}

// A system the export does not model is refused by name, and no file is
// written.
template <class P>
void export_refused(const std::string &expect) {
  const std::string root = ::testing::TempDir() + "gh_v2_refused";
  std::filesystem::remove_all(root);
  std::string why;
  try {
    export_stage<P>(root);
  } catch (const std::exception &e) {
    why = e.what();
  }
  std::printf("GH_V2_EXPORT profile=%s refused=%s\n", P::kId, why.c_str());
  EXPECT_NE(why.find(expect), std::string::npos) << why;
  EXPECT_NE(why.find("export does not model"), std::string::npos) << why;
  EXPECT_FALSE(std::filesystem::exists(root + "/" + P::kId));
  // The plan export alone refuses as well.
  why.clear();
  support::with_export_system<P>([&](const auto &c, size_t msg, size_t ctx) {
    try {
      compiler::export_lean_plan(
          c, compiler::ExportMeta{"mldsa-emulated", P::kId, "test", "test",
                                  msg, ctx});
    } catch (const std::exception &e) {
      why = e.what();
    }
    return 0;
  });
  EXPECT_NE(why.find(expect), std::string::npos) << why;
}
// The MAC tail by modular masking is exported: the plan's MAC record names
// the tail's parts by their labels, and the program holds the tail's record,
// its range message, the value the rows read it through, the cells and the
// carries, each as the program's own records state it (program_testing.h's
// expect_modular_tails).
template <class P>
void exports_modular() {
  static_assert(P::kFormat.mac_modular_tail);
  const std::string root = ::testing::TempDir() + "gh_v2_modular";
  std::filesystem::remove_all(root);
  const std::string path = export_stage<P>(root);
  // The plan's text with each run of white space as one space (its records
  // are written over several lines).
  std::string plan;
  for (char ch : slurp(path)) {
    const bool space = ch == ' ' || ch == '\n';
    if (!space || plan.empty() || plan.back() != ' ')
      plan.push_back(space ? ' ' : ch);
  }
  const std::string program =
      slurp((std::filesystem::path(path).parent_path() / "Program.lean")
                .string());
  // nch = 52 chunks of 128 bits at convMax = 504: accMax = 52 504 + 1, the
  // modulus 13105.
  // The plan's tail is the Lean plan's form, with no fields; the
  // accumulation's bound is the MAC record's accMax alone.
  EXPECT_NE(plan.find("accMax := 26209, tail := .modular, "), std::string::npos);
  EXPECT_EQ(plan.find(".modular {"), std::string::npos);
  EXPECT_NE(program.find("tail := .modular { accMax := 26209, weights := "),
            std::string::npos);
  EXPECT_NE(program.find("rangeMessages := [{ name := \"mac.quotient\", "
                         "phase := 1, size := 128, half := 13104, after := "),
            std::string::npos);
  EXPECT_NE(program.find("{ name := \"mac.cells\", "), std::string::npos);
  EXPECT_NE(program.find(" .modularBits, "), std::string::npos);
  EXPECT_NE(program.find(", kind := .rangeMessage 0, "), std::string::npos);
  for (const char *tail : {"tail := .hosted", "tail := .twoTail"})
    EXPECT_EQ(program.find(tail), std::string::npos) << tail;
  support::with_export_system<P>([&](const auto &c, size_t, size_t) {
    EXPECT_EQ(expect_modular_tails(c.program()), 1u);
    // The site's completeness steps: the rows and the carries' Boolean
    // predicate (the realization names no H predicate).
    EXPECT_EQ(expect_modular_steps(c), 2u);
    // A second type predicate the carries own (a copy of their Boolean
    // check, appended) gets no role in the site: the role goes to the one
    // predicate the carries' type source names.
    {
      ir::Program p = c.program();
      const std::map<size_t, size_t> sites = compiler::carry_bool_sites(p);
      EXPECT_EQ(sites.size(), 1u);
      if (sites.size() == 1) {
        const auto [pred, record] = *sites.begin();
        ir::Predicate second = p.predicates[pred];
        second.name += ".again";
        p.predicates.push_back(second);
        EXPECT_EQ(compiler::carry_bool_sites(p), sites);
        // With the type source naming the copy, the copy alone has the role.
        const ir::Id carries = p.predicates[pred].owner;
        p.values[carries].type_pred = ir::Id(p.predicates.size() - 1);
        EXPECT_EQ(compiler::carry_bool_sites(p),
                  (std::map<size_t, size_t>{{p.predicates.size() - 1, record}}));
      }
    }
    // The quotient's late value is no value of the program, and its zero
    // pad is no cell: the program has one message fewer than the system.
    EXPECT_EQ(c.program().messages.size() + 1, c.messages().size());
    for (const ir::Value &v : c.program().values)
      EXPECT_NE(v.name, "mac.quotient");
    return 0;
  });
}
TEST(V2StageCombos, ExportStageATail) {
  exports<param_sets::V2StageATail>();
}
TEST(V2StageCombos, ExportModularTail) {
  exports_modular<param_sets::V2StageATail>();
}
// The whole V2 format at the export's targets: the tail with the seal.
TEST(V2StageCombos, ExportFullV2) {
  exports<param_sets::V2ExportTargets>();
}
TEST(V2StageCombos, ExportModularFullV2) {
  exports_modular<param_sets::V2ExportTargets>();
}
// At V2Params' own target of the application (ground phases, independent
// chunk keys) with the tail.
TEST(V2StageCombos, ExportModularFullV2OwnTarget) {
  exports_modular<param_sets::V2Params>();
}
// The stage A format with the prefixed claim (the linear terminal under the
// claim of the published formats, which no stage profile has; reachable by
// the measurement's override alone) is refused by name at every stage
// profile that exports.
template <class P>
void export_refused_prefixed() {
  static_assert(P::kFormat.selector_free);
  setenv("GH_SELECTOR_FREE", "0", 1);
  export_refused<P>("ends in the linear terminal with the prefixed claim");
  unsetenv("GH_SELECTOR_FREE");
}
TEST(V2StageCombos, ExportRefusedPrefixedStageA) {
  export_refused_prefixed<param_sets::V2StageA>();
}
TEST(V2StageCombos, ExportRefusedPrefixedStageASeal) {
  export_refused_prefixed<param_sets::V2StageASeal>();
}
TEST(V2StageCombos, ExportRefusedPrefixedV2QStageA) {
  export_refused_prefixed<param_sets::V2QStageA>();
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::mldsa::emulated
