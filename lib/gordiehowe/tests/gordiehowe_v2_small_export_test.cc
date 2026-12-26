// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: small systems at the V2 stage A format
// (examples/shared/v2_stage_profiles.h's V2StageA), exported for a first
// reader of the plan's V2 records (compiler/v2_export.h) before the
// applications' plans.
//
//   SmallHash       one domain H over the hash field: 64 Bit cells with a
//                   committed sum and product of them, 16 cells of the
//                   subfield GF(2^16) in three tables a, b, c with a b = c
//                   as a batched zero check (a field batch of degree 2,
//                   which ends in the linear terminal) and a b c = d in
//                   the GKR circuit; its bits are packed by squaring
//                   chains, so it runs the Frobenius response
//   MergedBatchUnderLinearTerminal
//                   two relations merged into one batch, at the published
//                   format and under the linear terminal (one pad p_top per
//                   merged relation): honest proofs are accepted at both,
//                   and the export refuses the second by name
//   PrefixedLinearRefused
//                   the linear terminal with the prefixed claim (the stage
//                   A format under the measurement's GH_SELECTOR_FREE=0) is
//                   refused by the export by name; every stage profile has
//                   the selector-free claim
//   CoordinatePoints
//                   SmallHash at the last rung of the round target: its
//                   batch draws the zerocheck point one coordinate per
//                   challenge point, and its export holds that form
//   BatchRefusals   the other batch forms the export refuses, by name, and
//                   a Frobenius response over stages of different base
//                   degrees
//   ZeroRoundBatch  SmallHash with tables of one skip row (4 cells): its
//                   batch has no multilinear round, and its record no
//                   zerocheck point (no `batch.point` move or charge)
//   LastRung        a system with a circuit and no batch at the ladder's
//                   last rung (GH_ROUND_TARGET=n2): the exported target is
//                   the exact rational 2 / (|K| - 1)
//   SmallHashArith  two domains, H over the hash field and A over the
//                   emulated field (a Goldilocks extension): Bit cells of
//                   H, Bit cells of A copying them, and their equality by
//                   a polynomial MAC (tests/gordiehowe_proof_format_test.h's
//                   TwoDomains)
//
// Each compiles, proves and verifies, its program passes the program's
// checks, and its export is written under its own module name
// (Small.Hash.V2Params, Small.HashArith.V2Params,
// Small.Coordinates.V2Params) into the directory
// GH_V2_EXPORT_DIR names, in <profile id>-small/, or a temporary one, with
// the modules whose text does not depend on the forms
// (compiler/plan_proofs.h). Each prints GH_V2_SMALL lines: the proof's
// bytes, the interpretation of its field table, and per domain the plan's
// bytes, the tableau, the GKR layers and terms, and each batch.

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <map>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/v2_export.h"
#include "gordiehowe/examples/shared/program_testing.h"
#include "gordiehowe/examples/shared/v2_stage_profiles.h"
#include "gordiehowe/tests/compiled_test.h"
#include "gordiehowe/tests/gordiehowe_proof_format_test.h"
#include "gordiehowe/tests/scratch_dir.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples {
namespace {

// The suite's tests export or read the realized program.
using V2SmallExport = CompiledTest;

// One domain H over P's hash field with a circuit of more than one layer
// and one batched zero check.
template <class P>
struct SmallHash {
  using Env = examples::HashEnv<P>;
  using HF = typename Env::HF;
  using Sys = ConstraintSystem<typename P::ProtocolHash, HF>;
  using HV = std::vector<typename HF::Elt>;
  static constexpr size_t kBits = 64;
  // The tables' cells.
  const size_t words;
  Env env;
  Sys cs{"gh-v2-small-hash"};
  Ref<HF, Bit, Committed> xh;
  Ref<HF, Subfield<>, Committed> a, b, c, d;
  std::unique_ptr<typename Sys::Compiled> compiled;
  // BATCH: a b = c as a batched zero check, else in the circuit; WORDS
  // cells per table.
  explicit SmallHash(bool batch = true, size_t n = 16) : words(n) {
    const HF *pf = &env.hf;
    auto &H = cs.domain(examples::published_profile<P>(env.hf, env.rsh), "H");
    xh = H.priv(Bit{}, "xh", kBits);
    H.priv("lin", xh + xh.rotate(1, 0));
    H.priv("quad", xh & xh.rotate(3, 0));
    a = H.priv(Subfield{}, "a", words);
    b = H.priv(Subfield{}, "b", words);
    c = H.priv(Subfield{}, "c", words, depends_on(a, b),
               [pf](const HV &x, const HV &y) {
                 HV out;
                 for (size_t i = 0; i < x.size(); ++i)
                   out.push_back(pf->mulf(x[i], y[i]));
                 return out;
               });
    d = H.priv(Subfield{}, "d", words, depends_on(a, b, c),
               [pf](const HV &x, const HV &y, const HV &z) {
                 HV out;
                 for (size_t i = 0; i < x.size(); ++i)
                   out.push_back(pf->mulf(pf->mulf(x[i], y[i]), z[i]));
                 return out;
               });
    assert_zero(a * b - c, "product")
        .pin(batch ? Placement::kBatch : Placement::kCircuit);
    assert_zero(a * b * c - d, "cube").pin(Placement::kCircuit);
    compiled = compile(cs, examples::mac_profile<P>("gh-v2-small-test"));
  }
  typename Sys::Assignment witness() const {
    HV bits, x, y;
    for (size_t i = 0; i < kBits; ++i)
      bits.push_back((i * 37) % 5 < 2 ? env.hf.one() : env.hf.zero());
    for (size_t i = 0; i < words; ++i) {
      x.push_back(env.hf.of_scalar(3 * i + 1));
      y.push_back(env.hf.of_scalar(1000 + 7 * i));
    }
    typename Sys::Assignment w;
    w.set(xh, bits).set(a, x).set(b, y);
    return w;
  }
};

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

// TEXT with each line break and the next line's indentation as one space.
std::string flattened(std::string text) {
  for (size_t i = 0; (i = text.find("\n", i)) != std::string::npos;) {
    size_t j = i + 1;
    while (j < text.size() && text[j] == ' ') ++j;
    text.replace(i, j - i, " ");
  }
  return text;
}

// The compiled system C with the witness W at the profile P, as the
// configuration CONFIG under the Lean name LEAN: an honest proof is
// accepted, and the export. BATCHES is the number of batches the system
// has in all.
template <class P, class C, class W>
void exports_small(const C &c, const W &witness, const std::string &config,
                   const std::string &lean, size_t batches) {
  {
    const auto prep = c.prepare({});
    SecureRandomEngine rng;
    const auto proof = prep.prove(witness, rng);
    ASSERT_TRUE(prep.verify(proof));
    std::printf("GH_V2_SMALL config=%s profile=%s proof_bytes=%zu phases=%zu "
                "domains=%zu\n",
                config.c_str(), P::kId, proof.size(), c.phases(),
                c.num_domains());
  }
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", scratch_dir() + "gh_v2_export") +
      "/" + P::kId + "-small";
  compiler::ExportMeta meta{config, P::kId,
                            env_or("GH_V2_EXPORT_COMMIT", "test"),
                            env_or("GH_V2_EXPORT_RUN", "test"), 0, 0};
  meta.lean_name = lean + "." + param_sets::V2Params::kLeanParamSet;
  std::filesystem::remove_all(
      std::filesystem::path(compiler::lean_plan_file(root, meta))
          .parent_path());
  compiler::SystemPlan sp;
  const std::string path = write_plan(c, root, meta, {}, &sp);
  const std::string plan = slurp(path);
  check_program(compiler::build_program(c, meta));
  EXPECT_EQ(plan.find(root), std::string::npos);
  EXPECT_EQ(plan.find("assertionTerms"), std::string::npos);
  // The modules whose text does not depend on the forms: no shapes and no
  // source roles here.
  std::printf("GH_V2_SMALL config=%s modules=%d interp=%s opaque=%s why=%s\n",
              config.c_str(), int(sp.ok), sp.interp_desc.c_str(),
              sp.opaque.c_str(), sp.why.c_str());
  check_v2_modules(root, meta, sp, false, false);
  // One field with no opaque function (the model has no MAC tail), or the
  // hash field and the emulated field with the MAC's target bits.
  EXPECT_EQ(sp.interp_desc, c.num_domains() == 1
                                ? ".one .gf128 .none"
                                : ".two .gf128 .gold2 .targetBits");
  size_t nbatches = 0;
  for (size_t d = 0; d < c.num_domains(); ++d) {
    const DomainPlan p = c.compiled_domain(d).plan();
    const V2DomainRecord r = c.compiled_domain(d).v2_record();
    EXPECT_TRUE(r.eval.on);
    EXPECT_EQ(r.eval.nq, 0u);
    EXPECT_TRUE(r.single.on);
    size_t terms = 0, assertions = 0;
    std::string logw;
    for (const auto &l : r.single.layers) {
      terms += l.terms;
      assertions += l.assertions;
      logw += (logw.empty() ? "" : ",") + std::to_string(l.logw);
    }
    std::printf("GH_V2_SMALL config=%s domain=%s plan_bytes=%zu N=%zu k=%zu "
                "t=%zu s=%zu a=%zu kappa=%zu nu=%zu rows=%zu "
                "witness_cells=%zu prefix_cells=%zu prefix_masks=%zu "
                "linear_rows=%zu layers=%zu logw=%s terms=%zu assertions=%zu "
                "pads=%zu pad_start=%zu gkr_messages=%zu batches=%zu "
                "frobenius_relations=%zu frobenius_stages=%zu "
                "frobenius_base_degree=%zu inputs=%zu wires=%zu\n",
                config.c_str(), c.domain(d).name.c_str(), plan.size(),
                r.eval.N, r.eval.k, r.eval.t, r.eval.s, r.eval.a, r.eval.kappa,
                r.eval.nu, r.eval.rows, r.eval.witness_cells,
                r.eval.prefix_cells, r.eval.prefix_masks, r.eval.linear_rows,
                r.single.layers.size(), logw.c_str(), terms, assertions,
                r.single.pads, r.single.pad_start, r.single.messages,
                p.batches.size(), r.frobenius.relations, r.frobenius.stages,
                r.frobenius.base_degree, p.ninputs, p.wires);
    // The column round's switch: the prefix-row term is counted, the
    // tableau has prefix cells, and the round's numerator is
    // C(a - 1, t) + C(k - 1 + s, t) over C(N, t), as a reader recomputes
    // it from the record's numbers and the switch.
    std::printf("GH_V2_SMALL config=%s domain=%s subfield_rows=%d "
                "prefix_cells=%zu\n",
                config.c_str(), c.domain(d).name.c_str(),
                int(r.eval.subfield_rows), r.eval.prefix_cells);
    EXPECT_TRUE(r.eval.subfield_rows);
    EXPECT_GT(r.eval.prefix_cells, 0u);
    EXPECT_NE(flattened(plan).find(
                  "prefixCells := " + std::to_string(r.eval.prefix_cells) +
                  ", prefixMasks := " + std::to_string(r.eval.prefix_masks) +
                  ", subfieldRows := true, nq := 0, "),
              std::string::npos);
    {
      namespace pc = compiler::polynomial_choice_detail;
      namespace in = compiler::v2_export_internal;
      const auto &e = r.eval;
      const auto &col = e.rounds.back();
      EXPECT_EQ(col.name, "ligero.columns");
      EXPECT_EQ(col.num, in::decimal(in::sum(
                             pc::binomial(e.a - 1, e.t),
                             pc::binomial(e.k - 1 + e.s, e.t))));
      EXPECT_EQ(col.den, in::decimal(pc::binomial(e.N, e.t)));
    }
    // The Frobenius record: the relations with the stages that contribute
    // them and their base degree.
    EXPECT_EQ(compiler::v2_domain_unsupported(c.domain(d).name, r), "");
    if (r.frobenius.on) {
      EXPECT_GE(r.frobenius.stages, 1u);
      EXPECT_GE(r.frobenius.base_degree, 1u);
      EXPECT_FALSE(r.frobenius.mixed_base_degrees);
      EXPECT_NE(flattened(plan).find("frobenius := some { relations := " +
                          std::to_string(r.frobenius.relations) +
                          ", stages := " + std::to_string(r.frobenius.stages) +
                          ", baseDegree := " +
                          std::to_string(r.frobenius.base_degree) + ", "),
                std::string::npos);
    }
    for (const auto &b : p.batches) {
      ++nbatches;
      EXPECT_TRUE(b.linear_terminal) << b.name;
      EXPECT_TRUE(b.selector_free) << b.name;
      std::printf("GH_V2_SMALL config=%s domain=%s batch=%s arity=%zu "
                  "degree=%zu instances=%zu width=%zu rounds=%zu pads=%zu "
                  "linear_terminal=%d\n",
                  config.c_str(), c.domain(d).name.c_str(), b.name.c_str(),
                  size_t(b.arity), size_t(b.degree), size_t(b.instances),
                  size_t(b.width), size_t(b.rounds), size_t(b.pads),
                  int(b.linear_terminal));
    }
    // A batch's pads: the skip's, the rounds', the operands', p_D, p_top
    // (and the bit phase's), in the batch's block of circuit inputs.
    ASSERT_EQ(r.batches.size(), p.batches.size());
    const std::vector<size_t> sent = c.compiled_domain(d).batch_message_bytes();
    ASSERT_EQ(sent.size(), r.batches.size());
    // The batches' charges, summed by name and error, are the domain's.
    std::map<std::tuple<std::string, std::string, uint64_t>, size_t> mine,
        listed;
    for (const auto &x : r.own_rounds)
      if (x.name.rfind("batch.", 0) == 0)
        listed[std::make_tuple(x.name, x.num, x.nonzero)] += x.count;
    for (const auto &b : r.batches) {
      SCOPED_TRACE(b.name);
      EXPECT_EQ(compiler::v2_batch_unsupported("H", b), "");
      EXPECT_TRUE(b.selector_free);
      EXPECT_TRUE(b.linear_terminal);
      EXPECT_EQ(b.parts, 1u);
      EXPECT_EQ(b.skip_pads, (b.degree - 1) * (b.width - 1));
      EXPECT_EQ(b.round_pads, b.degree * b.rounds);
      EXPECT_EQ(b.terminal_pad, b.skip_pads + b.round_pads);
      EXPECT_EQ(b.d_pad, b.terminal_pad + b.operands);
      EXPECT_EQ(b.top_pad, b.d_pad + 1);
      EXPECT_EQ(b.top_pads, b.parts);
      EXPECT_EQ(b.bit_pads, 2 * b.bit_phase_rounds);
      if (b.bit_pads != 0) EXPECT_EQ(b.bit_pad, b.top_pad + b.top_pads);
      EXPECT_EQ(b.pads, b.top_pad + b.top_pads + b.bit_pads);
      EXPECT_LE(b.pad_input + b.pads, p.ninputs);
      // The pad block's committed cells: past the prefix, inside the
      // committed witness, and apart from the GKR pads' block.
      EXPECT_GE(b.pad_start, r.eval.prefix_cells);
      EXPECT_LE(b.pad_start + b.pads, r.eval.witness_cells);
      EXPECT_TRUE(b.pad_start + b.pads <= r.single.pad_start ||
                  r.single.pad_start + r.single.pads <= b.pad_start);
      EXPECT_EQ(b.degree, 2u);
      // The transcript: the sent elements are the proof's, every point has
      // the plain budget, and the moves are those of the charges.
      size_t elements = 0;
      for (const auto &m : b.messages) elements += m.elements * m.count;
      EXPECT_EQ(elements * p.field_bytes, sent[size_t(&b - r.batches.data())]);
      EXPECT_EQ(elements, b.pads - b.top_pads);
      for (const auto &x : b.points) {
        EXPECT_EQ(x.element_bytes, p.field_bytes);
        EXPECT_EQ(x.stream_bytes, P::ProtocolHash::kDigestSize + 206848u);
      }
      ASSERT_EQ(b.charges.size(), b.points.size());
      const size_t D = b.degree, w = b.width, n = b.rounds;
      size_t at = 0;
      auto expect = [&](const char *name, size_t count, uint64_t num,
                        uint64_t nonzero) {
        ASSERT_LT(at, b.charges.size());
        EXPECT_EQ(b.charges[at].name, name);
        EXPECT_EQ(b.points[at].name, name);
        EXPECT_EQ(b.charges[at].count, count) << name;
        EXPECT_EQ(b.points[at].count, count) << name;
        EXPECT_EQ(b.charges[at].num, std::to_string(num)) << name;
        EXPECT_EQ(b.charges[at].nonzero, nonzero) << name;
        ++at;
      };
      // A batch with no multilinear round has no zerocheck point; the
      // point by coordinates is n points of one element at 1 / |K| each.
      if (n > 0 && b.coordinate_points) expect("batch.coordinate", n, 1, 0);
      if (n > 0 && !b.coordinate_points) expect("batch.point", 1, n, 0);
      if (n > 0)
        EXPECT_EQ(b.points[0].elements, b.coordinate_points ? 1u : n);
      expect("batch.skip", 1, D * (w - 1), 0);
      if (n > 0) expect("batch.round", n, D, 0);
      expect("batch.terminal", 1, 0, 2);
      expect("batch.opening", 1, 1, 0);
      if (b.bit_phase_rounds != 0) expect("batch.bit", b.bit_phase_rounds, 2, 0);
      EXPECT_EQ(at, b.charges.size());
      for (const auto &x : b.charges)
        mine[std::make_tuple(x.name, x.num, x.nonzero)] += x.count;
      // The plan's text holds the record.
      const std::string term =
          "terminal := .linear { operands := " + std::to_string(b.operands) +
          ", degree := 2, parts := 1, padInput := " +
          std::to_string(b.pad_input) + ", padStart := " +
          std::to_string(b.pad_start) + ", skipPads := " +
          std::to_string(b.skip_pads) + ", roundPads := " +
          std::to_string(b.round_pads) + ", operandPads := " +
          std::to_string(b.terminal_pad) + ", pD := " +
          std::to_string(b.d_pad) + ", pTop := " + std::to_string(b.top_pad) +
          ", topCells := 1, bitPads := " + std::to_string(b.bit_pads) + " }";
      EXPECT_NE(flattened(plan).find(term), std::string::npos) << term;
      // The point form: printed only for the point by coordinates, after
      // the terminal; its first move is the coordinates'.
      const std::string point = term + ", point := .coordinates";
      EXPECT_EQ(flattened(plan).find(point) != std::string::npos,
                b.coordinate_points)
          << point;
      if (b.coordinate_points && n > 0) {
        const std::string first =
            "transcript := [.challenge { name := \"batch.coordinate\", kind := "
            ".field 1, " +
            (n != 1 ? "count := " + std::to_string(n) + ", " : std::string()) +
            "elementBytes := ";
        EXPECT_NE(flattened(plan).find(first), std::string::npos) << first;
        EXPECT_NE(flattened(plan).find(
                      "charges := [{ name := \"batch.coordinate\", " +
                      (n != 1 ? "count := " + std::to_string(n) + ", "
                              : std::string()) +
                      "error := .field 1 0 }"),
                  std::string::npos);
      }
      std::printf("GH_V2_SMALL config=%s domain=%s batch=%s pad_input=%zu "
                  "pad_start=%zu "
                  "terminal_pad=%zu d_pad=%zu top_pad=%zu monomials=%zu "
                  "linear_monomial=%d\n",
                  config.c_str(), c.domain(d).name.c_str(), b.name.c_str(),
                  b.pad_input, b.pad_start, b.terminal_pad, b.d_pad, b.top_pad,
                  b.monomials.size(), int(b.linear_monomial));
    }
    EXPECT_TRUE(mine == listed);
    // One selector-free flag, terminal, transcript and charge list per
    // batch; the target with the numerator over |K| - 1.
    if (c.num_domains() == 1) {
      auto count = [&](const std::string &what) {
        size_t k = 0;
        for (size_t at = plan.find(what); at != std::string::npos;
             at = plan.find(what, at + 1))
          ++k;
        return k;
      };
      EXPECT_EQ(count("selectorFree := true"), p.batches.size());
      EXPECT_EQ(count("terminal := .linear { "), p.batches.size());
      EXPECT_EQ(count("charges := ["), p.batches.size());
      EXPECT_EQ(count(".challenge { name := \"batch.terminal\""),
                p.batches.size());
      EXPECT_EQ(count("nonzeroNumerator := " +
                      std::to_string(p.round_target_nonzero)),
                1u);
      EXPECT_EQ(count("exact := .ratio"),
                p.round_target_set_num != 0 ? 1u : 0u);
    }
    EXPECT_EQ(r.target_nonzero, p.round_target_nonzero);
    EXPECT_EQ(r.target_set_num, p.round_target_set_num);
    for (const auto &x : r.own_rounds)
      std::printf("GH_V2_SMALL config=%s domain=%s round=%s count=%zu "
                  "num=%s nonzero=%llu\n",
                  config.c_str(), c.domain(d).name.c_str(), x.name.c_str(),
                  x.count, x.num.c_str(), (unsigned long long)x.nonzero);
  }
  EXPECT_EQ(nbatches, batches);
  // The program's batch records: each batch of the linear terminal names it
  // after its pads, with the pads the plan's record places.
  {
    const std::string program = slurp(compiler::lean_program_file(root, meta));
    size_t named = 0;
    for (size_t at = program.find("terminal := .linear");
         at != std::string::npos;
         at = program.find("terminal := .linear", at + 1))
      ++named;
    size_t linear = 0;
    for (const ir::Batch &b : c.program().batches) {
      if (!b.linear_terminal) continue;
      ++linear;
      // The program batch's record ends in its terminal, with the point
      // form the plan's batch has.
      const std::string terminal =
          b.coordinate_points ? "terminal := .linear .coordinates }"
                              : "terminal := .linear .oneMessage }";
      const std::string flat = flattened(program);
      const size_t at = flat.find("{ name := \"" + b.name + "\", domain := " +
                                  std::to_string(b.domain) + ", operands := ");
      ASSERT_NE(at, std::string::npos) << b.name;
      const size_t end = flat.find(" }", at) + 2;
      EXPECT_EQ(flat.substr(at, end - at).find(terminal),
                end - at - terminal.size())
          << b.name;
      for (const auto &x : c.compiled_domain(b.domain).plan().batches)
        if (x.name == b.name)
          EXPECT_EQ(x.coordinate_points, b.coordinate_points) << b.name;
      EXPECT_NE(program.find("{ name := \"" + b.name + "\", domain := " +
                             std::to_string(b.domain)),
                std::string::npos);
      EXPECT_NE(program.find("{ name := \"" + b.name + "\", domain := " +
                             std::to_string(b.domain) + ", "),
                std::string::npos)
          << b.name;
    }
    EXPECT_EQ(named, linear);
    EXPECT_EQ(linear, batches);
  }
}

TEST_F(V2SmallExport, SmallHash) {
  using P = param_sets::V2StageA;
  const SmallHash<P> m;
  // One batch, a circuit of more than one layer, the Frobenius response.
  const V2DomainRecord r = m.compiled->compiled_domain(0).v2_record();
  EXPECT_GT(r.single.layers.size(), 1u);
  EXPECT_TRUE(r.frobenius.on);
  // The bit stage GF(2) < GF(2^16): one stage of base degree 1, 120
  // relations.
  EXPECT_EQ(r.frobenius.relations, 120u);
  EXPECT_EQ(r.frobenius.stages, 1u);
  EXPECT_EQ(r.frobenius.base_degree, 1u);
  ASSERT_EQ(r.batches.size(), 1u);
  EXPECT_EQ(r.batches[0].rounds, 2u);
  EXPECT_EQ(r.batches[0].points.at(0).name, "batch.point");
  exports_small<P>(*m.compiled, m.witness(), "small-hash", "Small.Hash", 1);
}

// A batch with no multilinear round (its instances fill one skip row): the
// reduction draws no zerocheck point, and the record has no `batch.point`
// move, no `batch.round` move and neither charge. The system proves and
// verifies; its plan is checked as text and not written to the export
// directory.
TEST_F(V2SmallExport, ZeroRoundBatch) {
  using P = param_sets::V2StageA;
  const SmallHash<P> m(/*batch=*/true, /*words=*/4);
  {
    const auto prep = m.compiled->prepare({});
    SecureRandomEngine rng;
    EXPECT_TRUE(prep.verify(prep.prove(m.witness(), rng)));
  }
  const DomainPlan p = m.compiled->compiled_domain(0).plan();
  const V2DomainRecord r = m.compiled->compiled_domain(0).v2_record();
  ASSERT_EQ(r.batches.size(), 1u);
  const auto &b = r.batches[0];
  std::printf("GH_V2_SMALL config=small-zero-rounds batch=%s instances=%zu "
              "width=%zu rounds=%zu pads=%zu points=%zu charges=%zu\n",
              b.name.c_str(), size_t(p.batches[0].instances), b.width,
              b.rounds, b.pads, b.points.size(), b.charges.size());
  ASSERT_EQ(b.rounds, 0u);
  EXPECT_EQ(compiler::v2_batch_unsupported("H", b), "");
  EXPECT_EQ(b.round_pads, 0u);
  // skip, terminal, opening: no zerocheck point and no round.
  ASSERT_EQ(b.points.size(), 3u);
  EXPECT_EQ(b.points[0].name, "batch.skip");
  EXPECT_EQ(b.points[1].name, "batch.terminal");
  EXPECT_EQ(b.points[2].name, "batch.opening");
  ASSERT_EQ(b.charges.size(), 3u);
  EXPECT_EQ(b.charges[0].name, "batch.skip");
  EXPECT_EQ(b.charges[1].name, "batch.terminal");
  EXPECT_EQ(b.charges[2].name, "batch.opening");
  for (const auto &x : r.own_rounds) {
    EXPECT_NE(x.name, "batch.point");
    EXPECT_NE(x.name, "batch.round");
  }
  size_t elements = 0;
  for (const auto &x : b.messages) {
    EXPECT_NE(x.name, "batch.round.coefficients");
    elements += x.elements * x.count;
  }
  EXPECT_EQ(elements, b.pads - b.top_pads);
  compiler::ExportMeta meta{"small-zero-rounds", P::kId, "test", "test", 0, 0};
  meta.lean_name = "Small.ZeroRounds." +
                   std::string(param_sets::V2Params::kLeanParamSet);
  const std::string plan = compiler::export_lean_plan(*m.compiled, meta);
  EXPECT_NE(plan.find("rounds := 0"), std::string::npos);
  EXPECT_NE(plan.find("selectorFree := true"), std::string::npos);
  EXPECT_NE(plan.find(".challenge { name := \"batch.skip\""),
            std::string::npos);
  EXPECT_EQ(plan.find("\"batch.point\""), std::string::npos);
  EXPECT_EQ(plan.find("\"batch.round\""), std::string::npos);
  EXPECT_EQ(plan.find("\"batch.round.coefficients\""), std::string::npos);
}

TEST_F(V2SmallExport, SmallHashArith) {
  using P = param_sets::V2StageA;
  const format_testing::TwoDomains<P> m(96);
  exports_small<P>(*m.c, m.witness(), "small-hash-arith", "Small.HashArith",
                   0);
}

// Two relations of one domain, a b = c and a a = e, merged into one batch
// (Domain::merge_batch, Q_gamma = Q_0 + gamma Q_1).
template <class P>
struct MergedBatch {
  using Env = examples::HashEnv<P>;
  using HF = typename Env::HF;
  using Sys = ConstraintSystem<typename P::ProtocolHash, HF>;
  using HV = std::vector<typename HF::Elt>;
  static constexpr size_t kWords = 16;
  Env env;
  Sys cs{"gh-v2-merged-batch"};
  Ref<HF, Subfield<>, Committed> a, b, c, e;
  std::unique_ptr<typename Sys::Compiled> compiled;
  MergedBatch() {
    const HF *pf = &env.hf;
    auto &H = cs.domain(examples::published_profile<P>(env.hf, env.rsh), "H");
    a = H.priv(Subfield{}, "a", kWords);
    b = H.priv(Subfield{}, "b", kWords);
    c = H.priv(Subfield{}, "c", kWords, depends_on(a, b),
               [pf](const HV &x, const HV &y) {
                 HV out;
                 for (size_t i = 0; i < x.size(); ++i)
                   out.push_back(pf->mulf(x[i], y[i]));
                 return out;
               });
    e = H.priv(Subfield{}, "e", kWords, depends_on(a), [pf](const HV &x) {
      HV out;
      for (size_t i = 0; i < x.size(); ++i)
        out.push_back(pf->mulf(x[i], x[i]));
      return out;
    });
    H.merge_batch("merged", {assert_zero(a * b - c, "product"),
                             assert_zero(a * a - e, "square")});
    compiled = compile(cs, examples::mac_profile<P>("gh-v2-small-test"));
  }
  typename Sys::Assignment witness() const {
    HV x, y;
    for (size_t i = 0; i < kWords; ++i) {
      x.push_back(env.hf.of_scalar(3 * i + 1));
      y.push_back(env.hf.of_scalar(1000 + 7 * i));
    }
    typename Sys::Assignment w;
    w.set(a, x).set(b, y);
    return w;
  }
};
// The honest proofs accepted of 8; prints one GH_V2_MERGED line.
template <class P>
size_t merged_accepted() {
  const MergedBatch<P> m;
  const DomainPlan p = m.compiled->compiled_domain(0).plan();
  size_t parts = 0;
  bool linear = false;
  for (const auto &bt : p.batches) {
    parts = bt.parts.size();
    linear = bt.linear_terminal;
  }
  const auto prep = m.compiled->prepare({});
  SecureRandomEngine rng;
  size_t accepted = 0;
  for (int i = 0; i < 8; ++i)
    accepted += prep.verify(prep.prove(m.witness(), rng)) ? 1 : 0;
  std::printf("GH_V2_MERGED profile=%s parts=%zu linear_terminal=%d "
              "accepted=%zu of 8\n",
              P::kId, parts, int(linear), accepted);
  return accepted;
}
// The export of the compiled system C as CONFIG at profile P into a fresh
// directory: the reason it is refused ("" when it is written), with nothing
// written when it is refused, by the plan export alone as well.
template <class P, class C>
std::string export_refusal(const C &c, const std::string &config) {
  const std::string root = scratch_dir() + "gh_v2_small_refused";
  std::filesystem::remove_all(root);
  compiler::ExportMeta meta{config, P::kId, "test", "test", 0, 0};
  meta.lean_name = "Small.Refused." +
                   std::string(param_sets::V2Params::kLeanParamSet);
  std::string why, plan_why;
  try {
    write_plan(c, root, meta);
  } catch (const std::exception &e) {
    why = e.what();
  }
  try {
    compiler::export_lean_plan(c, meta);
  } catch (const std::exception &e) {
    plan_why = e.what();
  }
  std::printf("GH_V2_SMALL config=%s profile=%s refused=%s\n", config.c_str(),
              P::kId, why.c_str());
  EXPECT_EQ(why.empty(), plan_why.empty());
  if (!why.empty()) {
    EXPECT_NE(plan_why.find(why), std::string::npos) << plan_why;
    EXPECT_NE(why.find("export does not model"), std::string::npos) << why;
    EXPECT_FALSE(std::filesystem::exists(root));
  }
  return why;
}

// The merged batch's honest proofs are accepted at the published format
// (product cells) and under the linear terminal, whose layout has one pad
// p_top per merged relation. The export refuses the second by name: the
// plan's batch record is of one relation.
TEST_F(V2SmallExport, MergedBatchUnderLinearTerminal) {
  EXPECT_EQ(merged_accepted<param_sets::ROMParams>(), 8u);
  EXPECT_EQ(merged_accepted<param_sets::V2StageA>(), 8u);
  using P = param_sets::V2StageA;
  const MergedBatch<P> m;
  const V2DomainRecord r = m.compiled->compiled_domain(0).v2_record();
  ASSERT_EQ(r.batches.size(), 1u);
  EXPECT_EQ(r.batches[0].parts, 2u);
  EXPECT_EQ(r.batches[0].top_pads, 2u);
  EXPECT_EQ(r.batches[0].pads, r.batches[0].top_pad + 2);
  const std::string why = export_refusal<P>(*m.compiled, "small-merged");
  EXPECT_NE(why.find("the batch 'merged' of domain H merges 2 relations "
                     "under the linear terminal"),
            std::string::npos)
      << why;
}

// Sets the environment variable NAME to VALUE for its lifetime.
struct ScopedEnv {
  std::string name;
  ScopedEnv(const char *n, const char *value) : name(n) {
    setenv(n, value, 1);
  }
  ~ScopedEnv() { unsetenv(name.c_str()); }
};

// Every stage profile has the selector-free claim: the linear terminal
// with the prefixed claim is no stage's format.
static_assert(param_sets::V2StageA::kFormat.selector_free &&
              param_sets::V2StageASeal::kFormat.selector_free &&
              param_sets::V2StageATail::kFormat.selector_free &&
              param_sets::V2StageANoCanon::kFormat.selector_free &&
              param_sets::V2QStageA::kFormat.selector_free &&
              param_sets::V2Params::kFormat.selector_free &&
              param_sets::V2QParams::kFormat.selector_free);

// The linear terminal with the prefixed claim, reachable at a stage profile
// only through the measurement's override, proves and verifies and is
// refused by the export by name, at every stage profile that exports.
template <class P>
void prefixed_linear_refused() {
  const ScopedEnv env("GH_SELECTOR_FREE", "0");
  const SmallHash<P> m;
  const DomainPlan p = m.compiled->compiled_domain(0).plan();
  ASSERT_EQ(p.batches.size(), 1u);
  EXPECT_TRUE(p.batches[0].linear_terminal);
  EXPECT_FALSE(p.batches[0].selector_free);
  {
    const auto prep = m.compiled->prepare({});
    SecureRandomEngine rng;
    EXPECT_TRUE(prep.verify(prep.prove(m.witness(), rng)));
  }
  const std::string why = export_refusal<P>(*m.compiled, "small-prefixed");
  EXPECT_NE(why.find("the batch 'product' of domain H ends in the linear "
                     "terminal with the prefixed claim"),
            std::string::npos)
      << why;
}
TEST_F(V2SmallExport, PrefixedLinearRefused) {
  prefixed_linear_refused<param_sets::V2StageA>();
  prefixed_linear_refused<param_sets::V2StageASeal>();
  prefixed_linear_refused<param_sets::V2StageANoCanon>();
  prefixed_linear_refused<param_sets::V2QStageA>();
  // Without the override the same system exports (SmallHash above).
  const SmallHash<param_sets::V2StageA> m;
  EXPECT_TRUE(m.compiled->compiled_domain(0).plan().batches[0].selector_free);
}

// The batch forms the export refuses, each by its name, on the record.
TEST_F(V2SmallExport, BatchRefusals) {
  V2DomainRecord::BatchShape b;
  b.name = "q";
  b.width = 4;
  b.degree = 2;
  EXPECT_EQ(compiler::v2_batch_unsupported("H", b), "");
  b.selector_free = b.linear_terminal = true;
  EXPECT_EQ(compiler::v2_batch_unsupported("H", b), "");
  auto refused = [&](V2DomainRecord::BatchShape x, const char *what) {
    const std::string why = compiler::v2_batch_unsupported("H", x);
    EXPECT_NE(why.find(what), std::string::npos) << why;
    EXPECT_NE(why.find("the batch 'q' of domain H"), std::string::npos);
    EXPECT_EQ(compiler::v2_unsupported({why}), why);
  };
  // The point by coordinates is exported under the linear terminal with
  // one relation, and refused under the product terminal or merged.
  auto x = b;
  x.coordinate_points = true;
  EXPECT_EQ(compiler::v2_batch_unsupported("H", x), "");
  x.parts = 2;
  refused(x, "merges 2 relations under the linear terminal");
  x = b;
  x.coordinate_points = true;
  x.linear_terminal = false;
  refused(x, "one coordinate per challenge point under the product terminal");
  x = b;
  x.parts = 3;
  refused(x, "merges 3 relations under the linear terminal");
  x = b;
  x.selector_free = false;
  refused(x, "the linear terminal with the prefixed claim");
  x = b;
  x.linear_terminal = false;
  refused(x, "the selector-free claim with product cells");
  x = b;
  x.width = 1;
  refused(x, "skip width 1");
  // The linear terminal at every degree D >= 2.
  x = b;
  x.degree = 4;
  EXPECT_EQ(compiler::v2_batch_unsupported("H", x), "");
  // A Frobenius response over stages of different base degrees: the record
  // states one base degree.
  V2DomainRecord d;
  EXPECT_EQ(compiler::v2_domain_unsupported("H", d), "");
  d.frobenius.on = true;
  d.frobenius.relations = 126;
  d.frobenius.stages = 2;
  d.frobenius.base_degree = 1;
  EXPECT_EQ(compiler::v2_domain_unsupported("H", d), "");
  d.frobenius.mixed_base_degrees = true;
  const std::string why = compiler::v2_domain_unsupported("H", d);
  EXPECT_NE(why.find("the Frobenius response of domain H checks the squaring "
                     "chains of 2 stages of different base degrees"),
            std::string::npos)
      << why;
  EXPECT_EQ(compiler::v2_unsupported({why}), why);
  // The column round's switch against the prefix cells: the prefix-row term
  // counted with no prefix cell, and prefix cells without the term.
  V2DomainRecord e;
  e.eval.on = true;
  EXPECT_EQ(compiler::v2_domain_unsupported("H", e), "");
  e.eval.subfield_rows = true;
  e.eval.prefix_cells = 55;
  EXPECT_EQ(compiler::v2_domain_unsupported("H", e), "");
  e.eval.prefix_cells = 0;
  const std::string no_cells = compiler::v2_domain_unsupported("H", e);
  EXPECT_NE(no_cells.find("the evaluation test of domain H counts the "
                          "prefix-row term in its column round"),
            std::string::npos)
      << no_cells;
  EXPECT_NE(no_cells.find("no prefix cell"), std::string::npos);
  EXPECT_EQ(compiler::v2_unsupported({no_cells}), no_cells);
  e.eval.subfield_rows = false;
  e.eval.prefix_cells = 55;
  const std::string no_term = compiler::v2_domain_unsupported("H", e);
  EXPECT_NE(no_term.find("the evaluation test of domain H commits 55 prefix "
                         "cells and counts no prefix-row term"),
            std::string::npos)
      << no_term;
  EXPECT_EQ(compiler::v2_unsupported({no_term}), no_term);
  // Without the evaluation test the record states no switch.
  e.eval.on = false;
  EXPECT_EQ(compiler::v2_domain_unsupported("H", e), "");
}

// One domain over the hash field whose committed cells are all of the full
// field: its profile declares a subfield, and its packing tree is K alone,
// so the tableau has no prefix cell.
template <class P>
struct FieldOnly {
  using Env = examples::HashEnv<P>;
  using HF = typename Env::HF;
  using Sys = ConstraintSystem<typename P::ProtocolHash, HF>;
  using HV = std::vector<typename HF::Elt>;
  static constexpr size_t kCells = 8;
  Env env;
  Sys cs{"gh-v2-field-only"};
  Ref<HF, Field, Committed> a, b, c;
  std::unique_ptr<typename Sys::Compiled> compiled;
  FieldOnly() {
    const HF *pf = &env.hf;
    auto &H = cs.domain(examples::published_profile<P>(env.hf, env.rsh), "H");
    a = H.priv(Field{}, "a", kCells);
    b = H.priv(Field{}, "b", kCells);
    c = H.priv(Field{}, "c", kCells, depends_on(a, b),
               [pf](const HV &x, const HV &y) {
                 HV out;
                 for (size_t i = 0; i < x.size(); ++i)
                   out.push_back(pf->mulf(x[i], y[i]));
                 return out;
               });
    assert_zero(a * b - c, "product").pin(Placement::kCircuit);
    compiled = compile(cs, examples::mac_profile<P>("gh-v2-small-test"));
  }
  typename Sys::Assignment witness() const {
    HV x, y;
    for (size_t i = 0; i < kCells; ++i) {
      x.push_back(env.hf.of_scalar(3 * i + 1));
      y.push_back(env.hf.of_scalar(1000 + 7 * i));
    }
    typename Sys::Assignment w;
    w.set(a, x).set(b, y);
    return w;
  }
};

// The system proves and verifies. The column round counts the prefix-row
// term exactly when the layout has prefix cells (compiled_domain.h's
// prefix_term), as the proved bound and the plan reader do: here none, so
// the round is C(a - 1, t) / C(N, t) although the profile declares a
// subfield, and the export takes the system.
TEST_F(V2SmallExport, NoPrefixCellsNoSubfieldTerm) {
  using P = param_sets::V2StageA;
  const FieldOnly<P> m;
  {
    const auto prep = m.compiled->prepare({});
    SecureRandomEngine rng;
    EXPECT_TRUE(prep.verify(prep.prove(m.witness(), rng)));
  }
  const V2DomainRecord r = m.compiled->compiled_domain(0).v2_record();
  ASSERT_TRUE(r.eval.on);
  EXPECT_FALSE(r.eval.subfield_rows);
  EXPECT_EQ(r.eval.prefix_cells, 0u);
  EXPECT_EQ(r.eval.prefix_rows, 0u);
  EXPECT_EQ(r.eval.prefix_masks, 0u);
  {
    namespace pc = compiler::polynomial_choice_detail;
    namespace in = compiler::v2_export_internal;
    const auto &e = r.eval;
    EXPECT_EQ(e.rounds.back().num,
              in::decimal(pc::binomial(e.a - 1, e.t)));
  }
  EXPECT_EQ(export_refusal<P>(*m.compiled, "small-field-only"), "");
}

// A zerocheck point drawn one coordinate per challenge point (the round
// target's choice at the last rung, with the policy opened to the skip
// width it needs): the system proves and verifies, and its export holds
// the coordinate form: in the plan's batch the point form, one
// `batch.coordinate` move of one element per round in place of
// `batch.point`, the charge `batch.coordinate` n times at 1 / |K|, and in
// the program's batch the terminal `.linear .coordinates`.
TEST_F(V2SmallExport, CoordinatePoints) {
  using P = param_sets::V2StageA;
  const ScopedEnv target("GH_ROUND_TARGET", "n2");
  const ScopedEnv width("GH_MIN_SKIP_WIDTH", "2");
  const SmallHash<P> m;
  const DomainPlan p = m.compiled->compiled_domain(0).plan();
  ASSERT_EQ(p.batches.size(), 1u);
  EXPECT_TRUE(p.batches[0].coordinate_points);
  const V2DomainRecord r = m.compiled->compiled_domain(0).v2_record();
  ASSERT_EQ(r.batches.size(), 1u);
  const auto &b = r.batches[0];
  ASSERT_GT(b.rounds, 0u);
  EXPECT_EQ(compiler::v2_batch_unsupported("H", b), "");
  // The coordinates, then the one-message form's moves.
  ASSERT_FALSE(b.points.empty());
  EXPECT_EQ(b.points[0].name, "batch.coordinate");
  EXPECT_EQ(b.points[0].elements, 1u);
  EXPECT_EQ(b.points[0].count, b.rounds);
  for (const auto &x : b.points) EXPECT_NE(x.name, "batch.point");
  ASSERT_FALSE(b.charges.empty());
  EXPECT_EQ(b.charges[0].name, "batch.coordinate");
  EXPECT_EQ(b.charges[0].count, b.rounds);
  EXPECT_EQ(b.charges[0].num, "1");
  for (const auto &x : b.charges) EXPECT_NE(x.name, "batch.gamma");
  exports_small<P>(*m.compiled, m.witness(), "small-coordinates",
                   "Small.Coordinates", 1);
  // The written plan and program, as text.
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", scratch_dir() + "gh_v2_export") +
      "/" + P::kId + "-small";
  compiler::ExportMeta meta{"small-coordinates", P::kId, "", "", 0, 0};
  meta.lean_name =
      "Small.Coordinates." + std::string(param_sets::V2Params::kLeanParamSet);
  const std::string plan = slurp(compiler::lean_plan_file(root, meta));
  const std::string program = slurp(compiler::lean_program_file(root, meta));
  EXPECT_NE(plan.find("point := .coordinates"), std::string::npos);
  EXPECT_NE(plan.find("\"batch.coordinate\""), std::string::npos);
  EXPECT_EQ(plan.find("\"batch.point\""), std::string::npos);
  EXPECT_NE(program.find("terminal := .linear .coordinates }"),
            std::string::npos);
}

// The ladder's last rung on a system with a circuit and no batch: every
// round is at most 2 / (|K| - 1), and the plan's target is that rational.
TEST_F(V2SmallExport, LastRung) {
  using P = param_sets::V2StageA;
  const ScopedEnv target("GH_ROUND_TARGET", "n2");
  const SmallHash<P> m(/*batch=*/false);
  const DomainPlan p = m.compiled->compiled_domain(0).plan();
  EXPECT_TRUE(p.batches.empty());
  EXPECT_EQ(p.round_target_set_num, 2u);
  // |GF(2^128)| - 1.
  EXPECT_EQ(p.round_target_den, "340282366920938463463374607431768211455");
  EXPECT_EQ(p.round_target_num, 2u);
  EXPECT_EQ(p.round_target_nonzero, 2u);
  const V2DomainRecord r = m.compiled->compiled_domain(0).v2_record();
  EXPECT_EQ(r.target_set_num, 2u);
  EXPECT_EQ(r.target_den, p.round_target_den);
  for (const auto &x : r.own_rounds) {
    // NUM / |K| + NONZERO / (|K| - 1) at most 2 / (|K| - 1).
    EXPECT_LE(std::stoull(x.num) + x.nonzero, 2u) << x.name;
    EXPECT_TRUE(x.num == "0" || x.nonzero == 0) << x.name;
  }
  exports_small<P>(*m.compiled, m.witness(), "small-hash-last-rung",
                   "Small.HashLastRung", 0);
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", scratch_dir() + "gh_v2_export") +
      "/" + P::kId + "-small";
  compiler::ExportMeta meta{"small-hash-last-rung", P::kId, "test", "test", 0,
                            0};
  meta.lean_name = "Small.HashLastRung." +
                   std::string(param_sets::V2Params::kLeanParamSet);
  const std::string plan = slurp(compiler::lean_plan_file(root, meta));
  EXPECT_NE(plan.find("exact := .ratio 2 "
                      "340282366920938463463374607431768211455"),
            std::string::npos);
  EXPECT_NE(plan.find("numerator := 2"), std::string::npos);
  EXPECT_NE(plan.find("nonzeroNumerator := 2"), std::string::npos);
}

}  // namespace
}  // namespace proofs::gordiehowe::examples
