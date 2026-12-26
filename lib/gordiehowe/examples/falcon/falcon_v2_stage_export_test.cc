// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the export of the Falcon-512 emulated proof of possession at
// the V2 stage A format (examples/shared/v2_stage_profiles.h's V2StageA;
// compiler/v2_export.h), beside the ML-DSA-44 one of
// examples/mldsa/v2_stage_combos_test.cc.
//
//   Export   the system as the bench builds it compiles, proves and
//            verifies; its plan is written under the Lean name of the V2
//            parameters (Falcon512.Emulated.V2Params) into the directory
//            GH_V2_EXPORT_DIR names, in <profile id>/, or a temporary one,
//            recording the commit and run GH_V2_EXPORT_COMMIT and
//            GH_V2_EXPORT_RUN name. Every batch has the selector-free
//            claim and the linear terminal; one GH_V2_BATCH line per batch.
//            The modules whose text does not depend on the forms are
//            written beside the plan (compiler/plan_proofs.h).
//   ExportStageATail, ExportFullV2, ExportFullV2OwnTarget, ExportFullV2Q
//            the same statement with the MAC's odd side ended by modular
//            masking (V2StageATail; the whole format at the export's
//            targets; V2Params itself; V2QParams itself): proves, verifies
//            (and checks the proof's layout, proof_layout_testing.h) and
//            exports, the program stating the tail and naming the MAC's
//            H predicate.

#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>

#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/v2_export.h"
#include "gordiehowe/examples/falcon/falcon_emulated_fixture.h"
#include "gordiehowe/examples/shared/program_testing.h"
#include "gordiehowe/examples/shared/proof_layout_testing.h"
#include "gordiehowe/examples/shared/v2_stage_profiles.h"
#include "gordiehowe/tests/compiled_test.h"
#include "gordiehowe/tests/scratch_dir.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples::falcon::emulated {
namespace {

// The suite's tests export or read the realized program.
using FalconV2Stage = CompiledTest;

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

TEST_F(FalconV2Stage, ExportStageA) {
  using P = param_sets::V2StageA;
  using S = Falcon512;
  const Instance in = bench_instance<S>();
  const Env<P> env;
  FalconEmulatedSystem<P, S> t(env, in.msg.size());
  const auto c = t.compile();
  {
    const auto prep = c->prepare(t.statement(in.hhat));
    SecureRandomEngine rng;
    const auto proof = prep.prove(t.witness(in.nonce, in.msg, in.s2), rng);
    EXPECT_TRUE(prep.verify(proof));
    std::printf("GH_V2_EXPORT profile=%s config=falcon-emulated "
                "proof_bytes=%zu\n",
                P::kId, proof.size());
  }
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", scratch_dir() + "gh_v2_export") + "/" +
      P::kId;
  compiler::ExportMeta meta{std::string(S::kTag) + "-emulated", P::kId,
                            env_or("GH_V2_EXPORT_COMMIT", "test"),
                            env_or("GH_V2_EXPORT_RUN", "test"),
                            in.msg.size()};
  meta.lean_name = "Falcon512.Emulated." + std::string(P::kLeanParamSet);
  std::filesystem::remove_all(
      std::filesystem::path(compiler::lean_plan_file(root, meta))
          .parent_path());
  compiler::SystemPlan sp;
  const std::string path = write_plan(*c, root, meta, {}, &sp);
  EXPECT_NE(path.find("Falcon512/Emulated/V2Params/Plan.lean"),
            std::string::npos)
      << path;
  // The modules whose text does not depend on the forms, at the Falcon
  // frontend's interpretation.
  check_v2_modules(root, meta, sp, true, true);
  EXPECT_EQ(sp.interp_desc, ".two .gf128 .gold2 .falcon");
  const std::string plan = slurp(path);
  auto count = [&](const std::string &what) {
    size_t n = 0;
    for (size_t at = plan.find(what); at != std::string::npos;
         at = plan.find(what, at + 1))
      ++n;
    return n;
  };
  size_t batches = 0;
  for (size_t d = 0; d < c->num_domains(); ++d) {
    const V2DomainRecord r = c->compiled_domain(d).v2_record();
    EXPECT_TRUE(r.eval.on && r.single.on);
    for (const auto &b : r.batches) {
      ++batches;
      EXPECT_EQ(compiler::v2_batch_unsupported(c->domain(d).name, b), "");
      EXPECT_TRUE(b.selector_free && b.linear_terminal) << b.name;
      EXPECT_EQ(b.parts, 1u);
      std::string q;
      for (const auto &[cls, ops] : b.monomials) {
        q += cls == 1 ? "+" : cls == -1 ? "-" : "+c*";
        for (size_t i = 0; i < ops.size(); ++i)
          q += (i ? "*x" : "x") + std::to_string(ops[i]);
      }
      std::printf("GH_V2_BATCH config=falcon-emulated profile=%s domain=%s "
                  "batch=%s operands=%zu degree=%zu rounds=%zu width=%zu "
                  "parts=%zu bit_phase_rounds=%zu pads=%zu pad_input=%zu "
                  "pad_start=%zu "
                  "skip_pads=%zu round_pads=%zu terminal_pad=%zu d_pad=%zu "
                  "top_pad=%zu top_pads=%zu bit_pads=%zu relation=%s\n",
                  P::kId, c->domain(d).name.c_str(), b.name.c_str(),
                  b.operands, b.degree, b.rounds, b.width, b.parts,
                  b.bit_phase_rounds, b.pads, b.pad_input, b.pad_start,
                  b.skip_pads,
                  b.round_pads, b.terminal_pad, b.d_pad, b.top_pad, b.top_pads,
                  b.bit_pads, q.c_str());
    }
  }
  // The hash kernel, the magnitudes' products and the Boolean checks.
  EXPECT_EQ(batches, 3u);
  EXPECT_EQ(count("selectorFree := true"), batches);
  EXPECT_EQ(count("terminal := .linear { operands := "), batches);
  EXPECT_EQ(count("padStart := "), batches + c->num_domains());
  EXPECT_EQ(count("charges := ["), batches);
  EXPECT_EQ(count("openingTest := .eval { "), c->num_domains());
  EXPECT_EQ(count("subfieldRows := true"), c->num_domains());
  EXPECT_EQ(count("subfieldRows := "), c->num_domains());
  EXPECT_EQ(count("gkrForm := .singleHand { "), c->num_domains());
  EXPECT_EQ(count("exact := "), 0u);
  EXPECT_EQ(count(root), 0u);
}

// The Falcon-512 emulated proof of possession with the MAC's odd side ended
// by modular masking, at profile P: it proves and verifies, and its export
// writes every module; the program states the tail of its one MAC
// (program_testing.h's expect_modular_tails), whose H predicate mac.H the
// realization names, whatever the tail.
template <class P>
void exports_modular() {
  static_assert(P::kFormat.mac_modular_tail);
  using S = Falcon512;
  const Instance in = bench_instance<S>();
  const Env<P> env;
  FalconEmulatedSystem<P, S> t(env, in.msg.size());
  const auto c = t.compile();
  {
    const auto prep = c->prepare(t.statement(in.hhat));
    SecureRandomEngine rng;
    const auto proof = prep.prove(t.witness(in.nonce, in.msg, in.s2), rng);
    EXPECT_TRUE(prep.verify(proof));
    std::printf("GH_V2_EXPORT profile=%s config=falcon-emulated "
                "proof_bytes=%zu\n",
                P::kId, proof.size());
    // The exported system's proof layout.
    expect_proof_layout(*c, prep, t.witness(in.nonce, in.msg, in.s2),
                        typename Env<P>::Sys::ProveOptions{});
  }
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", scratch_dir() + "gh_v2_export") + "/" +
      P::kId;
  compiler::ExportMeta meta{std::string(S::kTag) + "-emulated", P::kId,
                            env_or("GH_V2_EXPORT_COMMIT", "test"),
                            env_or("GH_V2_EXPORT_RUN", "test"),
                            in.msg.size()};
  meta.lean_name = "Falcon512.Emulated." + std::string(P::kLeanParamSet);
  std::filesystem::remove_all(
      std::filesystem::path(compiler::lean_plan_file(root, meta))
          .parent_path());
  compiler::SystemPlan sp;
  const std::string path = write_plan(*c, root, meta, {}, &sp);
  std::printf("GH_V2_EXPORT profile=%s config=falcon-emulated plan=%s\n",
              P::kId, path.substr(root.size() + 1).c_str());
  check_v2_modules(root, meta, sp, true, true);
  const ir::Program &p = c->program();
  EXPECT_TRUE(p.unmodeled.empty());
  EXPECT_EQ(expect_modular_tails(p), 1u);
  // The site's completeness steps: the rows, the carries' Boolean predicate
  // and the named H predicate.
  EXPECT_EQ(expect_modular_steps(*c), 3u);
  size_t h = p.predicates.size();
  for (size_t i = 0; i < p.predicates.size(); ++i)
    if (p.predicates[i].name == "mac.H") h = i;
  ASSERT_LT(h, p.predicates.size());
  for (const ir::Predicate &q : p.predicates)
    if (q.body == ir::Predicate::kCross) EXPECT_EQ(size_t(q.mac.h_predicate), h);
  const std::string program =
      slurp((std::filesystem::path(path).parent_path() / "Program.lean")
                .string());
  EXPECT_NE(program.find(", hPredicate := some " + std::to_string(h) +
                         ", chunks := "),
            std::string::npos);
  EXPECT_NE(program.find(", tail := .modular { accMax := "),
            std::string::npos);
  EXPECT_EQ(program.find(root), std::string::npos);
}
TEST_F(FalconV2Stage, ExportStageATail) {
  exports_modular<param_sets::V2StageATail>();
}
TEST_F(FalconV2Stage, ExportFullV2) {
  exports_modular<param_sets::V2ExportTargets>();
}
TEST_F(FalconV2Stage, ExportFullV2OwnTarget) {
  exports_modular<param_sets::V2Params>();
}
// The same at the quantum profile (V2QParams itself).
TEST_F(FalconV2Stage, ExportFullV2Q) {
  exports_modular<param_sets::V2QParams>();
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::falcon::emulated
