// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the export of the round target's strengthenings (compiler/
// round_target.h: a phase's grind; compiler/mac.h: independent MAC keys)
// on the stage A format (examples/shared/v2_stage_profiles.h), on the
// ML-DSA-44 emulated proof of possession.
//
//   OwnTarget  V2StageAStrength: at the application's own target the
//              lookup phase is ground (the plan's phaseGrinds), and the MAC
//              takes independent chunk keys: its key is a challenge of its
//              chunks' count whose value the MAC's convolution and circuit
//              read, and the program has no powers value. The grind adds
//              no challenge, value, message or predicate to the program of
//              the statement at the export's targets. The system exports.

#include "gordiehowe/examples/mldsa/mldsa_emulated_fixture.h"

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>

#include <unistd.h>

#include "gordiehowe/compiler/compiled_domain.h"
#include "gordiehowe/compiler/v2_export.h"
#include "gordiehowe/examples/shared/proof_layout_testing.h"
#include "gordiehowe/examples/shared/v2_stage_profiles.h"
#include "gordiehowe/tests/scratch_dir.h"

namespace proofs::gordiehowe::examples::mldsa::emulated {
namespace {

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

size_t count(const std::string &text, const std::string &what) {
  size_t n = 0;
  for (size_t at = text.find(what); at != std::string::npos;
       at = text.find(what, at + 1))
    ++n;
  return n;
}

// The challenge NAME of program P, by index.
size_t challenge(const ir::Program &p, const std::string &name) {
  for (size_t j = 0; j < p.challenges.size(); ++j)
    if (p.challenges[j].name == name) return j;
  ADD_FAILURE() << "no challenge " << name;
  return 0;
}

// What a grind must not add: the committed and late values, the messages,
// the predicates and the tables of P.
struct Counts {
  size_t priv = 0, late = 0, messages = 0, predicates = 0, tables = 0;
  bool operator==(const Counts &) const = default;
};
Counts counts(const ir::Program &p) {
  Counts c;
  for (const ir::Value &v : p.values) {
    c.priv += v.kind == ir::Value::kPriv;
    c.late += v.kind == ir::Value::kLate;
  }
  c.messages = p.messages.size();
  c.predicates = p.predicates.size();
  c.tables = p.tables.size();
  return c;
}

// The stage A statement's MAC keys are independent, the V2 formats' key
// form: the key a challenge of the chunks' count, no powers value.
TEST(V2StageStrength, IndependentMacKeys) {
  support::with_export_system<param_sets::V2StageA>(
      [](const auto &c, size_t msg, size_t ctx) {
        const compiler::ExportMeta meta{"mldsa-emulated",
                                        param_sets::V2StageA::kId, "test",
                                        "test", msg, ctx};
        const std::string program = compiler::export_lean_program(c, meta);
        const std::string plan = compiler::export_lean_plan(c, meta);
        EXPECT_EQ(count(program, "mac.powers"), 0u);
        EXPECT_EQ(count(plan, "strengthened"), 0u);
        EXPECT_EQ(count(plan, "phaseGrinds"), c.phase_grinds().empty() ? 0u : 1u);
        EXPECT_EQ(count(plan, "keys := .independent"), 1u);
        EXPECT_EQ(count(program, ", keys := .independent, "), 1u);
        return 0;
      });
}

TEST(V2StageStrength, OwnTarget) {
  using P = param_sets::V2StageAStrength;
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", scratch_dir() + "gh_v2_export");
  std::filesystem::remove_all(root + "/" + P::kId);
  const std::string commit = env_or("GH_V2_EXPORT_COMMIT", "test");
  const std::string run = env_or("GH_V2_EXPORT_RUN", "test");
  // The native statement's full export at P, the embedding claims' source,
  // staged until this export is written.
  const mldsa::support::StagedNativeExport source = mldsa::support::export_native_staged<P>(
      scratch_dir() + "gh_v2_native_staging_" + P::kId + "_" + std::to_string(::getpid()),
      commit, run);
  const ir::Program plain_program =
      support::with_export_system<param_sets::V2StageA>(
          [](const auto &c, size_t, size_t) { return c.program(); });
  const Counts plain = counts(plain_program);
  compiler::ExportMeta meta;
  compiler::SystemPlan sp;
  std::string path;
  support::with_export_system<P>([&](const auto &c, size_t msg, size_t ctx) {
    const ir::Program &p = c.program();
    EXPECT_TRUE(p.unmodeled.empty());
    // A phase is ground.
    EXPECT_FALSE(c.phase_grinds().empty());
    for (const auto &[k, w] : c.phase_grinds())
      std::printf("GH_V2_STRENGTH phase %zu ground %u bits\n", k, w);
    // The MAC's keys are independent: its key is a challenge of its chunks'
    // count, drawn from the whole field, of the realization's role; the
    // program has no powers value, and the MAC's realization says so.
    bool independent = false;
    for (size_t d = 0; d < c.num_domains(); ++d)
      for (const auto &mk : c.compiled_domain(d).plan().mac_keys)
        independent = independent || mk.independent;
    EXPECT_TRUE(independent);
    const size_t beta = challenge(p, "mac.beta");
    size_t crosses = 0, chunks = 0;
    for (const ir::Predicate &q : p.predicates) {
      if (q.body != ir::Predicate::kCross) continue;
      ++crosses;
      EXPECT_TRUE(q.mac.independent);
      EXPECT_EQ(size_t(q.mac.key), beta);
      chunks = q.mac.chunks;
    }
    EXPECT_EQ(crosses, 1u);
    EXPECT_EQ(p.challenges[beta].size, chunks);
    EXPECT_GT(chunks, 1u);
    EXPECT_EQ(p.challenges[beta].sampler, ir::Challenge::Sampler::kFull);
    EXPECT_EQ(p.challenges[beta].role, ir::Challenge::Role::kRealization);
    size_t beta_value = p.values.size(), beta_values = 0;
    for (size_t v = 0; v < p.values.size(); ++v) {
      EXPECT_NE(p.values[v].name, "mac.powers");
      if (p.values[v].kind == ir::Value::kChallenge && p.values[v].ref == beta) {
        beta_value = v;
        ++beta_values;
        EXPECT_EQ(p.values[v].size(), chunks);
      }
    }
    EXPECT_EQ(beta_values, 1u);
    // The MAC's convolution takes the key's value as its weights.
    size_t convs = 0;
    for (const ir::NamedOp &op : p.ops) {
      if (op.kind != ir::NamedOp::kMacConv) continue;
      ++convs;
      EXPECT_EQ(size_t(op.value), beta_value);
    }
    EXPECT_GE(convs, 1u);
    // Nothing committed, late, sent or checked is added.
    EXPECT_EQ(counts(p), plain);
    meta = compiler::ExportMeta{"mldsa-emulated", P::kId, commit, run, msg, ctx};
    meta.lean_name = "MLDSA44.Emulated." + std::string(P::kLeanParamSet);
    check_program(compiler::build_program(c, meta));
    // The export: every module; each domain's GKR export passes its check
    // (the MAC's family of domain H at the key's value), and the native
    // statement's hash domain is embedded.
    path = write_plan(c, root + "/" + P::kId, meta,
                      {{"mldsa-native", &source.program}}, &sp);
    const std::string program = slurp(compiler::lean_program_file(
        root + "/" + P::kId, meta));
    const std::string bs = std::to_string(beta);
    EXPECT_EQ(count(program, "{ name := \"mac.beta\", field := 1, phase := 1, "
                             "size := " + std::to_string(chunks) +
                             ", sampler := .full, role := .realization "),
              1u);
    EXPECT_EQ(count(program, "{ name := \"mac.beta\", domain := 1, shape := [" +
                             std::to_string(chunks) + "], kind := .challenge " +
                             bs + ", type := .field, phase := 1, role := "
                             ".realization "),
              1u);
    EXPECT_EQ(count(program, ", key := " + bs + ", keys := .independent, "), 1u);
    EXPECT_EQ(count(program, "mac.powers"), 0u);
    EXPECT_EQ(count(program, ".macConv " + std::to_string(beta_value) + " "),
              convs);
    return 0;
  });
  source.place(root + "/" + P::kId);
  std::printf("GH_V2_EXPORT profile=%s plan=%s\n", P::kId,
              path.substr(root.size() + 1).c_str());
  check_v2_modules(root + "/" + P::kId, meta, sp, true, true);
  const std::string plan = slurp(path);
  EXPECT_EQ(count(plan, "keys := .independent"), 1u);
  EXPECT_EQ(count(plan, "strengthened"), 0u);
  EXPECT_EQ(count(plan, "phaseGrinds := ["), 1u);
}

// The whole V2 format at the application's own target: OwnTarget's ground
// phase with the seal and the MAC's tail by modular masking. The export
// writes every module; the program has the modular tail of its one MAC,
// whose record the program's own records bear out
// (program_testing.h's expect_modular_tails). At P's directory of
// GH_V2_EXPORT_DIR, or a temporary directory.
template <class P>
void full_format() {
  static_assert(P::kFormat.mac_modular_tail && P::kFormat.seal);
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", scratch_dir() + "gh_v2_export");
  // The profile's root also holds the other applications' exports at the
  // profile: only this application's files are replaced.
  std::filesystem::remove_all(root + "/" + P::kId +
                              "/GordieHoweCerts/Generated/MLDSA44");
  const std::string commit = env_or("GH_V2_EXPORT_COMMIT", "test");
  const std::string run = env_or("GH_V2_EXPORT_RUN", "test");
  // The native statement's full export at P, the embedding claims' source,
  // staged until this export is written.
  const mldsa::support::StagedNativeExport source = mldsa::support::export_native_staged<P>(
      scratch_dir() + "gh_v2_native_staging_" + P::kId + "_" + std::to_string(::getpid()),
      commit, run);
  compiler::ExportMeta meta;
  compiler::SystemPlan sp;
  std::string path;
  support::with_export_system<P>([&](const auto &c, size_t msg, size_t ctx) {
    const ir::Program &p = c.program();
    EXPECT_TRUE(p.unmodeled.empty());
    EXPECT_FALSE(c.phase_grinds().empty());
    EXPECT_EQ(expect_modular_tails(p), 1u);
    EXPECT_EQ(expect_modular_steps(c), 2u);
    meta = compiler::ExportMeta{"mldsa-emulated", P::kId, commit, run, msg, ctx};
    meta.lean_name = "MLDSA44.Emulated." + std::string(P::kLeanParamSet);
    check_program(compiler::build_program(c, meta));
    path = write_plan(c, root + "/" + P::kId, meta,
                      {{"mldsa-native", &source.program}}, &sp);
    const std::string program = slurp(compiler::lean_program_file(
        root + "/" + P::kId, meta));
    EXPECT_EQ(count(program, ", keys := .independent, "), 1u);
    EXPECT_EQ(count(program, "tail := .modular { accMax := "), 1u);
    return 0;
  });
  source.place(root + "/" + P::kId);
  std::printf("GH_V2_EXPORT profile=%s plan=%s\n", P::kId,
              path.substr(root.size() + 1).c_str());
  check_v2_modules(root + "/" + P::kId, meta, sp, true, true);
  const std::string plan = slurp(path);
  EXPECT_EQ(count(plan, "strengthened"), 0u);
  EXPECT_EQ(count(plan, "phaseGrinds := ["), 1u);
  EXPECT_EQ(count(plan, "tail := .modular,"), 1u);
  EXPECT_EQ(count(plan, "sealing := .sealed { "), 1u);
}
TEST(V2StageStrength, FullFormat) { full_format<param_sets::V2Params>(); }
// The same at the quantum profile, whose native statement (the embedding
// source) draws its odd domain's zerocheck point by coordinates.
TEST(V2StageStrength, FullFormatV2Q) { full_format<param_sets::V2QParams>(); }

// The proof layout of the exported statement at a shipped V2 profile P
// (examples/shared/proof_layout_testing.h), on the benchmark example.
template <class P>
void full_format_layout() {
  const Fixture<P> f;
  expect_proof_layout(*f.c, f.c->prepare(f.statement()), f.witness(),
                      typename Fixture<P>::Sys::ProveOptions{});
}
TEST(V2StageStrength, FullFormatLayout) {
  full_format_layout<param_sets::V2Params>();
}
TEST(V2StageStrength, FullFormatLayoutV2Q) {
  full_format_layout<param_sets::V2QParams>();
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::mldsa::emulated
