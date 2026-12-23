// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the export of a gadget's second draw (the round target's,
// compiler/round_target.h) on the stage A format
// (examples/shared/v2_stage_profiles.h), on the ML-DSA-44 emulated proof of
// possession.
//
//   Lookup2    V2StageALookup2: the lookup challenge of domain A is drawn
//              twice and nothing else is strengthened. The system exports:
//              the second copy is the redraw's challenge and its
//              challenge value under the first copy's owner, the program's
//              pairing of the two (redraws), a second weights block per
//              table and a second LogUp entry per group at the redraw, and
//              the plan's record; no committed value, late value, message
//              or predicate more than the system without the second draw.
//   OwnTarget  V2StageAStrength: at the application's own target the
//              selection and memory challenges of domain H are drawn twice
//              as well (source challenges, paired in the program's
//              redraws), and the MAC takes independent chunk keys: its key
//              is a challenge of its chunks' count whose value the MAC's
//              convolution and circuit read, and the program has no powers
//              value. The system exports.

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

// The redraw C2 of challenge C in P is another challenge of C's field,
// phase, sampler, size, role and owner, and is not itself drawn again.
void expect_redraw(const ir::Program &p, size_t c, size_t c2) {
  const ir::Challenge &a = p.challenges.at(c), &b = p.challenges.at(c2);
  EXPECT_NE(c, c2);
  EXPECT_EQ(a.field, b.field);
  EXPECT_EQ(a.phase, b.phase);
  EXPECT_EQ(a.size, 1u);
  EXPECT_EQ(b.size, 1u);
  EXPECT_EQ(a.sampler, b.sampler);
  EXPECT_EQ(a.tmax, b.tmax);
  EXPECT_EQ(a.role, b.role);
  EXPECT_EQ(a.owner, b.owner);
  for (const auto &[x, y] : p.redraws) {
    EXPECT_NE(size_t(x), c2);
    if (size_t(y) == c2) EXPECT_EQ(size_t(x), c);
  }
  // Each has one challenge value, in its field.
  for (size_t j : {c, c2}) {
    size_t values = 0;
    for (const ir::Value &v : p.values)
      if (v.kind == ir::Value::kChallenge && v.ref == j) ++values;
    EXPECT_EQ(values, 1u) << p.challenges[j].name;
  }
}

// What a second draw must not add: the committed and late values, the
// messages and the predicates of P.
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

TEST(V2StageStrength, Lookup2) {
  using P = param_sets::V2StageALookup2;
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", ::testing::TempDir() + "gh_v2_export");
  std::filesystem::remove_all(root + "/" + P::kId);
  const std::string commit = env_or("GH_V2_EXPORT_COMMIT", "test");
  const std::string run = env_or("GH_V2_EXPORT_RUN", "test");
  // The native statement's full export at P, the embedding claims' source,
  // staged until this export is written.
  const mldsa::support::StagedNativeExport source = mldsa::support::export_native_staged<P>(
      ::testing::TempDir() + "gh_v2_native_staging_" + P::kId + "_" + std::to_string(::getpid()),
      commit, run);
  EXPECT_TRUE(source.program.redraws.empty());
  // The same statement without the second draw.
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
    // One gadget drawn twice: the lookup of domain A.
    EXPECT_EQ(c.records().strengthened.size(), 1u);
    if (c.records().strengthened.size() != 1 || p.redraws.size() != 1) {
      ADD_FAILURE() << p.redraws.size() << " redraws";
      return 0;
    }
    EXPECT_EQ(c.records().strengthened[0].gadget, "alpha:A");
    for (size_t d = 0; d < c.num_domains(); ++d)
      for (const auto &mk : c.compiled_domain(d).plan().mac_keys)
        EXPECT_TRUE(mk.independent);
    const size_t a = challenge(p, "alpha:A"), a2 = challenge(p, "alpha:A#2");
    EXPECT_EQ(size_t(p.redraws[0].first), a);
    EXPECT_EQ(size_t(p.redraws[0].second), a2);
    expect_redraw(p, a, a2);
    EXPECT_EQ(p.challenges[a].sampler, ir::Challenge::Sampler::kMinusRange);
    EXPECT_EQ(p.challenges[a].role, ir::Challenge::Role::kRealization);
    // Every table of the challenge has, per group, the entry at the
    // challenge and the entry at the redraw, in the challenge's domain; and
    // per hosting circuit the weights at each.
    size_t groups = 0;
    for (size_t t = 0; t < p.tables.size(); ++t) {
      EXPECT_EQ(size_t(p.tables[t].alpha), a);
      for (size_t g = 0; g < p.tables[t].groups.size(); ++g, ++groups) {
        size_t first = 0, second = 0;
        for (const auto &[r, di] : p.realization_circuits) {
          if (r.kind != ir::RealRef::kLogup || size_t(r.a) != t ||
              size_t(r.b) != g)
            continue;
          EXPECT_EQ(di, p.tables[t].domain);
          first += r.redraw == ir::kNone;
          second += size_t(r.redraw) == a2;
        }
        EXPECT_EQ(first, 1u);
        EXPECT_EQ(second, 1u);
      }
      size_t w1 = 0, w2 = 0;
      for (const ir::Circuit &circ : p.circuits)
        for (const ir::InputBlock &in : circ.inputs) {
          if (in.kind != ir::InputBlock::kRealizationPub ||
              in.real.kind != ir::RealRef::kWeights || size_t(in.real.a) != t)
            continue;
          w1 += in.real.redraw == ir::kNone;
          w2 += size_t(in.real.redraw) == a2;
        }
      EXPECT_EQ(w1, 1u);
      EXPECT_EQ(w2, 1u);
    }
    EXPECT_GE(groups, 2u);
    // Nothing the prover chooses, sends or is asked is added.
    EXPECT_EQ(counts(p), plain);
    meta = compiler::ExportMeta{"mldsa-emulated", P::kId, commit, run, msg, ctx};
    meta.lean_name = "MLDSA44.Emulated." + std::string(P::kLeanParamSet);
    check_program(compiler::build_program(c, meta));
    // The export: every module, and each domain's GKR export passes its
    // check (the second copy's lookup entries among domain A's).
    path = write_plan(c, root + "/" + P::kId, meta,
                      {{"mldsa-native", &source.program}}, &sp);
    const std::string as = std::to_string(a), a2s = std::to_string(a2);
    const std::string program = slurp(compiler::lean_program_file(
        root + "/" + P::kId, meta));
    // The program's last list pairs the challenge with its redraw; the
    // sealing follows.
    EXPECT_NE(program.find(",\n    redraws := [(" + as + ", " + a2s +
                           ")],\n    sealing := .unsealed }\n\nend "),
              std::string::npos);
    // Each group's entry in its hosting circuit and in the realization
    // circuits' list, at the challenge and at the redraw.
    EXPECT_EQ(count(program, "(.logup "), 4 * groups);
    EXPECT_EQ(count(program, " (some " + a2s + ")), 0)"), groups);
    EXPECT_EQ(count(program, " (some " + a2s + "))"),
              2 * groups + p.tables.size());
    EXPECT_EQ(count(program, ".realizationPub (.weights "),
              2 * p.tables.size());
    EXPECT_EQ(count(program, "logupAt") + count(program, "weightsAt"), 0u);
    EXPECT_EQ(count(program, "{ name := \"alpha:A#2\", field := "), 1u);
    EXPECT_EQ(count(program, "{ name := \"alpha:A#2\", domain := 0, shape := "
                             "[1], kind := .challenge " + a2s),
              1u);
    return 0;
  });
  source.place(root + "/" + P::kId);
  std::printf("GH_V2_EXPORT profile=%s plan=%s\n", P::kId,
              path.substr(root.size() + 1).c_str());
  check_v2_modules(root + "/" + P::kId, meta, sp, true, true);
  const std::string plan = slurp(path);
  EXPECT_EQ(count(plan, "strengthened := [{ gadget := \"alpha:A\",\n"), 1u);
  EXPECT_EQ(count(plan, "redraws := [(\"alpha:A\", \"alpha:A#2\")] }]"), 1u);
  EXPECT_EQ(count(plan, "strengthened := "), 1u);
  for (const char *field : {"copies := ", "excluded := ", "excludedBound"})
    EXPECT_EQ(count(plan, field), 0u) << field;
  EXPECT_EQ(count(plan, "keys := .independent"), 1u);
  EXPECT_EQ(count(plan, root), 0u);
}

// The stage A statement has no second draw: no redraw and none of its
// forms in the text. Its MAC's keys are independent, the V2 formats' key
// form: the key a challenge of the chunks' count, no powers value.
TEST(V2StageStrength, NoSecondDraw) {
  support::with_export_system<param_sets::V2StageA>(
      [](const auto &c, size_t msg, size_t ctx) {
        const compiler::ExportMeta meta{"mldsa-emulated",
                                        param_sets::V2StageA::kId, "test",
                                        "test", msg, ctx};
        EXPECT_TRUE(c.program().redraws.empty());
        const std::string program = compiler::export_lean_program(c, meta);
        const std::string plan = compiler::export_lean_plan(c, meta);
        for (const char *what : {"(some ", "mac.powers"})
          EXPECT_EQ(count(program, what), 0u) << what;
        EXPECT_EQ(count(program, ",\n    redraws := [],\n"), 1u);
        EXPECT_EQ(count(plan, "strengthened"), 0u);
        EXPECT_EQ(count(plan, "keys := .independent"), 1u);
        EXPECT_EQ(count(program, ", keys := .independent, "), 1u);
        for (const ir::Challenge &ch : c.program().challenges)
          EXPECT_EQ(ch.name.find('#'), std::string::npos) << ch.name;
        return 0;
      });
}

TEST(V2StageStrength, OwnTarget) {
  using P = param_sets::V2StageAStrength;
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", ::testing::TempDir() + "gh_v2_export");
  std::filesystem::remove_all(root + "/" + P::kId);
  const std::string commit = env_or("GH_V2_EXPORT_COMMIT", "test");
  const std::string run = env_or("GH_V2_EXPORT_RUN", "test");
  // The native statement's full export at P, the embedding claims' source,
  // staged until this export is written.
  const mldsa::support::StagedNativeExport source = mldsa::support::export_native_staged<P>(
      ::testing::TempDir() + "gh_v2_native_staging_" + P::kId + "_" + std::to_string(::getpid()),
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
    // The lookup of domain A and the selection and the memory of domain H.
    EXPECT_EQ(c.records().strengthened.size(), 3u);
    EXPECT_EQ(p.redraws.size(), 3u);
    const size_t a = challenge(p, "alpha:A"), a2 = challenge(p, "alpha:A#2");
    expect_redraw(p, a, a2);
    for (const char *g : {"h2c.sample.select", "h2c.sample.mem"}) {
      const size_t d = challenge(p, std::string(g) + ".delta");
      const size_t d2 = challenge(p, std::string(g) + "#2.delta");
      expect_redraw(p, d, d2);
      // A source challenge drawn from the whole field, no table's.
      EXPECT_EQ(p.challenges[d2].role, ir::Challenge::Role::kSource);
      EXPECT_EQ(p.challenges[d2].sampler, ir::Challenge::Sampler::kFull);
      for (const ir::Table &t : p.tables) EXPECT_NE(size_t(t.alpha), d2);
      EXPECT_NE(std::find(p.redraws.begin(), p.redraws.end(),
                          std::make_pair(ir::Id(d), ir::Id(d2))),
                p.redraws.end());
    }
    for (const auto &[x, y] : p.redraws)
      std::printf("GH_V2_STRENGTH redraw %s -> %s\n",
                  p.challenges.at(x).name.c_str(),
                  p.challenges.at(y).name.c_str());
    // The second copies leave their gadgets' first copies in the forms of
    // the statement without them.
    EXPECT_GE(expect_first_copies_unchanged(
                  plain_program, p, {"h2c.sample.select", "h2c.sample.mem"}),
              2u);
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
    // Nothing committed, late or sent is added; the second copies of the
    // two source gadgets are predicates of their own.
    const Counts own = counts(p);
    EXPECT_EQ(own.priv, plain.priv);
    EXPECT_EQ(own.late, plain.late);
    EXPECT_EQ(own.messages, plain.messages);
    EXPECT_EQ(own.tables, plain.tables);
    EXPECT_GT(own.predicates, plain.predicates);
    std::printf("GH_V2_STRENGTH predicates %zu (without the second draws "
                "%zu)\n",
                own.predicates, plain.predicates);
    meta = compiler::ExportMeta{"mldsa-emulated", P::kId, commit, run, msg, ctx};
    meta.lean_name = "MLDSA44.Emulated." + std::string(P::kLeanParamSet);
    check_program(compiler::build_program(c, meta));
    // The export: every module; each domain's GKR export passes its check
    // (the second lookup entries of domain A, the MAC's family of domain H
    // at the key's value), and the native statement's hash domain is
    // embedded with its second copies' shared expressions.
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
    EXPECT_EQ(count(program, "redraws := [("), 1u);
    return 0;
  });
  source.place(root + "/" + P::kId);
  std::printf("GH_V2_EXPORT profile=%s plan=%s\n", P::kId,
              path.substr(root.size() + 1).c_str());
  check_v2_modules(root + "/" + P::kId, meta, sp, true, true);
  const std::string plan = slurp(path);
  EXPECT_EQ(count(plan, "keys := .independent"), 1u);
  EXPECT_EQ(count(plan, "strengthened := "), 2u);
  EXPECT_EQ(count(plan, "redraws := [(\"h2c.sample.select.delta\", "
                        "\"h2c.sample.select#2.delta\")]"),
            1u);
  EXPECT_EQ(count(plan, "redraws := [(\"h2c.sample.mem.delta\", "
                        "\"h2c.sample.mem#2.delta\")]"),
            1u);
  EXPECT_EQ(count(plan, "redraws := [(\"alpha:A\", \"alpha:A#2\")]"), 1u);
}

// The whole V2 format at the application's own target: the second draws of
// OwnTarget with the seal and the MAC's tail by modular masking. The
// export writes every module; the program has OwnTarget's three second
// draws and the modular tail of its one MAC, whose record the program's
// own records bear out (program_testing.h's expect_modular_tails). The
// range messages are written before the second draws. At P's directory of
// GH_V2_EXPORT_DIR, or a temporary directory.
template <class P>
void full_format() {
  static_assert(P::kFormat.mac_modular_tail && P::kFormat.seal);
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", ::testing::TempDir() + "gh_v2_export");
  // The profile's root also holds the other applications' exports at the
  // profile: only this application's files are replaced.
  std::filesystem::remove_all(root + "/" + P::kId +
                              "/GordieHoweCerts/Generated/MLDSA44");
  const std::string commit = env_or("GH_V2_EXPORT_COMMIT", "test");
  const std::string run = env_or("GH_V2_EXPORT_RUN", "test");
  // The native statement's full export at P, the embedding claims' source,
  // staged until this export is written.
  const mldsa::support::StagedNativeExport source = mldsa::support::export_native_staged<P>(
      ::testing::TempDir() + "gh_v2_native_staging_" + P::kId + "_" + std::to_string(::getpid()),
      commit, run);
  compiler::ExportMeta meta;
  compiler::SystemPlan sp;
  std::string path;
  support::with_export_system<P>([&](const auto &c, size_t msg, size_t ctx) {
    const ir::Program &p = c.program();
    EXPECT_TRUE(p.unmodeled.empty());
    EXPECT_EQ(c.records().strengthened.size(), 3u);
    EXPECT_EQ(p.redraws.size(), 3u);
    expect_redraw(p, challenge(p, "alpha:A"), challenge(p, "alpha:A#2"));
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
    const size_t ranges = program.find("\n    rangeMessages := [{ name := ");
    const size_t redraws = program.find("\n    redraws := [(");
    EXPECT_NE(ranges, std::string::npos);
    EXPECT_NE(redraws, std::string::npos);
    EXPECT_LT(ranges, redraws);
    return 0;
  });
  source.place(root + "/" + P::kId);
  std::printf("GH_V2_EXPORT profile=%s plan=%s\n", P::kId,
              path.substr(root.size() + 1).c_str());
  check_v2_modules(root + "/" + P::kId, meta, sp, true, true);
  const std::string plan = slurp(path);
  EXPECT_EQ(count(plan, "strengthened := "), 2u);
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
