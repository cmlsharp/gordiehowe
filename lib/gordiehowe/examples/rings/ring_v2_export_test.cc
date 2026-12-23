// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the private rings' exports at the V2 parameters, into the
// directory GH_V2_EXPORT_DIR names (or a temporary one), in
// <profile id>-ring/, with the provenance GH_V2_EXPORT_COMMIT and
// GH_V2_EXPORT_RUN (scripts/export_application.py's V2_STEPS):
//   RingV2Export.MLDSA44{V2,V2Q}    both ML-DSA-44 rings (ring_sources.h's
//                                   export_rings) with their names
//                                   (mldsa_ring_names), their ring-owned
//                                   sources, and the native single-signature
//                                   export where the native ring holds it
//   RingV2Export.Falcon512{V2,V2Q}  both Falcon-512 rings, sealed with
//                                   canonical columns, with their names
//                                   (falcon_ring_names)
//   RingV2Export.Layouts{V2,V2Q}    the four rings prove, verify and have
//                                   their proof layouts
//                                   (proof_layout_testing.h)
// and the embedding sources (ring_sources.h):
//   RingSources.PublishedShared     at the published profiles every source
//                                   is the single-signature program
//   RingSources.SharedNativeAtV2    the native ring's source at V2 is the
//                                   native single-signature program, byte
//                                   for byte
//   RingSources.FalconProfilesFollowFormat
//                                   both Falcon-512 rings' compile
//                                   profiles are the parameter set's
//                                   proof format at every profile

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <string>
#include <type_traits>
#include <vector>

#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/realized_program.h"
#include "gordiehowe/compiler/realized_program_io.h"
#include "gordiehowe/examples/rings/falcon_ring_testing.h"
#include "gordiehowe/examples/rings/ring_sources.h"
#include "gordiehowe/examples/shared/proof_layout_testing.h"
#include "params/param_sets.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::examples {
namespace {

namespace fs = std::filesystem;

constexpr size_t kRingSize = 64;

std::string env_or(const char *name, const std::string &fallback) {
  const char *x = std::getenv(name);
  return x != nullptr && *x != 0 ? std::string(x) : fallback;
}
// The root of profile P's ring exports.
template <class P>
std::string ring_root() {
  return env_or("GH_V2_EXPORT_DIR", ::testing::TempDir() + "gh_v2_export") + "/" +
         P::kId + "-ring";
}
std::string commit() { return env_or("GH_V2_EXPORT_COMMIT", "test"); }
std::string run_id() { return env_or("GH_V2_EXPORT_RUN", "test"); }

// The names in PROGRAM of a redraw's second copy (`#2`): its predicates',
// values' and challenges'.
std::vector<std::string> second_copies(const ir::Program &program) {
  std::vector<std::string> found;
  auto look = [&](const std::string &name) {
    if (name.find("#2") != std::string::npos) found.push_back(name);
  };
  for (const auto &q : program.predicates) look(q.name);
  for (const auto &c : program.challenges) look(c.name);
  return found;
}

// The modules of a full export at the Lean name LEAN_NAME below ROOT.
void expect_full_export(const std::string &root, const std::string &config,
                        const std::string &profile, const std::string &lean_name) {
  compiler::ExportMeta meta{config, profile, "", "", 0, 0};
  meta.lean_name = lean_name;
  for (const char *leaf : {"Plan", "Program", "Params", "Shapes", "ShapesCheck",
                           "ShapeFacts", "SourceRoles", "SourceRoleFacts"})
    EXPECT_TRUE(fs::exists(root + "/" + compiler::lean_module_path(meta, leaf) + ".lean"))
        << lean_name << " " << leaf;
}

// Both ML-DSA-44 rings at P, with the sources' expected Lean names (empty:
// the single-signature export's) and whether the native ring redraws
// SampleInBall's deltas (NATIVE_REDRAWS).
template <class P>
void mldsa_rings(const std::string &native, const std::string &carrier_native,
                 const std::string &carrier_emulated, bool native_redraws) {
  using mldsa::export_rings;
  const std::string root = ring_root<P>();
  fs::create_directories(root);
  const mldsa::RingExport x = export_rings<P>(root, commit(), run_id(), kRingSize);
  ASSERT_EQ(x.plans.size(), 2u);
  for (const auto &plan : x.plans)
    std::printf("GH_V2_EXPORT profile=%s plan=%s\n", P::kId,
                plan.substr(root.size() + 1).c_str());
  EXPECT_NE(x.plans[0].find("MLDSA44/Ring/Native/" + std::string(P::kLeanParamSet) +
                            "/Plan.lean"),
            std::string::npos);
  EXPECT_NE(x.plans[1].find("MLDSA44/Ring/Carrier/" + std::string(P::kLeanParamSet) +
                            "/Plan.lean"),
            std::string::npos);
  // Every source is at its ring's policy: its second copies (`#2`) are
  // the ring's own, so an embedding holds a `#2` predicate only where the
  // ring redraws it too (the native ring at V2), and a ring-owned source
  // has none.
  ASSERT_EQ(x.rings.size(), 2u);
  auto within = [](const ir::Program &source, const ir::Program &ring) {
    const std::vector<std::string> r = second_copies(ring);
    for (const std::string &name : second_copies(source))
      EXPECT_NE(std::find(r.begin(), r.end(), name), r.end()) << name;
  };
  within(x.native.program, x.rings[0]);
  within(x.carrier_native.program, x.rings[1]);
  within(x.carrier_emulated.program, x.rings[1]);
  for (const mldsa::RingSource *s : {&x.native, &x.carrier_native, &x.carrier_emulated})
    if (!s->lean_name.empty()) {
      EXPECT_TRUE(s->program.redraws.empty()) << s->lean_name;
      EXPECT_EQ(second_copies(s->program), std::vector<std::string>{}) << s->lean_name;
    }
  EXPECT_EQ(second_copies(x.rings[1]), std::vector<std::string>{});
  EXPECT_EQ(x.native.lean_name, native);
  EXPECT_EQ(x.carrier_native.lean_name, carrier_native);
  EXPECT_EQ(x.carrier_emulated.lean_name, carrier_emulated);
  // The ring-owned sources' full exports, with no figures; the rings state
  // theirs.
  for (const auto &[s, config] :
       {std::pair{&x.native, "mldsa-native"}, std::pair{&x.carrier_native, "mldsa-native"},
        std::pair{&x.carrier_emulated, "mldsa-emulated"}}) {
    if (s->lean_name.empty()) continue;
    expect_full_export(root, config, P::kId, s->lean_name);
    compiler::ExportMeta meta{config, P::kId, "", "", 0, 0};
    meta.lean_name = s->lean_name;
    EXPECT_FALSE(fs::exists(root + "/" + compiler::lean_module_path(meta, "Choices") + ".lean"))
        << s->lean_name;
  }
  for (const auto &plan : x.plans)
    EXPECT_TRUE(fs::exists(fs::path(plan).parent_path() / "Choices.lean")) << plan;
  // Each ring's names (mldsa_ring_names): the rows' vectors and matrix, the
  // embeddings' challenges' images, and the carrier's own fields. A ring that
  // redraws SampleInBall's deltas (the native ring at V2) takes the second
  // draw's extension, MldsaRingNSecondDrawNames, with the check leaf Redraws
  // in both check trees and the redraws' facts.
  EXPECT_EQ(!x.rings[0].redraws.empty(), native_redraws);
  EXPECT_TRUE(x.rings[1].redraws.empty());
  auto read = [](const fs::path &path) {
    std::ifstream in(path);
    return std::string((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
  };
  for (size_t i = 0; i < x.plans.size(); ++i) {
    const fs::path dir = fs::path(x.plans[i]).parent_path();
    const fs::path names = dir / "Names.lean";
    const std::string text = read(names);
    const bool redraws = !x.rings[i].redraws.empty();
    std::vector<std::string> parts = {
        std::string("instance names : GordieHowe.MLDSA44.Ring.MldsaRing") +
            (i ? "C" : redraws ? "NSecondDraw" : "N") + "Names Program.program where\n",
        "  rowA := Id.mat ![![", "  nativeChallenges := ⟨⟨",
        "@[shape_reads] theorem rowW_val : names.rowW = Id.vec !["};
    if (i == 1)
      parts.insert(parts.end(), {"  emulatedChallenges := ⟨⟨", "  rowQuot := Id.vec ![",
                                 "@[shape_reads] theorem signatureRelationQBase_val"});
    if (redraws)
      parts.insert(parts.end(), {"  sampleSelectDelta := ⟨", "  sampleMemDeltaCopy := ⟨"});
    for (const std::string &part : parts)
      EXPECT_NE(text.find(part), std::string::npos) << names << ": " << part;
    if (!redraws) EXPECT_EQ(text.find("sampleSelectDelta"), std::string::npos) << names;
    EXPECT_TRUE(fs::exists(dir / "PredicateRoles.lean")) << names;
    // The redraws' check leaf and facts.
    std::string rel = dir.string().substr(root.size() + 1);
    const std::string certs = "GordieHoweCerts/Generated/";
    ASSERT_EQ(rel.rfind(certs, 0), 0u) << rel;
    rel = rel.substr(certs.size());
    for (const char *tree : {"Kernel", "Native"}) {
      const fs::path leaf =
          fs::path(root) / "Check" / tree / "GordieHoweCheck" / rel / "Redraws.lean";
      EXPECT_EQ(fs::exists(leaf), redraws) << leaf;
      if (redraws)
        EXPECT_NE(read(leaf).find("theorem redrawsOk :\n    (Program.program.redraws == ["),
                  std::string::npos)
            << leaf;
    }
    const std::string facts = read(dir / "NameFacts.lean");
    EXPECT_EQ(facts.find("theorem redraws_eq : Program.program.redraws = [") !=
                  std::string::npos,
              redraws)
        << dir;
    if (redraws)
      for (const char *f : {"theorem redrawOf_sampleSelectDelta :",
                            "theorem redrawOf_sampleMemDelta :"})
        EXPECT_NE(facts.find(f), std::string::npos) << dir << ": " << f;
  }
  // A source the ring shares is the single-signature export, written here
  // too so that the root holds every module its rings import.
  if (native.empty()) {
    mldsa::support::export_plan<P>(root, commit(), run_id());
    expect_full_export(root, "mldsa-native", P::kId, "");
  }
}

TEST(RingV2Export, MLDSA44V2) {
  // At V2 the native ring's rounds are the native proof's; the carrier
  // takes the set's. The native ring redraws SampleInBall's deltas.
  mldsa_rings<param_sets::V2Params>("", "MLDSA44.Ring.Carrier.V2Params.NativeSource",
                                    "MLDSA44.Ring.Carrier.V2Params.EmulatedSource", true);
}
TEST(RingV2Export, MLDSA44V2Q) {
  // At V2Q the native proof redraws H's sampler (h2c.sample.mem#2); neither
  // ring does.
  mldsa_rings<param_sets::V2QParams>("MLDSA44.Ring.Native.V2QParams.NativeSource",
                                     "MLDSA44.Ring.Carrier.V2QParams.NativeSource",
                                     "MLDSA44.Ring.Carrier.V2QParams.EmulatedSource", false);
  EXPECT_NE(second_copies(mldsa::support::export_program<param_sets::V2QParams>()),
            std::vector<std::string>{});
}

template <class P>
void falcon_rings() {
  using falcon::Falcon512;
  using falcon::ring::FalconRingCarrierSystem;
  using falcon::ring::FalconRingNativeSystem;
  const std::string root = ring_root<P>();
  fs::create_directories(root);
  for (const std::string &plan :
       {falcon::ring::export_plan<P, FalconRingCarrierSystem<P, Falcon512>>(
            root, "falcon-ring-carrier", commit(), run_id(), kRingSize),
        falcon::ring::export_plan<P, FalconRingNativeSystem<P, Falcon512>>(
            root, "falcon-ring-native", commit(), run_id(), kRingSize)}) {
    std::printf("GH_V2_EXPORT profile=%s plan=%s\n", P::kId,
                plan.substr(root.size() + 1).c_str());
    EXPECT_NE(plan.find("Falcon512/Ring/"), std::string::npos);
    EXPECT_TRUE(fs::exists(fs::path(plan).parent_path() / "Choices.lean")) << plan;
    // The ring takes P's proof format: the seal and the canonical columns.
    std::ifstream in(plan);
    const std::string text((std::istreambuf_iterator<char>(in)),
                           std::istreambuf_iterator<char>());
    EXPECT_NE(text.find("sealing"), std::string::npos) << plan;
    EXPECT_NE(text.find("canonicalColumns"), std::string::npos) << plan;
    // The ring's names (falcon_ring_names), its predicates' roles, and the
    // configured program's honest conditions.
    const fs::path dir = fs::path(plan).parent_path();
    const bool carrier = plan.find("/Carrier/") != std::string::npos;
    std::ifstream nin(dir / "Names.lean");
    const std::string names((std::istreambuf_iterator<char>(nin)),
                            std::istreambuf_iterator<char>());
    std::vector<std::string> parts = {
        std::string("instance names : GordieHowe.Falcon512.Ring.FalconRing") +
            (carrier ? "C" : "N") + "Names Program.program where\n",
        "  memberSelectFold := ⟨", "  power256Ref := ⟨", "  signatureZero := ⟨"};
    if (carrier)
      parts.insert(parts.end(), {"  signatureEquationQBase := ", "  normSumZero := ⟨",
                                 "@[shape_reads] theorem mag1Digits_val"});
    else
      parts.insert(parts.end(), {"  encodingSlackOffset := ⟨", "  normZero := ⟨",
                                 "  encodingMidIdx := idx"});
    for (const std::string &part : parts)
      EXPECT_NE(names.find(part), std::string::npos) << dir << ": " << part;
    for (const char *leaf : {"NameFacts.lean", "PredicateRoles.lean", "Completion.lean"})
      EXPECT_TRUE(fs::exists(dir / leaf)) << dir << ": " << leaf;
  }
}

// Both Falcon-512 rings' compile profiles are P's proof format
// (mac_profile), as the proofs of possession's: at every profile, the
// published ones included.
template <class P>
void falcon_ring_profiles() {
  for (const CompileProfile &c : {falcon::ring::carrier_compile_profile<P>(),
                                  falcon::ring::native_compile_profile<P>()}) {
    EXPECT_EQ(c.param_set, std::string(P::kDigestLabel)) << c.name;
    EXPECT_EQ(c.seal, P::kFormat.seal) << c.name;
    EXPECT_EQ(c.canonical_columns, P::kFormat.canonical_columns) << c.name;
    EXPECT_EQ(c.mac_modular_tail, P::kFormat.mac_modular_tail) << c.name;
    EXPECT_EQ(c.independent_mac_keys, P::kFormat.independent_mac_keys) << c.name;
  }
}
TEST(RingSources, FalconProfilesFollowFormat) {
  falcon_ring_profiles<param_sets::ROMParams>();
  falcon_ring_profiles<param_sets::QROMParams>();
  falcon_ring_profiles<param_sets::V2Params>();
  falcon_ring_profiles<param_sets::V2QParams>();
  EXPECT_TRUE(falcon::ring::carrier_compile_profile<param_sets::V2Params>().seal);
  EXPECT_FALSE(falcon::ring::native_compile_profile<param_sets::ROMParams>().seal);
}
TEST(RingV2Export, Falcon512V2) { falcon_rings<param_sets::V2Params>(); }
TEST(RingV2Export, Falcon512V2Q) { falcon_rings<param_sets::V2QParams>(); }

// The proof layouts of the four exported rings at a shipped V2 profile P
// (examples/shared/proof_layout_testing.h), on rings of the exports' size:
// the ML-DSA-44 rings on the benchmark example, the Falcon-512 rings on
// their instances (falcon_ring_testing.h), the signer last.
template <class P>
void ring_layouts() {
  const auto &ex = ml_dsa::GetMlDsa44BenchmarkExample();
  auto mldsa_ring = [&](auto system) {
    using T = typename decltype(system)::type;
    const typename T::E e;
    T t(e, kRingSize, ex.msg.size(), ex.ctx.size());
    const auto c = t.compile();
    const mldsa::support::RingCase<mldsa::MLDSA44> rc(ex, kRingSize,
                                                      kRingSize - 1);
    expect_proof_layout(*c, c->prepare(t.statement(rc.ring, rc.ex.msg, rc.ex.ctx)),
                        t.witness(rc.signer), typename T::Sys::ProveOptions{});
  };
  mldsa_ring(std::type_identity<mldsa::MLDSARingNativeSystem<P, mldsa::MLDSA44>>{});
  mldsa_ring(std::type_identity<mldsa::MLDSARingCarrierSystem<P, mldsa::MLDSA44>>{});
  auto falcon_ring = [](auto system, const auto &in) {
    using T = typename decltype(system)::type;
    const typename T::Env env;
    T t(env, in.R);
    const auto c = t.compile();
    expect_proof_layout(*c, c->prepare(t.statement(in.ring, in.c)),
                        t.witness(in.signer, in.h, in.s2),
                        typename T::Sys::ProveOptions{});
  };
  using falcon::Falcon512;
  falcon_ring(std::type_identity<falcon::ring::FalconRingCarrierSystem<P, Falcon512>>{},
              falcon::ring::carrier_instance<P, Falcon512>(kRingSize));
  falcon_ring(std::type_identity<falcon::ring::FalconRingNativeSystem<P, Falcon512>>{},
              falcon::ring::native_instance<P, Falcon512>(kRingSize));
}
TEST(RingV2Export, LayoutsV2) { ring_layouts<param_sets::V2Params>(); }
TEST(RingV2Export, LayoutsV2Q) { ring_layouts<param_sets::V2QParams>(); }

// The published profiles name no ring rounds: each ring's sources are the
// single-signature programs, whose exports the published roots hold.
TEST(RingSources, PublishedShared) {
  static_assert(mldsa::native_source_shared<param_sets::ROMParams, false>());
  static_assert(mldsa::native_source_shared<param_sets::ROMParams, true>());
  static_assert(mldsa::emulated_source_shared<param_sets::ROMParams>());
  static_assert(mldsa::native_source_shared<param_sets::QROMParams, false>());
  static_assert(mldsa::native_source_shared<param_sets::QROMParams, true>());
  static_assert(mldsa::emulated_source_shared<param_sets::QROMParams>());
  static_assert(mldsa::native_source_shared<param_sets::V2Params, false>());
  static_assert(!mldsa::native_source_shared<param_sets::V2Params, true>());
  static_assert(!mldsa::native_source_shared<param_sets::V2QParams, false>());
}

// Where the source is shared, its program is the single-signature one, byte
// for byte.
TEST(RingSources, SharedNativeAtV2) {
  using P = param_sets::V2Params;
  EXPECT_EQ(ir::write_program(
                mldsa::support::export_program<mldsa::RingSourceProfile<P, false>>()),
            ir::write_program(mldsa::support::export_program<P>()));
}

}  // namespace
}  // namespace proofs::gordiehowe::examples
