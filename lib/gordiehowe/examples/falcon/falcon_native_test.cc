// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the Falcon-512 native proof of possession (falcon_native.h):
// the typed suite FalconNative (falcon_native_cases.h) at Falcon-512, and
//
//   FalconNative512.Layout              cells, needles, groups, realizations
//   FalconNativeV2.VerifyWorkspaceHoldsArrays
//                                       no verification array outside the
//                                       verification's workspace
//   FalconNativeV2.ConcurrentVerifications
//                                       verifications at once, each with
//                                       its verdict in its own workspace
//
// The benches, the plan export and the compile report are
// falcon_native_bench's commands (falcon_native_bench.cc).

#include "gordiehowe/compiler/test_switches.h"
#include "gordiehowe/examples/falcon/falcon_native_cases.h"
#include "gordiehowe/examples/shared/proof_layout_testing.h"
#include "gordiehowe/examples/shared/verify_workspace_testing.h"
#include "gordiehowe/tests/scratch_dir.h"

namespace proofs::gordiehowe::examples::falcon::native {
namespace {

INSTANTIATE_TYPED_TEST_SUITE_P(Falcon512, FalconNative,
                               instance::Cases<Falcon512>, instance::CaseName);

template <class P>
class FalconNative512 : public ::testing::Test {};
TYPED_TEST_SUITE(FalconNative512, param_sets::Profiles,
                 param_sets::ProfileName);

// A's layout: the norm's column carries in a table of 189 rows (one
// carry per column, below the honest 189), the
// other static needles and every late MAC needle in the table of 64 under
// one late histogram (one group of at most 12288 needles in both profiles),
// the field equality, and the MAC's grouping.
TYPED_TEST(FalconNative512, Layout) {
  using P = TypeParam;
  const Env<P> env;
  FalconNativeSystem<P, Falcon512> t(env, 32);
  auto c = t.compile();
  const std::string r = c->report();
  const bool qrom = std::is_same_v<P, param_sets::QROMParams>;
  for (const std::string want : {
           std::string("assert_mod 'signature.equation': m = p = 12289, the "
                       "field equality (512 affine rows)"),
           std::string("norm.cc: direct T=189 -> bound 189"),
           std::string("encoding.high: complement T=64"),
           qrom ? std::string("table A.64: 9925 static and 2304 dynamic "
                              "needles; one late histogram of 64")
                : std::string("table A.64: 9925 static and 1152 dynamic "
                              "needles; one late histogram of 64"),
           std::string("table A.189: 5120 static and 0 dynamic needles"),
       })
    EXPECT_NE(r.find(want), std::string::npos) << want << "\n" << r;
  const auto &A = a_domain<P>(t.cs);
  // A commits no unused top batch carries, one carry per norm column, the
  // budget's four digits and the 189 rows' histogram, with one range group
  // in the table of 64.
  EXPECT_EQ(c->coordinates(A.index), qrom ? 27336u : 25672u);
}

// The export of the native statement at a shipped V2 profile P (the whole
// V2 format at the application's own target): into GH_V2_EXPORT_DIR's
// DIR/, or a temporary directory. Prints the plan's path, or why the
// export is refused, and the tails of the program's MACs.
template <class P>
void shipped_profile_export(const std::string &dir) {
  // It reads the realized program: compiled, not loaded.
  const compiler::RuntimeRoundtripOff compiled;
  const char *e = std::getenv("GH_V2_EXPORT_DIR");
  const std::string root =
      (e != nullptr && *e != 0 ? std::string(e)
                               : scratch_dir() + "gh_v2_export") +
      "/" + dir;
  auto env_or = [](const char *name) {
    const char *x = std::getenv(name);
    return std::string(x != nullptr && *x != 0 ? x : "test");
  };
  std::string path, why;
  try {
    path = export_plan<P>(root, env_or("GH_V2_EXPORT_COMMIT"),
                          env_or("GH_V2_EXPORT_RUN"), 32);
  } catch (const std::exception &x) {
    why = x.what();
  }
  size_t modular = 0, published = 0;
  {
    const Env<P> env;
    FalconNativeSystem<P, Falcon512> t(env, 32);
    const auto c = t.compile();
    for (const ir::Predicate &q : c->program().predicates)
      if (q.body == ir::Predicate::kCross) ++(q.mac.modular ? modular : published);
  }
  std::printf("GH_V2_EXPORT profile=%s config=falcon-native %s%s modular_tails=%zu "
              "published_tails=%zu\n",
              P::kId, why.empty() ? "plan=" : "refused=",
              why.empty() ? path.substr(root.size() + 1).c_str() : why.c_str(),
              modular, published);
  // The export writes every module; the one MAC keeps the published tail:
  // the odd domain's characteristic 12289 is below the modular tail's
  // least characteristic (mac_tail.h's mac_tail_fits).
  EXPECT_EQ(why, "");
  EXPECT_EQ(modular, 0u);
  EXPECT_EQ(published, 1u);
}
TEST(FalconNativeV2, ShippedProfileExport) {
  shipped_profile_export<param_sets::V2Params>("v2-native");
}
// The same at the quantum profile, over F_q^20 at 2^-251.
TEST(FalconNativeV2, ShippedProfileExportV2Q) {
  shipped_profile_export<param_sets::V2QParams>("v2q-native");
}

// The proof layout of the native statement at a shipped V2 profile P
// (examples/shared/proof_layout_testing.h), on the benchmark instance.
template <class P>
void shipped_profile_layout() {
  const Fixture<P> f;
  expect_proof_layout(*f.c, f.c->prepare(f.t.statement(f.in.hhat)),
                      f.witness(), typename Fixture<P>::ProveOptions{});
}
TEST(FalconNativeV2, ShippedProfileLayout) {
  shipped_profile_layout<param_sets::V2Params>();
}
TEST(FalconNativeV2, ShippedProfileLayoutV2Q) {
  shipped_profile_layout<param_sets::V2QParams>();
}

// The verification's workspace holds its arrays at the shipped V2 profile
// (examples/shared/verify_workspace_testing.h), two domains in turn with
// one thread.
TEST(FalconNativeV2, VerifyWorkspaceHoldsArrays) {
  const Fixture<param_sets::V2Params> f;
  expect_workspace_holds_arrays(f.c->prepare(f.t.statement(f.in.hhat)),
                                f.witness());
}

TEST(FalconNativeV2, ConcurrentVerifications) {
  const Fixture<param_sets::V2Params> f;
  expect_concurrent_verifications(f.c->prepare(f.t.statement(f.in.hhat)),
                                  f.witness());
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::falcon::native
