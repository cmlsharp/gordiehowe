// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the ML-DSA-44 private rings' embedding sources and exports.
// A ring arm holds parts of the single-signature programs
// (mldsa_shape_inputs.h's embeddings), and compiler/embedding.h maps every
// held equality and every source challenge by name. So each arm's source
// is the single-signature program compiled at the arm's own policy:
//   RingSourceProfile<P, false>  the native ring's: P with the native ML-DSA
//                                proof's rounds replaced by the native
//                                ring's (ProofFormat::mldsa_ring_native,
//                                ML-DSA-44's entry)
//   RingSourceProfile<P, true>   the carrier ring's: P with the emulated
//                                ML-DSA proof's rounds replaced by the
//                                carrier ring's
//                                (ProofFormat::mldsa_ring_carrier,
//                                ML-DSA-44's entry) and the native one's
//                                hash domain by the carrier's; the native
//                                proof's odd domain, which the carrier does
//                                not hold, takes the published sets'
//                                rounds (published_rounds)
// Where the arm's policy is the single-signature proof's (every published
// profile; the native ring at V2), the source is the single-signature
// program and its embedding claims import that program's export. Elsewhere
// the source is ring-owned: its full export is written beside the ring's,
// under the ring's Lean name (`MLDSA44.Ring.Carrier.V2Params.NativeSource`),
// and states no figures (ExportMeta::figures), since no configuration
// proves it alone.
//   export_rings<P>(dir, ...)    both rings' exports with their ring-owned
//                                sources

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_RINGS_RING_SOURCES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_RINGS_RING_SOURCES_H_

#include <unistd.h>

#include <cstddef>
#include <filesystem>
#include <string>
#include <type_traits>
#include <vector>

#include "circuits/tests/pq/ml_dsa/ml_dsa_44_examples.h"
#include "gordiehowe/compiler/embedding.h"
#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/realized_program.h"
#include "gordiehowe/compiler/test_switches.h"
#include "gordiehowe/examples/mldsa/mldsa_emulated_testing.h"
#include "gordiehowe/examples/mldsa/mldsa_native_testing.h"
#include "gordiehowe/examples/rings/mldsa_ring_testing.h"
#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/program_testing.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples::mldsa {

// The profile P with the ML-DSA proofs' rounds at a ring arm's policy:
// the native ring's (kCarrier false) or the carrier ring's (kCarrier true).
template <class P, bool kCarrier>
struct RingSourceProfile : P {
  static constexpr param_sets::ProofFormat format() {
    param_sets::ProofFormat x = P::kFormat;
    if (kCarrier) {
      const param_sets::ApplicationRounds &carrier =
          P::kFormat.mldsa_ring_carrier[0];
      x.mldsa_native = {carrier.hash,
                        published_rounds<P, typename P::MLDSANativeField>()};
      x.lattice_emulated = carrier;
    } else {
      x.mldsa_native = P::kFormat.mldsa_ring_native[0];
    }
    return x;
  }
  static constexpr param_sets::ProofFormat kFormat = format();
};

namespace ring_sources_internal {

constexpr bool same(const param_sets::DomainRounds &a,
                    const param_sets::DomainRounds &b) {
  return a.target_half == b.target_half &&
         a.min_skip_width == b.min_skip_width;
}
constexpr bool same(const param_sets::ApplicationRounds &a,
                    const param_sets::ApplicationRounds &b) {
  return same(a.hash, b.hash) && same(a.odd, b.odd);
}

}  // namespace ring_sources_internal

// Whether the arm's native source at P is the native single-signature
// program: its rounds, the only part of the format the arm changes, are
// P's.
template <class P, bool kCarrier>
constexpr bool native_source_shared() {
  return ring_sources_internal::same(
      RingSourceProfile<P, kCarrier>::kFormat.mldsa_native,
      P::kFormat.mldsa_native);
}
// Whether the carrier's emulated source at P is the emulated
// single-signature program: its rounds and its native part's are P's.
template <class P>
constexpr bool emulated_source_shared() {
  return native_source_shared<P, true>() &&
         ring_sources_internal::same(
             RingSourceProfile<P, true>::kFormat.lattice_emulated,
             P::kFormat.lattice_emulated);
}

// An embedding source: its program, and the Lean configuration name of its
// export (empty: the single-signature export's own).
struct RingSource {
  ir::Program program;
  std::string lean_name;
};

namespace ring_sources_internal {

// The source of the configuration CONFIG (mldsa-native, mldsa-emulated),
// compiled by WITH_SYSTEM at the arm's profile Q: its program, and, when
// it is ring-owned (OWNER, the ring's Lean configuration name, nonempty),
// its full export written into STAGING under OWNER.<LEAF>Source (a leaf
// that repeats no component of OWNER, `Native` among them), with
// SOURCES, the sources it holds itself.
template <class Q, class WithSystem>
RingSource source(WithSystem with_system, const std::string &config,
                  const std::string &leaf, const std::string &owner,
                  const std::string &staging, const std::string &commit,
                  const std::string &run_id,
                  const compiler::EmbeddingSources &sources = {}) {
  return with_system([&](const auto &c, size_t msg, size_t ctx) {
    RingSource s{c.program(), owner.empty() ? "" : owner + "." + leaf + "Source"};
    if (!s.lean_name.empty()) {
      compiler::ExportMeta meta{config, Q::kId, commit, run_id, msg, ctx};
      meta.lean_name = s.lean_name;
      meta.figures = false;
      write_plan(c, staging, meta, sources);
    }
    return s;
  });
}

}  // namespace ring_sources_internal

// What export_rings wrote: the rings' plan paths and realized programs
// (native first), and the sources they hold.
struct RingExport {
  std::vector<std::string> plans;
  std::vector<ir::Program> rings;
  RingSource native, carrier_native, carrier_emulated;
};

// The ML-DSA-44 rings' exports at profile P, of R members, into DIR: each
// ring's plan, program and proof modules (write_plan), with its sources at
// its own policy, and the full export of each ring-owned source. The
// sources are written through a staging directory and placed once both
// rings' exports have been written, so that a refused ring export leaves
// no source file behind.
template <class P>
RingExport export_rings(const std::string &dir, const std::string &commit,
                        const std::string &run_id, size_t R) {
  // It reads the realized program: compiled, not loaded.
  const compiler::RuntimeRoundtripOff compiled;
  namespace fs = std::filesystem;
  using ring_sources_internal::source;
  using NP = RingSourceProfile<P, false>;
  using CP = RingSourceProfile<P, true>;
  const auto &ex = ml_dsa::GetMlDsa44BenchmarkExample();
  const std::string native_ring = "mldsa-ring-native";
  const std::string carrier_ring = "mldsa-ring-carrier";
  const std::string staging =
      (fs::temp_directory_path() /
       ("gh_ring_sources_" + std::string(P::kId) + "_" + std::to_string(::getpid())))
          .string();
  fs::remove_all(staging);
  auto owner = [](bool shared, const std::string &config) {
    return shared ? std::string() : compiler::lean_config_name(config, P::kId);
  };
  auto with_native = [](auto fn) { return support::with_export_system<NP>(fn); };
  auto with_carrier_native = [](auto fn) { return support::with_export_system<CP>(fn); };
  auto with_carrier_emulated = [](auto fn) {
    return emulated::support::with_export_system<CP>(fn);
  };
  RingExport out;
  try {
    out.native = source<NP>(with_native, "mldsa-native", "Native",
                            owner(native_source_shared<P, false>(), native_ring),
                            staging, commit, run_id);
    out.carrier_native =
        source<CP>(with_carrier_native, "mldsa-native", "Native",
                   owner(native_source_shared<P, true>(), carrier_ring), staging,
                   commit, run_id);
    const RingSource &n = out.native, &cn = out.carrier_native;
    out.carrier_emulated =
        source<CP>(with_carrier_emulated, "mldsa-emulated", "Emulated",
                   owner(emulated_source_shared<P>(), carrier_ring), staging, commit,
                   run_id, {{"mldsa-native", {&cn.program, cn.lean_name}}});
    const RingSource &ce = out.carrier_emulated;
    auto ring = [&](auto system, const std::string &config,
                    const compiler::EmbeddingSources &sources) {
      using T = typename decltype(system)::type;
      const typename T::E e;
      T t(e, R, ex.msg.size(), ex.ctx.size());
      const auto c = t.compile();
      const compiler::ExportMeta meta{config, P::kId, commit, run_id,
                                      ex.msg.size(), ex.ctx.size()};
      out.plans.push_back(write_plan(*c, dir, meta, sources));
      out.rings.push_back(c->program());
    };
    ring(std::type_identity<MLDSARingNativeSystem<P, MLDSA44>>{}, native_ring,
         {{"mldsa-native", {&n.program, n.lean_name}}});
    ring(std::type_identity<MLDSARingCarrierSystem<P, MLDSA44>>{}, carrier_ring,
         {{"mldsa-native", {&cn.program, cn.lean_name}},
          {"mldsa-emulated", {&ce.program, ce.lean_name}}});
  } catch (...) {
    fs::remove_all(staging);
    throw;
  }
  if (fs::exists(staging)) {
    fs::copy(staging, dir, fs::copy_options::recursive | fs::copy_options::overwrite_existing);
    fs::remove_all(staging);
  }
  return out;
}

}  // namespace proofs::gordiehowe::examples::mldsa

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_RINGS_RING_SOURCES_H_
