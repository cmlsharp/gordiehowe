// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the V2 parameters with parts of the V2 proof format switched
// to their published form, for the export of V2 plans to the Lean
// formalization one feature at a time (compiler/v2_export.h).
//
// Each profile is V2Params with another ProofFormat: the fields, hash,
// rates, the set's targets and its policy are V2Params'. The emulated
// lattice applications, whose plans the stages export, are at 2^-113.5
// (2^-241 QROM-sized) under the set's policy in every stage: at V2Params'
// own target for them the compiler draws the lookup, the selection and the
// memory challenges twice (exported at V2StageAStrength and
// V2StageALookup2). The MAC's keys are independent in every stage, the V2
// formats' key form. Its kLeanParamSet stays
// V2Params (the Lean parameter set is the fields, hash and targets; the
// format is the plan's record); kId and kDigestLabel name the stage, so
// that two stages' systems have different digests and cache keys.
//
//   V2StageA      the evaluation test with the single-hand GKR and the
//                 product-free commitment it needs (nq = 0); no seal, the
//                 published MAC tail. The smallest combination under which
//                 the evaluation test compiles.
//   V2StageASeal  V2StageA with the seal.
//   V2StageATail  V2StageA with the MAC tail by modular masking.
//   V2StageANoCanon  V2StageA without the canonical column coding.
//   V2QStageA     V2QParams with V2StageA's changes (no seal, the published
//                 MAC tail); its kLeanParamSet is V2QParams'.
// The claim form of the batches' zerochecks is the V2 format's in every
// profile (ProofFormat::selector_free): no profile has the linear terminal
// with the prefixed claim.
//   The profiles below fail to compile a system with a GKR circuit or a
//   squaring chain (the evaluation test refuses product constraints); the
//   tests name the failures.
//   V2TwoHand     the evaluation test with the two-hand GKR.
//   V2TwoHandProducts  with the two-hand GKR and product constraints.
//   V2SingleProducts   with the single-hand GKR and product constraints.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_V2_STAGE_PROFILES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_V2_STAGE_PROFILES_H_

#include "params/param_sets.h"

namespace proofs::param_sets {

// F with the lattice applications at targets the set's policy reaches
// with no second draw: the emulated proofs of possession at
// EMULATED half bits, the native ones at NATIVE (Falcon native's odd domain
// at FALCON_ODD; 0: its field's), the rings at the set's.
constexpr ProofFormat with_export_rounds(ProofFormat f, uint16_t emulated,
                                         uint16_t native,
                                         uint16_t falcon_odd) {
  f.lattice_emulated = {{emulated}, {emulated}};
  f.mldsa_native = {{native}, {native}};
  for (auto &r : f.falcon_native) r = {{native}, {falcon_odd}};
  for (auto &r : f.mldsa_ring_native) r = {};
  for (auto &r : f.falcon_ring_native) r = {};
  for (auto &r : f.mldsa_ring_carrier) r = {};
  for (auto &r : f.falcon_ring_carrier) r = {};
  return f;
}
// V2Params' and V2QParams' formats at those targets: 2^-113.5 (F_q^9 at
// its field's 2^-106), and 2^-241 emulated and 2^-239 native.
inline constexpr ProofFormat kV2ExportFormat =
    with_export_rounds(kV2Format, 227, 227, 0);
inline constexpr ProofFormat kV2QExportFormat =
    with_export_rounds(kV2QFormat, 482, 478, 478);

// V2Params' format with the named parts replaced.
constexpr ProofFormat v2_format_with(bool canonical_columns, bool seal,
                                     bool single_hand,
                                     bool product_free,
                                     bool mac_modular_tail) {
  ProofFormat f = kV2ExportFormat;
  f.canonical_columns = canonical_columns;
  f.seal = seal;
  f.single_hand = single_hand;
  f.product_free = product_free;
  f.mac_modular_tail = mac_modular_tail;
  return f;
}

#define GORDIEHOWE_V2_STAGE_PROFILE(NAME, ID, FORMAT)   \
  struct NAME : V2Params {                              \
    static constexpr char kId[] = ID;                   \
    static constexpr char kDigestLabel[] = ID;          \
    static constexpr ProofFormat kFormat = FORMAT;      \
  };

GORDIEHOWE_V2_STAGE_PROFILE(V2StageA, "v2-stage-a",
                            v2_format_with(true, false, true, true,
                                           false))
GORDIEHOWE_V2_STAGE_PROFILE(V2StageASeal, "v2-stage-a-seal",
                            v2_format_with(true, true, true, true,
                                           false))
GORDIEHOWE_V2_STAGE_PROFILE(V2StageATail, "v2-stage-a-tail",
                            v2_format_with(true, false, true, true,
                                           true))
GORDIEHOWE_V2_STAGE_PROFILE(V2StageANoCanon, "v2-stage-a-nocanon",
                            v2_format_with(false, false, true, true,
                                           false))
GORDIEHOWE_V2_STAGE_PROFILE(V2TwoHand, "v2-two-hand",
                            v2_format_with(true, false, false, true,
                                           false))
GORDIEHOWE_V2_STAGE_PROFILE(V2TwoHandProducts, "v2-two-hand-products",
                            v2_format_with(true, false, false, false,
                                           false))
GORDIEHOWE_V2_STAGE_PROFILE(V2SingleProducts, "v2-single-products",
                            v2_format_with(true, false, true, false,
                                           false))

// V2Params' format at the applications' own targets (2^-123 for the
// lattice applications: the lookup, the selection and the memory challenges
// drawn twice) with the published MAC tail and no seal: the round target's
// strengthenings on the stage A format.
constexpr ProofFormat v2_stage_a_strength_format() {
  ProofFormat f = kV2Format;
  f.seal = false;
  f.mac_modular_tail = false;
  return f;
}
GORDIEHOWE_V2_STAGE_PROFILE(V2StageAStrength, "v2-stage-a-strength",
                            v2_stage_a_strength_format())
// V2StageA with the emulated lattice applications' odd domain at 2^-123 and
// their hash domain at the export's 2^-113.5: the lookup challenge of the
// odd domain is drawn twice and nothing else is strengthened (no second
// draw in the hash domain).
constexpr ProofFormat v2_stage_a_lookup2_format() {
  ProofFormat f = v2_format_with(true, false, true, true, false);
  f.lattice_emulated = {{227}, {246, true}};
  return f;
}
GORDIEHOWE_V2_STAGE_PROFILE(V2StageALookup2, "v2-stage-a-lookup2",
                            v2_stage_a_lookup2_format())

// V2QParams' format without the seal and with the published MAC tail.
constexpr ProofFormat v2q_stage_a_format() {
  ProofFormat f = kV2QExportFormat;
  f.seal = false;
  f.mac_modular_tail = false;
  return f;
}
struct V2QStageA : V2QParams {
  static constexpr char kId[] = "v2q-stage-a";
  static constexpr char kDigestLabel[] = "v2q-stage-a";
  static constexpr ProofFormat kFormat = v2q_stage_a_format();
};

// The V2 parameters with the whole V2 format and the lattice applications
// at the export's targets (with_export_rounds): the systems the program
// export describes or refuses for their format alone.
GORDIEHOWE_V2_STAGE_PROFILE(V2ExportTargets, "v2-export-targets",
                            kV2ExportFormat)
struct V2QExportTargets : V2QParams {
  static constexpr char kId[] = "v2q-export-targets";
  static constexpr char kDigestLabel[] = "v2q-export-targets";
  static constexpr ProofFormat kFormat = kV2QExportFormat;
};
// The profile of P's format at the export's targets: P itself for a
// published parameter set, which names no application target.
template <class P>
struct ExportTargets {
  using type = P;
};
template <>
struct ExportTargets<V2Params> {
  using type = V2ExportTargets;
};
template <>
struct ExportTargets<V2QParams> {
  using type = V2QExportTargets;
};

#undef GORDIEHOWE_V2_STAGE_PROFILE

}  // namespace proofs::param_sets

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_V2_STAGE_PROFILES_H_
