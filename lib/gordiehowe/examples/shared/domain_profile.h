// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the default profile of a domain from its field and the
// parameter set P (params/param_sets.h). The examples declare their
// domains' fields and Reed-Solomon factories. Everything else of a
// domain's profile is a function of the field and of P's targets and rates
// (P::kTargets, P::kRates):
//
//   target      the per-round Ligero target: the application's where it
//               names one, else P::kTargets' (2^-113.5 at the ROM
//               parameters and 2^-236 at the QROM parameters;
//               compiler/ligero_choice.h). At a V2 set the application
//               must name one. The compiler chooses
//               block_enc, the opened columns, the masking and the
//               agreement threshold for the tableau it builds
//   test        the opening test of the tableau, P::kFormat's: the
//               polynomial opening test at the V2 parameters
//               (DomainProfile::polynomial_test), whose tableau search
//               ranges over the inverse rates up to P::kTableauSearch's
//               under its prover-work guard
//   leaf salts  P::kFormat's length in digests of P's hash (two at the
//               ROM and QROM parameters)
//   rate        per field family, P::kRates' inverse rate (the largest
//               whose summed prover and verifier time is within 5% of the
//               field's fastest)
//   block grid  the block_enc values the field's encoder admits: a
//               geometric grid below 2^16 over GF(2^k), a
//               power-of-two block over Goldilocks and Fp128 (their
//               subgroup encoders), a power of two over F_p256, and up to
//               the native NTT's length over F_q^m (4096 for q = 12289,
//               8192 for q = 8380417; longer codewords take the CRT
//               encoder)
//   field       the field's name in the plans, the space its prime
//               field occupies, whether it has a subfield, and its
//               placement rates (param_sets.h)

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_DOMAIN_PROFILE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_DOMAIN_PROFILE_H_

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <optional>
#include <string>
#include <type_traits>

#include "algebra/fp_p128.h"
#include "params/param_sets.h"
#include "ec/p256.h"
#include "gordiehowe/compiler/ligero_choice.h"
#include "gordiehowe/domain.h"
#include "zk/zk_extension_packed.h"

namespace proofs::gordiehowe::examples {

// The per-round Ligero target of the parameter set P.
template <class P>
constexpr compiler::LigeroTarget ligero_target() {
  return compiler::LigeroTarget{P::kTargets.ligero_half,
                                P::kTargets.own_round_fallback};
}

// Measurement: the per-round target the environment variable
// GH_ROUND_TARGET names, in half bits (252: every round of every domain at
// most 2^-126), or as "n<k>" the ladder's last rung, k over the challenge
// set ("n2": every round at most 2 / (M - 1), M the smallest field of the
// system's domains; LigeroTarget::set_num), for the parameter sets of the
// V2 format; none when it is
// unset or empty. Such a target has no fallback: the compiler strengthens
// the front-end rounds to it (compiler/round_target.h, compiled_domain.h)
// and plans the tableau at it, or the compile fails. It is read at each
// call, so a test may set it between two systems.
inline std::optional<compiler::LigeroTarget> round_target_override() {
  const char *e = std::getenv("GH_ROUND_TARGET");
  if (e == nullptr || *e == 0) return std::nullopt;
  if (*e == 'n') {
    const unsigned long num = std::strtoul(e + 1, nullptr, 10);
    if (num == 0 || num > 65535)
      fail("GH_ROUND_TARGET: n<k>, k over the challenge set, k from 1 to "
           "65535");
    return compiler::LigeroTarget{0, false, uint16_t(num)};
  }
  const unsigned long half = std::strtoul(e, nullptr, 10);
  if (half == 0 || half > 4096)
    fail("GH_ROUND_TARGET: a per-round target in half bits, 1 to 4096, or "
         "n<k>");
  return compiler::LigeroTarget{uint16_t(half), false};
}

// The rounds of a domain over F that stays at the published sets' target by
// choice: the set's own at a published set; at a V2 set, whose domains must
// name a target (Targets::named_only), the same number, named: 2^-113.5 or
// 2^-236, or the field's where F is too small for it
// (ProofFormat::falcon_native_field_target_half).
template <class P, class F>
constexpr param_sets::DomainRounds published_rounds() {
  if (!P::kTargets.named_only) return {};
  if constexpr (std::is_same_v<F, typename P::FalconNativeField>)
    if (P::kFormat.falcon_native_field_target_half != 0)
      return {P::kFormat.falcon_native_field_target_half};
  return {P::kTargets.ligero_half};
}

// The per-round target of a domain of parameter set P: the application's
// APP_HALF, in half bits and without a fallback, when it names one (the
// tracked applications', param_sets.h's ProofFormat); else the set's, or a
// failure where the set has none (Targets::named_only); or, in the V2
// format, the measurement's override.
template <class P>
compiler::LigeroTarget domain_target(uint16_t app_half = 0) {
  if (P::kTargets.named_only && app_half == 0)
    fail(std::string("domain_profile: a domain at the parameter set ") +
         P::kId +
         " names no per-round target, and the set has no default. Name the "
         "application's in ProofFormat (params/param_sets.h), or call "
         "published_profile for the published sets' target");
  if (P::kFormat.single_hand)
    if (const auto t = round_target_override()) return *t;
  if (app_half != 0) return compiler::LigeroTarget{app_half, false};
  return ligero_target<P>();
}

// Measurement: the strengthening policy the environment variable
// GH_MIN_SKIP_WIDTH (a power of two) names for the parameter sets of the V2
// format, in place of the set's when it is set and not empty. Read at each
// call.
inline std::optional<unsigned> min_skip_width_override() {
  const char *e = std::getenv("GH_MIN_SKIP_WIDTH");
  if (e == nullptr || *e == 0) return std::nullopt;
  const unsigned long w = std::strtoul(e, nullptr, 10);
  if (w == 0 || w > 16 || (w & (w - 1)) != 0)
    fail("GH_MIN_SKIP_WIDTH: a skip width, a power of two from 1 to 16");
  return unsigned(w);
}

// Measurement: the claim form of the batches' zerochecks that the
// environment variable GH_SELECTOR_FREE names ("0": the prefixed claim,
// otherwise the selector-free one; compiler/field_skip.h) for the parameter
// sets of the V2 format, in place of the set's when it is set and not
// empty. Read at each call.
inline std::optional<bool> selector_free_override() {
  const char *e = std::getenv("GH_SELECTOR_FREE");
  if (e == nullptr || *e == 0) return std::nullopt;
  return std::string(e) != "0";
}

namespace domain_profile_detail {

template <class F>
inline constexpr bool kGoldilocks =
    std::is_same_v<F, Fp64G2> || std::is_same_v<F, Fp64G4>;

// The base modulus of an F_q^m extension (0 for any other field).
template <class F>
constexpr uint64_t extension_q() {
  if constexpr (!F::kCharacteristicTwo && !kGoldilocks<F> &&
                ExtensionTraits<F>::supported)
    return F::kProtocolFieldId[0];
  else
    return 0;
}

}  // namespace domain_profile_detail

// The default profile of a domain over F with the encoder RSF in profile
// P; APP is the application's per-round target and strengthening policy
// for the domain (param_sets.h's DomainRounds; zero: the set's).
template <class P, class F, class RSF>
DomainProfile<F, RSF, typename P::ProtocolHash> domain_profile(
    const F &f, const RSF &rsf, const param_sets::DomainRounds &app) {
  namespace d = domain_profile_detail;
  using compiler::BlockGrid;
  DomainProfile<F, RSF, typename P::ProtocolHash> p;
  p.f = &f;
  p.rsf = &rsf;
  p.rates = param_sets::placement_rates<F>();
  p.target = domain_target<P>(app.target_half);
  p.min_skip_width = app.min_skip_width != 0 ? app.min_skip_width
                                             : P::kFormat.min_skip_width;
  if (P::kFormat.single_hand)
    if (const auto w = min_skip_width_override()) p.min_skip_width = *w;
  p.polynomial_test = P::kFormat.polynomial_test;
  p.evaluation_test = P::kFormat.evaluation_test;
  p.column_grind_bits = P::kFormat.column_grind_bits;
  p.column_grind_gain = P::kFormat.column_grind_gain;
  p.rate_max = P::kTableauSearch.rate_max;
  p.work_percent = P::kTableauSearch.work_percent;
  p.saving_percent = P::kTableauSearch.saving_percent;
  p.saving_per_work_percent = P::kTableauSearch.saving_per_work_percent;
  // Two digests is the commitment's default length (0).
  p.leaf_salt_bytes = P::kFormat.leaf_salt_digests == 2
                          ? 0
                          : P::kFormat.leaf_salt_digests *
                                P::ProtocolHash::kDigestSize;
  p.single_hand = P::kFormat.single_hand;
  p.product_free = P::kFormat.product_free;
  p.selector_free = P::kFormat.selector_free;
  if (P::kFormat.single_hand)
    if (const auto sf = selector_free_override()) p.selector_free = *sf;
  p.has_subfield = true;
  constexpr param_sets::Rates rates = P::kRates;
  constexpr uint64_t q = d::extension_q<F>();
  if constexpr (F::kCharacteristicTwo) {
    p.field_name = "GF(2^" + std::to_string(F::kBits) + ")";
    p.prime = Space::kPrime;
    p.rate = rates.binary;
    p.block_grid = BlockGrid::kGeometric16;
  } else if constexpr (d::kGoldilocks<F>) {
    p.field_name = "Goldilocks^" + std::to_string(F::kBytes / 8);
    p.prime = Space::kSubfield;
    p.rate = rates.goldilocks;
    p.block_grid = BlockGrid::kPowerOfTwoBlock;
  } else if constexpr (q != 0) {
    p.field_name = "F_q^" + std::to_string(ExtensionTraits<F>::degree);
    p.prime = Space::kSubfield;
    // F_q^6 and F_q^11 (ML-DSA, q = 8380417); F_q^9 and F_q^20 (Falcon,
    // q = 12289).
    p.rate = q == 12289 ? rates.falcon : rates.mldsa;
    p.block_grid = BlockGrid::kGeometric8;
    p.max_block_enc = q == 12289 ? 4096 : 8192;
  } else if constexpr (std::is_same_v<F, Fp256Base>) {
    p.field_name = "F_p256";
    p.prime = Space::kField;
    p.rate = rates.p256;
    p.block_grid = BlockGrid::kPowerOfTwo;
  } else if constexpr (std::is_same_v<F, Fp128<>>) {
    p.field_name = "Fp128";
    p.prime = Space::kField;
    p.rate = rates.fp128;
    p.block_grid = BlockGrid::kPowerOfTwoBlock;
  } else {
    static_assert(sizeof(F) == 0, "domain_profile: no default for this field");
  }
  return p;
}

// The same with the application's per-round target APP_HALF in half bits
// under the set's policy.
template <class P, class F, class RSF>
DomainProfile<F, RSF, typename P::ProtocolHash> domain_profile(
    const F &f, const RSF &rsf, uint16_t app_half) {
  return domain_profile<P>(f, rsf, param_sets::DomainRounds{app_half});
}
// The same at the set's target and policy: a published set's only.
template <class P, class F, class RSF>
DomainProfile<F, RSF, typename P::ProtocolHash> domain_profile(
    const F &f, const RSF &rsf) {
  static_assert(!P::kTargets.named_only,
                "domain_profile: a V2 parameter set has no default per-round "
                "target. Name the application's (ProofFormat, "
                "params/param_sets.h), or call published_profile for the "
                "published sets' target");
  return domain_profile<P>(f, rsf, param_sets::DomainRounds{});
}

// The same at the published sets' target, named (published_rounds): the
// systems whose V2 proofs stay at it, unit-test fixtures among them.
template <class P, class F, class RSF>
DomainProfile<F, RSF, typename P::ProtocolHash> published_profile(
    const F &f, const RSF &rsf) {
  return domain_profile<P>(f, rsf, published_rounds<P, F>());
}

}  // namespace proofs::gordiehowe::examples

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_DOMAIN_PROFILE_H_
