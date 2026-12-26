// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// Field profiles of the PQ flagships. A profile fixes the fields, the MAC
// width and every free circuit parameter; the flagships read nothing else.
// The structures and their fields follow PQ/Params.lean of the Lean library,
// and each
// derived quantity is computed here the way Params.lean computes it. The
// inequalities Params.lean checks by `decide` are static_asserts below.
#ifndef PRIVACY_PROOFS_ZK_LIB_PARAMS_PARAM_SETS_H_
#define PRIVACY_PROOFS_ZK_LIB_PARAMS_PARAM_SETS_H_
#include <array>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

#include "algebra/fp14_n.h"
#include "algebra/fp24_6.h"
#include "algebra/fp_goldilocks.h"
#include "algebra/fp_goldilocks4.h"
#include "algebra/fp_native_wide.h"
#include "algebra/fp_p128.h"
#include "circuits/mac/linear_mac.h"
// placement_rates<F>(): the placement rule's rates per field, generated from
// a rate measurement.
#include "params/placement_rates_measured.h"
#include "ec/p256.h"
#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"
#include "gordiehowe/compiler/ligero_choice.h"
#include "gordiehowe/compiler/placement_rates.h"
#include "util/crypto.h"
#include "util/panic.h"

namespace proofs::param_sets {

// MACShape w T: GF(2^w) = GF(2)[x]/(x^w + SUM_{d in T} x^d).
template <size_t W> struct MACShape {
  static constexpr size_t kBits = W, kBytes = W / 8;
  static constexpr const auto &kTaps = linear_mac::Shape<W>::kTaps;
  // The largest coefficient of the folded integer product of two Boolean
  // W-vectors. Every term is nonnegative, so the all-ones inputs attain it.
  static constexpr uint64_t kConvMax = [] {
    std::array<uint64_t, 2 * W - 1> a{};
    for (size_t k = 0; k < 2 * W - 1; ++k)
      a[k] = k < W ? k + 1 : 2 * W - 1 - k;
    for (size_t k = 2 * W - 2; k >= W; --k)
      for (int d : linear_mac::Shape<W>::kTaps)
        a[k - W + d] += a[k];
    uint64_t m = 0;
    for (size_t k = 0; k < W; ++k)
      m = a[k] > m ? a[k] : m;
    return m;
  }();
  static_assert(kConvMax <= 8 * W, "convMax_le");
  static_assert(W % 16 == 0, "sampleBits_dvd");
  static_assert(kTaps[0] == 0, "zero_mem");
};
static_assert(MACShape<128>::kConvMax == 506);
static_assert(MACShape<256>::kConvMax == 1027);

// One Ligero half: rate, opened columns, block_enc (0 searches it).
struct LigeroHalf {
  size_t rate, nreq, block_enc;
};

// FalconNativeArm: norm limb base B, MAC group bound G, magnitude limbs L_a,
// periodic norm accumulation width W_c.
struct FalconNativeArm {
  uint64_t B;
  size_t G, L_a, W_c;
};
// FalconEmuArm: range table size T, MAC limb base B2, limbs of s1, of the
// norm magnitudes, of the norm sum, and of the signature quotient.
struct FalconEmuArm {
  uint64_t T, B2;
  size_t L_s1, L_a, L_sum, L_dq;
};
// MLDSANativeArm and MLDSAEmuArm: range base B1, MAC limb base B2.
struct MLDSANativeArm {
  uint64_t B1, B2;
};
struct MLDSAEmuArm {
  uint64_t B1, B2;
};

// A profile's security targets:
//   ligero_half         the per-round target of its domains' Ligero, in
//                       half bits: per-round errors at most
//                       2^-(ligero_half / 2)
//                       (gordiehowe/compiler/ligero_choice.h's LigeroTarget)
//   own_round_fallback  whether a domain one of whose own rounds besides
//                       Ligero's exceeds the target is planned at the
//                       largest of them; otherwise such a domain is a
//                       compile error
//   baseline_bits       the per-round target, in bits, of the Longfellow
//                       baseline columns the hash comparisons run beside
//                       the profile
//   named_only          every domain's application names its own target
//                       (DomainRounds): a domain that names none is an error
//                       (examples/shared/domain_profile.h), and LIGERO_HALF
//                       is only the number published_rounds names
struct Targets {
  uint16_t ligero_half;
  bool own_round_fallback;
  unsigned baseline_bits;
  bool named_only = false;
};
// The classical targets, 2^-113.5 per round, and the post-quantum ones,
// 2^-236.
inline constexpr Targets kClassicalTargets{227, true, 108};
inline constexpr Targets kPostQuantumTargets{472, false, 236};
// The V2 parameter sets': the same numbers, without a fallback. No domain
// takes them unless its application names them.
inline constexpr Targets kV2ClassicalTargets{227, false, 108, true};
inline constexpr Targets kV2PostQuantumTargets{472, false, 236, true};

// One domain's per-round target and strengthening policy where its
// application names them:
//   target_half     the target in half bits (0: the set's; an error where the
//                   set has Targets::named_only)
//   min_skip_width  the narrowest skip width a batch of this domain may take
//                   (0: the set's)
struct DomainRounds {
  uint16_t target_half = 0;
  unsigned min_skip_width = 0;
};
// An application's: its hash domain's (the binary field) and its odd
// domain's (the signature's algebra).
struct ApplicationRounds {
  DomainRounds hash = {}, odd = {};
};

// A profile's proof format, where it departs from the published one:
//   canonical_columns  the verifier takes the opened columns' run coding
//                      in the writer's encoding only (zk/zk_proof.h's
//                      ColumnCoding::kCanonical)
//   seal               the proof ends with the seal, the main transcript's
//                      digest after the join of the domains' branches
//                      (gordiehowe/transcript_fork.h): one digest of the
//                      profile's hash
//   polynomial_test    the domains' commitments run the polynomial
//                      opening test (ligero/ligero_param.h's
//                      LigeroMasking::kPolynomial) in place of the
//                      low-degree, linear and quadratic tests
//   leaf_salt_digests  the length of a Merkle leaf's salt, in digests of
//                      the profile's hash: 2 or 1
//                      (merkle/merkle_commitment.h)
//   single_hand        the domains' GKR is the single-hand sumcheck with a
//                      linear terminal (sumcheck/single_hand.h)
//   product_free       the domains' commitments have no product
//                      constraint: a batch of degree 2 ends in the linear
//                      terminal (gordiehowe/compiler/field_skip.h), the
//                      squaring chains are checked by one Frobenius
//                      response (gordiehowe/compiler/tree_zk.h), and the
//                      placement rule sends no check to quadratic triples
//   mac_modular_tail   the MACs' odd sides end in the tail by modular
//                      masking (gordiehowe/compiler/mac.h, mac_tail.h)
//                      where the odd field's characteristic admits it
//   evaluation_test    the domains' polynomial opening test is the
//                      evaluation test (ligero/ligero_param.h's
//                      LigeroMode::poly_evaluation: a sumcheck over the
//                      witness positions and one row combination of degree
//                      < k in place of the linear response, the cutoff
//                      k + 2s + 1); it needs product_free. A measurement compares it with the
//                      test it replaces by the environment variable
//                      GH_EVALUATION_TEST
//                      (gordiehowe/compiler/compile_options.h)
//   min_skip_width     the strengthening policy of the set's domains
//                      (gordiehowe/domain.h's DomainProfile): the
//                      narrowest skip width a batch may take (16: none
//                      narrows, and no zerocheck point is drawn by
//                      coordinates), to bring a domain's rounds to its
//                      target; a phase's challenges are brought to it by
//                      the phase's grind (gordiehowe/compiler/
//                      round_target.h). A target the policy does not reach
//                      fails the compile. The published sets allow
//                      everything (their targets ask for none of it)
//   mdoc_target_half   the per-round target, in half bits, of the ECDSA mDL
//                      presentation's domains where it is not the set's
//                      (Targets::ligero_half; 0: the set's). An explicit
//                      number: no target is searched for
//   falcon_native_field_target_half
//                      the number published_rounds names for a domain over
//                      the set's Falcon native field, in half bits (0: the
//                      set's), where that field is too small for the set's
//                      target under the policy
//   lattice_emulated, mldsa_native, falcon_native, mldsa_ring_native,
//   falcon_ring_native, mldsa_ring_carrier, falcon_ring_carrier
//                      the lattice applications' per-round targets and
//                      strengthening policies, per domain
//                      (ApplicationRounds; a zero entry is the set's
//                      target and policy, and no target at the V2 sets),
//                      explicit as the mDL's: the
//                      emulated ML-DSA and Falcon proofs of possession of
//                      every parameter set; the native ML-DSA ones; the
//                      native Falcon ones (Falcon-512, Falcon-1024); the
//                      native ML-DSA rings (ML-DSA-44, -65, -87); the
//                      native Falcon rings (Falcon-512, Falcon-1024; their
//                      one domain is the odd one); the carrier ML-DSA rings
//                      (ML-DSA-44, -65, -87); the carrier Falcon rings
//                      (Falcon-512, Falcon-1024; their one domain, over the
//                      emulated field, is the odd one). The composite
//                      signature takes mldsa_native (its ECDSA domain the
//                      hash domain's target) and the post-quantum mdoc its
//                      arm's (mldsa_native, lattice_emulated)
//   column_grind_bits  under the evaluation test, the column round's grind
//                      w (ligero/ligero_param.h's LigeroMode::grind_bits;
//                      0: none): the prover searches a nonce whose point's
//                      stream begins with w zero bits, and the column
//                      round's bound is divided by 2^w
//   column_grind_gain  what the tableau search spends that grind on
//                      (gordiehowe/compiler/ligero_choice.h's GrindGain):
//                      a smaller proof or a faster prover
//   selector_free      the batches' zerochecks keep the selector-free
//                      claim in their multilinear rounds
//                      (gordiehowe/compiler/field_skip.h): the verifier's
//                      claim carries no factor eq(rho_i, s_i), and a round
//                      of a batch of degree D has D bad challenges in
//                      place of D + 1. The published formats, whose proofs
//                      and Lean description fix the prefixed claim, do
//                      not have it
struct ProofFormat {
  bool canonical_columns;
  bool seal;
  bool polynomial_test;
  unsigned leaf_salt_digests;
  bool single_hand;
  bool product_free;
  bool mac_modular_tail;
  bool evaluation_test = false;
  unsigned min_skip_width = 1;
  uint16_t mdoc_target_half = 0;
  uint16_t falcon_native_field_target_half = 0;
  bool selector_free = false;
  unsigned column_grind_bits = 0;
  gordiehowe::compiler::GrindGain column_grind_gain =
      gordiehowe::compiler::GrindGain::kSmallerProof;
  // Per application, as the targets are: whether its equalities between
  // the hash domain and the odd domain lower to the link in the exponent
  // (gordiehowe/link.h, gordiehowe/compiler/mac.h's link;
  // CompileProfile::exponent_link) in place of the polynomial MAC, for the
  // sides the link can take: the ECDSA mDL presentation, the emulated
  // ML-DSA and Falcon proofs of possession, and the native ones. The
  // polynomial MAC is the default (off here); the ECDSA mDL at the V2
  // parameters names the link for itself (kV2Format), and the lattice
  // applications, none of whose equal bits the link can take, keep the
  // MAC. The measurement's GH_EXPONENT_LINK ("1" or "0") names the form
  // for a set with the single-hand sumcheck in place of the application's
  // setting (gordiehowe/examples/shared/setup.h's mac_profile): "0" runs
  // the mDL at the V2 parameters with the MAC.
  bool mdoc_exponent_link = false;
  bool lattice_exponent_link = false;
  bool lattice_native_exponent_link = false;
  ApplicationRounds lattice_emulated = {};
  ApplicationRounds mldsa_native = {};
  ApplicationRounds falcon_native[2] = {};
  ApplicationRounds mldsa_ring_native[3] = {};
  ApplicationRounds falcon_ring_native[2] = {};
  ApplicationRounds mldsa_ring_carrier[3] = {};
  ApplicationRounds falcon_ring_carrier[2] = {};
  // The key form of the polynomial MAC between the hash domain and an odd
  // domain (CompileProfile::independent_mac_keys): one independent key per
  // chunk, charged 1 / |K|, in place of the powers of one key, charged
  // (chunks) / |K|. The V2 formats' key form; the published formats keep
  // the powers.
  bool independent_mac_keys = false;
  // The SLH-DSA proof of possession's one domain, the hash domain.
  DomainRounds slh_dsa = {};
  // The hash comparisons' one domain (bench/hash_comparisons).
  DomainRounds hash_comparison = {};
};
// The V2 parameters' leaf salts: two digests (64 bytes with SHA-256, 96 with
// SHA-384), the published length, at which the statistical leaf-hiding bound
// of the everlasting zero-knowledge theorem applies. 1 is the digest-length
// salt, which that bound does not cover.
inline constexpr unsigned kV2LeafSaltDigests = 2;
// The V2 parameters' column-round grind (ProofFormat::column_grind_bits,
// column_grind_gain): w = 8 at both sizes, the w within 0.06 ms of the
// prover's best at the measured attempt cost (one Keccak-f and one or two
// compressions per attempt, about 0.6 us with SHA-256 and 0.9 us with
// SHA-384), spent on a smaller proof.
inline constexpr unsigned kV2ColumnGrindBits = 8;
inline constexpr gordiehowe::compiler::GrindGain kV2ColumnGrindGain =
    gordiehowe::compiler::GrindGain::kSmallerProof;
// The published format, the ROM and QROM parameter sets', and the V2
// parameters'.
inline constexpr ProofFormat kPublishedFormat{false, false, false, 2,
                                              false, false, false};
// The V2 parameters' strengthening policy: no second lookup draw and no
// narrower skip, but where an application's domain names its own
// (DomainRounds). The targets are per application, every one an explicit
// number without a fallback. The set's own are 2^-113.5 (ROM-sized,
// kV2ClassicalTargets) and 2^-236 (QROM-sized).
// The knee is 2^-123 (ROM-sized) and 2^-251 (QROM-sized), set by the hash
// domain's skip round: these are the highest half-bit targets at which the
// hash domain's bit-sliced batch keeps its skip of width 16 (30 / |K|
// within the target's 32 / |K|). The ECDSA mDL (mdoc_target_half), the
// ML-DSA and Falcon proofs of possession, emulated and native, the SLH-DSA
// proof of possession and the hash comparisons are at the knee, as
// are the native ML-DSA-44 ring, the carrier ML-DSA-44 ring and the
// carrier Falcon-512 ring at both sizes, the native ML-DSA-65 ring,
// ROM-sized, and the native Falcon rings, QROM-sized. Each domain of these
// is at the knee, except Falcon native's odd domain below. The composite
// signature and the post-quantum mdoc's two arms take their base
// statements' targets (mldsa_native, lattice_emulated).
// A phase whose challenges' sum in a field exceeds the target's numerator
// is ground (compiler/round_target.h: the least w with the sum at most the
// numerator times 2^w, w at most kMaxGrindBits). Each application's skip
// policy is the least that reaches its target:
//   - ML-DSA native and the native ML-DSA-44 ring, QROM-sized: in the odd
//     domain, over F_q^11 of 2^252.98 elements (the target's numerator is
//     3), the Boolean batch's skip at width 2 with its zerocheck point by
//     coordinates (width 4 is 6 / |K|); the hash domain keeps the set's
//     policy;
//   - every other: the set's policy.
// Falcon native's odd field, ROM-sized, is too small for the knee. Over
// F_q^9, of 2^122.3 elements, Falcon-512 native's odd domain reaches
// 2^-118.5 (its Boolean batch's point round, 12 / |K|) and the native
// Falcon-512 ring 2^-119 (a norm batch's point round, 9 / |K|). No grind
// moves these rounds. Both are at 2^-118.5. Falcon-1024 native's odd
// domain and the native Falcon-1024 ring are at 2^-107. Falcon native's
// hash domain is at the knee.
// The rest name the set's 2^-113.5 and 2^-236: the native ML-DSA-87 ring,
// ROM-sized, the native ML-DSA-65 and ML-DSA-87 rings, QROM-sized, and the
// carrier ML-DSA-65, ML-DSA-87 and Falcon-1024 rings. The reachable targets
// are read from the compile report's line (report only; compiled_domain.h's
// reach).
constexpr ProofFormat v2_format() {
  ProofFormat f{true, true, true, kV2LeafSaltDigests, true, true, true};
  f.evaluation_test = true;
  f.min_skip_width = 16;
  f.mdoc_target_half = 246;
  f.falcon_native_field_target_half = 212;
  f.selector_free = true;
  f.mdoc_exponent_link = true;
  f.independent_mac_keys = true;
  f.column_grind_bits = kV2ColumnGrindBits;
  f.column_grind_gain = kV2ColumnGrindGain;
  f.lattice_emulated = {{246}, {246}};
  f.mldsa_native = {{246}, {246}};
  f.falcon_native[0] = {{246}, {237}};
  f.falcon_native[1] = {{246}, {214}};
  f.slh_dsa = {246};
  f.hash_comparison = {246};
  f.mldsa_ring_native[0] = {{246}, {246}};
  f.mldsa_ring_native[1] = {{246}, {246}};
  f.mldsa_ring_native[2] = {{227}, {227}};
  f.falcon_ring_native[0] = {{}, {237}};
  f.falcon_ring_native[1] = {{}, {214}};
  for (auto &r : f.mldsa_ring_carrier) r = {{227}, {227}};
  f.mldsa_ring_carrier[0] = {{246}, {246}};
  f.falcon_ring_carrier[0] = {{}, {246}};
  f.falcon_ring_carrier[1] = {{}, {227}};
  return f;
}
constexpr ProofFormat v2q_format() {
  ProofFormat f{true, true, true, kV2LeafSaltDigests, true, true, true};
  f.evaluation_test = true;
  f.min_skip_width = 16;
  f.selector_free = true;
  f.independent_mac_keys = true;
  f.column_grind_bits = kV2ColumnGrindBits;
  f.column_grind_gain = kV2ColumnGrindGain;
  f.lattice_emulated = {{502}, {502}};
  f.mldsa_native = {{502}, {502, 2}};
  f.falcon_native[0] = {{502}, {502}};
  f.falcon_native[1] = {{502}, {502}};
  f.slh_dsa = {502};
  f.hash_comparison = {502};
  f.mldsa_ring_native[0] = {{502}, {502, 2}};
  f.mldsa_ring_native[1] = {{472}, {472}};
  f.mldsa_ring_native[2] = {{472}, {472}};
  f.falcon_ring_native[0] = {{}, {502}};
  f.falcon_ring_native[1] = {{}, {502}};
  f.mldsa_ring_carrier[0] = {{502}, {502}};
  f.mldsa_ring_carrier[1] = {{472}, {472}};
  f.mldsa_ring_carrier[2] = {{472}, {472}};
  f.falcon_ring_carrier[0] = {{}, {502}};
  f.falcon_ring_carrier[1] = {{}, {472}};
  return f;
}
inline constexpr ProofFormat kV2Format = v2_format();
inline constexpr ProofFormat kV2QFormat = v2q_format();
static_assert(kV2LeafSaltDigests == 1 || kV2LeafSaltDigests == 2);

// A profile's inverse code rates by field family: per field, the largest
// inverse rate whose summed prover and verifier time is within 5% of the
// field's fastest. BINARY is GF(2^k); GOLDILOCKS the Goldilocks
// extensions; MLDSA and FALCON the extensions of F_q for q = 8380417 and
// q = 12289; P256 the P-256 base field; FP128 the prime field Fp128.
struct Rates {
  size_t binary, goldilocks, mldsa, falcon, p256, fp128;
};

// A profile's search for the tableau of the polynomial opening test
// (gordiehowe/compiler/compiled_domain.h's choose_tableau_polynomial):
//   rate_max        the largest inverse rate searched: a domain's
//                   candidates are its block grid's at every inverse rate
//                   from its field family's (Rates) to RATE_MAX; 0 searches
//                   the family's rate alone
//   work_percent    the prover-work guard: a candidate is admitted when
//                   the cells its encoder computes (rows times the encoded
//                   row) are at most WORK_PERCENT / 100 times those of the
//                   choice at the family's rate
//   saving_percent  or when its predicted bytes are at most
//                   1 - SAVING_PERCENT / 100 times that choice's; 100
//                   admits no candidate past the work guard
//   saving_per_work_percent
//                   the exchange rate: a candidate of more cells than that
//                   choice is admitted only when the fraction of that
//                   choice's bytes it saves is at least
//                   SAVING_PER_WORK_PERCENT / 100 times the fraction of
//                   cells it adds (45: each 1% of cells buys at least
//                   0.45% of bytes); 0 asks nothing
struct TableauSearch {
  size_t rate_max;
  unsigned work_percent;
  unsigned saving_percent;
  unsigned saving_per_work_percent;
};
// The family's rate alone, and the V2 parameters' search. On the tracked
// statements' measured frontier (benchmarks/2026-11-13-v2-c3 of the
// measurements' repository) an exchange rate of 45% keeps the moves that
// save 1.5% to 4% of a proof for at most 2% of prover time (the Goldilocks
// extensions, F_q^6) and drops those that cost time for under 1% of bytes
// (GF(2^k) past rate 1/12) or cost the verifier more than they save
// (F_p256).
inline constexpr TableauSearch kRateOfFamily{0, 100, 100, 0};
inline constexpr TableauSearch kV2TableauSearch{16, 110, 100, 45};

constexpr uint64_t kFalconQ = 12289;
// Falcon-512, the set PQ/Params.lean formalizes: the checks of Derived
// below are its. The examples' parameter sets (Falcon-512 and Falcon-1024,
// gordiehowe/examples/falcon/falcon_params.h) share FalconNativeArm and
// FalconEmuArm; the gadgets and lowerings certify the conditions on them at
// each set's n and beta^2 when a system is declared.
constexpr size_t kFalconN = 512;
// Falcon crosses c: 16 bits per coefficient.
constexpr size_t kFalconBits = 16 * kFalconN;
// ML-DSA crosses w1 (768 bytes) and the (sup, sgn) pair of each of the 256
// challenge coefficients.
constexpr size_t kMLDSABits = 8 * 768 + 2 * 256;

struct ROMParams {
  static constexpr char kId[] = "narrow";
  static constexpr char kName[] = "pq-narrow-v1-sha256-gf128-gold2-native9-6";
  // The Lean parameter set the plan exports name (plan_export.h).
  static constexpr char kLeanParamSet[] = "ROMParams";
  // The profile's label in a runtime file's identity and the system digest
  // (CompileProfile::param_set); empty, as here, it enters neither.
  static constexpr char kDigestLabel[] = "";
  // The ROM parameters: classical targets.
  static constexpr Targets kTargets = kClassicalTargets;
  static constexpr ProofFormat kFormat = kPublishedFormat;
  static constexpr TableauSearch kTableauSearch = kRateOfFamily;
  static constexpr Rates kRates{12, 5, 9, 5, 4, 4};
  // Commitments, circuit ids and the Fiat-Shamir transcript.
  using ProtocolHash = SHA256;
  using HashField = GF2_128<>;
  using MacField = GF2_128<>;
  using EmulatedField = Fp64G2;
  using FalconNativeField = Fp14_9;
  using MLDSANativeField = Fp24_6;
  using Mac = MACShape<128>;
  static constexpr unsigned kSkipWidth = 16;
  static constexpr FalconNativeArm kFalconNative{64, 16, 3, 63};
  // Needles per Falcon native range group; each group's count stays below q.
  static constexpr size_t kFalconNativeRangeGroup = kFalconQ - 1;
  static constexpr FalconEmuArm kFalconEmu{2048, 128, 2, 2, 3, 3};
  static constexpr MLDSANativeArm kMLDSANative{512, 115};
  static constexpr MLDSAEmuArm kMLDSAEmu{4096, 115};
  // The Ligero halves read here: the Falcon ring's carrier domain
  // (examples/rings/falcon_ring_params.h) and gordiehowe_batch_words_test.
  // The compiled configurations take theirs from examples/shared/domain_profile.h.
  static constexpr LigeroHalf kFalconEmuA{7, 132, 4607};
  static constexpr LigeroHalf kFalconNativeH{7, 132, 4096};
  // The P-256 base field, ECDSA's domain, prime and unpacked (ROM parameters
  // only).
  using EcdsaField = Fp256Base;
  // The arithmetic domain of the RSA system (gordiehowe/examples/rsa_pkcs1.h).
  using ArithField = EmulatedField;
};

struct QROMParams {
  static constexpr char kId[] = "wide";
  static constexpr char kName[] = "pq-wide-v1-sha384-gf256-gold4-native20-11";
  static constexpr char kLeanParamSet[] = "QROMParams";
  static constexpr char kDigestLabel[] = "";
  // The QROM parameters: post-quantum targets.
  static constexpr Targets kTargets = kPostQuantumTargets;
  static constexpr ProofFormat kFormat = kPublishedFormat;
  static constexpr TableauSearch kTableauSearch = kRateOfFamily;
  static constexpr Rates kRates{12, 6, 9, 12, 6, 4};
  // Commitments, circuit ids and the Fiat-Shamir transcript.
  using ProtocolHash = SHA384;
  using HashField = GF2_256<>;
  using MacField = GF2_256<>;
  using EmulatedField = Fp64G4;
  using FalconNativeField = FalconField20;
  using MLDSANativeField = MlDsaField11;
  using Mac = MACShape<256>;
  static constexpr unsigned kSkipWidth = 16;
  static constexpr FalconNativeArm kFalconNative{64, 7, 3, 63};
  // Needles per Falcon native range group; each group's count stays below q.
  static constexpr size_t kFalconNativeRangeGroup = kFalconQ - 1;
  static constexpr FalconEmuArm kFalconEmu{2048, 128, 2, 2, 3, 3};
  static constexpr MLDSANativeArm kMLDSANative{512, 116};
  static constexpr MLDSAEmuArm kMLDSAEmu{4096, 116};
  // block_enc from each tableau's size search, as in ROMParams.
  // nreq: the smallest column count meeting the target at unique decoding
  // (the Lean listBounds, with the prefix-row subfield term), for the
  // tableau (N, k) that block_enc and rate fix.
  static constexpr LigeroHalf kFalconEmuA{6, 293, 8191};
  static constexpr LigeroHalf kFalconNativeH{9, 269, 7039};
  // The arithmetic domain of the RSA system, as in ROMParams.
  using ArithField = EmulatedField;
};

// ROMParams with the RSA system's arithmetic domain in the prime field Fp128
// (p = 2^128 - 2^108 + 1, algebra/fp_p128.h): unpacked, its designated
// subfield the field itself, with roots of unity of order 2^108 for the
// Reed-Solomon encoder (algebra/reed_solomon_fp.h) and the
// transforms. ROM parameters only: the QROM target of 2^-236
// per round needs a challenge field above 2^128. Not in AllProfiles: only the
// RSA system reads it.
struct ROMParamsFp128 : ROMParams {
  static constexpr char kId[] = "narrow-fp128";
  static constexpr char kName[] = "pq-narrow-v1-sha256-gf128-fp128";
  using ArithField = Fp128<>;
};

// The V2 parameters: the two profiles the V2 proof system's components land
// behind, so that the ROM and QROM parameter sets keep their proofs.
// V2Params is the classical one, over the ROM parameters' fields and hash,
// and V2QParams below the post-quantum one, over the QROM parameters'. Each
// holds its published sibling's values until a component changes them; its
// label enters the system digest (kDigestLabel), so its proofs are its own.
// Their proof format is kV2Format.
struct V2Params {
  static constexpr char kId[] = "v2";
  static constexpr char kName[] = "pq-v2-sha256-gf128-gold2-native9-6";
  static constexpr char kLeanParamSet[] = "V2Params";
  static constexpr char kDigestLabel[] = "v2";
  static constexpr Targets kTargets = kV2ClassicalTargets;
  static constexpr ProofFormat kFormat = kV2Format;
  static constexpr TableauSearch kTableauSearch = kV2TableauSearch;
  static constexpr Rates kRates{12, 5, 9, 5, 4, 4};
  // Commitments, circuit ids and the Fiat-Shamir transcript.
  using ProtocolHash = SHA256;
  using HashField = GF2_128<>;
  using MacField = GF2_128<>;
  using EmulatedField = Fp64G2;
  using FalconNativeField = Fp14_9;
  using MLDSANativeField = Fp24_6;
  using Mac = MACShape<128>;
  static constexpr unsigned kSkipWidth = 16;
  static constexpr FalconNativeArm kFalconNative{64, 16, 3, 63};
  // Needles per Falcon native range group; each group's count stays below q.
  static constexpr size_t kFalconNativeRangeGroup = kFalconQ - 1;
  static constexpr FalconEmuArm kFalconEmu{2048, 128, 2, 2, 3, 3};
  static constexpr MLDSANativeArm kMLDSANative{512, 115};
  static constexpr MLDSAEmuArm kMLDSAEmu{4096, 115};
  // The Ligero halves, as in ROMParams.
  static constexpr LigeroHalf kFalconEmuA{7, 132, 4607};
  static constexpr LigeroHalf kFalconNativeH{7, 132, 4096};
  // The P-256 base field, ECDSA's domain, as in ROMParams.
  using EcdsaField = Fp256Base;
  // The arithmetic domain of the RSA system, as in ROMParams.
  using ArithField = EmulatedField;
};

// The V2 parameters at the post-quantum targets (see V2Params): the QROM
// parameters' values.
struct V2QParams {
  static constexpr char kId[] = "v2q";
  static constexpr char kName[] = "pq-v2q-sha384-gf256-gold4-native20-11";
  static constexpr char kLeanParamSet[] = "V2QParams";
  static constexpr char kDigestLabel[] = "v2q";
  static constexpr Targets kTargets = kV2PostQuantumTargets;
  static constexpr ProofFormat kFormat = kV2QFormat;
  static constexpr TableauSearch kTableauSearch = kV2TableauSearch;
  static constexpr Rates kRates{12, 6, 9, 12, 6, 4};
  // Commitments, circuit ids and the Fiat-Shamir transcript.
  using ProtocolHash = SHA384;
  using HashField = GF2_256<>;
  using MacField = GF2_256<>;
  using EmulatedField = Fp64G4;
  using FalconNativeField = FalconField20;
  using MLDSANativeField = MlDsaField11;
  using Mac = MACShape<256>;
  static constexpr unsigned kSkipWidth = 16;
  static constexpr FalconNativeArm kFalconNative{64, 7, 3, 63};
  // Needles per Falcon native range group; each group's count stays below q.
  static constexpr size_t kFalconNativeRangeGroup = kFalconQ - 1;
  static constexpr FalconEmuArm kFalconEmu{2048, 128, 2, 2, 3, 3};
  static constexpr MLDSANativeArm kMLDSANative{512, 116};
  static constexpr MLDSAEmuArm kMLDSAEmu{4096, 116};
  // The Ligero halves, as in QROMParams.
  static constexpr LigeroHalf kFalconEmuA{6, 293, 8191};
  static constexpr LigeroHalf kFalconNativeH{9, 269, 7039};
  // The arithmetic domain of the RSA system, as in QROMParams.
  using ArithField = EmulatedField;
};

constexpr uint64_t power(uint64_t b, size_t e) {
  uint64_t r = 1;
  for (size_t i = 0; i < e; ++i)
    r *= b;
  return r;
}
constexpr uint64_t kGoldilocksP = 0xFFFFFFFF00000001ull;
constexpr uint64_t kMLDSAQ = 8380417;
// FalconParams falcon512.
constexpr uint64_t kFalconBetaSq = 34034726;
static_assert(5 * kFalconQ < (uint64_t{1} << 16), "bound_lt");
// MLDSAParams mldsa44.
constexpr uint64_t kMLDSAK = 4, kMLDSAL = 4, kMLDSAN = 256, kMLDSAOmega = 80;
static_assert(kMLDSAK * kMLDSAN * 6 + 2 * kMLDSAN == kMLDSABits);

// Derived quantities.
template <class P> struct Derived {
  static constexpr size_t kW = P::Mac::kBits;
  static constexpr uint64_t kConvMax = P::Mac::kConvMax;
  // chunks = bits / w, exact.
  static_assert(kFalconBits % kW == 0, "FalconParams.MACWidth");
  static_assert(kMLDSABits % kW == 0, "MLDSAParams.MACWidth");
  static constexpr size_t kFalconChunks = kFalconBits / kW;
  static constexpr size_t kMLDSAChunks = kMLDSABits / kW;
  // Falcon native MAC groups: consecutive runs of at most G chunks; the last
  // group may be smaller.
  static constexpr size_t kG = P::kFalconNative.G;
  static constexpr size_t kFalconGroups = (kFalconChunks + kG - 1) / kG;
  static constexpr size_t group_size(size_t g) {
    return kFalconChunks - g * kG < kG ? kFalconChunks - g * kG : kG;
  }
  // A group accumulator stays below q, and its halved quotient fits two
  // base-B limbs.
  static constexpr uint64_t kB = P::kFalconNative.B;
  static constexpr size_t kGroupQuotientLimbs = 2;
  static_assert(kG * kConvMax < kFalconQ, "Falcon native G * convMax < q");
  static_assert(kG * kConvMax / 2 < kB * kB, "Falcon native quotient limbs");
  static_assert(1 + 2 * (kB * kB - 1) < kFalconQ, "Falcon native group tail");
  static_assert((kFalconGroups + 1) / 2 < kB, "macFinalQuot");
  static_assert((2 * kFalconGroups + 1) * kW <= 2 * 12288 - 19649 - 514,
                "macNeedleBudget");
  static_assert(kB == 64, "tableEq");
  static_assert((kB - 1) + P::kFalconNative.W_c * (kB - 1) + (kB - 1) <
                    kFalconQ,
                "normColumn");
  static_assert(2 * (kB - 1) + 1 < kFalconQ, "normComplement");
  // FalconEmuArm, over the Goldilocks characteristic.
  static constexpr uint64_t kT = P::kFalconEmu.T;
  static constexpr uint64_t kFalconEmuB2 = P::kFalconEmu.B2;
  static_assert(kFalconQ <= power(kT, P::kFalconEmu.L_s1), "coefficientFits");
  static_assert(kFalconQ <= power(kT, P::kFalconEmu.L_a), "magnitudeFits");
  static_assert(kFalconBetaSq + 1 <= power(kT, P::kFalconEmu.L_sum),
                "normSumFits");
  static_assert(kFalconEmuB2 > 0, "B2_pos");
  static_assert(2 * (power(kT, P::kFalconEmu.L_s1) - 1) < kGoldilocksP,
                "coefficientTwoSided");
  static_assert(2 * (power(kT, P::kFalconEmu.L_sum) - 1) < kGoldilocksP,
                "normTwoSided");
  static_assert(2 * kFalconN * kFalconQ * kFalconQ < kGoldilocksP,
                "magnitudeSquares");
  static_assert(kFalconQ * (power(kT, P::kFalconEmu.L_dq) - 1) < kGoldilocksP,
                "quotientProduct");
  static_assert(kFalconEmuB2 <= kT, "dynTableFits");
  static_assert(kT == 2048, "tableIsMagnitudeBound");
  static_assert(kFalconChunks * kConvMax + 1 < kGoldilocksP, "emulated macAcc");
  static_assert(1 + 2 * (kT - 1) + 2 * kFalconEmuB2 * (kT - 1) < kGoldilocksP,
                "emulated macTail");
  // Falcon emulated honest MAC quotient: every 16-bit sample below 5q has a
  // zero bit, so each chunk loses at least w/16 from convMax.
  static_assert((kFalconChunks * (kConvMax - kW / 16) + 1) / 2 <
                    kFalconEmuB2 * kFalconEmuB2,
                "Falcon emulated honestQuot");
  static constexpr uint64_t kKN = kMLDSAK * kMLDSAN, kLN = kMLDSAL * kMLDSAN;
  static_assert(4 * kKN + 1 + 4 * kLN + 2 * kW < kMLDSAQ, "native needles_lt");
  static_assert(2 * kKN + 3 * kKN + 4 * kKN + 1 + 4 * kLN + 2 * kW <
                    kGoldilocksP,
                "emulated needles_lt");
  static_assert(P::kMLDSAEmu.B1 == 4096, "B1_eq");
  // gamma_1 - beta of ML-DSA-44.
  static constexpr uint64_t kMLDSANormBound = (uint64_t{1} << 17) - 78;
  static_assert(P::kMLDSANative.B2 <= P::kMLDSANative.B1, "native dyn_le");
  static_assert(2 * kMLDSANormBound - 1 <=
                    P::kMLDSANative.B1 * P::kMLDSANative.B1,
                "native normRadix");
  static_assert(1 + 2 * (P::kMLDSANative.B1 - 1) +
                        2 * P::kMLDSANative.B2 * (P::kMLDSANative.B1 - 1) <
                    kMLDSAQ,
                "native macTail");
  static_assert(P::kMLDSAEmu.B2 <= P::kMLDSAEmu.B1, "emulated dyn_le");
  static_assert(1 + 2 * (P::kMLDSAEmu.B1 - 1) +
                        2 * P::kMLDSAEmu.B2 * (P::kMLDSAEmu.B1 - 1) <
                    kGoldilocksP,
                "emulated macTail");
  // ML-DSA MAC quotients.
  static_assert((kMLDSAChunks * kConvMax + 1) / 2 <
                    P::kMLDSANative.B2 * P::kMLDSANative.B2,
                "ML-DSA native quotient");
  static_assert((kMLDSAChunks * kConvMax + 1) / 2 <
                    P::kMLDSAEmu.B2 * P::kMLDSAEmu.B2,
                "ML-DSA emulated quotient");
};
template struct Derived<ROMParams>;
template struct Derived<QROMParams>;
template struct Derived<V2Params>;
template struct Derived<V2QParams>;
static_assert(Derived<QROMParams>::kFalconGroups == 5 &&
              Derived<QROMParams>::group_size(4) == 4);
static_assert(Derived<ROMParams>::kFalconGroups == 4 &&
              Derived<ROMParams>::group_size(3) == 16);

// Every profile, default first. A new profile is a struct like QROMParams
// and ROMParams above plus an entry here and in
// GORDIEHOWE_EXAMPLE_PROFILES (gordiehowe/examples/instances.h); the
// benchmarks pick it up.
template <class... Ps> struct ProfileList {};
using AllProfiles = ProfileList<QROMParams, ROMParams, V2Params, V2QParams>;
// The published parameter sets: the profiles whose tableaus, figures and
// exports the typed tests pin (params/param_sets_testing.h's Profiles).
using PublishedProfiles = ProfileList<QROMParams, ROMParams>;
// The profiles outside AllProfiles: variants one system reads.
using VariantProfiles = ProfileList<ROMParamsFp128>;

// Calls fn(P{}) for every profile P of the list.
template <class Fn, class... Ps>
void for_each_profile(Fn &&fn, ProfileList<Ps...>) {
  (fn(Ps{}), ...);
}
// The kId of every profile of AllProfiles, in order.
inline std::vector<std::string> profile_ids() {
  std::vector<std::string> ids;
  for_each_profile([&](auto p) { ids.push_back(decltype(p)::kId); },
                   AllProfiles{});
  return ids;
}
// Whether ID names a profile of AllProfiles.
inline bool is_profile_id(std::string_view id) {
  bool found = false;
  for_each_profile([&](auto p) { found = found || id == decltype(p)::kId; },
                   AllProfiles{});
  return found;
}
// The kName a run records for the profile ID: the profile's of AllProfiles,
// and for a variant (ROMParamsFp128) the name of the profile of
// AllProfiles it derives from. Empty when ID names neither.
inline std::string profile_name(std::string_view id) {
  std::string name;
  for_each_profile(
      [&](auto p) {
        if (id == decltype(p)::kId) name = decltype(p)::kName;
      },
      AllProfiles{});
  if (!name.empty()) return name;
  for_each_profile(
      [&](auto v) {
        using V = decltype(v);
        if (id != V::kId) return;
        for_each_profile(
            [&](auto p) {
              using B = decltype(p);
              if (std::is_base_of_v<B, V>) name = B::kName;
            },
            AllProfiles{});
      },
      VariantProfiles{});
  return name;
}
// Whether ID names a profile of AllProfiles with an ECDSA domain
// (EcdsaField): the profiles the ECDSA mDL is defined at.
inline bool has_ecdsa_field(std::string_view id) {
  bool found = false;
  for_each_profile(
      [&](auto p) {
        using Q = decltype(p);
        if constexpr (requires { typename Q::EcdsaField; })
          found = found || id == Q::kId;
      },
      AllProfiles{});
  return found;
}
// The Lean parameter set of the profile ID (its kLeanParamSet), a variant's
// included. Empty when ID names no profile.
inline std::string lean_param_set(std::string_view id) {
  std::string name;
  auto take = [&](auto p) {
    if (id == decltype(p)::kId) name = decltype(p)::kLeanParamSet;
  };
  for_each_profile(take, AllProfiles{});
  for_each_profile(take, VariantProfiles{});
  return name;
}

// Calls fn(P{}) for the profile P whose kId is ID; an empty ID selects the
// first, the default. fn is a generic lambda that reads the profile as
// decltype(p). An ID that names no profile is a check failure.
template <class Fn, class First, class... Rest>
decltype(auto) with_profile_in(std::string_view id, Fn &&fn,
                               ProfileList<First, Rest...>) {
  if (id.empty() || id == First::kId)
    return fn(First{});
  if constexpr (sizeof...(Rest) > 0) {
    return with_profile_in(id, std::forward<Fn>(fn), ProfileList<Rest...>{});
  } else {
    check(false, "the field profile id names no profile");
    return fn(First{});
  }
}
template <class Fn> decltype(auto) with_profile(std::string_view id, Fn &&fn) {
  return with_profile_in(id, std::forward<Fn>(fn), AllProfiles{});
}

}  // namespace proofs::param_sets

#endif  // PRIVACY_PROOFS_ZK_LIB_PARAMS_PARAM_SETS_H_
