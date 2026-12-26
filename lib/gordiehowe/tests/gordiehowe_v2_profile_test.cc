// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the V2 parameters (params/param_sets.h's V2Params and
// V2QParams) beside their published siblings, the ROM and the QROM
// parameters, on the ECDSA mDL (the list-radius build, 1 attribute; the
// ROM parameters and V2Params only, the profiles with an ECDSA domain), the
// ML-DSA-44 proofs of possession (emulated and native) and the Falcon-512
// proof of possession (emulated), each as its bench builds it. Each of the
// V2 parameters holds its sibling's fields, hash, rates and targets, and
// its domains run the polynomial opening test (ProofFormat::
// polynomial_test) and end with the seal. At both parameter sets
//   - every domain of the V2 system has the polynomial test's parameters
//     at an inverse rate from its sibling's to the search's largest
//     (TableauSearch::rate_max), each round within the target and the
//     cutoff at least 2k + s, and its parameter record (the bench hook's
//     PQ_PARAMS entry) names the test, its batching degree and the leaves'
//     salt length; the sibling's record does not name the test; a domain
//     under the evaluation test (ProofFormat::evaluation_test) has one
//     repetition, the cutoff k + 2s + 1, no bound on the systems and its
//     round of gamma and the constraint challenges at 2 / |K|;
//   - one seed gives one proof, single-threaded and on the pool, accepted
//     by both verifiers; its components sum to its length: per domain the
//     response H (rho (k + s) elements), the response Z (2k - t - 1) or
//     under the evaluation test sigma, the rounds and E (1 + 2 nu + k), no
//     other response, t salts of the format's length (ProofFormat::
//     leaf_salt_digests), and the seal;
//   - a proof of either parameter set verifies under its own and is
//     rejected under the other; the V2 proof is rejected with its last
//     byte changed, cut short, extended, with a byte changed in a domain's
//     H, Z (or sigma, the rounds and E), salts, opened columns or Merkle
//     path, and with empty runs
//     before the opened columns (which the published reader takes).
// At both V2 parameter sets the ML-DSA-44 emulated proof of possession
// also compiles at the highest target (every round at most 2 / |K|), its
// lookup phase ground by 13 bits at V2Params and 14 at V2QParams (the
// compile report lists each with its expected attempts), and its proof
// verifies.
// The tests also check the profile lists: the benches' (AllProfiles) holds
// both V2 parameters, the typed tests' (PublishedProfiles) neither, and a
// profile's name, Lean parameter set and ECDSA domain are found by its id.

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <vector>

#include "bench/bench_hook.h"
#include "bench/hook_flags.h"
#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/examples/falcon/falcon_emulated_fixture.h"
#include "gordiehowe/examples/mdoc/mdoc_fixture.h"
#include "gordiehowe/examples/mldsa/mldsa_emulated_fixture.h"
#include "gordiehowe/examples/mldsa/mldsa_native_fixture.h"
#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/proof_bytes.h"
#include "gordiehowe/tests/gordiehowe_proof_format_test.h"
#include "gordiehowe/threads_testing.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "params/param_sets_testing.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples {
namespace {

using param_sets::QROMParams;
using param_sets::ROMParams;
using param_sets::V2Params;
using param_sets::V2QParams;

// The V2 parameters' types and targets are the ROM parameters'.
static_assert(std::is_same_v<V2Params::ProtocolHash, ROMParams::ProtocolHash>);
static_assert(std::is_same_v<V2Params::HashField, ROMParams::HashField>);
static_assert(std::is_same_v<V2Params::EmulatedField, ROMParams::EmulatedField>);
static_assert(
    std::is_same_v<V2Params::MLDSANativeField, ROMParams::MLDSANativeField>);
static_assert(
    std::is_same_v<V2Params::FalconNativeField, ROMParams::FalconNativeField>);
static_assert(std::is_same_v<V2Params::EcdsaField, ROMParams::EcdsaField>);
// The same per-round number, without the fallback: an explicit target.
static_assert(ligero_target<V2Params>() ==
              (compiler::LigeroTarget{227, false}));
// V2QParams' are the QROM parameters'.
static_assert(std::is_same_v<V2QParams::ProtocolHash, QROMParams::ProtocolHash>);
static_assert(std::is_same_v<V2QParams::HashField, QROMParams::HashField>);
static_assert(
    std::is_same_v<V2QParams::EmulatedField, QROMParams::EmulatedField>);
static_assert(
    std::is_same_v<V2QParams::MLDSANativeField, QROMParams::MLDSANativeField>);
static_assert(std::is_same_v<V2QParams::FalconNativeField,
                             QROMParams::FalconNativeField>);
static_assert(std::is_same_v<V2QParams::Mac, QROMParams::Mac>);
static_assert(ligero_target<V2QParams>() == ligero_target<QROMParams>());
static_assert(ligero_target<ROMParams>() == compiler::LigeroTarget::kClassical);
// The published parameter sets search their families' rates alone and keep
// leaf salts of two digests; the V2 parameters' salts are
// kV2LeafSaltDigests long.
static_assert(ROMParams::kTableauSearch.rate_max == 0 &&
              QROMParams::kTableauSearch.rate_max == 0);
static_assert(V2Params::kTableauSearch.rate_max == 16 &&
              V2Params::kTableauSearch.work_percent == 110 &&
              V2Params::kTableauSearch.saving_percent == 100 &&
              V2Params::kTableauSearch.saving_per_work_percent == 45);
static_assert(V2QParams::kTableauSearch.rate_max == 16 &&
              V2QParams::kTableauSearch.work_percent == 110);
static_assert(ROMParams::kFormat.leaf_salt_digests == 2 &&
              QROMParams::kFormat.leaf_salt_digests == 2);
static_assert(V2Params::kFormat.leaf_salt_digests ==
                  param_sets::kV2LeafSaltDigests &&
              V2QParams::kFormat.leaf_salt_digests ==
                  param_sets::kV2LeafSaltDigests);
static_assert(ligero_target<QROMParams>() ==
              compiler::LigeroTarget::kPostQuantum);

// Whether PREP rejects PROOF (a parse failure may throw).
template <class Prep>
bool rejects(const Prep &prep, const std::vector<uint8_t> &proof) {
  try {
    return !prep.verify(proof);
  } catch (const std::runtime_error &) {
    return true;
  }
}

// PUB and V2: one application's compiled system at the published
// parameter set PUB (ROM) and at its V2 sibling V2 (V2), with the statement
// and witness of each.
template <class PUB, class V2, class C, class A>
void expect_polynomial_test(const std::string &config, const C &rom,
                            const A &st_rom, const A &w_rom, const C &v2,
                            const A &st_v2, const A &w_v2) {
  namespace hook = bench_hook;
  static_assert(V2::kFormat.polynomial_test && V2::kFormat.seal);
  static_assert(!PUB::kFormat.polynomial_test && !PUB::kFormat.seal);
  const size_t k = C::Hash::kDigestSize;
  // The parameters: the polynomial test's at the V2 parameters.
  ASSERT_EQ(rom.num_domains(), v2.num_domains());
  const hook::Options opts;
  for (size_t d = 0; d < rom.num_domains(); ++d) {
    SCOPED_TRACE("domain " + v2.domain(d).name);
    const DomainPlan q = rom.compiled_domain(d).plan();
    const DomainPlan p = v2.compiled_domain(d).plan();
    EXPECT_FALSE(q.polynomial);
    ASSERT_TRUE(p.polynomial);
    EXPECT_TRUE(p.list_radius);
    EXPECT_FALSE(p.split);
    EXPECT_GE(p.rate, q.rate);
    EXPECT_LE(p.rate, std::max(q.rate, V2::kTableauSearch.rate_max));
    EXPECT_EQ(p.rate, p.N / p.k);
    // The leaves' salts.
    EXPECT_EQ(q.leaf_salt_bytes, 2 * k);
    EXPECT_EQ(p.leaf_salt_bytes, V2::kFormat.leaf_salt_digests * k);
    // Rows of k logical positions and N leaves; t blinding cells.
    EXPECT_EQ(p.block_enc, p.k + p.N);
    EXPECT_EQ(p.r, p.t);
    EXPECT_LT(p.t, p.k);
    // Every round within the planned target; the cutoff.
    EXPECT_GE(p.commit_bits, p.target);
    EXPECT_GE(p.test_bits, p.target);
    EXPECT_GE(p.column_bits, p.target);
    // The application's per-round target of the domain, an explicit number
    // without a fallback (the mDL's, the emulated lattice applications' or
    // ML-DSA native's, for its hash or its odd domain; else the set's), and
    // the domain's strengthening policy: the set's (no second lookup draw,
    // no narrower skip, no point by coordinates) but where the application
    // names its own for the domain. The target is within what the domain
    // reaches under the policy (the report's line). The lookup challenge is
    // drawn twice exactly in a domain whose application allows it (each
    // such domain's target is below the challenge's numerator), and a batch
    // is narrower than its own width, with its point by coordinates,
    // exactly in a domain whose application names a narrower skip (ML-DSA
    // native's odd domain, QROM-sized: width 2).
    {
      const param_sets::DomainRounds mdl{V2::kFormat.mdoc_target_half};
      const param_sets::ApplicationRounds app =
          config == "mdoc" ? param_sets::ApplicationRounds{mdl, mdl}
          : config == "ml-native" ? V2::kFormat.mldsa_native
                                  : V2::kFormat.lattice_emulated;
      const param_sets::DomainRounds r =
          p.characteristic == 2 ? app.hash : app.odd;
      const size_t half =
          r.target_half != 0 ? r.target_half : V2::kTargets.ligero_half;
      EXPECT_EQ(p.target, double(half) / 2);
      EXPECT_FALSE(p.target_fallback);
      EXPECT_GT(p.round_target_num, 0u);
      static_assert(V2::kFormat.min_skip_width == 16);
      EXPECT_EQ(p.min_skip_width,
                r.min_skip_width != 0 ? r.min_skip_width : 16u);
      EXPECT_GE(p.reach_half, half);
      for (const auto &b : p.batches) {
        if (r.min_skip_width == 0) {
          EXPECT_FALSE(b.coordinate_points) << b.name;
          EXPECT_TRUE(b.width == 16 || b.width == 4) << b.name;
        } else {
          EXPECT_TRUE(b.coordinate_points) << b.name;
          EXPECT_EQ(b.width, r.min_skip_width) << b.name;
        }
      }
      // Each phase meets the round target at its grind (compiler/
      // round_target.h): S <= B 2^w, w at most kMaxGrindBits, w the
      // system's grind of the phase; and some phase of the emulated
      // applications' odd domain is ground (their lookup's numerator is
      // above the target's).
      bool ground = false;
      for (const auto &x : p.own_rounds) {
        if (x.name.rfind("phase", 0) != 0) continue;
        const size_t k = std::stoul(x.name.substr(5));
        EXPECT_EQ(x.grind, v2.phase_grind(k)) << x.name;
        EXPECT_LE(x.grind, kMaxGrindBits) << x.name;
        EXPECT_LE((unsigned __int128)x.num,
                  (unsigned __int128)p.round_target_num << x.grind)
            << x.name;
        ground = ground || x.grind != 0;
      }
      if (config != "mdoc" && config != "ml-native" &&
          p.characteristic != 2)
        EXPECT_TRUE(ground) << config;
      std::printf("V2_REACH config=%s profile=%s domain=%s target_half=%zu "
                  "reach_half=%zu reach_num=%llu round=%s\n",
                  config.c_str(), V2::kId, v2.domain(d).name.c_str(), half,
                  p.reach_half, (unsigned long long)p.reach_num,
                  p.reach_round.c_str());
    }
    // The V2 parameters' opening test is the evaluation test: the
    // polynomial test's rows, the cutoff k + 2s + 1 (no term 2k + s: the
    // response E has degree < k), a cube of k - t positions the layout
    // admits, and its rounds listed (gamma with alphal 2, rho 1, the first
    // round 2 over |K| - 1 when the cube is no power of two, the others 2
    // each).
    static_assert(V2::kFormat.evaluation_test);
    EXPECT_TRUE(p.evaluation);
    EXPECT_FALSE(q.evaluation);
    EXPECT_TRUE(q.opening_rounds.empty());
    if (p.evaluation) {
      EXPECT_EQ(p.agreement, p.k + 2 * p.batch_degree + 1);
      const size_t cube = p.k - p.t;
      size_t nu = 0;
      while ((size_t{1} << nu) < cube) ++nu;
      const bool pow2 = cube == (size_t{1} << nu);
      EXPECT_TRUE(pow2 || cube >= (size_t{1} << (nu - 1)) + 2);
      EXPECT_EQ(p.eval_rounds, nu);
      EXPECT_EQ(p.eval_first_restricted, !pow2);
      using OR = DomainPlan::OpeningRound;
      std::vector<OR> want{{"ligero.eval.gamma", 1, 2, 0},
                           {"ligero.eval.rho", 1, 1, 0}};
      want.push_back(pow2 ? OR{"ligero.eval.round1", 1, 2, 0}
                          : OR{"ligero.eval.round1", 1, 0, 2});
      if (nu > 1) want.push_back({"ligero.eval.round", nu - 1, 2, 0});
      EXPECT_EQ(p.opening_rounds, want);
    } else {
      EXPECT_GE(p.agreement, 2 * p.k + p.batch_degree);
    }
    EXPECT_GE(p.agreement, p.k + 2 * p.batch_degree + 1);
    EXPECT_LE(p.agreement, p.N);
    if (p.evaluation) {
      EXPECT_EQ(p.ldt_reps, 1u);
      EXPECT_EQ(p.systems, 0u);
    } else {
      EXPECT_GE(p.systems, 1u);
    }
    // The domain's challenge points whose streams grow with its rows, in
    // transcript order: the batching challenge first (on the main
    // transcript, where the response H is absorbed before the phases and
    // the fork into the domains' branches), and the point of gamma and
    // alphal last (on the domain's branch, a continuation of the main
    // transcript after H), whose stream holds one gamma per witness row
    // (the committed rows but fstar, R and R') beside the linear test's
    // rows.
    ASSERT_GE(p.stream_points.size(), 2u);
    EXPECT_EQ(p.stream_points.front().name, "ligero.batch");
    EXPECT_EQ(p.stream_points.back().name, "ligero.alphal");
    for (size_t i = 1; i < p.stream_points.size(); ++i)
      EXPECT_NE(p.stream_points[i].name, "ligero.batch");
    const size_t batched = p.stream_points.front().rows /
                           (p.ldt_reps * (p.batch_degree + 1));
    EXPECT_EQ(p.stream_points.front().rows,
              batched * p.ldt_reps * (p.batch_degree + 1));
    EXPECT_GE(batched, p.nrow - p.ldt_reps);
    if (p.evaluation) {
      EXPECT_EQ(batched, p.nrow - 1);
      EXPECT_GE(p.stream_points.back().rows, p.nrow - 3 + 1);
    }
    const hook::Setup su_rom{config.c_str(), PUB::kId};
    const hook::Setup su_v2{config.c_str(), V2::kId};
    const std::string e_rom = hook::params_entry(
        q, rom.domain(d).name, su_rom, hook::hash_record<typename C::Hash>(),
        opts);
    const std::string e_v2 = hook::params_entry(
        p, v2.domain(d).name, su_v2,
        hook::hash_record<typename C::Hash>(p.leaf_salt_bytes), opts);
    EXPECT_NE(e_rom.find("\"leaf_salt_bytes\":" + std::to_string(2 * k)),
              std::string::npos)
        << e_rom;
    EXPECT_NE(e_v2.find("\"leaf_salt_bytes\":" +
                        std::to_string(p.leaf_salt_bytes)),
              std::string::npos)
        << e_v2;
    EXPECT_EQ(e_rom.find("polynomial"), std::string::npos) << e_rom;
    EXPECT_NE(e_v2.find("\"masking\":\"polynomial\""), std::string::npos)
        << e_v2;
    EXPECT_NE(e_v2.find("\"s\":" + std::to_string(p.batch_degree) + ","),
              std::string::npos)
        << e_v2;
    EXPECT_NE(e_v2.find("\"systems\":" + std::to_string(p.systems) + ","),
              std::string::npos)
        << e_v2;
    EXPECT_EQ(e_v2.find("\"second_batch\""), std::string::npos) << e_v2;
    std::printf("V2_DOMAIN config=%s profile=%s domain=%s field=%llu^%llu "
                "evaluation=%d N=%zu k=%zu s=%zu cutoff=%zu t=%zu rows=%zu "
                "bits=%.3f/%.3f/%.3f\n",
                config.c_str(), V2::kId, v2.domain(d).name.c_str(),
                static_cast<unsigned long long>(p.characteristic),
                static_cast<unsigned long long>(p.protocol_degree),
                p.evaluation ? 1 : 0,
                p.N, p.k, p.batch_degree, p.agreement, p.t, p.nrow,
                p.commit_bits, p.test_bits, p.column_bits);
  }
  // The digests differ.
  EXPECT_NE(rom.digest(), v2.digest());

  const auto prep_rom = rom.prepare(st_rom);
  const auto prep_v2 = v2.prepare(st_v2);
  // One seed, one proof, single-threaded and on the pool (the commitments
  // in domain order); its bytes by component.
  {
    std::vector<std::vector<uint8_t>> proofs;
    ProofBytes pb;
    for (const bool multi : {false, true}) {
      typename C::ProveOptions opt;
      opt.multithreaded = multi;
      opt.serial_commitments = true;
      opt.proof_bytes = &pb;
      threads_testing::SeededEngine rng(7);
      proofs.push_back(prep_v2.prove(w_v2, rng, opt));
    }
    EXPECT_TRUE(proofs[0] == proofs[1]) << "serial and pool proofs";
    for (const bool multi : {false, true})
      EXPECT_TRUE(prep_v2.verify(proofs[0], nullptr, multi));
    EXPECT_EQ(pb.total(), proofs[1].size());
    EXPECT_EQ(pb.seal, k);
    ASSERT_EQ(pb.domains.size(), v2.num_domains());
    for (size_t d = 0; d < v2.num_domains(); ++d) {
      SCOPED_TRACE("domain " + v2.domain(d).name);
      const DomainPlan p = v2.compiled_domain(d).plan();
      const ZkProofBytes &z = pb.domains[d].zk;
      const size_t fb = p.field_bytes;
      EXPECT_EQ(z.y_ldt, p.ldt_reps * (p.k + p.batch_degree) * fb);
      // Sigma, two coefficients per round and E in place of Z.
      EXPECT_EQ(z.y_dot, p.evaluation ? (1 + 2 * p.eval_rounds + p.k) * fb
                                      : (2 * p.k - p.t - 1) * fb);
      EXPECT_EQ(z.y_quad_0, 0u);
      EXPECT_EQ(z.y_quad_2, 0u);
      EXPECT_EQ(z.nonces, p.t * V2::kFormat.leaf_salt_digests * k);
      // The opened entries of the committed rows but fstar and u (R under
      // the evaluation test).
      const size_t solved = p.ldt_reps + 1;
      EXPECT_LE(z.columns, (p.nrow - solved) * p.t * fb);
      EXPECT_GT(z.columns, (p.nrow - solved) * p.t * fb / 2);
    }
  }
  // Each parameter set's proofs are its own.
  {
    SecureRandomEngine rng;
    typename C::ProveOptions opt;
    ProofBytes pb;
    opt.proof_bytes = &pb;
    const std::vector<uint8_t> a = prep_rom.prove(w_rom, rng);
    const std::vector<uint8_t> b = prep_v2.prove(w_v2, rng, opt);
    EXPECT_TRUE(prep_rom.verify(a));
    EXPECT_TRUE(prep_v2.verify(b));
    EXPECT_TRUE(rejects(prep_v2, a));
    EXPECT_TRUE(rejects(prep_rom, b));
    std::printf("V2_PROOF_BYTES config=%s published=%s bytes=%zu v2=%s "
                "bytes=%zu\n",
                config.c_str(), PUB::kId, a.size(), V2::kId, b.size());
    // The V2 proof ends with its seal: a changed last byte is rejected; so
    // is the proof cut short or extended.
    std::vector<uint8_t> bad = b;
    bad.back() ^= 0x01;
    EXPECT_TRUE(rejects(prep_v2, bad));
    bad = b;
    bad.pop_back();
    EXPECT_TRUE(rejects(prep_v2, bad));
    bad = b;
    bad.push_back(0);
    EXPECT_TRUE(rejects(prep_v2, bad));
    // A byte changed in each domain's H, Z, salts, opened columns and
    // Merkle path, and an element removed from H or from Z (the rest of
    // the proof then parses at other offsets).
    size_t at = pb.seed + pb.grind_total() + pb.late_total();
    for (size_t d = 0; d < pb.domains.size(); ++d) {
      SCOPED_TRACE("domain " + pb.domains[d].name);
      const ZkProofBytes &z = pb.domains[d].zk;
      const size_t fb = v2.compiled_domain(d).plan().field_bytes;
      const size_t h = at + pb.domains[d].batch + z.root + z.sumcheck +
                       z.packed_m + z.extension_m;
      const size_t zs = h + z.y_ldt;
      // The column round's nonce (z.grind bytes) lies before the salts.
      const size_t nonce = zs + z.y_dot + z.y_quad_0 + z.y_quad_2;
      const size_t salts = nonce + z.grind;
      const size_t columns = salts + z.nonces;
      const size_t path = columns + z.columns + z.column_runs + z.path_count;
      for (const size_t off :
           {h, zs - 1, zs, nonce, salts - 1, salts, columns - 1,
            path - z.path_count - 1, path, path + z.path - 1}) {
        bad = b;
        bad[off] ^= 0x01;
        EXPECT_TRUE(rejects(prep_v2, bad)) << "byte " << off - at;
      }
      for (const size_t off : {h, zs}) {
        bad = b;
        bad.erase(bad.begin() + off, bad.begin() + off + fb);
        EXPECT_TRUE(rejects(prep_v2, bad)) << "element at " << off - at;
        bad = b;
        bad.insert(bad.begin() + off, fb, 0);
        EXPECT_TRUE(rejects(prep_v2, bad)) << "element at " << off - at;
      }
      // A proof that holds entries for the rows fstar and u as well, (rho +
      // 1) t elements before the sent ones, in the first run or as a run of
      // their own: rejected, by its length.
      {
        const DomainPlan p = v2.compiled_domain(d).plan();
        const size_t extra =
            (p.ldt_reps + 1) * p.t * fb;
        bad = b;
        bad.insert(bad.begin() + columns + 4, extra, 0);
        EXPECT_TRUE(rejects(prep_v2, bad)) << "entries of fstar and u";
        bad = b;
        bad.insert(bad.begin() + columns, extra, 0);
        EXPECT_TRUE(rejects(prep_v2, bad)) << "entries of fstar and u";
      }
      at += pb.domains[d].total();
    }
    // The published reader takes two empty runs before the first domain's
    // opened columns; the V2 parameters' canonical reader does not.
    for (const bool v2_side : {false, true}) {
      typename C::ProveOptions o2;
      ProofBytes pb2;
      o2.proof_bytes = &pb2;
      const std::vector<uint8_t> p = v2_side ? prep_v2.prove(w_v2, rng, o2)
                                             : prep_rom.prove(w_rom, rng, o2);
      const ZkProofBytes &z = pb2.domains.at(0).zk;
      const size_t columns = pb2.seed + pb2.grind_total() + pb2.late_total() +
                             pb2.domains[0].batch + z.root + z.sumcheck +
                             z.packed_m + z.extension_m + z.y_ldt + z.y_dot +
                             z.y_quad_0 + z.y_quad_2 + z.grind + z.nonces;
      std::vector<uint8_t> q(p.begin(), p.begin() + columns);
      q.insert(q.end(), 8, 0);
      q.insert(q.end(), p.begin() + columns, p.end());
      EXPECT_EQ(rejects(v2_side ? prep_v2 : prep_rom, q), v2_side);
    }
  }
}

TEST(V2Profile, EcdsaMdl) {
  namespace m = mdoc::full;
  const m::Instance x = m::instance_of(m::bench_case(3, 1));
  const m::Built rom = m::build_list_radius<ROMParams>(1);
  const m::Built v2 = m::build_list_radius<V2Params>(1);
  expect_polynomial_test<ROMParams, V2Params>("mdoc", *rom.c, rom.sys->statement(x.statement),
                        rom.sys->witness(x.data), *v2.c,
                        v2.sys->statement(x.statement),
                        v2.sys->witness(x.data));
}

// The ML-DSA-44 emulated proof of possession at PUB and at V2.
template <class PUB, class V2>
void mldsa44_emulated() {
  namespace e = mldsa::emulated;
  using S = mldsa::MLDSA44;
  const auto &ex = mldsa::support::benchmark_example<S>();
  const mldsa::support::Existing<S> old{ex};
  const auto sig = old.signature();
  e::Env<PUB> env_rom;
  e::Env<V2> env_v2;
  e::MLDSAEmulatedSystem<PUB, S> rom(env_rom, ex.msg.size(), ex.ctx.size());
  e::MLDSAEmulatedSystem<V2, S> v2(env_v2, ex.msg.size(), ex.ctx.size());
  expect_polynomial_test<PUB, V2>(
      "ml-emulated", *rom.compile(), rom.statement(ex.pkey, ex.ctx),
      rom.witness(ex.msg, sig), *v2.compile(), v2.statement(ex.pkey, ex.ctx),
      v2.witness(ex.msg, sig));
}
TEST(V2Profile, MlDsa44Emulated) { mldsa44_emulated<ROMParams, V2Params>(); }
TEST(V2QProfile, MlDsa44Emulated) { mldsa44_emulated<QROMParams, V2QParams>(); }

// An environment variable set for a scope.
struct ScopedEnv {
  std::string name;
  ScopedEnv(const char *n, const char *value) : name(n) {
    ::setenv(n, value, 1);
  }
  ~ScopedEnv() { ::unsetenv(name.c_str()); }
};

// The ML-DSA-44 emulated proof of possession at V2's highest target (every
// round at most 2 / |K|, the skip opened to width 1), the measurement's
// highest-target row. Its odd domain's lookup phase (phase 1) needs the
// largest phase grind of the measured programs, WANT bits (13 at V2Params,
// 14 at V2QParams). The system compiles with that grind on phase 1, no
// phase is ground by more, every phase round meets the target at its
// grind, the compile report lists phase 1 for both domains with WANT bits
// and 2^WANT expected attempts, and a proof verifies.
template <class V2>
void mldsa44_emulated_highest_target(unsigned want) {
  namespace e = mldsa::emulated;
  using S = mldsa::MLDSA44;
  const ScopedEnv target("GH_ROUND_TARGET", "n2");
  const ScopedEnv width("GH_MIN_SKIP_WIDTH", "1");
  const auto &ex = mldsa::support::benchmark_example<S>();
  const mldsa::support::Existing<S> old{ex};
  const auto sig = old.signature();
  e::Env<V2> env;
  e::MLDSAEmulatedSystem<V2, S> sys(env, ex.msg.size(), ex.ctx.size());
  const auto c = sys.compile();
  EXPECT_EQ(c->phase_grind(1), want);
  for (const auto &[k, w] : c->phase_grinds()) EXPECT_LE(w, want) << k;
  for (size_t d = 0; d < c->num_domains(); ++d) {
    const DomainPlan p = c->compiled_domain(d).plan();
    EXPECT_EQ(p.round_target_num, 2u) << c->domain(d).name;
    for (const auto &x : p.own_rounds) {
      if (x.name.rfind("phase", 0) != 0) continue;
      EXPECT_EQ(x.grind, c->phase_grind(std::stoul(x.name.substr(5))))
          << x.name;
      EXPECT_LE((unsigned __int128)x.num,
                (unsigned __int128)p.round_target_num << x.grind)
          << x.name;
    }
  }
  // The report's line per domain of phase 1.
  const std::string report = c->report();
  const std::string ground = "; the phase is ground by " +
                             std::to_string(want) + " bits, 2^" +
                             std::to_string(want) + " = " +
                             std::to_string(uint64_t{1} << want) +
                             " expected attempts";
  for (const char *d : {"H", "A"}) {
    const size_t at =
        report.find("domain " + std::string(d) + ", phase 1: ");
    ASSERT_NE(at, std::string::npos) << d << "\n" << report;
    const std::string line = report.substr(at, report.find('\n', at) - at);
    EXPECT_NE(line.find(ground), std::string::npos) << line;
  }
  EXPECT_NE(report.find("domain A, phase 1: the round target 2/|K|: the "
                        "challenges' sum " +
                        std::string(want == 13 ? "15237" : "17409") +
                        " needs a grind of " + std::to_string(want) +
                        " bits" + ground),
            std::string::npos)
      << report;
  const auto prep = c->prepare(sys.statement(ex.pkey, ex.ctx));
  threads_testing::SeededEngine rng(7);
  const std::vector<uint8_t> proof = prep.prove(sys.witness(ex.msg, sig), rng);
  EXPECT_TRUE(prep.verify(proof));
}
TEST(V2Profile, MlDsa44EmulatedHighestTarget) {
  mldsa44_emulated_highest_target<V2Params>(13);
}
TEST(V2QProfile, MlDsa44EmulatedHighestTarget) {
  mldsa44_emulated_highest_target<V2QParams>(14);
}

// The ML-DSA-44 native proof of possession at PUB and at V2.
template <class PUB, class V2>
void mldsa44_native() {
  using S = mldsa::MLDSA44;
  const auto &ex = mldsa::support::benchmark_example<S>();
  const mldsa::support::Existing<S> old{ex};
  const auto sig = old.signature();
  mldsa::Env<PUB> env_rom;
  mldsa::Env<V2> env_v2;
  mldsa::MLDSANativeSystem<PUB, S> rom(env_rom, ex.msg.size(), ex.ctx.size());
  mldsa::MLDSANativeSystem<V2, S> v2(env_v2, ex.msg.size(), ex.ctx.size());
  expect_polynomial_test<PUB, V2>(
      "ml-native", *rom.compile(), rom.statement(ex.pkey, ex.ctx),
      rom.witness(ex.msg, sig), *v2.compile(), v2.statement(ex.pkey, ex.ctx),
      v2.witness(ex.msg, sig));
}
TEST(V2Profile, MlDsa44Native) { mldsa44_native<ROMParams, V2Params>(); }
TEST(V2QProfile, MlDsa44Native) { mldsa44_native<QROMParams, V2QParams>(); }

// The Falcon-512 emulated proof of possession at PUB and at V2.
template <class PUB, class V2>
void falcon512_emulated() {
  namespace e = falcon::emulated;
  using S = falcon::Falcon512;
  const e::Instance in = e::bench_instance<S>();
  e::Env<PUB> env_rom;
  e::Env<V2> env_v2;
  e::FalconEmulatedSystem<PUB, S> rom(env_rom, in.msg.size());
  e::FalconEmulatedSystem<V2, S> v2(env_v2, in.msg.size());
  expect_polynomial_test<PUB, V2>(
      "fn-emulated", *rom.compile(), rom.statement(in.hhat),
      rom.witness(in.nonce, in.msg, in.s2), *v2.compile(),
      v2.statement(in.hhat), v2.witness(in.nonce, in.msg, in.s2));
}
TEST(V2Profile, Falcon512Emulated) {
  falcon512_emulated<ROMParams, V2Params>();
}
TEST(V2QProfile, Falcon512Emulated) {
  falcon512_emulated<QROMParams, V2QParams>();
}

TEST(V2Profile, ProfileLists) {
  // The benches take the V2 parameters; the default profile is unchanged.
  EXPECT_EQ(param_sets::profile_ids(),
            (std::vector<std::string>{"wide", "narrow", "v2", "v2q"}));
  EXPECT_TRUE(param_sets::is_profile_id("v2"));
  EXPECT_TRUE(param_sets::is_profile_id("v2q"));
  EXPECT_FALSE(param_sets::is_profile_id("narrow-fp128"));
  EXPECT_FALSE(param_sets::is_profile_id(""));
  EXPECT_STREQ(param_sets::with_profile(
                   "v2", [](auto p) { return decltype(p)::kName; }),
               V2Params::kName);
  EXPECT_STREQ(param_sets::with_profile(
                   "v2q", [](auto p) { return decltype(p)::kName; }),
               V2QParams::kName);
  EXPECT_STREQ(
      param_sets::with_profile("", [](auto p) { return decltype(p)::kId; }),
      "wide");
  // The typed tests run the published parameter sets.
  static_assert(std::is_same_v<param_sets::Profiles,
                               ::testing::Types<QROMParams, ROMParams>>);
  // By id: the name a run records (a variant's is its base's), the Lean
  // parameter set, the ECDSA domain.
  EXPECT_EQ(param_sets::profile_name("narrow"), ROMParams::kName);
  EXPECT_EQ(param_sets::profile_name("wide"), QROMParams::kName);
  EXPECT_EQ(param_sets::profile_name("v2"), V2Params::kName);
  EXPECT_EQ(param_sets::profile_name("v2q"), V2QParams::kName);
  EXPECT_EQ(param_sets::profile_name("narrow-fp128"), ROMParams::kName);
  EXPECT_EQ(param_sets::profile_name("other"), "");
  EXPECT_EQ(compiler::lean_param_set("narrow"), "ROMParams");
  EXPECT_EQ(compiler::lean_param_set("narrow-fp128"), "ROMParams");
  EXPECT_EQ(compiler::lean_param_set("wide"), "QROMParams");
  EXPECT_EQ(compiler::lean_param_set("v2"), "V2Params");
  EXPECT_EQ(compiler::lean_param_set("v2q"), "V2QParams");
  EXPECT_EQ(compiler::lean_param_set("test"), "TestParams");
  EXPECT_TRUE(param_sets::has_ecdsa_field("narrow"));
  EXPECT_TRUE(param_sets::has_ecdsa_field("v2"));
  EXPECT_FALSE(param_sets::has_ecdsa_field("wide"));
  EXPECT_FALSE(param_sets::has_ecdsa_field("v2q"));
  // Each V2 profile has its own label in the digests.
  EXPECT_STRNE(V2Params::kDigestLabel, V2QParams::kDigestLabel);
  EXPECT_STRNE(V2Params::kDigestLabel, "");
  EXPECT_STRNE(V2QParams::kDigestLabel, "");
}

// A target's fallback enters a key or digest only where it differs from
// the rule the ROM and QROM parameter sets' digests were made under.
// The tracked applications' targets and the V2 sets' policy, pinned: the
// set's 2^-113.5 and 2^-236 without a fallback; the knee, 2^-123
// (ROM-sized) and 2^-251 (QROM-sized), for the mDL, the lattice proofs of
// possession, the native ML-DSA-44 ring, the carrier ML-DSA-44 and
// Falcon-512 rings, the native ML-DSA-65 ring ROM-sized, the native Falcon
// rings QROM-sized, SLH-DSA and the hash comparisons; the odd domain of
// ML-DSA native and of the native ML-DSA-44 ring QROM-sized with a skip of
// width 2; Falcon native's odd domain and the native Falcon rings
// ROM-sized at 2^-118.5 (Falcon-512) and 2^-107 (Falcon-1024); the other
// rings at the set's number, named; the set's policy: no narrower skip.
namespace pins {
constexpr bool same(const param_sets::DomainRounds &a, uint16_t half,
                    unsigned width = 0) {
  return a.target_half == half && a.min_skip_width == width;
}
constexpr const param_sets::ProofFormat &v2 = V2Params::kFormat;
constexpr const param_sets::ProofFormat &v2q = V2QParams::kFormat;
static_assert(same(v2.lattice_emulated.hash, 246) &&
              same(v2.lattice_emulated.odd, 246));
static_assert(same(v2q.lattice_emulated.hash, 502) &&
              same(v2q.lattice_emulated.odd, 502));
static_assert(same(v2.mldsa_native.hash, 246) &&
              same(v2.mldsa_native.odd, 246));
static_assert(same(v2q.mldsa_native.hash, 502) &&
              same(v2q.mldsa_native.odd, 502, 2));
static_assert(same(v2.falcon_native[0].hash, 246) &&
              same(v2.falcon_native[0].odd, 237) &&
              same(v2.falcon_native[1].hash, 246) &&
              same(v2.falcon_native[1].odd, 214));
static_assert(same(v2q.falcon_native[0].hash, 502) &&
              same(v2q.falcon_native[0].odd, 502) &&
              same(v2q.falcon_native[1].hash, 502) &&
              same(v2q.falcon_native[1].odd, 502));
static_assert(same(v2.mldsa_ring_native[0].hash, 246) &&
              same(v2.mldsa_ring_native[0].odd, 246) &&
              same(v2.mldsa_ring_native[1].hash, 246) &&
              same(v2.mldsa_ring_native[1].odd, 246) &&
              same(v2.mldsa_ring_native[2].hash, 227) &&
              same(v2.mldsa_ring_native[2].odd, 227));
static_assert(same(v2q.mldsa_ring_native[0].hash, 502) &&
              same(v2q.mldsa_ring_native[0].odd, 502, 2) &&
              same(v2q.mldsa_ring_native[1].hash, 472) &&
              same(v2q.mldsa_ring_native[1].odd, 472) &&
              same(v2q.mldsa_ring_native[2].hash, 472) &&
              same(v2q.mldsa_ring_native[2].odd, 472));
static_assert(same(v2.falcon_ring_native[0].odd, 237) &&
              same(v2.falcon_ring_native[1].odd, 214) &&
              same(v2q.falcon_ring_native[0].odd, 502) &&
              same(v2q.falcon_ring_native[1].odd, 502));
static_assert(same(v2.mldsa_ring_carrier[0].hash, 246) &&
              same(v2.mldsa_ring_carrier[0].odd, 246) &&
              same(v2.mldsa_ring_carrier[1].hash, 227) &&
              same(v2.mldsa_ring_carrier[1].odd, 227) &&
              same(v2.mldsa_ring_carrier[2].hash, 227) &&
              same(v2.mldsa_ring_carrier[2].odd, 227) &&
              same(v2q.mldsa_ring_carrier[0].hash, 502) &&
              same(v2q.mldsa_ring_carrier[0].odd, 502) &&
              same(v2q.mldsa_ring_carrier[1].hash, 472) &&
              same(v2q.mldsa_ring_carrier[1].odd, 472) &&
              same(v2q.mldsa_ring_carrier[2].hash, 472) &&
              same(v2q.mldsa_ring_carrier[2].odd, 472));
static_assert(same(v2.falcon_ring_carrier[0].odd, 246) &&
              same(v2.falcon_ring_carrier[1].odd, 227) &&
              same(v2q.falcon_ring_carrier[0].odd, 502) &&
              same(v2q.falcon_ring_carrier[1].odd, 472));
static_assert(same(v2.slh_dsa, 246) && same(v2q.slh_dsa, 502));
static_assert(same(v2.hash_comparison, 246) &&
              same(v2q.hash_comparison, 502));
// The published sets name no application target and no policy.
constexpr const param_sets::ProofFormat &rom = ROMParams::kFormat;
constexpr const param_sets::ProofFormat &qrom = QROMParams::kFormat;
static_assert(same(rom.lattice_emulated.hash, 0) &&
              same(rom.lattice_emulated.odd, 0) &&
              same(rom.mldsa_native.hash, 0) &&
              same(rom.mldsa_native.odd, 0) &&
              same(rom.falcon_native[0].odd, 0) &&
              same(rom.falcon_native[1].odd, 0) &&
              same(rom.mldsa_ring_native[0].odd, 0) &&
              same(rom.falcon_ring_native[0].odd, 0) &&
              same(rom.mldsa_ring_carrier[0].odd, 0) &&
              same(rom.falcon_ring_carrier[0].odd, 0) &&
              same(rom.slh_dsa, 0) && same(qrom.slh_dsa, 0) &&
              same(rom.hash_comparison, 0) &&
              same(qrom.hash_comparison, 0));
static_assert(same(qrom.lattice_emulated.hash, 0) &&
              same(qrom.lattice_emulated.odd, 0) &&
              same(qrom.mldsa_native.hash, 0) &&
              same(qrom.mldsa_native.odd, 0) &&
              same(qrom.falcon_native[0].odd, 0) &&
              same(qrom.falcon_native[1].odd, 0) &&
              same(qrom.mldsa_ring_carrier[0].odd, 0) &&
              same(qrom.falcon_ring_carrier[0].odd, 0));
}  // namespace pins
static_assert(V2Params::kTargets.ligero_half == 227 &&
              !V2Params::kTargets.own_round_fallback);
static_assert(V2QParams::kTargets.ligero_half == 472 &&
              !V2QParams::kTargets.own_round_fallback);
static_assert(V2Params::kFormat.mdoc_target_half == 246 &&
              V2Params::kFormat.falcon_native_field_target_half == 212 &&
              V2QParams::kFormat.falcon_native_field_target_half == 0);
static_assert(V2QParams::kFormat.mdoc_target_half == 0);
static_assert(V2Params::kFormat.min_skip_width == 16 &&
              V2QParams::kFormat.min_skip_width == 16);
// The column round's grind: one setting for both V2 sets, none in the
// published ones.
static_assert(V2Params::kFormat.column_grind_bits ==
                  param_sets::kV2ColumnGrindBits &&
              V2QParams::kFormat.column_grind_bits ==
                  param_sets::kV2ColumnGrindBits &&
              V2Params::kFormat.column_grind_gain ==
                  param_sets::kV2ColumnGrindGain &&
              ROMParams::kFormat.column_grind_bits == 0);
static_assert(ROMParams::kFormat.min_skip_width == 1 &&
              ROMParams::kFormat.mdoc_target_half == 0 &&
              ROMParams::kFormat.falcon_native_field_target_half == 0);

// A V2 set has no default target: a domain that names none is refused, also
// under the measurement's override; a published set's takes the set's.
static_assert(V2Params::kTargets.named_only && V2QParams::kTargets.named_only &&
              !ROMParams::kTargets.named_only &&
              !QROMParams::kTargets.named_only);
template <class P>
void expect_named_only() {
  EXPECT_THROW(domain_target<P>(0), std::runtime_error);
  EXPECT_EQ(domain_target<P>(246), (compiler::LigeroTarget{246, false}));
  EXPECT_EQ((published_rounds<P, typename P::HashField>().target_half),
            P::kTargets.ligero_half);
  const mldsa::Env<P> env;
  EXPECT_THROW(
      domain_profile<P>(env.hf, env.rsh, param_sets::DomainRounds{}),
      std::runtime_error);
}
TEST(V2Profile, DomainsNameTheirTarget) {
  expect_named_only<V2Params>();
  expect_named_only<V2QParams>();
  EXPECT_EQ(domain_target<ROMParams>(0), ligero_target<ROMParams>());
  EXPECT_EQ(domain_target<QROMParams>(0), ligero_target<QROMParams>());
}

// The benches' records at a V2 set P name a system with P's seal and label
// only: any other is refused, unless the invocation names it a measurement.
template <class P>
void expect_set_required() {
  using System = format_testing::OneDomain<P>;
  const auto refused = [](const CompileProfile &cp) {
    const System t(16, cp);
    EXPECT_THROW(bench_hook::require_set(*t.c, P::kId), bench::UsageError);
    // The name of another set asks for nothing of this one.
    EXPECT_NO_THROW(bench_hook::require_set(*t.c, ROMParams::kId));
    bench::unsealed_ablation() = true;
    EXPECT_NO_THROW(bench_hook::require_set(*t.c, P::kId));
    bench::unsealed_ablation() = false;
  };
  const CompileProfile set = mac_profile<P>("gh-set-test");
  EXPECT_NO_THROW(
      bench_hook::require_set(*System(16, set).c, P::kId));
  refused(CompileProfile{});
  CompileProfile unsealed = set;
  unsealed.seal = false;
  refused(unsealed);
  CompileProfile unlabelled = set;
  unlabelled.param_set.clear();
  refused(unlabelled);
}
TEST(V2Profile, BenchRefusesAnotherSystem) {
  expect_set_required<V2Params>();
  expect_set_required<V2QParams>();
}

TEST(V2Profile, TargetFallbackInDigests) {
  using compiler::LigeroTarget;
  EXPECT_FALSE(compiler::target_names_fallback(LigeroTarget::kClassical));
  EXPECT_FALSE(compiler::target_names_fallback(LigeroTarget::kPostQuantum));
  EXPECT_FALSE(
      compiler::target_names_fallback(LigeroTarget::kClassicalFallback));
  EXPECT_TRUE(compiler::target_names_fallback(LigeroTarget{227, false}));
  EXPECT_TRUE(compiler::target_names_fallback(LigeroTarget{240, true}));
  EXPECT_FALSE(compiler::target_names_fallback(LigeroTarget{240, false}));
}

}  // namespace
}  // namespace proofs::gordiehowe::examples
