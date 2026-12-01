// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the link in the exponent (CompileProfile::
// exponent_link; link.h, compiler/mac.h's link) in its rescaled case,
// between GF(2^128) and F_p256 (2^q p >= 2^128 - 1: two trees under two
// rescalings, and a conversion round), at the V2 parameters.
//
// On a system of two domains (tests/gordiehowe_link_testing.h): the shape
// and the zero-knowledge layout, the MAC without the flag, the cheaters,
// the tampered messages and proof bytes, link.h's arithmetic and the
// conversion round's count.
// On the mDL with the link: the honest proof verifies on this thread and
// on the pool, one seed gives the same proof on either, the three crossing
// values (768 bits) leave the P-256 domain's commitment and no MAC is
// left, and a witness whose domains differ in e or in dpky (each domain
// valid on its own) is rejected.
// The exact case (the lattice statements' fields) is
// tests/gordiehowe_link_test.cc's.

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/plan_program.h"
#include "gordiehowe/compiler/v2_export.h"
#include "gordiehowe/examples/mdoc/mdoc_fixture.h"
#include "gordiehowe/link.h"
#include "gordiehowe/proof_bytes.h"
#include "gordiehowe/tests/gordiehowe_link_testing.h"
#include "gordiehowe/threads_testing.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples::mdoc::full {
namespace {

using param_sets::V2Params;

static_assert(!param_sets::ROMParams::kFormat.mdoc_exponent_link);
// The mDL names the link for itself at the V2 parameters; the lattice
// applications keep the MAC.
static_assert(param_sets::V2Params::kFormat.mdoc_exponent_link &&
              !param_sets::V2Params::kFormat.lattice_exponent_link &&
              !param_sets::V2Params::kFormat.lattice_native_exponent_link);

using LinkTwo = link_testing::LinkTwo<Sys, HF, AF>;

std::unique_ptr<LinkTwo> two(bool link) {
  CompileProfile cp = examples::mac_profile<V2Params>("gh-link-test");
  cp.exponent_link = link;
  return std::make_unique<LinkTwo>(hf(), af(), list_h_profile<V2Params>(),
                                   list_a_profile<V2Params>(), 96, cp);
}
const LinkTwo &linked() {
  static const LinkTwo *m = two(true).release();
  return *m;
}
const LinkTwo &unlinked() {
  static const LinkTwo *m = two(false).release();
  return *m;
}

TEST(ExponentLink, Shape) {
  const link::Shape sh = linked().shape();
  // The rescaled case: a prime field, two trees over the same leaves.
  EXPECT_FALSE(sh.exact);
  EXPECT_EQ(sh.coords, 1u);
  EXPECT_EQ(sh.trees, 2u);
  EXPECT_EQ(sh.rescalings(), 2u);
  EXPECT_EQ(sh.mask_bits, 256u);
  EXPECT_EQ(sh.qbits, 9u);
  link_testing::expect_shape(linked(), unlinked());
}
TEST(ExponentLink, OffKeepsTheMac) { link_testing::expect_mac(unlinked()); }
TEST(ExponentLink, Cheaters) { link_testing::expect_cheaters(linked()); }
TEST(ExponentLink, RejectedMessages) {
  link_testing::expect_messages(linked());
}
TEST(ExponentLink, RejectedProofBytes) {
  link_testing::expect_bytes(linked());
}
TEST(ExponentLink, Arithmetic) {
  link_testing::expect_arithmetic(hf(), af());
  // The conversion round's count at 1,024 leaves: (2 floor(2^10 p / M) +
  // 1)^2, below 2^279.
  const WideUint p = field_characteristic(af());
  const WideUint count = link::conversion_count(p, 10, 128);
  EXPECT_TRUE(count < WideUint::pow2(279));
  EXPECT_TRUE(WideUint::pow2(277) < count);
}

// ----------------------------------------------------------- the mDL --

Built &mdl() {
  static Built *b = [] {
    CompileProfile cp = compile_profile<V2Params>(true);
    cp.exponent_link = true;
    return new Built(build(list_h_profile<V2Params>(),
                           list_a_profile<V2Params>(), 1,
                           examples::mdoc::kBlocks, true, {}, &cp));
  }();
  return *b;
}

bool accepts(const Built &b, const Instance &x, std::string *why = nullptr) {
  auto prep = b.c->prepare(b.sys->statement(x.statement));
  Sys::ProveOptions opt;
  opt.require_satisfied = false;
  SecureRandomEngine rng;
  try {
    return prep.verify(prep.prove(b.sys->witness(x.data), rng, opt));
  } catch (const std::exception &e) {
    if (why != nullptr) *why = e.what();
    return false;
  }
}

TEST(ExponentLinkMdoc, HonestAndShape) {
  Built &b = mdl();
  const Instance x = instance_of(bench_case(3, 1));
  auto prep = b.c->prepare(b.sys->statement(x.statement));
  for (const bool multi : {false, true}) {
    Sys::ProveOptions opt;
    opt.multithreaded = multi;
    ProofBytes pb;
    opt.proof_bytes = &pb;
    SecureRandomEngine rng;
    const auto proof = prep.prove(b.sys->witness(x.data), rng, opt);
    EXPECT_TRUE(prep.verify(proof));
    EXPECT_TRUE(prep.verify(proof, nullptr, /*multithreaded=*/true));
    EXPECT_EQ(pb.late_total(), 0u);
    EXPECT_EQ(pb.domains.at(1).link, AF::kBytes + 3u);
    EXPECT_GT(pb.domains.at(0).link_gkr, 0u);
    auto bad = proof;
    bad[pb.seed + pb.domains.at(0).total() + pb.domains.at(1).batch + 5] ^= 4;
    EXPECT_FALSE(prep.verify(bad));
    bad = proof;
    bad[pb.seed + pb.domains.at(0).batch + 9] ^= 4;
    EXPECT_FALSE(prep.verify(bad));
  }
  // One seed, one proof, on this thread and on the pool.
  std::vector<std::vector<uint8_t>> proofs;
  for (const bool multi : {false, true}) {
    Sys::ProveOptions opt;
    opt.multithreaded = multi;
    opt.serial_commitments = true;
    threads_testing::SeededEngine rng(7);
    proofs.push_back(prep.prove(b.sys->witness(x.data), rng, opt));
  }
  EXPECT_TRUE(proofs[0] == proofs[1]) << "serial and pool proofs";
  const std::string report = b.c->report();
  EXPECT_NE(report.find("768 shared bits leave A's commitment"),
            std::string::npos);
  EXPECT_NE(report.find("768 of 768 equal bits"), std::string::npos) << report;
  EXPECT_NE(report.find("link_inputs=768"), std::string::npos);
  EXPECT_EQ(report.find("Boolean checks"), std::string::npos) << report;
  for (size_t id = 0; id < b.c->nodes().size(); ++id)
    EXPECT_NE(b.c->nodes()[id].name.rfind("mac.", 0), 0u)
        << b.c->nodes()[id].name;
}

// Each domain valid on its own, the two differing in one crossing value.
TEST(ExponentLinkMdoc, CrossingMismatchRejected) {
  Built &b = mdl();
  const Instance base = instance_of(bench_case(3, 1));
  std::mt19937_64 g(1135);
  {
    std::string why;
    EXPECT_TRUE(accepts(b, resigned(base, agreeing(g), g), &why))
        << "re-signed honest: " << why;
  }
  {
    Resign r = agreeing(g);
    r.other_digest = true;
    EXPECT_FALSE(accepts(b, resigned(base, r, g))) << "e";
  }
  {
    Resign r = agreeing(g);
    r.device_d = negate_scalar(r.device_d);
    r.device_q = gmult(r.device_d);
    EXPECT_FALSE(accepts(b, resigned(base, r, g))) << "dpky";
  }
}

// A linked input of A that is no bit while H's is one: one entry of A's
// e, dpkx or dpky raised by 2. A commits no cell and makes no Boolean
// check of a linked input; the link's message binds A's input claim to
// H's committed bits, so the verifier rejects the proof whatever A's own
// constraints make of the changed input. A prover that forms no proof at
// all (a generator of A refuses the value) is no acceptance either; the
// test prints which of the two happened.
TEST(ExponentLinkMdoc, NonBooleanLinkedInputRejected) {
  Built &b = mdl();
  const Instance x = instance_of(bench_case(3, 1));
  const DomainPlan a = b.c->compiled_domain(1).plan();
  ASSERT_TRUE(a.link.odd);
  std::vector<size_t> linked;
  for (size_t id = 0; id < b.c->nodes().size(); ++id) {
    const auto &n = b.c->nodes()[id];
    const auto ends = [&n](const std::string &s) {
      return n.name == s || (n.name.size() > s.size() &&
                             n.name.compare(n.name.size() - s.size() - 1,
                                            s.size() + 1, "." + s) == 0);
    };
    if (n.domain == 1 && n.type.base == Base::kBit && n.n == 256 &&
        n.kind == Kind::kAdvice && (ends("e") || ends("dpkx") || ends("dpky")))
      linked.push_back(id);
  }
  ASSERT_EQ(linked.size(), 3u);
  using Value = Sys::Assignment::Value;
  using AV = std::vector<AF::Elt>;
  size_t verifier = 0, prover = 0;
  for (const size_t node : linked)
    for (const size_t at : {size_t(0), size_t(100), size_t(255)}) {
      auto prep = b.c->prepare(b.sys->statement(x.statement));
      Sys::ProveOptions opt;
      opt.require_satisfied = false;
      opt.tamper_unchecked = true;
      opt.tamper = [node, at](size_t id, Value &v) {
        if (id != node) return;
        af().add(std::get<AV>(v).at(at), af().of_scalar(2));
      };
      SecureRandomEngine rng;
      std::vector<uint8_t> proof;
      try {
        proof = prep.prove(b.sys->witness(x.data), rng, opt);
      } catch (const std::exception &) {
        ++prover;
        continue;
      }
      ++verifier;
      EXPECT_FALSE(prep.verify(proof))
          << b.c->nodes()[node].name << "[" << at << "] + 2 ACCEPTED";
    }
  std::printf("GH_MDL_LINK_NON_BOOLEAN verifier_rejections=%zu "
              "prover_refusals=%zu\n",
              verifier, prover);
  EXPECT_EQ(verifier + prover, 9u);
  EXPECT_GT(verifier, 0u);
}

// ------------------------------------------- the mDL's default at V2 --

// The proof of X by B at seed 7 with serial commitments, checked.
std::vector<uint8_t> seeded_proof(const Built &b, const Instance &x) {
  auto prep = b.c->prepare(b.sys->statement(x.statement));
  Sys::ProveOptions opt;
  opt.serial_commitments = true;
  threads_testing::SeededEngine rng(7);
  std::vector<uint8_t> proof = prep.prove(b.sys->witness(x.data), rng, opt);
  EXPECT_TRUE(prep.verify(proof));
  return proof;
}
bool has_round(const DomainPlan &p, const std::string &name) {
  for (const auto &x : p.own_rounds)
    if (x.name == name) return true;
  return false;
}
bool has_mac_node(const Built &b) {
  for (size_t id = 0; id < b.c->nodes().size(); ++id)
    if (b.c->nodes()[id].name.rfind("mac.", 0) == 0) return true;
  return false;
}

// The mDL as its bench builds it at the V2 parameters takes the link (the
// application's setting, ProofFormat::mdoc_exponent_link): no MAC is left,
// the MAC key's rounds are gone, the link's rounds are listed on its two
// domains, and the plan and program exports refuse the system naming the
// link. The relation is the parameter set's (mdoc_testing.h's checks_for:
// the document type's and the namespace's windows at V2 and the walk of
// valueDigests that puts each disclosed digest in the namespace's map, in
// domain H under either form). With the MAC, by the compile profile or by
// the measurement's GH_EXPONENT_LINK=0, the same statement still proves and
// verifies, with a MAC and no link, and its proof is the larger. The
// published parameters' mDL has the MAC.
TEST(ExponentLinkMdoc, DefaultAtV2AndTheMacBeside) {
  const Instance x = instance_for<V2Params>(bench_case(3, 1));
  const examples::mdoc::MdocChecks checks = checks_for<V2Params>(x.statement);
  EXPECT_EQ(checks.windows(), 2u);
  EXPECT_EQ(checks.walk_steps, examples::mdoc::kWalkSteps);
  EXPECT_TRUE(checks.signature_range);
  unsetenv("GH_EXPONENT_LINK");
  EXPECT_TRUE(compile_profile<V2Params>().exponent_link);
  EXPECT_FALSE(compile_profile<param_sets::ROMParams>().exponent_link);
  const Built link = build_list_radius<V2Params>(
      1, examples::mdoc::kBlocks, true, {}, checks);
  ASSERT_EQ(link.c->num_domains(), 2u);
  const DomainPlan h = link.c->compiled_domain(0).plan();
  const DomainPlan a = link.c->compiled_domain(1).plan();
  EXPECT_TRUE(h.link.binary && a.link.odd);
  EXPECT_FALSE(h.link.exact);
  EXPECT_EQ(a.link.shared, 768u);
  EXPECT_EQ(a.link.trees, 2u);
  EXPECT_FALSE(has_mac_node(link));
  EXPECT_TRUE(h.mac_keys.empty() && a.mac_keys.empty());
  EXPECT_TRUE(has_round(a, "link.eta"));
  EXPECT_TRUE(has_round(a, "link.conversion"));
  for (const char *r : {"link.gkr.weights", "link.gkr.point", "link.gkr.round",
                        "link.gkr.terminal", "link.gkr.alpha"})
    EXPECT_TRUE(has_round(h, r)) << r;
  // The export refuses the linked system by the link's name.
  const std::string why = compiler::v2_system_unsupported(*link.c);
  EXPECT_NE(why.find("the system has a link in the exponent"),
            std::string::npos)
      << why;
  for (const bool program : {false, true}) {
    std::string thrown;
    const compiler::ExportMeta meta{"mdoc", V2Params::kId, "test", "test", 0,
                                    0};
    try {
      if (program)
        compiler::build_program(*link.c, meta);
      else
        compiler::export_lean_plan(*link.c, meta);
    } catch (const std::exception &e) {
      thrown = e.what();
    }
    EXPECT_NE(thrown.find("the system has a link in the exponent"),
              std::string::npos)
        << thrown;
  }

  // The MAC, by the measurement's switch and by the compile profile.
  setenv("GH_EXPONENT_LINK", "0", 1);
  EXPECT_FALSE(compile_profile<V2Params>().exponent_link);
  const Built mac = build_list_radius<V2Params>(
      1, examples::mdoc::kBlocks, true, {}, checks);
  unsetenv("GH_EXPONENT_LINK");
  CompileProfile cp = compile_profile<V2Params>(true);
  cp.exponent_link = false;
  const Built mac2 = build(list_h_profile<V2Params>(),
                           list_a_profile<V2Params>(), 1,
                           examples::mdoc::kBlocks, true, {}, &cp, checks);
  for (const Built *m : {&mac, &mac2}) {
    const DomainPlan mh = m->c->compiled_domain(0).plan();
    const DomainPlan ma = m->c->compiled_domain(1).plan();
    EXPECT_FALSE(mh.link.binary || ma.link.odd);
    EXPECT_TRUE(has_mac_node(*m));
    EXPECT_FALSE(has_round(ma, "link.eta"));
    EXPECT_FALSE(has_round(mh, "link.gkr.round"));
  }
  const std::vector<uint8_t> pl = seeded_proof(link, x);
  const std::vector<uint8_t> pm = seeded_proof(mac, x);
  const std::vector<uint8_t> pm2 = seeded_proof(mac2, x);
  EXPECT_TRUE(pm == pm2) << "the switch and the profile name one system";
  EXPECT_LT(pl.size(), pm.size());
  std::printf("GH_MDL_LINK seed=7 link_bytes=%zu mac_bytes=%zu\n", pl.size(),
              pm.size());
  // The published parameters' mDL keeps the MAC.
  const Built rom = build_list_radius<param_sets::ROMParams>(1);
  EXPECT_TRUE(has_mac_node(rom));
  EXPECT_FALSE(rom.c->compiled_domain(1).plan().link.odd);
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::mdoc::full
