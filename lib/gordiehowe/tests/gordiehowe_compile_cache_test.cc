// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe compile cache (compiler/compile_cache.h; gordiehowe_test
// binary): a system compiled from the cache has the digest, report,
// circuit ids and plan export of a fresh compile and proves and verifies
// against it, under the test profile and under measured rates with a
// Ligero target (a provisional pass, placement costs, the tableau search);
// a changed domain profile, placement rate, compile profile, relation or
// test hook on a stored decision misses the cache; an entry that fails its
// checks (its hash, its key, a record that does not fit) is discarded and
// replaced; a circuit closure without a key, or a rate request scan, is
// not stored.

#include <algorithm>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include <unistd.h>

#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/plan_program.h"
#include "gordiehowe/compiler/realized_program_io.h"
#include "gordiehowe/tests/gordiehowe_test.h"
#include "gordiehowe/membership.h"
#include "util/diagnostics.h"

namespace proofs::gordiehowe {
namespace {

using Kind = CacheOutcome::Kind;
using Profile = DomainProfile<AF, RSA, SHA384>;

// The test profile at Ligero rate RATE and NREQ opened columns, block_enc
// from the same parameters.
Profile profile_at(size_t rate, size_t nreq) {
  Profile p = env().profile();
  p.rate = rate;
  p.nreq = nreq;
  const RS *r = &env().rs;
  p.block_enc = [r, rate, nreq](const Circuit<AF> &, size_t nw, size_t nq) {
    return r->block_enc<SHA384>("gordiehowe", nw, nq, rate, nreq);
  };
  return p;
}

// The test profile under measured placement rates (so a provisional pass
// runs and placements are costed) and the classical Ligero target (so the
// tableau search runs).
Profile measured_profile() {
  Profile p = env().profile();
  p.rates.gkr_term = 0.25;
  p.rates.commit_full = 1.5;
  p.rates.stage.chains = {{{1, 4}, 1, 1, 1, 1, 1, 1},
                          {{1, 2, 4}, 1, 1, 1, 1, 1, 1}};
  p.target = compiler::LigeroTarget::kClassical;
  p.block_grid = compiler::BlockGrid::kPowerOfTwoBlock;
  return p;
}

// The plan export of C, or the message it fails with.
std::string plan_export(const Sys::Compiled &c) {
  try {
    return compiler::export_lean_plan(c, {"cache", "test", "x", "x"});
  } catch (const std::exception &e) {
    return std::string("failed: ") + e.what();
  }
}

// A fresh cache directory under the test's temporary directory, removed
// with the fixture.
struct CacheDir {
  std::string dir = ::testing::TempDir() + "/gh-compile-cache-" +
                    std::to_string(static_cast<long>(::getpid())) + "-" +
                    ::testing::UnitTest::GetInstance()
                        ->current_test_info()
                        ->name();
  CacheDir() { std::filesystem::remove_all(dir); }
  ~CacheDir() { std::filesystem::remove_all(dir); }
  CompileCache cache() const { return CompileCache{dir}; }
  size_t entries() const {
    if (!std::filesystem::exists(dir)) return 0;
    size_t n = 0;
    for (const auto &e : std::filesystem::directory_iterator(dir))
      n += e.path().extension() == ".ghcc";
    return n;
  }
};

// The cached relation: x, four Subfield values, rows of the public table
// rows and below 1000 (assert_in's keyed lookup closure and the range
// lowering's digits), and y = x * x + C in the circuit, z = x + 5 in
// affine rows.
struct CachedSystem {
  Sys cs{"gh-compile-cache"};
  Ref<AF> rows, x, y, z;
  explicit CachedSystem(const Profile &p, uint64_t c = 3) {
    auto &A = cs.domain(p, "A");
    const auto r = A.pub(Subfield{}, "rows", 8);
    const auto xs = A.priv(Subfield{}, "x", 4);
    const auto ys = A.priv(Field{}, "y", 4);
    const auto zs = A.priv(Field{}, "z", 4);
    assert_in(xs, in_table(cs, "t", r), "m");
    assert_range(xs, 1000, "r");
    assert_zero(xs * xs + c - ys, "square").pin(Placement::kCircuit);
    assert_zero(xs + 5 - zs, "shift");
    rows = r;
    x = xs;
    y = ys;
    z = zs;
  }
  std::unique_ptr<Sys::Compiled> compile(const CompileCache &cache,
                                         const CompileProfile &cp = {}) {
    return gordiehowe::compile(cs, cp, cache);
  }
  std::unique_ptr<Sys::Compiled> compile(const CompileOptions &options) {
    return gordiehowe::compile(cs, CompileProfile{}, options);
  }
  Assignment statement() const {
    const AF &af = env().af;
    Vec r;
    for (uint64_t v : {7, 11, 13, 17, 19, 23, 29, 31})
      r.push_back(af.of_scalar(v));
    Assignment st;
    st.set(rows, r);
    return st;
  }
  Assignment witness(uint64_t c = 3) const {
    const AF &af = env().af;
    Vec xv, yv, zv;
    for (uint64_t v : {11, 29, 7, 11}) {
      xv.push_back(af.of_scalar(v));
      yv.push_back(af.of_scalar(v * v + c));
      zv.push_back(af.of_scalar(v + 5));
    }
    Assignment w;
    w.set(x, xv).set(y, yv).set(z, zv);
    return w;
  }
};

// A proof by A's prover verifies under B (both compiled from one relation).
bool proves_across(const Sys::Compiled &a, const Sys::Compiled &b,
                   const CachedSystem &s) {
  SecureRandomEngine rng;
  const auto proof = a.prepare(s.statement()).prove(s.witness(), rng);
  // A proof of another format may fail to parse.
  try {
    return b.prepare(s.statement()).verify(proof);
  } catch (const std::runtime_error &) {
    return false;
  }
}

// Under PROFILE: a fresh compile, a stored one and a hit, with one digest,
// report, circuit ids and plan export; proofs cross between the hit and
// the fresh system; a witness off the table fails under the hit.
void cached_matches_fresh(const CacheDir &d, const Profile &profile) {
  CachedSystem s0(profile);
  const auto fresh = s0.compile(CompileCache{});
  EXPECT_EQ(fresh->cache().kind, Kind::kOff);

  CachedSystem s1(profile);
  const auto stored = s1.compile(d.cache());
  EXPECT_EQ(stored->cache().kind, Kind::kStored) << stored->cache().reason;
  EXPECT_EQ(d.entries(), 1u);
  EXPECT_EQ(stored->digest(), fresh->digest());

  CachedSystem s2(profile);
  const auto hit = s2.compile(d.cache());
  ASSERT_EQ(hit->cache().kind, Kind::kHit) << hit->cache().reason;
  EXPECT_EQ(hit->cache().file, stored->cache().file);
  EXPECT_EQ(hit->digest(), fresh->digest());
  EXPECT_EQ(hit->report(), fresh->report());
  EXPECT_EQ(plan_export(*hit), plan_export(*fresh));
  // The hit's realized program is the fresh compile's, byte for byte, and
  // so is its Lean module.
  EXPECT_EQ(ir::write_program(hit->program()), ir::write_program(fresh->program()));
  const compiler::ExportMeta meta{"compile-cache", "test", "", "", 0, 0, ""};
  EXPECT_EQ(compiler::export_lean_program(*hit, meta),
            compiler::export_lean_program(*fresh, meta));
  EXPECT_EQ(plan_export(*hit).rfind("failed", 0), std::string::npos)
      << plan_export(*hit);
  for (size_t i = 0; i < hit->num_domains(); ++i)
    EXPECT_EQ(std::string(reinterpret_cast<const char *>(
                              hit->compiled_domain(i).circuit_id()),
                          Sys::Compiled::Hash::kDigestSize),
              std::string(reinterpret_cast<const char *>(
                              fresh->compiled_domain(i).circuit_id()),
                          Sys::Compiled::Hash::kDigestSize));
  EXPECT_TRUE(proves_across(*hit, *fresh, s2));
  EXPECT_TRUE(proves_across(*fresh, *hit, s2));
  // A witness off the table fails under the loaded circuit.
  const AF &af = env().af;
  Assignment bad = s2.witness();
  bad.set(s2.x, Vec{af.of_scalar(12), af.of_scalar(29), af.of_scalar(7),
                    af.of_scalar(11)});
  SecureRandomEngine rng;
  bool rejected = true;
  try {
    rejected = !hit->prepare(s2.statement())
                    .verify(hit->prepare(s2.statement()).prove(bad, rng));
  } catch (const std::exception &) {
  }
  EXPECT_TRUE(rejected);
}

TEST(GordieHoweCompileCache, CachedMatchesFresh) {
  const CacheDir d;
  cached_matches_fresh(d, env().profile());
}

// Measured rates and a Ligero target: the hit reads the provisional
// tableau, the placements and the Ligero choice from the entry.
TEST(GordieHoweCompileCache, CachedMatchesFreshMeasured) {
  const CacheDir d;
  ASSERT_TRUE(measured_profile().rates.measured());
  cached_matches_fresh(d, measured_profile());
}

// A compile option that changes a stored decision (the Ligero choice's
// forced repetitions or masking, a forced packing chain) is in the key: the
// system misses and stores its own entry.
TEST(GordieHoweCompileCache, TestHooksMiss) {
  const CacheDir d;
  CachedSystem s0(measured_profile());
  const auto base = s0.compile(d.cache());
  ASSERT_EQ(base->cache().kind, Kind::kStored) << base->cache().reason;
  auto misses = [&](const char *what, CompileOptions o) {
    SCOPED_TRACE(what);
    o.cache = d.cache();
    CachedSystem s(measured_profile());
    const auto c = s.compile(o);
    EXPECT_EQ(c->cache().kind, Kind::kStored) << c->cache().reason;
    EXPECT_NE(c->cache().file, base->cache().file);
  };
  CompileOptions o;
  o.ldt_reps = 2;
  misses("forced repetitions", o);
  o = {};
  o.domain_ldt_reps["A"] = 2;
  misses("forced repetitions of A", o);
  o = {};
  o.ligero_masking = LigeroMasking::kUntested;
  misses("forced masking", o);
  o = {};
  o.forced_chains = {{{1, 4}, {1, 2, 4}}};
  misses("forced chain", o);
  CachedSystem again(measured_profile());
  EXPECT_EQ(again.compile(d.cache())->cache().kind, Kind::kHit);
}

// The rate run's request scan (diagnostics::Options::rate_requests) needs
// the placement rule to run, so it compiles without the cache.
TEST(GordieHoweCompileCache, RateRequestsNotStored) {
  const CacheDir d;
  const diagnostics::Options before = diagnostics::options();
  ASSERT_TRUE(before.rate_requests.empty());
  const std::string scan = d.dir + "-requests.txt";
  diagnostics::Options scanning = before;
  scanning.rate_requests = scan;
  diagnostics::set(scanning);
  CachedSystem s(measured_profile());
  const auto c = s.compile(d.cache());
  diagnostics::set(before);
  std::filesystem::remove(scan);
  EXPECT_EQ(c->cache().kind, Kind::kNotStored);
  EXPECT_NE(c->cache().reason.find("rate request scan"), std::string::npos)
      << c->cache().reason;
  EXPECT_EQ(d.entries(), 0u);
}

// The polynomial opening test (DomainProfile::polynomial_test): the hit
// reads its parameters (the batching degree among them) from the entry;
// the flag enters the key and the digest; forced repetitions are the
// batching round's.
TEST(GordieHoweCompileCache, PolynomialTest) {
  const CacheDir d;
  Profile p = measured_profile();
  p.polynomial_test = true;
  cached_matches_fresh(d, p);
  CachedSystem s0(p), s1(measured_profile());
  const auto poly = s0.compile(d.cache());
  const auto split = s1.compile(d.cache());
  EXPECT_EQ(poly->cache().kind, Kind::kHit) << poly->cache().reason;
  EXPECT_EQ(split->cache().kind, Kind::kStored) << split->cache().reason;
  EXPECT_NE(poly->digest(), split->digest());
  const DomainPlan a = poly->compiled_domain(0).plan();
  EXPECT_TRUE(a.polynomial);
  EXPECT_FALSE(split->compiled_domain(0).plan().polynomial);
  EXPECT_EQ(a.block_enc, a.k + a.N);
  EXPECT_GE(a.agreement, 2 * a.k + a.batch_degree);
  EXPECT_EQ(a.ldt_reps, 1u);
  EXPECT_FALSE(proves_across(*poly, *split, s0));
  CompileOptions two;
  two.ldt_reps = 2;
  CachedSystem s2(p);
  const auto c2 = s2.compile(two);
  EXPECT_EQ(c2->compiled_domain(0).plan().ldt_reps, 2u);
  EXPECT_NE(c2->digest(), poly->digest());
  EXPECT_TRUE(proves_across(*c2, *c2, s2));
  EXPECT_FALSE(proves_across(*c2, *poly, s2));
}

// The cells the encoder of GRID computes for P's committed rows.
uint64_t encoded_cells(const DomainPlan &p, compiler::BlockGrid grid) {
  return uint64_t(p.nrow) * compiler::encoded_cells(grid, p.block_enc);
}

// The bytes of one proof by C, and its bytes by component.
size_t proof_size(const Sys::Compiled &c, const CachedSystem &s,
                  ProofBytes *pb = nullptr) {
  SecureRandomEngine rng;
  ProveOptions opt;
  opt.proof_bytes = pb;
  return c.prepare(s.statement()).prove(s.witness(), rng, opt).size();
}

// The polynomial opening test's tableau search over the inverse rates
// (DomainProfile::rate_max, work_percent, saving_percent): the choice at
// the profile's rate is the reference; the searched choice has a rate in
// range, cells within the work guard of the reference's and a proof no
// larger than the reference's; without the guard (a large work_percent, or
// a saving_percent of 0) the choice is the smallest proof's; the exchange
// rate (saving_per_work_percent) refuses candidates whose saving does not
// cover their added cells; the knobs enter the key; a forced rate
// (CompileOptions) is taken, by domain name first.
TEST(GordieHoweCompileCache, TableauRateSearch) {
  const CacheDir d;
  Profile base = measured_profile();
  base.polynomial_test = true;
  CachedSystem s0(base);
  const auto ref = s0.compile(d.cache());
  ASSERT_EQ(ref->cache().kind, Kind::kStored) << ref->cache().reason;
  const DomainPlan r = ref->compiled_domain(0).plan();
  EXPECT_EQ(r.rate, base.rate);

  // A rate_max no larger than the rate searches the rate alone: the
  // reference's entry.
  Profile same = base;
  same.rate_max = base.rate;
  same.work_percent = 150;
  CachedSystem s_same(same);
  EXPECT_EQ(s_same.compile(d.cache())->cache().kind, Kind::kHit);

  Profile p = base;
  p.rate_max = 16;
  p.work_percent = 110;
  p.saving_percent = 100;
  CachedSystem s1(p);
  const auto c = s1.compile(d.cache());
  ASSERT_EQ(c->cache().kind, Kind::kStored) << c->cache().reason;
  const DomainPlan a = c->compiled_domain(0).plan();
  EXPECT_TRUE(a.polynomial);
  EXPECT_GE(a.rate, base.rate);
  EXPECT_LE(a.rate, 16u);
  EXPECT_EQ(a.block_enc, a.k + a.N);
  EXPECT_GE(a.commit_bits, a.target);
  EXPECT_GE(a.column_bits, a.target);
  EXPECT_LE(100 * encoded_cells(a, base.block_grid),
            110 * encoded_cells(r, base.block_grid));
  // The fixed bytes of a proof (its bytes outside the Merkle path, whose
  // length varies from proof to proof).
  auto fixed = [](const Sys::Compiled &cc, const CachedSystem &s) {
    ProofBytes pb;
    const size_t n = proof_size(cc, s, &pb);
    return n - pb.domains.at(0).zk.path;
  };
  EXPECT_LE(fixed(*c, s1), fixed(*ref, s0));
  CachedSystem s1b(p);
  const auto hit = s1b.compile(d.cache());
  EXPECT_EQ(hit->cache().kind, Kind::kHit) << hit->cache().reason;
  EXPECT_EQ(hit->digest(), c->digest());
  EXPECT_TRUE(proves_across(*c, *hit, s1));

  // No work guard, by either knob: one choice, of a proof no larger than
  // the guarded one's and of at least its cells.
  Profile wide = p;
  wide.work_percent = 100000;
  Profile saving = p;
  saving.saving_percent = 0;
  CachedSystem s2(wide), s3(saving);
  const auto cw = s2.compile(d.cache());
  const auto cs = s3.compile(d.cache());
  EXPECT_EQ(cw->cache().kind, Kind::kStored) << cw->cache().reason;
  EXPECT_EQ(cs->cache().kind, Kind::kStored) << cs->cache().reason;
  const DomainPlan w = cw->compiled_domain(0).plan();
  const DomainPlan v = cs->compiled_domain(0).plan();
  EXPECT_EQ(w.N, v.N);
  EXPECT_EQ(w.k, v.k);
  EXPECT_EQ(w.t, v.t);
  EXPECT_LE(fixed(*cw, s2), fixed(*c, s1));
  EXPECT_GE(encoded_cells(w, base.block_grid),
            encoded_cells(a, base.block_grid));

  // A work guard of 1%: only candidates of the reference's cells or fewer.
  Profile tight = p;
  tight.work_percent = 1;
  CachedSystem s4(tight);
  const DomainPlan t4 = s4.compile(CompileCache{})->compiled_domain(0).plan();
  EXPECT_EQ(t4.N, r.N);
  EXPECT_EQ(t4.k, r.k);

  // The exchange rate. An unpayable one (every 1% of cells must buy 100%
  // of bytes) admits only candidates of the reference's cells or fewer,
  // whatever the work guard; it enters the key. A rate of zero asks
  // nothing: the unguarded choice.
  Profile dear = wide;
  dear.saving_per_work_percent = 10000;
  CachedSystem s6(dear);
  const auto cd = s6.compile(d.cache());
  EXPECT_EQ(cd->cache().kind, Kind::kStored) << cd->cache().reason;
  const DomainPlan t6 = cd->compiled_domain(0).plan();
  EXPECT_LE(encoded_cells(t6, base.block_grid),
            encoded_cells(r, base.block_grid));
  EXPECT_LE(fixed(*cd, s6), fixed(*ref, s0));
  // A payable rate: a choice between the reference and the unguarded
  // one, in cells and in the fixed bytes of a proof.
  Profile fair = wide;
  fair.saving_per_work_percent = 40;
  CachedSystem s7(fair);
  const auto cf = s7.compile(CompileCache{});
  const DomainPlan t7 = cf->compiled_domain(0).plan();
  EXPECT_LE(encoded_cells(t7, base.block_grid),
            encoded_cells(w, base.block_grid));
  EXPECT_LE(fixed(*cf, s7), fixed(*ref, s0));
  EXPECT_GE(fixed(*cf, s7), fixed(*cw, s2));

  // Forced rates.
  for (const size_t rate : {size_t(7), size_t(12)}) {
    CompileOptions o;
    o.tableau_rate = rate;
    CachedSystem s(p);
    const DomainPlan f = s.compile(o)->compiled_domain(0).plan();
    EXPECT_EQ(f.rate, rate);
    EXPECT_EQ(f.N, rate * f.k);
  }
  CompileOptions by_name;
  by_name.tableau_rate = 7;
  by_name.domain_tableau_rate["A"] = 9;
  by_name.domain_tableau_rate["other"] = 11;
  CachedSystem s5(p);
  const auto forced = s5.compile(by_name);
  EXPECT_EQ(forced->compiled_domain(0).plan().rate, 9u);
  EXPECT_TRUE(proves_across(*forced, *forced, s5));
}

// The leaves' salt length (DomainProfile::leaf_salt_bytes): two digests by
// default and the profile's otherwise, under the polynomial opening test
// and under split masks; it enters the key and the digest, and a proof at
// one length is rejected at the other.
TEST(GordieHoweCompileCache, LeafSaltLength) {
  const size_t k = SHA384::kDigestSize;
  for (const bool polynomial : {true, false}) {
    SCOPED_TRACE(polynomial ? "polynomial test" : "split masks");
    const CacheDir d;
    Profile two = measured_profile();
    two.polynomial_test = polynomial;
    Profile one = two;
    one.leaf_salt_bytes = k;
    CachedSystem s2(two), s1(one);
    const auto c2 = s2.compile(d.cache());
    const auto c1 = s1.compile(d.cache());
    EXPECT_EQ(c2->cache().kind, Kind::kStored) << c2->cache().reason;
    EXPECT_EQ(c1->cache().kind, Kind::kStored) << c1->cache().reason;
    EXPECT_NE(c1->digest(), c2->digest());
    const DomainPlan p2 = c2->compiled_domain(0).plan();
    const DomainPlan p1 = c1->compiled_domain(0).plan();
    EXPECT_EQ(p2.leaf_salt_bytes, 2 * k);
    EXPECT_EQ(p1.leaf_salt_bytes, k);
    ProofBytes b2, b1;
    proof_size(*c2, s2, &b2);
    proof_size(*c1, s1, &b1);
    EXPECT_EQ(b2.domains.at(0).zk.nonces, p2.t * 2 * k);
    EXPECT_EQ(b1.domains.at(0).zk.nonces, p1.t * k);
    EXPECT_TRUE(proves_across(*c1, *c1, s1));
    EXPECT_TRUE(proves_across(*c2, *c2, s2));
    EXPECT_FALSE(proves_across(*c1, *c2, s1));
    EXPECT_FALSE(proves_across(*c2, *c1, s2));
    CachedSystem again(one);
    const auto hit = again.compile(d.cache());
    EXPECT_EQ(hit->cache().kind, Kind::kHit) << hit->cache().reason;
    EXPECT_EQ(hit->digest(), c1->digest());
    EXPECT_EQ(hit->compiled_domain(0).plan().leaf_salt_bytes, k);
  }
}

// The evaluation test (CompileOptions::evaluation_test = 2, or
// DomainProfile::evaluation_test): the option enters the key and the
// digest; the domain takes the evaluation test (one repetition, the cutoff
// k + 2s + 1, a cube k - t that the layout admits, the response of
// 1 + 2 nu + k elements in place of Z and no other); its choice is stored
// and read back; proofs do not pass between it and the test without the
// option.
TEST(GordieHoweCompileCache, EvaluationTest) {
  const CacheDir d;
  Profile both = measured_profile();
  both.polynomial_test = true;
  both.single_hand = true;
  both.product_free = true;
  CachedSystem s0(both), s1(both);
  const auto c0 = s0.compile(d.cache());
  ASSERT_EQ(c0->cache().kind, Kind::kStored) << c0->cache().reason;
  const DomainPlan p0 = c0->compiled_domain(0).plan();
  ASSERT_EQ(p0.nq, 0u);
  EXPECT_FALSE(p0.evaluation);
  CompileOptions o;
  o.cache = d.cache();
  o.evaluation_test = 2;
  const auto c1 = gordiehowe::compile(s1.cs, CompileProfile{}, o);
  ASSERT_EQ(c1->cache().kind, Kind::kStored) << c1->cache().reason;
  EXPECT_NE(c1->cache().file, c0->cache().file);
  EXPECT_NE(c1->digest(), c0->digest());
  const DomainPlan p1 = c1->compiled_domain(0).plan();
  ASSERT_TRUE(p1.evaluation);
  EXPECT_EQ(p1.ldt_reps, 1u);
  EXPECT_EQ(p1.systems, 0u);
  EXPECT_EQ(p1.agreement, p1.k + 2 * p1.batch_degree + 1);
  const size_t kappa = p1.k - p1.t;
  size_t nu = 0;
  while ((size_t{1} << nu) < kappa) ++nu;
  const bool pow2 = kappa == (size_t{1} << nu);
  EXPECT_TRUE(pow2 || kappa >= (size_t{1} << (nu - 1)) + 2);
  EXPECT_EQ(p1.eval_rounds, nu);
  EXPECT_EQ(p1.eval_first_restricted, !pow2);
  EXPECT_GE(p1.commit_bits, p1.target);
  EXPECT_GE(p1.test_bits, p1.target);
  EXPECT_GE(p1.column_bits, p1.target);
  ProofBytes b0, b1;
  const size_t n0 = proof_size(*c0, s0, &b0);
  const size_t n1 = proof_size(*c1, s1, &b1);
  EXPECT_EQ(b1.domains.at(0).zk.y_dot, (1 + 2 * nu + p1.k) * p1.field_bytes);
  EXPECT_EQ(b1.domains.at(0).zk.y_ldt,
            (p1.k + p1.batch_degree) * p1.field_bytes);
  std::printf("EVALUATION_TEST without: N=%zu k=%zu t=%zu rows=%zu "
              "bytes=%zu; with: N=%zu k=%zu t=%zu rows=%zu cube=%zu "
              "rounds=%zu bytes=%zu\n",
              p0.N, p0.k, p0.t, p0.nrow, n0, p1.N,
              p1.k, p1.t, p1.nrow, kappa, nu, n1);
  EXPECT_TRUE(proves_across(*c1, *c1, s1));
  EXPECT_FALSE(proves_across(*c0, *c1, s0));
  EXPECT_FALSE(proves_across(*c1, *c0, s1));
  // Read back.
  {
    CachedSystem again(both);
    const auto hit = gordiehowe::compile(again.cs, CompileProfile{}, o);
    EXPECT_EQ(hit->cache().kind, Kind::kHit) << hit->cache().reason;
    EXPECT_EQ(hit->digest(), c1->digest());
    const DomainPlan ph = hit->compiled_domain(0).plan();
    EXPECT_TRUE(ph.evaluation);
    EXPECT_EQ(ph.eval_rounds, p1.eval_rounds);
    EXPECT_EQ(ph.eval_first_restricted, p1.eval_first_restricted);
    EXPECT_TRUE(proves_across(*c1, *hit, again));
  }
  // The profile's knob selects the same test, under its own key.
  {
    Profile ev = both;
    ev.evaluation_test = true;
    CachedSystem s3(ev);
    const auto c3 = s3.compile(d.cache());
    EXPECT_EQ(c3->cache().kind, Kind::kStored) << c3->cache().reason;
    const DomainPlan p3 = c3->compiled_domain(0).plan();
    EXPECT_TRUE(p3.evaluation);
    EXPECT_EQ(p3.k, p1.k);
    EXPECT_EQ(p3.t, p1.t);
    EXPECT_TRUE(proves_across(*c3, *c3, s3));
  }
  // The option forces the test without it on a profile with the knob,
  // under a key of its own: the choice is the profile's without the knob.
  {
    Profile ev = both;
    ev.evaluation_test = true;
    CachedSystem s5(ev);
    CompileOptions off;
    off.cache = d.cache();
    off.evaluation_test = 1;
    const auto c5 = gordiehowe::compile(s5.cs, CompileProfile{}, off);
    EXPECT_EQ(c5->cache().kind, Kind::kStored) << c5->cache().reason;
    const DomainPlan p5 = c5->compiled_domain(0).plan();
    EXPECT_FALSE(p5.evaluation);
    EXPECT_TRUE(p5.opening_rounds.empty());
    EXPECT_EQ(p5.k, p0.k);
    EXPECT_EQ(p5.t, p0.t);
    EXPECT_TRUE(proves_across(*c5, *c5, s5));
  }
  // The rounds between the batching and the columns, as the plan lists
  // them: gamma with alphal 2, rho 1, the first round 2 over |K| - 1 when
  // its challenge is restricted, the other rounds 2 each.
  {
    using R = DomainPlan::OpeningRound;
    std::vector<R> want{{"ligero.eval.gamma", 1, 2, 0},
                        {"ligero.eval.rho", 1, 1, 0}};
    want.push_back(pow2 ? R{"ligero.eval.round1", 1, 2, 0}
                        : R{"ligero.eval.round1", 1, 0, 2});
    if (nu > 1) want.push_back({"ligero.eval.round", nu - 1, 2, 0});
    EXPECT_EQ(p1.opening_rounds, want);
    EXPECT_TRUE(p0.opening_rounds.empty());
  }
}

TEST(GordieHoweCompileCache, ProfileChangeMisses) {
  const CacheDir d;
  CachedSystem s0(env().profile());
  const auto base = s0.compile(d.cache());
  ASSERT_EQ(base->cache().kind, Kind::kStored) << base->cache().reason;

  // Each change misses, compiles afresh and stores its own entry; the
  // system compiled from the cache next time is the changed one.
  auto misses = [&](const Profile &p, const CompileProfile &cp,
                    const char *what) {
    SCOPED_TRACE(what);
    CachedSystem s(p);
    const auto c = s.compile(d.cache(), cp);
    EXPECT_EQ(c->cache().kind, Kind::kStored) << c->cache().reason;
    EXPECT_NE(c->cache().file, base->cache().file);
    CachedSystem again(p);
    const auto h = again.compile(d.cache(), cp);
    EXPECT_EQ(h->cache().kind, Kind::kHit) << h->cache().reason;
    EXPECT_EQ(h->digest(), c->digest());
  };
  // The Ligero rate, and the opened columns.
  misses(profile_at(8, kNreq), {}, "rate");
  misses(profile_at(kRate, 80), {}, "nreq");
  // A placement rate: it decides placements but enters no description.
  Profile rates = env().profile();
  rates.rates.gkr_term = 0.25;
  rates.rates.commit_full = 1.5;
  // Measured rates weigh A's packing chains, so they state theirs.
  rates.rates.stage.chains = {{{1, 4}, 1, 1, 1, 1, 1, 1},
                              {{1, 2, 4}, 1, 1, 1, 1, 1, 1}};
  misses(rates, {}, "placement rates");
  // A packing chain's rate: with measured rates it decides the packing
  // tree's chains.
  Profile stage = env().profile();
  stage.rates.stage.chains.push_back({{1, 2, 4}, 1, 1, 1, 1, 1, 1});
  misses(stage, {}, "stage rates");
  // The packing tree's largest edge.
  Profile dmax = env().profile();
  dmax.d_max = 8;
  misses(dmax, {}, "d_max");
  // The Ligero target the compiler chooses the parameters from
  // (DomainProfile::target, ligero_choice.h), and its block grid's cap.
  Profile target = env().profile();
  target.target = compiler::LigeroTarget::kClassical;
  target.block_grid = compiler::BlockGrid::kPowerOfTwoBlock;
  misses(target, {}, "target");
  Profile capped = target;
  capped.max_block_enc = 4095;
  misses(capped, {}, "max_block_enc");
  // The compile profile.
  CompileProfile cp;
  cp.name = "gh-compile-cache-other";
  misses(env().profile(), cp, "compile profile");
  EXPECT_EQ(d.entries(), 9u);
}

TEST(GordieHoweCompileCache, RelationChangeMisses) {
  const CacheDir d;
  CachedSystem s0(env().profile(), 3);
  const auto base = s0.compile(d.cache());
  ASSERT_EQ(base->cache().kind, Kind::kStored);
  // Another constant in the circuit's predicate: its expression differs.
  CachedSystem s1(env().profile(), 4);
  const auto other = s1.compile(d.cache());
  EXPECT_EQ(other->cache().kind, Kind::kStored);
  EXPECT_NE(other->digest(), base->digest());
  SecureRandomEngine rng;
  EXPECT_TRUE(other->prepare(s1.statement())
                  .verify(other->prepare(s1.statement())
                              .prove(s1.witness(4), rng)));
}

TEST(GordieHoweCompileCache, BadEntryDiscarded) {
  const CacheDir d;
  CachedSystem s0(env().profile());
  const auto base = s0.compile(d.cache());
  ASSERT_EQ(base->cache().kind, Kind::kStored);
  // A flipped byte: the file's hash fails, the system compiles afresh and
  // its entry replaces the bad one.
  std::vector<uint8_t> b = *compiler::read_file(base->cache().file);
  b[b.size() / 2] ^= 1;
  ASSERT_EQ(compiler::write_file(d.dir, base->cache().file, b), "");
  CachedSystem s1(env().profile());
  const auto c = s1.compile(d.cache());
  EXPECT_EQ(c->cache().kind, Kind::kDiscarded);
  EXPECT_NE(c->cache().reason.find("hash"), std::string::npos)
      << c->cache().reason;
  EXPECT_EQ(c->digest(), base->digest());
  CachedSystem s2(env().profile());
  EXPECT_EQ(s2.compile(d.cache())->cache().kind, Kind::kHit);
}

// An entry whose hash holds but whose realized program does not build its
// domains (a truncated realization record, a delta index past its table, a
// declaration with no element, an element with no declaration) is
// discarded: the system compiles afresh, with the fresh digest, and
// replaces it.
TEST(GordieHoweCompileCache, MalformedRecordDiscarded) {
  for (const char *what : {"decisions", "circuit", "no element", "no entry"}) {
    SCOPED_TRACE(what);
    const CacheDir d;
    CachedSystem s0(measured_profile());
    const auto base = s0.compile(d.cache());
    ASSERT_EQ(base->cache().kind, Kind::kStored) << base->cache().reason;
    const std::vector<uint8_t> bytes = *compiler::read_file(base->cache().file);
    compiler::CacheKey key;
    std::copy(bytes.begin() + 12, bytes.begin() + 12 + key.size(), key.begin());
    std::string why;
    auto e = compiler::parse_entry(bytes, key, why);
    ASSERT_TRUE(e) << why;
    auto prog = ir::read_program(e->program);
    ASSERT_TRUE(prog);
    ir::DomainRealization &rec = prog->realizations.at(0);
    const std::string w = what;
    if (w == "decisions") {
      rec.decisions.resize(rec.decisions.size() / 2);
    } else if (w == "circuit") {
      ASSERT_GE(rec.circuit.size(), 4u);
      // The last term's delta index, past any delta table.
      for (size_t i = rec.circuit.size() - 4; i < rec.circuit.size(); ++i)
        rec.circuit[i] = 0xff;
    } else if (w == "no element") {
      // A declaration of domain 0 that names no element of the program.
      bool moved = false;
      for (auto &q : prog->predicates)
        if (!moved && q.origin.kind == ir::Origin::kDecl && q.origin.domain == 0) {
          q.origin.index = 1u << 30;
          moved = true;
        }
      ASSERT_TRUE(moved);
    } else {
      // An entry of the domain's circuit that the program does not list.
      ASSERT_FALSE(prog->circuits.empty());
      ASSERT_FALSE(prog->circuits[0].entries.empty());
      prog->circuits[0].entries.pop_back();
    }
    e->program = ir::write_program(*prog);
    ASSERT_EQ(compiler::write_file(d.dir, base->cache().file,
                                   compiler::entry_bytes(key, *e)),
              "");
    CachedSystem s1(measured_profile());
    const auto c = s1.compile(d.cache());
    EXPECT_EQ(c->cache().kind, Kind::kDiscarded);
    EXPECT_NE(c->cache().reason.find("does not build"), std::string::npos)
        << c->cache().reason;
    EXPECT_EQ(c->digest(), base->digest());
    CachedSystem s2(measured_profile());
    EXPECT_EQ(s2.compile(d.cache())->cache().kind, Kind::kHit);
  }
}

// The index maps' family form reads back every map (empty, constant,
// descending, periodic, nested periodic, irregular); a family whose head
// names itself, a family nested past the depth bound, or a map past the
// size bound is malformed.
TEST(GordieHoweCompileCache, IndexMapFamilies) {
  std::vector<std::vector<size_t>> maps(7);
  maps[1] = {5, 5, 5, 5};
  maps[2] = {9, 7, 5, 3, 1};
  for (size_t b = 0; b < 40; ++b)
    for (size_t i = 0; i < 32; ++i) maps[3].push_back(b * 256 + i);
  for (size_t b = 0; b < 16; ++b)
    for (size_t c = 0; c < 4; ++c)
      for (size_t i = 0; i < 8; ++i) maps[4].push_back(b * 32 + (3 - c) * 8 + i);
  for (size_t b = 0; b < 20; ++b)
    for (size_t i = 0; i < 32; ++i) maps[5].push_back(b * 32 + (i + 1) % 32);
  maps[6] = {3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9};
  ir::Program p;
  p.index_maps = maps;
  const auto q = ir::read_program(ir::write_program(p));
  ASSERT_TRUE(q);
  EXPECT_EQ(q->index_maps, maps);

  // Whether the varints XS read as index maps.
  auto reads = [](const std::vector<uint64_t> &xs) {
    ir::io_internal::W w;
    for (uint64_t x : xs) w.u(x);
    ir::io_internal::R r{w.b};
    std::vector<std::vector<size_t>> out;
    ir::io_internal::get_index_maps(r, out);
    return r.ok;
  };
  // Shapes: a count, then a run as (0, zigzag step, count) or a family as
  // (1, head count, (zigzag base, shape) per head item, times, zigzag
  // delta). Maps: a count, then per map an item count and (zigzag base,
  // shape) per item.
  EXPECT_TRUE(reads({1, 0, 2, 3, 1, 1, 0, 0}));
  // A family whose head names the family itself.
  EXPECT_FALSE(reads({1, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0}));
  // 70 families, each one copy of the previous: nested past the bound.
  std::vector<uint64_t> deep = {71, 0, 2, 1};
  for (uint64_t k = 1; k <= 70; ++k)
    deep.insert(deep.end(), {1, 1, 0, k - 1, 1, 0});
  deep.insert(deep.end(), {1, 1, 0, 70});
  EXPECT_FALSE(reads(deep));
  // A run of 2^40 entries.
  EXPECT_FALSE(reads({1, 0, 2, uint64_t(1) << 40, 1, 1, 0, 0}));
}

// An entry of another key under this key's file name (a stale copy) is
// discarded and replaced.
TEST(GordieHoweCompileCache, OtherKeyDiscarded) {
  const CacheDir d;
  CachedSystem s0(env().profile());
  const auto a = s0.compile(d.cache());
  CachedSystem s1(profile_at(8, kNreq));
  const auto b = s1.compile(d.cache());
  ASSERT_EQ(a->cache().kind, Kind::kStored);
  ASSERT_EQ(b->cache().kind, Kind::kStored);
  ASSERT_EQ(compiler::write_file(d.dir, a->cache().file,
                                 *compiler::read_file(b->cache().file)),
            "");
  CachedSystem s2(env().profile());
  const auto c = s2.compile(d.cache());
  EXPECT_EQ(c->cache().kind, Kind::kDiscarded);
  EXPECT_NE(c->cache().reason.find("another key"), std::string::npos)
      << c->cache().reason;
  EXPECT_EQ(c->digest(), a->digest());
}

TEST(GordieHoweCompileCache, ClosureWithoutKeyNotStored) {
  const CacheDir d;
  TestSystem t;
  const auto c = gordiehowe::compile(t.cs, CompileProfile{}, d.cache());
  EXPECT_EQ(c->cache().kind, Kind::kNotStored);
  EXPECT_NE(c->cache().reason.find("closure without a key"), std::string::npos)
      << c->cache().reason;
  EXPECT_EQ(d.entries(), 0u);
}

// CompileOptions::cache names the directory of compile(System&, profile,
// options); by default the cache is off.
TEST(GordieHoweCompileCache, Environment) {
  const CacheDir d;
  CachedSystem s0(env().profile());
  EXPECT_EQ(compile(s0.cs, CompileProfile{})->cache().kind, Kind::kOff);
  CompileOptions o;
  o.cache.dir = d.dir;
  CachedSystem s1(env().profile());
  const auto c = compile(s1.cs, CompileProfile{}, o);
  CachedSystem s2(env().profile());
  const auto h = compile(s2.cs, CompileProfile{}, o);
  EXPECT_EQ(c->cache().kind, Kind::kStored);
  EXPECT_EQ(h->cache().kind, Kind::kHit);
  EXPECT_EQ(d.entries(), 1u);
}

}  // namespace
}  // namespace proofs::gordiehowe
