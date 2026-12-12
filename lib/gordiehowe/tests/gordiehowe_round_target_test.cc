// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the round target (compiler/round_target.h,
// compiled_domain.h's kernel_width and batch_coordinate_points), on a
// system of two domains at the V2 parameters: a
// binary domain H with a MAC'd bit string and a multiset equality, and an
// odd domain A with the MAC's other side and a range lookup. The target is
// the measurement's (GH_ROUND_TARGET, examples/shared/domain_profile.h).
//   - Default: without a target override nothing is strengthened; the
//     batches are charged round by round.
//   - Strengthened: at the largest target (every round at most 3 / |K| or
//     4 / |K|) the multiset and the lookup are drawn twice, the MAC's keys
//     are independent, the skips are narrow and long points are drawn by
//     coordinates; every listed round meets the target; the batch rounds
//     and the phases recomputed here from the plan's shape are the
//     compiler's; proofs verify, serial and pooled proofs are equal, and
//     tampered values are rejected.
//   - SecondDrawRejects: a witness that violates the multiset equality
//     (the lookup) and a first challenge forced onto a root of its identity
//     are accepted by the system without the second draw and rejected by
//     the system with it.
//   - Interchange: systems compiled at two targets have different digests,
//     do not verify each other's proofs, and miss each other's compile
//     cache entry.
//   - Unreachable: a target above the reachable one fails the compile,
//     naming the round and the smallest reachable error; a challenge of the
//     application's own above the target fails it, naming the challenge.
//   - Cheapest: of two multisets either of which reaches the target alone,
//     the smaller is drawn twice.
//   - Published: the ROM and QROM parameter sets ignore the override.

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <functional>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <tuple>
#include <variant>
#include <vector>

#include <unistd.h>

#include "gordiehowe/compiler/plan_proofs.h"
#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/instances.h"
#include "gordiehowe/lib/permutation.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/system.h"
#include "gordiehowe/tests/gordiehowe_proof_format_test.h"
#include "gordiehowe/threads_testing.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples {
namespace {

using format_testing::rejects;
using param_sets::QROMParams;
using param_sets::ROMParams;
using param_sets::V2Params;
using param_sets::V2QParams;

// The published parameter sets keep their targets; the V2 sets' defaults
// are theirs.
static_assert(ROMParams::kTargets.ligero_half == 227 &&
              ROMParams::kTargets.own_round_fallback);
static_assert(QROMParams::kTargets.ligero_half == 472 &&
              !QROMParams::kTargets.own_round_fallback);
static_assert(V2Params::kTargets.ligero_half == 227 &&
              !V2Params::kTargets.own_round_fallback);
static_assert(V2QParams::kTargets.ligero_half == 472 &&
              !V2QParams::kTargets.own_round_fallback);

// GH_ROUND_TARGET, GH_ALLOW_SECOND_LOOKUP and GH_MIN_SKIP_WIDTH for a scope
// ("" unsets one: the set's value).
struct PolicyEnv {
  PolicyEnv(const std::string &half, const std::string &lookup,
            const std::string &width) {
    put("GH_ROUND_TARGET", half);
    put("GH_ALLOW_SECOND_LOOKUP", lookup);
    put("GH_MIN_SKIP_WIDTH", width);
  }
  ~PolicyEnv() {
    ::unsetenv("GH_ROUND_TARGET");
    ::unsetenv("GH_ALLOW_SECOND_LOOKUP");
    ::unsetenv("GH_MIN_SKIP_WIDTH");
  }
  static void put(const char *name, const std::string &v) {
    if (v.empty())
      ::unsetenv(name);
    else
      ::setenv(name, v.c_str(), 1);
  }
};
// GH_ROUND_TARGET for a scope ("" unsets it, and the policy is then the
// set's); a target is measured with every strengthening allowed.
struct TargetEnv : PolicyEnv {
  explicit TargetEnv(const std::string &half)
      : PolicyEnv(half, half.empty() ? "" : "1", half.empty() ? "" : "1") {}
};

// The largest target a domain with batches reaches, in half bits: 2^-126 in
// the 128-bit fields and 2^-254 in the 256-bit ones (numerator 3 or 4).
template <class P>
std::string top_target() {
  return P::HashField::kBits == 128 ? "252" : "508";
}

// The system: N bits of H MAC'd to A, a multiset equality of two lists of
// PERM subfield values of H (and of PERM2 more when nonzero), and RANGE
// values of A in [0, 256), which the range lowering binds to two digits in
// [0, 16) each. H's predicate of degree 2 and A's Boolean checks are pinned
// to batches, so that each domain has one.
// A predicate outside the multiset equality M that reads its delta: the
// product of delta - l against itself, which holds for every delta.
template <class F>
void read_outside(const Scope &s, const lib::permutation::Multiset<F> &m,
                  const Ref<F> &l) {
  lib::permutation::assert_products_equal(
      m.delta, Expr<F>(l), std::optional<Expr<F, Bit>>(), Expr<F>(l),
      s.name("outside"));
}

template <class P>
struct Target {
  using Env = mldsa::emulated::Env<P>;
  using HF = typename Env::HF;
  using AF = typename Env::AF;
  using Sys = typename Env::Sys;
  using HV = std::vector<typename HF::Elt>;
  using AV = std::vector<typename AF::Elt>;
  Env env;
  Sys cs{"gh-round-target"};
  Ref<HF, Bit, Committed> xh;
  Ref<AF, Bit, Committed> xa;
  Ref<HF> l, r, l2, r2;
  Ref<AF> v;
  size_t len, perm, perm2, range;
  std::unique_ptr<typename Sys::Compiled> c;
  // OUTSIDE: a predicate that is no part of the multiset equality reads
  // its challenge (read_outside).
  explicit Target(size_t n = 300, size_t np = 24, size_t nr = 40,
                  size_t np2 = 0, const CompileOptions &options = {},
                  bool outside = false, unsigned lookup_reader = 0)
      : len(n), perm(np), perm2(np2), range(nr) {
    auto &H = cs.domain(domain_profile<P>(env.hf, env.rsh), "H");
    auto &A = cs.domain(domain_profile<P>(env.af, env.rsa.factory()), "A");
    xh = H.priv(Bit{}, "xh", n);
    H.priv("quad", xh & xh.rotate(3, 0));
    for (const auto &pr : H.predicates())
      if (*pr.pin == Placement::kAuto && !pr.e->structured &&
          expr_degree(pr.e) == 2)
        Predicate(pr.pin).pin(Placement::kBatch);
    A.pin_bit_checks(Placement::kBatch);
    const AF *pa = &env.af;
    const HF *ph = &env.hf;
    xa = A.priv(Bit{}, "xa", n, depends_on(xh), [pa, ph](const HV &b) {
      AV out;
      for (const auto &x : b)
        out.push_back(x == ph->one() ? pa->one() : pa->zero());
      return out;
    });
    assert_same_bits(xh, xa);
    l = H.priv(Subfield{}, "l", np);
    r = H.priv(Subfield{}, "r", np);
    {
      lib::permutation::Records<HF, 1> left(H), right(H);
      left.push(l);
      right.push(r);
      const auto ms =
          lib::permutation::assert_multiset_equal(cs, H, "perm", left, right);
      if (outside) read_outside<HF>(cs, ms, l);
    }
    if (np2 != 0) {
      l2 = H.priv(Subfield{}, "l2", np2);
      r2 = H.priv(Subfield{}, "r2", np2);
      lib::permutation::Records<HF, 1> left(H), right(H);
      left.push(l2);
      right.push(r2);
      lib::permutation::assert_multiset_equal(cs, H, "perm2", left, right);
    }
    v = A.priv(Subfield{}, "v", nr);
    assert_range(v, 256, "v");
    CompileProfile profile = mac_profile<P>("gh-round-target-test");
    // Tests only: a circuit that is no lookup group reads the lookup
    // challenge (1) or a table's weights (2).
    profile.test_lookup_reader = lookup_reader;
    c = compile(cs, profile, options);
  }
  // The witness; BAD_PERM makes the lists {a, b, rest} and {a, c, rest}
  // with b != c (a = 1).
  typename Sys::Assignment witness(bool bad_perm = false) const {
    HV bits, lv, rv, lv2, rv2;
    for (size_t i = 0; i < len; ++i)
      bits.push_back((i * 37) % 5 < 2 ? env.hf.one() : env.hf.zero());
    for (size_t i = 0; i < perm; ++i) lv.push_back(env.hf.of_scalar(i + 1));
    for (size_t i = 0; i < perm; ++i) rv.push_back(lv[perm - 1 - i]);
    // r's last entry is l[0] = 1 and stays; its first entry changes.
    if (bad_perm) rv[0] = env.hf.of_scalar(perm + 7);
    for (size_t i = 0; i < perm2; ++i) lv2.push_back(env.hf.of_scalar(3 * i + 2));
    for (size_t i = 0; i < perm2; ++i) rv2.push_back(lv2[perm2 - 1 - i]);
    AV vv;
    for (size_t i = 0; i < range; ++i)
      vv.push_back(env.af.of_scalar((i * 53) % 256));
    typename Sys::Assignment w;
    w.set(xh, bits);
    w.set(l, lv);
    w.set(r, rv);
    if (perm2 != 0) {
      w.set(l2, lv2);
      w.set(r2, rv2);
    }
    w.set(v, vv);
    return w;
  }
  size_t node_named(const std::string &name) const {
    for (size_t id = 0; id < c->nodes().size(); ++id)
      if (c->nodes()[id].name == name) return id;
    return SIZE_MAX;
  }
  // The first node whose name begins with PREFIX.
  size_t node_prefixed(const std::string &prefix) const {
    for (size_t id = 0; id < c->nodes().size(); ++id)
      if (c->nodes()[id].name.rfind(prefix, 0) == 0) return id;
    return SIZE_MAX;
  }
  // A prover's change of values: the first high digit of the range values
  // becomes 18, outside the table [0, 16), and, with RAISE, the histogram's
  // count of 0 grows by 2.
  std::function<void(size_t, typename Sys::Value &)> bad_digit(
      bool raise) const {
    const size_t digit = node_named("range.v.d1");
    const size_t hist = node_prefixed("range.static:");
    EXPECT_NE(digit, SIZE_MAX);
    EXPECT_NE(hist, SIZE_MAX);
    const AF *af = &env.af;
    return [digit, hist, raise, af](size_t id, typename Sys::Value &x) {
      if (id == digit) std::get<AV>(x)[0] = af->of_scalar(18);
      if (id == hist && raise) {
        auto &v = std::get<AV>(x);
        v[0] = af->addf(v[0], af->of_scalar(2));
      }
    };
  }
};

// One proof of M's witness W at seed 7.
template <class M>
std::vector<uint8_t> prove(const M &m, const typename M::Sys::Assignment &w,
                           bool multi = false) {
  const auto prep = m.c->prepare({});
  typename M::Sys::ProveOptions opt;
  opt.multithreaded = multi;
  opt.serial_commitments = true;
  threads_testing::SeededEngine rng(7);
  return prep.prove(w, rng, opt);
}

// Whether M accepts the proof of a prover on the witness W whose values
// TAMPER changes (made without the prover's own checks).
template <class M, class Tamper>
bool cheater_accepted(const M &m, const typename M::Sys::Assignment &w,
                      Tamper &&tamper) {
  const auto prep = m.c->prepare({});
  SecureRandomEngine rng;
  typename M::Sys::ProveOptions opt;
  opt.require_satisfied = false;
  opt.tamper_unchecked = true;
  opt.tamper = tamper;
  std::vector<uint8_t> bad;
  try {
    bad = prep.prove(w, rng, opt);
  } catch (const std::runtime_error &) {
    return false;
  }
  const bool a = !rejects(prep, bad);
  const bool b = !rejects(prep, bad, /*multithreaded=*/true);
  EXPECT_EQ(a, b) << "this thread and the pool";
  return a;
}

// A round as the plan lists it: (name, num, nonzero) -> count.
using RoundKey = std::tuple<std::string, uint64_t, uint64_t>;

// The batch rounds of a domain recomputed from the plan's batches
// (field_skip.h, batch.h): per batch of degree D, width w, r zerocheck
// variables and p parts, the point r + p - 1 (or gamma p - 1 and r
// coordinates of 1), the skip D (w - 1), r rounds of D + 1 (of D with the
// selector-free claim), the linear terminal D over |K| - 1, the opening 1,
// and 2 per bit-phase round.
std::map<RoundKey, size_t> batch_rounds(const DomainPlan &p) {
  std::map<RoundKey, size_t> out;
  auto put = [&](const char *name, size_t count, uint64_t num, uint64_t nz) {
    if (count != 0 && (num != 0 || nz != 0)) out[{name, num, nz}] += count;
  };
  for (const auto &b : p.batches) {
    const uint64_t merge = b.parts.size() > 1 ? b.parts.size() - 1 : 0;
    if (b.coordinate_points) {
      put("batch.gamma", 1, merge, 0);
      put("batch.coordinate", b.rounds, 1, 0);
    } else {
      put("batch.point", 1, b.rounds + merge, 0);
    }
    put("batch.skip", 1, b.degree * (b.width - 1), 0);
    put("batch.round", b.rounds, b.degree + (b.selector_free ? 0 : 1), 0);
    if (b.linear_terminal) put("batch.terminal", 1, 0, b.degree);
    put("batch.opening", 1, 1, 0);
    put("batch.bit", b.bit_phase, 2, 0);
  }
  return out;
}

// The phases of a domain recomputed from the plan's challenges: the plain
// challenges' numerators (one more for a challenge drawn outside a set: n /
// (|K| - |U|) <= (n + 1) / |K|) and one unit when a challenge is drawn
// twice.
std::map<RoundKey, size_t> phase_rounds(const DomainPlan &p) {
  std::map<size_t, std::pair<uint64_t, bool>> ph;
  for (const auto &c : p.challenges) {
    auto &x = ph[c.phase];
    if (c.copies == 1)
      x.first += c.num + (c.excluded != 0 ? 1 : 0);
    else
      x.second = true;
  }
  std::map<RoundKey, size_t> out;
  for (const auto &[k, x] : ph)
    out[{"phase" + std::to_string(k), x.first + (x.second ? 1 : 0), 0}] = 1;
  return out;
}

// The plan's own rounds of the kinds batch.* and phase*, and the largest
// numerator bound among all of them (num, plus nonzero + 1 over |K| - 1).
struct Listed {
  std::map<RoundKey, size_t> batches, phases;
  uint64_t worst = 0;
  bool summed = false;
};
Listed listed(const DomainPlan &p) {
  Listed out;
  for (const auto &r : p.own_rounds) {
    const RoundKey k{r.name, r.num, r.nonzero};
    if (r.name.rfind("batch.", 0) == 0) out.batches[k] += r.count;
    if (r.name.rfind("phase", 0) == 0) out.phases[k] += r.count;
    if (r.name == "batches") out.summed = true;
    out.worst = std::max(out.worst, r.num + (r.nonzero ? r.nonzero + 1 : 0));
  }
  return out;
}

template <class C>
const DomainPlan::Challenge *challenge_of(const C &c, size_t d,
                                          const std::string &label,
                                          DomainPlan &keep) {
  keep = c.compiled_domain(d).plan();
  for (const auto &x : keep.challenges)
    if (x.label == label) return &x;
  return nullptr;
}

template <class P>
void default_target() {
  TargetEnv env("");
  const Target<P> m;
  EXPECT_TRUE(m.c->records().strengthened.empty());
  // The V2 formats' key form.
  for (const auto &mk : m.c->records().mac_keys) EXPECT_TRUE(mk.independent);
  size_t batches = 0;
  for (size_t d = 0; d < m.c->num_domains(); ++d) {
    const DomainPlan p = m.c->compiled_domain(d).plan();
    SCOPED_TRACE("domain " + m.c->domain(d).name);
    // The V2 sets' targets have no fallback and are far above every round
    // of this system (numerators 2^14.5 and above 2^19); their policy
    // allows no second lookup draw and no narrower skip.
    EXPECT_GT(p.round_target_num, uint64_t(1) << 14);
    EXPECT_FALSE(p.allow_second_lookup);
    EXPECT_EQ(p.min_skip_width, 16u);
    EXPECT_GT(p.reach_half, size_t(P::kTargets.ligero_half));
    for (const auto &x : p.challenges) EXPECT_EQ(x.copies, 1u) << x.label;
    for (const auto &b : p.batches) {
      EXPECT_FALSE(b.coordinate_points) << b.name;
      EXPECT_TRUE(b.width == 16 || b.width == 4) << b.name << " " << b.width;
      ++batches;
    }
    const Listed got = listed(p);
    EXPECT_FALSE(got.summed);
    EXPECT_EQ(got.batches, batch_rounds(p));
    EXPECT_EQ(got.phases, phase_rounds(p));
  }
  EXPECT_GT(batches, 0u);
  const auto proof = prove(m, m.witness());
  const auto prep = m.c->prepare({});
  EXPECT_TRUE(prep.verify(proof));
}
TEST(RoundTarget, DefaultV2) { default_target<V2Params>(); }
TEST(RoundTarget, DefaultV2Q) { default_target<V2QParams>(); }

template <class P>
void strengthened() {
  TargetEnv env(top_target<P>());
  const Target<P> m;
  const auto &c = *m.c;
  std::printf("ROUND_TARGET report\n%s\n", c.report().c_str());
  // The multiset and the lookup are drawn twice; the MAC's keys are
  // independent, as at every target.
  std::vector<std::string> gadgets;
  for (const auto &st : c.records().strengthened) {
    EXPECT_EQ(st.copies, 2u);
    EXPECT_EQ(st.challenges.size(), st.redraws.size());
    gadgets.push_back(st.gadget);
  }
  EXPECT_EQ(gadgets, (std::vector<std::string>{"perm", "alpha:A"}));
  ASSERT_EQ(c.records().mac_keys.size(), 1u);
  EXPECT_TRUE(c.records().mac_keys[0].independent);
  EXPECT_NE(m.node_named("perm#2.delta"), SIZE_MAX);
  EXPECT_NE(m.node_named("alpha:A#2"), SIZE_MAX);
  const size_t beta = m.node_named("mac.beta");
  ASSERT_NE(beta, SIZE_MAX);
  EXPECT_EQ(c.nodes()[beta].n, c.records().mac_keys[0].nch);
  EXPECT_GT(c.records().mac_keys[0].nch, 1u);
  // The source challenges' error fractions (the figures' sourceErrors): a
  // redraw's is (0, |K|), however its copy's charges were recorded, and the
  // first draw keeps its charge.
  {
    const auto sources = compiler::source_challenges_of(c);
    const auto degree = [&](size_t j) {
      for (const auto &x : sources)
        if (x.index == j) return x.degree;
      return std::string("none");
    };
    size_t redraws = 0;
    for (const auto &[first, second] : c.program().redraws) {
      const std::string &name = c.program().challenges.at(second).name;
      if (degree(second) == "none") continue;
      ++redraws;
      EXPECT_EQ(degree(second), "0") << name;
      EXPECT_NE(degree(first), "0") << c.program().challenges.at(first).name;
    }
    EXPECT_GT(redraws, 0u);
  }
  size_t batches = 0, narrowed = 0;
  for (size_t d = 0; d < c.num_domains(); ++d) {
    const DomainPlan p = c.compiled_domain(d).plan();
    SCOPED_TRACE("domain " + c.domain(d).name);
    EXPECT_TRUE(p.round_target_num == 3 || p.round_target_num == 4)
        << p.round_target_num;
    for (const auto &b : p.batches) {
      ++batches;
      // The widest width whose skip meets the target.
      EXPECT_LE(b.degree * (b.width - 1), p.round_target_num) << b.name;
      EXPECT_TRUE(b.width == 1 ||
                  b.degree * (2 * b.width - 1) > p.round_target_num ||
                  b.width == 16 || b.width == 4)
          << b.name << " width " << b.width;
      if (b.width < 4) ++narrowed;
      const size_t merge = b.parts.size() > 1 ? b.parts.size() - 1 : 0;
      EXPECT_EQ(b.coordinate_points,
                b.rounds + merge > p.round_target_num)
          << b.name;
    }
    const Listed got = listed(p);
    EXPECT_FALSE(got.summed);
    EXPECT_EQ(got.batches, batch_rounds(p));
    EXPECT_EQ(got.phases, phase_rounds(p));
    // Every round meets the target, and the floor is 3.
    EXPECT_LE(got.worst, p.round_target_num);
    EXPECT_LE(got.worst, 3u);
    for (const auto &x : p.challenges) {
      if (x.label == "perm.delta" || x.label == "alpha:A")
        EXPECT_EQ(x.copies, 2u) << x.label;
      if (x.label == "mac.beta") {
        EXPECT_EQ(x.copies, 1u);
        EXPECT_EQ(x.num, 1u);
      }
    }
    std::string line;
    for (const auto &r : p.own_rounds)
      line += " " + r.name + " x" + std::to_string(r.count) + " " +
              std::to_string(r.num) + "+" + std::to_string(r.nonzero) + "nz";
    std::printf("ROUND_TARGET rounds %s%s\n", c.domain(d).name.c_str(),
                line.c_str());
  }
  EXPECT_GT(batches, 0u);
  EXPECT_GT(narrowed, 0u);
  // Proofs: accepted on this thread and on the pool, the same bytes from a
  // serial and a pooled prover.
  const auto proof = prove(m, m.witness());
  const auto prep = c.prepare({});
  EXPECT_TRUE(prep.verify(proof));
  EXPECT_TRUE(prep.verify(proof, nullptr, /*multithreaded=*/true));
  EXPECT_TRUE(proof == prove(m, m.witness(), /*multi=*/true))
      << "serial and pool proofs";
  // Rejected: a bit of A that differs from H's; lists that differ; a digit
  // outside the table.
  const size_t xa = m.xa.id;
  EXPECT_FALSE(cheater_accepted(
      m, m.witness(), [&m, xa](size_t id, typename Target<P>::Sys::Value &x) {
        if (id != xa) return;
        auto &v = std::get<typename Target<P>::AV>(x);
        v[5] = v[5] == m.env.af.one() ? m.env.af.zero() : m.env.af.one();
      }));
  const auto none = [](size_t, typename Target<P>::Sys::Value &) {};
  EXPECT_FALSE(cheater_accepted(m, m.witness(/*bad_perm=*/true), none));
  EXPECT_FALSE(cheater_accepted(m, m.witness(), m.bad_digit(false)));
}
TEST(RoundTarget, StrengthenedV2) { strengthened<V2Params>(); }
TEST(RoundTarget, StrengthenedV2Q) { strengthened<V2QParams>(); }

// A challenge drawn twice is read by its gadget's own predicates alone: a
// system in which another predicate reads the multiset equality's delta
// compiles at a target that draws it once (the predicate's degree is in
// the challenge's numerator) and fails to compile, naming the predicate,
// at a target that draws it twice (the second copy would not check it).
template <class P>
void outside_reader() {
  {
    TargetEnv env("200");
    const Target<P> m(300, 24, 40, 0, {}, /*outside=*/true);
    EXPECT_TRUE(m.c->records().strengthened.empty());
    EXPECT_TRUE(m.c->prepare({}).verify(prove(m, m.witness())));
  }
  TargetEnv env(top_target<P>());
  std::string why;
  try {
    const Target<P> m(300, 24, 40, 0, {}, /*outside=*/true);
  } catch (const std::exception &e) {
    why = e.what();
  }
  EXPECT_NE(why.find("the predicate 'outside' of domain H, which is not one "
                     "of the gadget's own, reads it"),
            std::string::npos)
      << why;
  EXPECT_NE(why.find("'perm.delta' of 'perm'"), std::string::npos) << why;
}
TEST(RoundTarget, OutsideReaderV2) { outside_reader<V2Params>(); }
TEST(RoundTarget, OutsideReaderV2Q) { outside_reader<V2QParams>(); }

// The stream bytes on which a challenge draws X.
template <class F>
std::vector<uint8_t> draw_bytes(const F &f, const typename F::Elt &x) {
  std::vector<uint8_t> b(F::kBytes);
  f.to_bytes_field(b.data(), x);
  return b;
}

// The multiset: the lists {1, b, rest} and {1, c, rest} with b != c differ,
// and prod (delta - l_i) - prod (delta - r_i) = (c - b) prod over the
// common values, which vanishes at delta = 1. With the first delta forced
// to 1, the system with one draw accepts the false statement and the
// system with two rejects it (its second delta is the transcript's).
template <class P>
void second_draw_multiset() {
  using M = Target<P>;
  const auto none = [](size_t, typename M::Sys::Value &) {};
  for (const bool twice : {false, true}) {
    // A target every round of the one-draw system meets (2^-100), and the
    // largest one.
    TargetEnv env(twice ? top_target<P>() : "200");
    const M m;
    EXPECT_EQ(m.node_named("perm#2.delta") != SIZE_MAX, twice);
    m.c->set_challenge_prefix("perm.delta",
                              draw_bytes(m.env.hf, m.env.hf.one()));
    // The honest prover is accepted either way.
    const auto prep = m.c->prepare({});
    EXPECT_TRUE(prep.verify(prove(m, m.witness())));
    EXPECT_EQ(std::get<typename M::HV>(m.c->drawn_challenge("perm.delta")).at(0),
              m.env.hf.one());
    EXPECT_EQ(cheater_accepted(m, m.witness(/*bad_perm=*/true), none), !twice)
        << (twice ? "two draws" : "one draw");
  }
}
TEST(RoundTarget, SecondDrawRejectsMultisetV2) {
  second_draw_multiset<V2Params>();
}
TEST(RoundTarget, SecondDrawRejectsMultisetV2Q) {
  second_draw_multiset<V2QParams>();
}

// The lookup: the needle 18 lies outside the table [0, 16) and the
// histogram's count of 0 is raised by 2, so the identity's defect is F(X) =
// 1 / (X - 18) - 2 / X, which vanishes at X = 36 (outside the table, so a
// value alpha may take). With the first alpha forced to 36, the system with
// one draw accepts and the system with two rejects.
template <class P>
void second_draw_lookup() {
  using M = Target<P>;
  for (const bool twice : {false, true}) {
    TargetEnv env(twice ? top_target<P>() : "200");
    const M m;
    EXPECT_EQ(m.node_named("alpha:A#2") != SIZE_MAX, twice);
    const auto &af = m.env.af;
    m.c->set_challenge_prefix("alpha:A", draw_bytes(af, af.of_scalar(36)));
    const auto prep = m.c->prepare({});
    EXPECT_TRUE(prep.verify(prove(m, m.witness())));
    EXPECT_EQ(std::get<typename M::AV>(m.c->drawn_challenge("alpha:A")).at(0),
              af.of_scalar(36));
    // Without the raised count the defect 1 / (X - 18) has no root: rejected
    // at the forced alpha too.
    EXPECT_FALSE(cheater_accepted(m, m.witness(), m.bad_digit(false)));
    EXPECT_EQ(cheater_accepted(m, m.witness(), m.bad_digit(true)), !twice)
        << (twice ? "two draws" : "one draw");
  }
}
TEST(RoundTarget, SecondDrawRejectsLookupV2) { second_draw_lookup<V2Params>(); }
TEST(RoundTarget, SecondDrawRejectsLookupV2Q) {
  second_draw_lookup<V2QParams>();
}

// The second draw of a lookup challenge requires that the first draw's
// readers be the range tables' weights and the lookup groups' terms
// (range.h's lookup_redraw_obstacle): every other reader is named, and the
// compile fails with it. The systems above pass the requirement (their
// second draws are declared).
TEST(RoundTarget, LookupRedrawReaders) {
  using compiler::range_internal::LookupChallengeReaders;
  using compiler::range_internal::lookup_redraw_obstacle;
  const std::set<size_t> weights = {7, 9};
  LookupChallengeReaders ok;
  ok.computed = {{"range.weights:A.256", 7}, {"range.weights:A.645", 9}};
  ok.constraints = {"range.lookup:A.256", "range.lookup:A.645.g1"};
  ok.weight_constraints = ok.constraints;
  const std::set<std::string> groups = {"range.lookup:A.256",
                                        "range.lookup:A.645.g1"};
  EXPECT_EQ(lookup_redraw_obstacle("alpha:A", weights, groups, ok), "");
  EXPECT_EQ(lookup_redraw_obstacle("alpha:A", weights, groups, {}), "");
  auto refused = [&](LookupChallengeReaders r, const std::string &what) {
    const std::string why =
        lookup_redraw_obstacle("alpha:A", weights, groups, r);
    EXPECT_NE(why.find("the lookup challenge 'alpha:A' is drawn a second "
                       "time and its first draw is " + what),
              std::string::npos)
        << why;
    EXPECT_NE(why.find("which the second draw does not check again"),
              std::string::npos)
        << why;
  };
  // A public value computed from it that is no weight table of its tables.
  LookupChallengeReaders r = ok;
  r.computed.push_back({"in.weights:A", 11});
  refused(r, "read by the public value 'in.weights:A'");
  // A circuit, an affine constraint or a batch that is no lookup group.
  r = ok;
  r.constraints.push_back("mac.H");
  refused(r, "read by the constraint 'mac.H'");
  // A circuit named as a lookup group that is none of the groups the
  // second draw declares again.
  r = ok;
  r.constraints.push_back("range.lookup:A.999");
  refused(r, "read by the constraint 'range.lookup:A.999'");
  // A reader of a table's weights that is no group: a public value, a
  // constraint.
  r = ok;
  r.weight_computed = {"slice"};
  refused(r, "read, through its tables' weights, by the public value 'slice'");
  r = ok;
  r.weight_constraints.push_back("other.circuit");
  refused(r, "read, through its tables' weights, by the constraint "
             "'other.circuit'");
  // A predicate with a degree in it (a selection, a packing).
  r = ok;
  r.predicates = {"member.select"};
  refused(r, "read by the predicate 'member.select'");
  // A MAC keyed at it.
  r = ok;
  r.macs = {"mac"};
  refused(r, "the key of the MAC 'mac'");
  // A set-membership lookup that draws it.
  r = ok;
  r.memberships = {"A.in0"};
  refused(r, "the LogUp challenge of the set-membership lookup 'A.in0'");
}
// The collector of the lookup challenge's readers on a real system: with a
// circuit that is no lookup group reading the challenge (WHICH = 1) or the
// first table's weights (2), the system compiles at a target that draws
// the lookup challenge once and fails to compile, naming the circuit, at a
// target that draws it twice.
template <class P>
void lookup_extra_reader(unsigned which) {
  {
    TargetEnv env("200");
    const Target<P> m(300, 24, 40, 0, {}, false, which);
    EXPECT_EQ(m.node_named("alpha:A#2"), SIZE_MAX);
    EXPECT_TRUE(m.c->prepare({}).verify(prove(m, m.witness())));
  }
  TargetEnv env(top_target<P>());
  std::string why;
  try {
    const Target<P> m(300, 24, 40, 0, {}, false, which);
  } catch (const std::exception &e) {
    why = e.what();
  }
  EXPECT_NE(why.find(which == 1
                         ? "its first draw is read by the constraint "
                           "'test.reader:A'"
                         : "its first draw is read, through its tables' "
                           "weights, by the constraint 'test.reader:A'"),
            std::string::npos)
      << why;
}
TEST(RoundTarget, LookupChallengeReaderV2) {
  lookup_extra_reader<V2Params>(1);
}
TEST(RoundTarget, LookupWeightsReaderV2) { lookup_extra_reader<V2Params>(2); }
TEST(RoundTarget, LookupChallengeReaderV2Q) {
  lookup_extra_reader<V2QParams>(1);
}

struct CacheDir {
  std::string dir = ::testing::TempDir() + "/gh-round-target-" +
                    std::to_string(static_cast<long>(::getpid()));
  CacheDir() { std::filesystem::remove_all(dir); }
  ~CacheDir() { std::filesystem::remove_all(dir); }
};

// Two targets: different digests, no proof of one verifies under the other,
// and the compile cache's entry of one is no hit for the other (each
// recorded choice is in the digest and in the cache's key).
template <class P>
void interchange() {
  using M = Target<P>;
  using Kind = CacheOutcome::Kind;
  const CacheDir dir;
  CompileOptions options;
  options.cache = CompileCache{dir.dir};
  const std::string top = top_target<P>();
  // 2^-121 and the largest: the first leaves this small system's
  // challenges at one draw.
  const std::string low = P::HashField::kBits == 128 ? "242" : "498";
  std::unique_ptr<M> a, b, a2;
  {
    TargetEnv env(low);
    a = std::make_unique<M>(300, 24, 40, 0, options);
  }
  {
    TargetEnv env(top);
    b = std::make_unique<M>(300, 24, 40, 0, options);
  }
  {
    TargetEnv env(low);
    a2 = std::make_unique<M>(300, 24, 40, 0, options);
  }
  EXPECT_EQ(a->c->cache().kind, Kind::kStored) << a->c->cache().reason;
  EXPECT_EQ(b->c->cache().kind, Kind::kStored) << b->c->cache().reason;
  EXPECT_EQ(a2->c->cache().kind, Kind::kHit) << a2->c->cache().reason;
  EXPECT_NE(a->c->digest(), b->c->digest());
  EXPECT_EQ(a->c->digest(), a2->c->digest());
  EXPECT_TRUE(a->c->records().strengthened.empty());
  EXPECT_FALSE(b->c->records().strengthened.empty());
  const auto pa = prove(*a, a->witness());
  const auto pb = prove(*b, b->witness());
  const auto va = a->c->prepare({});
  const auto vb = b->c->prepare({});
  EXPECT_TRUE(va.verify(pa));
  EXPECT_TRUE(vb.verify(pb));
  EXPECT_TRUE(a2->c->prepare({}).verify(pa));
  EXPECT_TRUE(rejects(va, pb));
  EXPECT_TRUE(rejects(vb, pa));
}
TEST(RoundTarget, InterchangeV2) { interchange<V2Params>(); }
TEST(RoundTarget, InterchangeV2Q) { interchange<V2QParams>(); }

// The message of the CompileError that building FN's system throws.
template <class Fn>
std::string compile_error(Fn &&fn) {
  try {
    fn();
  } catch (const CompileError &e) {
    return e.what();
  }
  return "";
}

// The half-bit rung above the last one a terminal's 2 / (|K| - 1) meets
// (2^-127, 2^-255): the compile fails and names the round and the smallest
// reachable error. A target above an application's own challenge: the
// compile fails and names the challenge.
template <class P>
void unreachable() {
  using M = Target<P>;
  {
    TargetEnv env(P::HashField::kBits == 128 ? "254" : "510");
    const std::string e = compile_error([] { const M m; });
    EXPECT_NE(e.find("ligero.eval.round1, 2/(|K| - 1), exceeds the Ligero "
                     "target 2^-" +
                     std::string(P::HashField::kBits == 128 ? "127" : "255")),
              std::string::npos)
        << e;
    EXPECT_NE(e.find("smallest reachable per-round error is 2/(|K| - 1)"),
              std::string::npos)
        << e;
  }
  {
    TargetEnv env(top_target<P>());
    using Env = mldsa::emulated::Env<P>;
    using HF = typename Env::HF;
    Env en;
    typename Env::Sys cs{"gh-round-target-own"};
    auto &H = cs.domain(domain_profile<P>(en.hf, en.rsh), "H");
    auto a = H.priv(Subfield{}, "a", 4);
    auto b = H.priv(Subfield{}, "b", 4);
    auto g = H.challenge("g");
    const Expr<HF> g2 = Expr<HF>(g) * Expr<HF>(g);
    assert_zero((g2 * g2 * g2) * (Expr<HF>(a) - Expr<HF>(b)), cs.name("own"));
    const std::string e = compile_error([&] {
      (void)compile(cs, mac_profile<P>("gh-round-target-test"));
    });
    EXPECT_NE(e.find("the challenge 'g'"), std::string::npos) << e;
    EXPECT_NE(e.find("has no strengthening"), std::string::npos) << e;
    EXPECT_NE(e.find("smallest reachable error is"), std::string::npos) << e;
  }
}
TEST(RoundTarget, UnreachableV2) { unreachable<V2Params>(); }

// A redraw copy declares its gadget's predicates again, predicate by
// predicate: at the largest target, a gadget whose challenge g two
// predicates read at degrees 1 and 5 is drawn twice (one draw's 6 / |K|
// misses the target). A second copy whose predicates read its challenge at
// degrees 5 and 1 compiles; one at degrees 3 and 3 (the same sum, another
// multiset) fails to compile, naming the two challenges.
template <class P>
void redraw_degrees() {
  TargetEnv env(top_target<P>());
  using Env = mldsa::emulated::Env<P>;
  using HF = typename Env::HF;
  for (const bool same : {true, false}) {
    SCOPED_TRACE(same ? "degrees 5 and 1" : "degrees 3 and 3");
    Env en;
    typename Env::Sys cs{"gh-round-target-redraw"};
    auto &H = cs.domain(domain_profile<P>(en.hf, en.rsh), "H");
    auto a = H.priv(Subfield{}, "a", 4);
    auto b = H.priv(Subfield{}, "b", 4);
    const Expr<HF> diff = Expr<HF>(a) - Expr<HF>(b);
    const size_t first = H.predicates().size();
    const auto g_ref = H.challenge("g");
    const Expr<HF> g = Expr<HF>(g_ref);
    assert_zero(g * diff, cs.name("one"));
    assert_zero(g * g * g * g * g * diff, cs.name("five"));
    std::string error;
    try {
      cs.amplifier(
          "g", {g_ref.id}, {H.index, first, H.predicates().size()},
          [&](unsigned c) {
            const std::string k = "#" + std::to_string(c);
            const auto gc_ref = H.challenge("g" + k);
            const Expr<HF> gc = Expr<HF>(gc_ref);
            if (same) {
              assert_zero(gc * gc * gc * gc * gc * diff, cs.name("five" + k));
              assert_zero(gc * diff, cs.name("one" + k));
            } else {
              assert_zero(gc * gc * gc * diff, cs.name("three" + k));
              assert_zero(gc * gc * gc * diff, cs.name("three'" + k));
            }
            return std::vector<size_t>{gc_ref.id};
          });
      const auto c = compile(cs, mac_profile<P>("gh-round-target-test"));
      std::vector<std::string> gadgets;
      for (const auto &st : c->records().strengthened) gadgets.push_back(st.gadget);
      EXPECT_EQ(gadgets, std::vector<std::string>{"g"});
    } catch (const std::exception &e) {
      error = e.what();
    }
    if (same) {
      EXPECT_EQ(error, "");
    } else {
      EXPECT_NE(error.find("does not declare the predicates of the first "
                           "again (the degrees in 'g#2' and in 'g' differ)"),
                std::string::npos)
          << error;
    }
  }
}
TEST(RoundTarget, RedrawDegreesV2) { redraw_degrees<V2Params>(); }
TEST(RoundTarget, RedrawDegreesV2Q) { redraw_degrees<V2QParams>(); }

// The strengthening policy. At the largest target under the V2 sets' policy
// (no second lookup draw, no narrower skip) the compile fails, naming the
// lookup's challenge and the policy; with the second lookup draw allowed it
// fails on a batch's round, naming the policy's skip width; with both
// opened the same target compiles, proves and verifies. The policy is in
// the digest: at the set's own target, where no strengthening is taken
// under either policy, the systems of two policies have different digests.
// The report's line (the highest target the system reaches under its
// policy, read from the plans) is exact on this system: that target
// compiles under the set's policy and one half bit more does not.
template <class P>
void policy() {
  using M = Target<P>;
  {
    PolicyEnv env(top_target<P>(), "", "");
    const std::string e = compile_error([] { const M m; });
    EXPECT_NE(e.find("alpha:"), std::string::npos) << e;
    EXPECT_NE(e.find("allow_second_lookup = false"), std::string::npos) << e;
    EXPECT_NE(e.find("smallest reachable error is"), std::string::npos) << e;
  }
  {
    PolicyEnv env(top_target<P>(), "1", "16");
    const std::string e = compile_error([] { const M m; });
    EXPECT_NE(e.find("its batch."), std::string::npos) << e;
    EXPECT_NE(e.find("min_skip_width = 16"), std::string::npos) << e;
    EXPECT_NE(e.find("smallest reachable per-round error is"),
              std::string::npos)
        << e;
  }
  {
    PolicyEnv env(top_target<P>(), "1", "1");
    const M m;
    for (size_t d = 0; d < m.c->num_domains(); ++d) {
      const DomainPlan p = m.c->compiled_domain(d).plan();
      EXPECT_TRUE(p.allow_second_lookup);
      EXPECT_EQ(p.min_skip_width, 1u);
    }
    const auto prep = m.c->prepare({});
    EXPECT_TRUE(prep.verify(prove(m, m.witness())));
  }
  size_t reach = 0;
  std::unique_ptr<M> own, open;
  {
    PolicyEnv env("", "", "");
    own = std::make_unique<M>();
    const M &m = *own;
    for (size_t d = 0; d < m.c->num_domains(); ++d) {
      const DomainPlan p = m.c->compiled_domain(d).plan();
      ASSERT_GT(p.reach_half, 0u);
      if (reach == 0 || p.reach_half < reach) reach = p.reach_half;
    }
    EXPECT_NE(m.c->report().find("highest per-round target the system "
                                 "reaches under its strengthening policy"),
              std::string::npos);
  }
  {
    PolicyEnv env("", "1", "1");
    open = std::make_unique<M>();
    EXPECT_TRUE(open->c->records().strengthened.empty());
    EXPECT_NE(open->c->digest(), own->c->digest());
  }
  {
    PolicyEnv env(std::to_string(reach), "", "");
    const M m;
    for (size_t d = 0; d < m.c->num_domains(); ++d) {
      const DomainPlan p = m.c->compiled_domain(d).plan();
      for (const auto &c : p.challenges)
        if (c.label.rfind("alpha:", 0) == 0) EXPECT_EQ(c.copies, 1u);
      for (const auto &b : p.batches) {
        EXPECT_FALSE(b.coordinate_points) << b.name;
        EXPECT_TRUE(b.width == 16 || b.width == 4) << b.name;
      }
    }
    const auto prep = m.c->prepare({});
    EXPECT_TRUE(prep.verify(prove(m, m.witness())));
  }
  {
    PolicyEnv env(std::to_string(reach + 1), "", "");
    const std::string e = compile_error([] { const M m; });
    EXPECT_NE(e.find("strengthening policy"), std::string::npos) << e;
  }
}
// The top of the ladder. With the selector-free claim and the combinations
// charged per challenge point, every round of the system is at most 2 over
// its challenge set, so:
//   - the last half-bit rung compiles, proves and verifies: 2^-126.5 in the
//     128-bit fields and 2^-254.5 in the 256-bit ones (the largest with
//     2^-(h / 2) >= 2 / (|K| - 1) in each of the system's fields);
//   - the last rung "2 over the challenge set" (GH_ROUND_TARGET=n2: 2 / (M -
//     1), M the smallest field of the system's domains) compiles, proves
//     and verifies, with every listed round within it, compared exactly: a
//     round over |K| at most 2 M' / (M - 1) and one over |K| - 1 likewise
//     (the record's numerators), which are 2 and 2 in the smallest field;
//   - the two targets have different digests;
//   - one rung above, 1 over the challenge set, fails the compile, naming
//     the round.
template <class P>
void last_rung() {
  using M = Target<P>;
  const std::string half = P::HashField::kBits == 128 ? "253" : "509";
  std::vector<uint8_t> half_digest;
  for (const std::string &target : {half, std::string("n2")}) {
    SCOPED_TRACE("target " + target);
    TargetEnv env(target);
    const M m;
    const auto &c = *m.c;
    if (target == half)
      half_digest.assign(c.digest().begin(), c.digest().end());
    else
      EXPECT_NE(half_digest,
                std::vector<uint8_t>(c.digest().begin(), c.digest().end()));
    size_t smallest = 0;
    for (size_t d = 0; d < c.num_domains(); ++d) {
      const DomainPlan p = c.compiled_domain(d).plan();
      SCOPED_TRACE("domain " + c.domain(d).name);
      EXPECT_EQ(p.round_target_set_num, target == "n2" ? 2u : 0u);
      EXPECT_EQ(p.round_target_half, size_t(std::stoul(half)));
      EXPECT_EQ(p.round_target_den.empty(), target != "n2");
      EXPECT_GE(p.round_target_num, 2u);
      EXPECT_GE(p.round_target_nonzero, 2u);
      EXPECT_LE(p.round_target_nonzero, p.round_target_num);
      if (p.round_target_num == 2 && p.round_target_nonzero == 2) ++smallest;
      for (const auto &b : p.batches) {
        EXPECT_TRUE(b.selector_free) << b.name;
        EXPECT_LE(b.degree * (b.width - 1), p.round_target_num) << b.name;
      }
      const Listed got = listed(p);
      EXPECT_EQ(got.batches, batch_rounds(p));
      EXPECT_EQ(got.phases, phase_rounds(p));
      for (const auto &r : p.own_rounds) {
        EXPECT_TRUE(r.num == 0 || r.nonzero == 0) << r.name;
        EXPECT_LE(r.num, p.round_target_num) << r.name;
        EXPECT_LE(r.nonzero, p.round_target_nonzero) << r.name;
        if (r.name == "combinations") EXPECT_EQ(r.num, 1u);
        if (r.name == "batch.round") EXPECT_EQ(r.num, 2u);
      }
      for (const auto &r : p.opening_rounds) {
        EXPECT_LE(r.num, p.round_target_num) << r.name;
        EXPECT_LE(r.nonzero, p.round_target_nonzero) << r.name;
      }
    }
    // The system's smallest field has the numerators 2 and 2.
    EXPECT_GT(smallest, 0u);
    const auto proof = prove(m, m.witness());
    const auto prep = c.prepare({});
    EXPECT_TRUE(prep.verify(proof));
    EXPECT_TRUE(prep.verify(proof, nullptr, /*multithreaded=*/true));
    EXPECT_TRUE(proof == prove(m, m.witness(), /*multi=*/true))
        << "serial and pool proofs";
    const size_t xa = m.xa.id;
    EXPECT_FALSE(cheater_accepted(
        m, m.witness(),
        [&m, xa](size_t id, typename Target<P>::Sys::Value &x) {
          if (id != xa) return;
          auto &v = std::get<typename Target<P>::AV>(x);
          v[5] = v[5] == m.env.af.one() ? m.env.af.zero() : m.env.af.one();
        }));
  }
  {
    TargetEnv env("n1");
    const std::string e = compile_error([] { const M m; });
    // The first round above it: a phase of the hash domain (the MAC's key
    // and one unit for the challenges drawn twice), which the round
    // target's pass names; without such a phase, a round the domain's
    // check names.
    EXPECT_TRUE(e.find("the round target 1/|K| cannot be met") !=
                    std::string::npos ||
                e.find("exceeds the Ligero target 1/(M - 1)") !=
                    std::string::npos)
        << e;
    EXPECT_TRUE(e.find("phase 1") != std::string::npos ||
                e.find("round") != std::string::npos)
        << e;
  }
}
TEST(RoundTarget, LastRungV2) { last_rung<V2Params>(); }
TEST(RoundTarget, LastRungV2Q) { last_rung<V2QParams>(); }
TEST(RoundTarget, PolicyV2) { policy<V2Params>(); }
TEST(RoundTarget, PolicyV2Q) { policy<V2QParams>(); }
TEST(RoundTarget, UnreachableV2Q) { unreachable<V2QParams>(); }

// Two multisets of 300 and 290 records under the target 512 / |K| (2^-119
// in a 128-bit field): the MAC's keys are independent (the format's key
// form, charged 1), the sum 300 + 290 + 1 exceeds 512, either multiset
// drawn twice reaches it, and the smaller is.
TEST(RoundTarget, CheapestV2) {
  TargetEnv env("238");
  const Target<V2Params> m(300, 300, 40, 290);
  const auto &rec = m.c->records();
  ASSERT_EQ(rec.mac_keys.size(), 1u);
  EXPECT_TRUE(rec.mac_keys[0].independent);
  ASSERT_EQ(rec.strengthened.size(), 1u);
  EXPECT_EQ(rec.strengthened[0].gadget, "perm2");
  EXPECT_NE(m.c->report().find("smallest numerator that reaches the target"),
            std::string::npos)
      << m.c->report();
  const DomainPlan h = m.c->compiled_domain(0).plan();
  EXPECT_EQ(h.round_target_num, 512u);
  EXPECT_LE(listed(h).worst, 512u);
  EXPECT_EQ(listed(h).phases, phase_rounds(h));
  const auto prep = m.c->prepare({});
  EXPECT_TRUE(prep.verify(prove(m, m.witness())));
}

// The published parameter sets ignore the override: their targets, their
// summed batch charge, no record of the round target.
template <class P>
void published() {
  TargetEnv env("252");
  const format_testing::TwoDomains<P> m(96);
  EXPECT_TRUE(m.c->records().strengthened.empty());
  for (size_t d = 0; d < m.c->num_domains(); ++d) {
    const DomainPlan p = m.c->compiled_domain(d).plan();
    EXPECT_EQ(p.target, compiler::target_bits(ligero_target<P>()));
    for (const auto &r : p.own_rounds)
      EXPECT_NE(r.name.rfind("batch.", 0), 0u) << r.name;
    for (const auto &b : p.batches) EXPECT_FALSE(b.coordinate_points);
  }
}
TEST(RoundTarget, PublishedROM) { published<ROMParams>(); }
TEST(RoundTarget, PublishedQROM) { published<QROMParams>(); }

}  // namespace
}  // namespace proofs::gordiehowe::examples
