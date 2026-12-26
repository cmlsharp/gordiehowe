// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the round target (compiler/round_target.h,
// compiled_domain.h's kernel_width and batch_coordinate_points), on a
// system of two domains at the V2 parameters: a
// binary domain H with a MAC'd bit string and a multiset equality, and an
// odd domain A with the MAC's other side and a range lookup. The target is
// the measurement's (GH_ROUND_TARGET, examples/shared/domain_profile.h).
//   - PhaseGrindBits: the rule, the least w with S <= B 2^w, at several
//     w (0, 1, 9, 12, 16) and past the most.
//   - Default: without a target override nothing is strengthened; the
//     batches are charged round by round.
//   - Ground: at the largest target (every round at most 3 / |K| or
//     4 / |K|) the phases of the multiset and the lookup are ground, the
//     MAC's keys are independent, the skips are narrow and long points are
//     drawn by coordinates; every listed round meets the target, a phase at
//     its grind; the batch rounds and the phases recomputed here from the
//     plan's shape are the compiler's; proofs verify, serial and pooled
//     proofs are equal, and tampered values are rejected.
//   - GroundProofRejects: a proof whose phase nonce is changed, or that is
//     cut inside the nonces, is rejected; the nonces follow the seed at
//     the layout's widths.
//   - Interchange: systems compiled at two targets have different digests,
//     do not verify each other's proofs, and refuse each other's runtime
//     file.
//   - Unreachable: a target above the reachable one fails the compile,
//     naming the round and the smallest reachable error; a phase whose sum
//     needs more than the most grind bits fails it, naming the challenge.
//   - OneBit: a phase one bit above the target is ground by one bit.
//   - Published: the ROM and QROM parameter sets ignore the override.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <tuple>
#include <variant>
#include <vector>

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

// The failing-grind hook (random/transcript.h's grind_testing): this test
// binary defines it, so its provers can take a failing nonce on request.
namespace proofs::grind_testing {
Hook *hook() {
  static Hook h;
  return &h;
}
}  // namespace proofs::grind_testing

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

// GH_ROUND_TARGET and GH_MIN_SKIP_WIDTH for a scope ("" unsets one: the
// set's value).
struct PolicyEnv {
  PolicyEnv(const std::string &half, const std::string &width) {
    put("GH_ROUND_TARGET", half);
    put("GH_MIN_SKIP_WIDTH", width);
  }
  ~PolicyEnv() {
    ::unsetenv("GH_ROUND_TARGET");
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
      : PolicyEnv(half, half.empty() ? "" : "1") {}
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
  explicit Target(size_t n = 300, size_t np = 24, size_t nr = 40,
                  size_t np2 = 0, const CompileOptions &options = {})
      : len(n), perm(np), perm2(np2), range(nr) {
    auto &H = cs.domain(published_profile<P>(env.hf, env.rsh), "H");
    auto &A = cs.domain(published_profile<P>(env.af, env.rsa.factory()), "A");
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
      lib::permutation::assert_multiset_equal(cs, H, "perm", left, right);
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
    c = compile(cs, mac_profile<P>("gh-round-target-test"), options);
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

// A round as the plan lists it: (name, num, nonzero, grind) -> count.
using RoundKey = std::tuple<std::string, uint64_t, uint64_t, unsigned>;

// The batch rounds of a domain recomputed from the plan's batches
// (field_skip.h, batch.h): per batch of degree D, width w, r zerocheck
// variables and p parts, the point r + p - 1 (or gamma p - 1 and r
// coordinates of 1), the skip D (w - 1), r rounds of D + 1 (of D with the
// selector-free claim), the linear terminal D over |K| - 1, the opening 1,
// and 2 per bit-phase round.
std::map<RoundKey, size_t> batch_rounds(const DomainPlan &p) {
  std::map<RoundKey, size_t> out;
  auto put = [&](const char *name, size_t count, uint64_t num, uint64_t nz) {
    if (count != 0 && (num != 0 || nz != 0)) out[{name, num, nz, 0}] += count;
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

// The phases of a domain recomputed from the plan's challenges: the
// challenges' numerators (one more for a challenge drawn outside a set: n /
// (|K| - |U|) <= (n + 1) / |K|), at the system's grind of the phase.
template <class C>
std::map<RoundKey, size_t> phase_rounds(const C &c, const DomainPlan &p) {
  std::map<size_t, uint64_t> ph;
  for (const auto &x : p.challenges)
    ph[x.phase] += x.num + (x.excluded != 0 ? 1 : 0);
  std::map<RoundKey, size_t> out;
  for (const auto &[k, s] : ph)
    out[{"phase" + std::to_string(k), s, 0, c.phase_grind(k)}] = 1;
  return out;
}

// Whether every phase of P meets its round target at its grind, with the
// least such grind for the system: every domain's phase round within its
// target at the grind, S <= B 2^w, and the grind the least w with
// sum_K S_K / B_K <= 2^w over the phase's fields K (S_K the field's phase
// numerator, B_K its target; compiler::phase_sum_grind_bits). The tests'
// systems have one domain per field (H over the binary field, A over the
// prime field), so the fields are the domains.
template <class C>
void expect_phases_ground(const C &c) {
  // Per phase, per domain (its field): (S_K, B_K).
  std::map<size_t, std::map<size_t, std::pair<Bound, Bound>>> fields;
  for (size_t d = 0; d < c.num_domains(); ++d) {
    const DomainPlan p = c.compiled_domain(d).plan();
    for (const auto &r : p.own_rounds) {
      if (r.name.rfind("phase", 0) != 0) continue;
      const size_t k = std::stoul(r.name.substr(5));
      EXPECT_EQ(r.grind, c.phase_grind(k)) << r.name;
      EXPECT_LE((unsigned __int128)r.num,
                (unsigned __int128)p.round_target_num << r.grind)
          << r.name;
      fields[k][d] = {Bound(r.num), Bound(p.round_target_num)};
    }
  }
  for (const auto &[k, fs] : fields) {
    std::vector<std::pair<Bound, Bound>> sums;
    for (const auto &[d, sb] : fs) sums.push_back(sb);
    EXPECT_EQ(c.phase_grind(k), compiler::phase_sum_grind_bits(sums)) << k;
  }
  for (const auto &[k, w] : c.phase_grinds()) {
    EXPECT_EQ(fields.count(k), 1u) << k;
    EXPECT_LE(w, kMaxGrindBits);
  }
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
    const RoundKey k{r.name, r.num, r.nonzero, r.grind};
    if (r.name.rfind("batch.", 0) == 0) out.batches[k] += r.count;
    if (r.name.rfind("phase", 0) == 0) out.phases[k] += r.count;
    if (r.name == "batches") out.summed = true;
    // A ground phase meets the target at its grind (expect_phases_ground).
    if (r.grind != 0) continue;
    out.worst = std::max(out.worst, r.num + (r.nonzero ? r.nonzero + 1 : 0));
  }
  return out;
}

TEST(RoundTarget, PhaseGrindBits) {
  using compiler::phase_grind_bits;
  EXPECT_EQ(phase_grind_bits(0, 3), 0u);
  EXPECT_EQ(phase_grind_bits(3, 3), 0u);
  EXPECT_EQ(phase_grind_bits(4, 3), 1u);
  EXPECT_EQ(phase_grind_bits(6, 3), 1u);
  EXPECT_EQ(phase_grind_bits(7, 3), 2u);
  // Every w up to the most: S = B 2^w needs w bits, and one more needs w + 1.
  for (unsigned w = 0; w <= kMaxGrindBits; ++w) {
    const Bound s = Bound(31) * Bound(uint64_t{1} << w);
    EXPECT_EQ(phase_grind_bits(s, 31), w) << w;
    if (w < kMaxGrindBits) EXPECT_EQ(phase_grind_bits(s + 1, 31), w + 1) << w;
  }
  // The shipped emulated lookup at w = 9: 15237 over 31.
  EXPECT_EQ(phase_grind_bits(15237, 31), 9u);
  // Past the most, and a budget of 0.
  EXPECT_EQ(phase_grind_bits(Bound(31) * Bound(uint64_t{1} << 16) + 1, 31),
            kMaxGrindBits + 1);
  EXPECT_EQ(phase_grind_bits(1, 0), kMaxGrindBits + 1);
  EXPECT_EQ(phase_grind_bits(0, 0), 0u);
}

// The phase's grind sums its fields' shares: two fields each within their
// budget (3 <= 4) together need one bit (3/4 + 3/4 > 1), and three thirds
// need none (the sum is exactly 1, compared without rounding).
TEST(RoundTarget, PhaseSumGrindBits) {
  using compiler::phase_grind_bits;
  using compiler::phase_sum_grind_bits;
  EXPECT_EQ(phase_grind_bits(3, 4), 0u);
  EXPECT_EQ(phase_sum_grind_bits({{3, 4}}), 0u);
  EXPECT_EQ(phase_sum_grind_bits({{3, 4}, {3, 4}}), 1u);
  EXPECT_EQ(phase_sum_grind_bits({{1, 3}, {1, 3}, {1, 3}}), 0u);
  EXPECT_EQ(phase_sum_grind_bits({{1, 3}, {1, 3}, {2, 3}}), 1u);
  // The largest field's own bits are a floor: 15237 / 31 needs 9.
  EXPECT_EQ(phase_sum_grind_bits({{15237, 31}, {1, 1 << 20}}), 9u);
  // Unequal budgets: 5/2 + 1/8 = 21/8 needs 2 bits; 4/2 + 0 needs 1.
  EXPECT_EQ(phase_sum_grind_bits({{5, 2}, {1, 8}}), 2u);
  EXPECT_EQ(phase_sum_grind_bits({{4, 2}, {0, 8}}), 1u);
}

template <class P>
void default_target() {
  TargetEnv env("");
  const Target<P> m;
  EXPECT_TRUE(m.c->phase_grinds().empty());
  // The V2 formats' key form.
  for (const auto &mk : m.c->records().mac_keys) EXPECT_TRUE(mk.independent);
  size_t batches = 0;
  for (size_t d = 0; d < m.c->num_domains(); ++d) {
    const DomainPlan p = m.c->compiled_domain(d).plan();
    SCOPED_TRACE("domain " + m.c->domain(d).name);
    // The V2 sets' targets have no fallback and are far above every round
    // of this system (numerators 2^14.5 and above 2^19); their policy
    // allows no narrower skip.
    EXPECT_GT(p.round_target_num, uint64_t(1) << 14);
    EXPECT_EQ(p.min_skip_width, 16u);
    EXPECT_GT(p.reach_half, size_t(P::kTargets.ligero_half));
    for (const auto &b : p.batches) {
      EXPECT_FALSE(b.coordinate_points) << b.name;
      EXPECT_TRUE(b.width == 16 || b.width == 4) << b.name << " " << b.width;
      ++batches;
    }
    const Listed got = listed(p);
    EXPECT_FALSE(got.summed);
    EXPECT_EQ(got.batches, batch_rounds(p));
    EXPECT_EQ(got.phases, phase_rounds(*m.c, p));
  }
  EXPECT_GT(batches, 0u);
  const auto proof = prove(m, m.witness());
  const auto prep = m.c->prepare({});
  EXPECT_TRUE(prep.verify(proof));
}
TEST(RoundTarget, DefaultV2) { default_target<V2Params>(); }
TEST(RoundTarget, DefaultV2Q) { default_target<V2QParams>(); }

template <class P>
void ground() {
  // It reads the realized program: compiled, not loaded.
  const compiler::RuntimeRoundtripOff compiled;
  TargetEnv env(top_target<P>());
  const Target<P> m;
  const auto &c = *m.c;
  std::printf("ROUND_TARGET report\n%s\n", c.report().c_str());
  // The phases of the multiset and the lookup are ground; the MAC's keys
  // are independent, as at every target.
  EXPECT_FALSE(c.phase_grinds().empty());
  for (const auto &[k, w] : c.phase_grinds())
    std::printf("ROUND_TARGET phase %zu ground %u bits\n", k, w);
  expect_phases_ground(c);
  ASSERT_EQ(c.records().mac_keys.size(), 1u);
  EXPECT_TRUE(c.records().mac_keys[0].independent);
  const size_t beta = m.node_named("mac.beta");
  ASSERT_NE(beta, SIZE_MAX);
  EXPECT_EQ(c.nodes()[beta].n, c.records().mac_keys[0].nch);
  EXPECT_GT(c.records().mac_keys[0].nch, 1u);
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
    EXPECT_EQ(got.phases, phase_rounds(c, p));
    // Every round but a ground phase meets the target, and the floor is 3.
    EXPECT_LE(got.worst, p.round_target_num);
    EXPECT_LE(got.worst, 3u);
    for (const auto &x : p.challenges)
      if (x.label == "mac.beta") EXPECT_EQ(x.num, 1u);
    std::string line;
    for (const auto &r : p.own_rounds)
      line += " " + r.name + " x" + std::to_string(r.count) + " " +
              std::to_string(r.num) + "+" + std::to_string(r.nonzero) + "nz" +
              (r.grind != 0 ? "/2^" + std::to_string(r.grind) : "");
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
TEST(RoundTarget, GroundV2) { ground<V2Params>(); }
TEST(RoundTarget, GroundV2Q) { ground<V2QParams>(); }

// A ground system's proof: the nonces follow the seed, one per ground
// phase at the layout's width (grind_nonce_bytes); a proof with a nonce
// bit flipped, or cut inside the nonces, is rejected (the flipped nonce
// either fails the grind test or moves the phase's challenges off the
// prover's).
template <class P>
void ground_proof_rejects() {
  TargetEnv env(top_target<P>());
  const Target<P> m;
  const auto &c = *m.c;
  ASSERT_FALSE(c.phase_grinds().empty());
  const ProofLayout l = c.proof_layout();
  size_t nonces = 0;
  for (size_t k = 0; k < l.grind.size(); ++k) {
    const unsigned w = c.phase_grind(k);
    EXPECT_EQ(l.grind[k], grind_nonce_bytes(w, P::ProtocolHash::kDigestSize))
        << k;
    nonces += l.grind[k];
  }
  EXPECT_EQ(nonces, l.grind_total());
  const auto proof = prove(m, m.witness());
  const auto prep = c.prepare({});
  ASSERT_TRUE(prep.verify(proof));
  for (size_t at = l.seed; at < l.seed + nonces; ++at)
    for (const uint8_t bit : {uint8_t(1), uint8_t(0x80)}) {
      auto bad = proof;
      bad[at] ^= bit;
      EXPECT_TRUE(rejects(prep, bad)) << "nonce byte " << at;
    }
  for (const size_t cut : {l.seed + 1, l.seed + nonces - 1}) {
    const std::vector<uint8_t> bad(proof.begin(), proof.begin() + cut);
    EXPECT_TRUE(rejects(prep, bad)) << "cut at " << cut;
  }
}
TEST(RoundTarget, GroundProofRejectsV2) { ground_proof_rejects<V2Params>(); }
TEST(RoundTarget, GroundProofRejectsV2Q) {
  ground_proof_rejects<V2QParams>();
}

// Two targets: different digests, no proof of one verifies under the other,
// and the runtime file of one loads for the same target only (each
// recorded choice changes the nodes, which the file's skeleton holds).
template <class P>
void interchange() {
  // It writes a runtime file of its own: compiled, not loaded.
  const compiler::RuntimeRoundtripOff compiled;
  using M = Target<P>;
  const std::string top = top_target<P>();
  // 2^-121 and the largest: the first leaves this small system's
  // challenges at one draw.
  const std::string low = P::HashField::kBits == 128 ? "242" : "498";
  std::unique_ptr<M> a, b, a2;
  {
    TargetEnv env(low);
    a = std::make_unique<M>(300, 24, 40, 0);
  }
  {
    TargetEnv env(top);
    b = std::make_unique<M>(300, 24, 40, 0);
  }
  CompileOptions load;
  load.runtime = std::make_shared<const compiler::RuntimeFile>(
      compiler::RuntimeFile::parse(runtime_file(*a->c).bytes()));
  {
    TargetEnv env(low);
    a2 = std::make_unique<M>(300, 24, 40, 0, load);
  }
  {
    TargetEnv env(top);
    EXPECT_THROW(M(300, 24, 40, 0, load), RuntimeFileError);
  }
  EXPECT_TRUE(a2->c->loaded());
  EXPECT_NE(a->c->digest(), b->c->digest());
  EXPECT_EQ(a->c->digest(), a2->c->digest());
  EXPECT_TRUE(a->c->phase_grinds().empty());
  EXPECT_FALSE(b->c->phase_grinds().empty());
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

// A system loaded from a runtime file grinds as the compiled one: the file
// holds every ground phase and every domain's column grind, so the loaded
// prover writes the compiled prover's bytes, and the loaded verifier
// rejects a proof with a byte of a phase's nonce or of a domain's column
// nonce changed (the changed nonce fails the grind test or moves the
// challenges off the prover's).
template <class P>
void loaded_grinds() {
  // It writes a runtime file of its own: compiled, then loaded here.
  const compiler::RuntimeRoundtripOff compiled;
  using M = Target<P>;
  TargetEnv env(top_target<P>());
  const M m;
  CompileOptions load;
  load.runtime = std::make_shared<const compiler::RuntimeFile>(
      compiler::RuntimeFile::parse(runtime_file(*m.c).bytes()));
  const M l(300, 24, 40, 0, load);
  ASSERT_TRUE(l.c->loaded());
  ASSERT_FALSE(m.c->phase_grinds().empty());
  EXPECT_EQ(l.c->phase_grinds(), m.c->phase_grinds());
  size_t column_ground = 0;
  for (size_t d = 0; d < m.c->num_domains(); ++d) {
    const DomainPlan a = m.c->compiled_domain(d).plan();
    const DomainPlan b = l.c->compiled_domain(d).plan();
    EXPECT_EQ(b.column_grind_bits, a.column_grind_bits) << d;
    column_ground += a.column_grind_bits != 0;
  }
  ASSERT_GT(column_ground, 0u);
  EXPECT_EQ(l.c->proof_layout().grind, m.c->proof_layout().grind);

  const auto proof = prove(m, m.witness());
  EXPECT_TRUE(proof == prove(l, m.witness())) << "compiled and loaded provers";
  const auto prep = l.c->prepare({});
  ASSERT_TRUE(prep.verify(proof));
  typename M::Sys::ProveOptions opt;
  opt.serial_commitments = true;
  ProofBytes pb;
  opt.proof_bytes = &pb;
  threads_testing::SeededEngine rng(7);
  ASSERT_TRUE(m.c->prepare({}).prove(m.witness(), rng, opt) == proof);
  size_t phases = 0, columns = 0;
  for (const auto &p : format_testing::parts_of(pb)) {
    const bool phase = p.name.rfind("grind_p", 0) == 0;
    const bool column = p.domain >= 0 && p.name.size() > 6 &&
                        p.name.compare(p.name.size() - 6, 6, ".grind") == 0;
    if ((!phase && !column) || p.length == 0) continue;
    (phase ? phases : columns) += 1;
    for (const size_t at : {p.offset, p.offset + p.length - 1})
      for (const uint8_t bit : {uint8_t(1), uint8_t(0x80)}) {
        auto bad = proof;
        bad[at] ^= bit;
        EXPECT_TRUE(rejects(prep, bad)) << p.name << " byte " << at;
        EXPECT_TRUE(rejects(prep, bad, /*multithreaded=*/true))
            << p.name << " byte " << at;
      }
  }
  EXPECT_EQ(phases, m.c->phase_grinds().size());
  EXPECT_EQ(columns, column_ground);
}
TEST(RoundTarget, LoadedGrindsV2) { loaded_grinds<V2Params>(); }
TEST(RoundTarget, LoadedGrindsV2Q) { loaded_grinds<V2QParams>(); }

// A proof consistent in everything but one grind: its prover takes, at one
// ground point, the least nonce whose test fails and carries on honestly
// with the challenges that follow (grind_testing::hook, which this file
// alone defines). The compiled and the loaded verifier reject it, at one
// thread and on the pool: once at a phase's point, once at a domain's
// column round. The first byte where it differs from the honest proof lies
// in that point's nonce, so the nonce is the only change the prover made.
template <class P>
void failed_grind_rejected() {
  // It writes a runtime file of its own: compiled, then loaded here.
  const compiler::RuntimeRoundtripOff compiled;
  using M = Target<P>;
  TargetEnv env(top_target<P>());
  const M m;
  CompileOptions load;
  load.runtime = std::make_shared<const compiler::RuntimeFile>(
      compiler::RuntimeFile::parse(runtime_file(*m.c).bytes()));
  const M l(300, 24, 40, 0, load);
  ASSERT_TRUE(l.c->loaded());
  size_t column_ground = 0;
  for (size_t d = 0; d < m.c->num_domains(); ++d)
    column_ground += m.c->compiled_domain(d).plan().column_grind_bits != 0;
  const size_t phases = m.c->phase_grinds().size();
  ASSERT_GT(phases, 0u);
  ASSERT_GT(column_ground, 0u);
  grind_testing::Hook &h = *grind_testing::hook();
  h.fail_call = -1;
  h.calls = 0;
  typename M::Sys::ProveOptions opt;
  opt.serial_commitments = true;
  ProofBytes pb;
  opt.proof_bytes = &pb;
  threads_testing::SeededEngine rng(7);
  const auto honest = m.c->prepare({}).prove(m.witness(), rng, opt);
  // One search per ground point, the phases' first (serial prover).
  ASSERT_EQ(h.calls.load(), long(phases + column_ground));
  const auto parts = format_testing::parts_of(pb);
  for (const bool phase : {true, false}) {
    SCOPED_TRACE(phase ? "a phase's grind" : "a column round's grind");
    h.calls = 0;
    h.fail_call = phase ? 0 : long(phases);
    const auto bad = prove(m, m.witness());
    h.fail_call = -1;
    // The challenges after the failed grind differ, so the opened columns
    // and the proof's length may differ too.
    const size_t common = std::min(bad.size(), honest.size());
    size_t first = 0;
    while (first < common && bad[first] == honest[first]) ++first;
    ASSERT_LT(first, common);
    std::string where;
    for (const auto &p : parts)
      if (first >= p.offset && first < p.offset + p.length) where = p.name;
    EXPECT_TRUE(phase ? where.rfind("grind_p", 0) == 0
                      : where.size() > 6 &&
                            where.compare(where.size() - 6, 6, ".grind") == 0)
        << "first difference at " << first << " in " << where;
    for (const auto *c : {m.c.get(), l.c.get()}) {
      const auto prep = c->prepare({});
      const char *who = c->loaded() ? "loaded" : "compiled";
      EXPECT_TRUE(rejects(prep, bad)) << who;
      EXPECT_TRUE(rejects(prep, bad, /*multithreaded=*/true)) << who;
    }
  }
}
TEST(RoundTarget, FailedGrindRejectedV2) { failed_grind_rejected<V2Params>(); }
TEST(RoundTarget, FailedGrindRejectedV2Q) {
  failed_grind_rejected<V2QParams>();
}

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
// reachable error. A phase whose challenges' sum is above the target times
// 2^kMaxGrindBits (a multiset of 300000 records: its sum 300001 at 3 /
// |K| or 4 / |K| needs 17 bits): the compile fails and names the challenge
// and the bits it needs.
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
    const std::string e = compile_error([] { const M m(300, 300000, 40); });
    EXPECT_NE(e.find("cannot be met"), std::string::npos) << e;
    EXPECT_NE(e.find("'perm.delta'"), std::string::npos) << e;
    EXPECT_NE(e.find("needs a grind of more than " +
                     std::to_string(kMaxGrindBits) +
                     " bits, the most a phase takes"),
              std::string::npos)
        << e;
  }
}
TEST(RoundTarget, UnreachableV2) { unreachable<V2Params>(); }

// The strengthening policy. At the largest target under the V2 sets' policy
// (no narrower skip) the compile fails on a batch's round, naming the
// policy's skip width; with the skip opened the same target compiles,
// proves and verifies. The policy is in the digest: at the set's own
// target, where no strengthening is taken under either policy, the systems
// of two policies have different digests.
// The report's line (the highest target the system reaches under its
// policy, read from the plans) is exact on this system: that target
// compiles under the set's policy and one half bit more does not.
template <class P>
void policy() {
  using M = Target<P>;
  {
    PolicyEnv env(top_target<P>(), "16");
    const std::string e = compile_error([] { const M m; });
    EXPECT_NE(e.find("its batch."), std::string::npos) << e;
    EXPECT_NE(e.find("min_skip_width = 16"), std::string::npos) << e;
    EXPECT_NE(e.find("smallest reachable per-round error is"),
              std::string::npos)
        << e;
  }
  {
    PolicyEnv env(top_target<P>(), "1");
    const M m;
    for (size_t d = 0; d < m.c->num_domains(); ++d) {
      const DomainPlan p = m.c->compiled_domain(d).plan();
      EXPECT_EQ(p.min_skip_width, 1u);
    }
    const auto prep = m.c->prepare({});
    EXPECT_TRUE(prep.verify(prove(m, m.witness())));
  }
  size_t reach = 0;
  std::unique_ptr<M> own, open;
  {
    PolicyEnv env("", "");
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
    PolicyEnv env("", "1");
    open = std::make_unique<M>();
    EXPECT_TRUE(open->c->phase_grinds().empty());
    EXPECT_NE(open->c->digest(), own->c->digest());
  }
  {
    PolicyEnv env(std::to_string(reach), "");
    const M m;
    expect_phases_ground(*m.c);
    for (size_t d = 0; d < m.c->num_domains(); ++d) {
      const DomainPlan p = m.c->compiled_domain(d).plan();
      for (const auto &b : p.batches) {
        EXPECT_FALSE(b.coordinate_points) << b.name;
        EXPECT_TRUE(b.width == 16 || b.width == 4) << b.name;
      }
    }
    const auto prep = m.c->prepare({});
    EXPECT_TRUE(prep.verify(prove(m, m.witness())));
  }
  {
    PolicyEnv env(std::to_string(reach + 1), "");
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
      EXPECT_EQ(got.phases, phase_rounds(c, p));
      for (const auto &r : p.own_rounds) {
        EXPECT_TRUE(r.num == 0 || r.nonzero == 0) << r.name;
        // A ground phase at its grind (expect_phases_ground).
        if (r.grind != 0) continue;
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
    expect_phases_ground(c);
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
    // The first round above it: a batch's round (2 / |K|), which the
    // domain's check names (a phase is ground to it).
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
// form, charged 1), the sum 300 + 290 + 1 exceeds 512 and is within 1024,
// so their phase is ground by one bit; the proof verifies and one with the
// nonce changed does not.
TEST(RoundTarget, OneBitV2) {
  TargetEnv env("238");
  const Target<V2Params> m(300, 300, 40, 290);
  const auto &rec = m.c->records();
  ASSERT_EQ(rec.mac_keys.size(), 1u);
  EXPECT_TRUE(rec.mac_keys[0].independent);
  ASSERT_EQ(m.c->phase_grinds().size(), 1u);
  EXPECT_EQ(m.c->phase_grinds().begin()->second, 1u);
  EXPECT_NE(m.c->report().find("needs a grind of 1 bits"), std::string::npos)
      << m.c->report();
  expect_phases_ground(*m.c);
  const DomainPlan h = m.c->compiled_domain(0).plan();
  EXPECT_EQ(h.round_target_num, 512u);
  EXPECT_LE(listed(h).worst, 512u);
  EXPECT_EQ(listed(h).phases, phase_rounds(*m.c, h));
  const auto prep = m.c->prepare({});
  auto proof = prove(m, m.witness());
  EXPECT_TRUE(prep.verify(proof));
  proof[m.c->proof_layout().seed] ^= 1;
  EXPECT_TRUE(rejects(prep, proof));
}

// The published parameter sets ignore the override: their targets, their
// summed batch charge, no record of the round target.
template <class P>
void published() {
  TargetEnv env("252");
  const format_testing::TwoDomains<P> m(96);
  EXPECT_TRUE(m.c->phase_grinds().empty());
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
