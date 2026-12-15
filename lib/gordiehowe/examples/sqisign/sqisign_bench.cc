// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The bench of SQIsign's emulated arithmetic: sqisign_bench COMMAND [FLAG...].
//   mul   a batch of multiplications modulo p = 3 2^324 - 1 in the
//         Goldilocks-extension domain (emulated.h): --mults constraints of
//         --shape fp (z_i = z_{i-1} z_{i-2}, one product of two wires) or
//         fp2 (the two coordinates of (u + v)(u - w) in F_{p^2}: two
//         products of two-term combinations each), packed --slots to a
//         group (1: one quotient and one carry row per constraint).
//   host  the host verifier and the tapes on a fixture, without a proof:
//         the fixture is accepted, changed signatures, messages and keys
//         are rejected, every part's tape is satisfied by the host
//         verifier's values, its outputs are the host verifier's, and a
//         changed input fails a constraint.
//   prove a part of verification (sqisign.h's Part; core is the largest
//         relation, with the hash) on a fixture: --part, --relation
//         public, hidden or both (the parts without the hash have no
//         message), --check for the negative cases.
// Each run prints one GH_SQISIGN line: prover and verifier time (medians
// of --reps after one warm-up), the proof's size and the committed counts.

#include <chrono>
#include <cstdio>
#include <memory>
#include <random>
#include <string>
#include <vector>

#include "bench/cli.h"
#include "gordiehowe/examples/sigpop/bench.h"
#include "gordiehowe/examples/sqisign/emulated.h"
#include "gordiehowe/examples/sqisign/sqisign.h"
#include "gordiehowe/threads.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"
#include "util/log.h"

namespace proofs::gordiehowe::examples::sqisign {
namespace {

using sigpop::Clock;
using sigpop::median;
using sigpop::ms_since;

// The tape of COUNT multiplication constraints of SHAPE, and with WITNESS
// an assignment from SEED.
r1cs::Builder mul_program(const std::string &shape, size_t count, bool witness,
                          uint64_t seed, const r1cs::Radix &radix) {
  r1cs::Builder b(witness, radix);
  std::mt19937_64 rng(seed);
  auto random_fp = [&] {
    Limbs c{};
    for (size_t i = 0; i < 5; ++i) c[i] = rng();
    return fp::from_canonical(c);
  };
  if (shape == "fp") {
    std::vector<Fp> v = {random_fp(), random_fp()};
    std::vector<r1cs::Lc> w = {b.wire(v[0]), b.wire(v[1])};
    for (size_t i = 0; i < count; ++i) {
      const size_t n = v.size();
      v.push_back(fp::mul(v[n - 1], v[n - 2]));
      w.push_back(b.wire(v.back()));
      b.assert_mod({{w[n - 1], w[n - 2]}}, w[n]);
    }
  } else if (shape == "fp2") {
    std::vector<Fp2> v;
    std::vector<r1cs::Lc> re, im;
    for (size_t i = 0; i < 3; ++i) {
      v.push_back({random_fp(), random_fp()});
      re.push_back(b.wire(v.back().re));
      im.push_back(b.wire(v.back().im));
    }
    for (size_t i = 0; 2 * i < count; ++i) {
      const size_t n = v.size();
      const Fp2 x = fp2_add(v[n - 1], v[n - 2]), y = fp2_sub(v[n - 1], v[n - 3]);
      v.push_back(fp2_mul(x, y));
      const r1cs::Lc x0 = re[n - 1] + re[n - 2], x1 = im[n - 1] + im[n - 2];
      const r1cs::Lc y0 = re[n - 1] - re[n - 3], y1 = im[n - 1] - im[n - 3];
      re.push_back(b.wire(v.back().re));
      im.push_back(b.wire(v.back().im));
      b.assert_mod({{x0, y0}, {-x1, y1}}, re[n]);
      b.assert_mod({{x0, y1}, {x1, y0}}, im[n]);
    }
  } else if (shape == "bit" || shape == "lc3") {
    // d = s (x - y) for a bit s (bit) or a wire s (lc3), then (y + d) x.
    std::vector<Fp> v = {random_fp(), random_fp()};
    std::vector<r1cs::Lc> w = {b.wire(v[0]), b.wire(v[1])};
    for (size_t i = 0; 2 * i < count; ++i) {
      const size_t n = v.size();
      const bool bit = (rng() & 1) != 0;
      const Fp sv = shape == "bit" ? (bit ? fp::one() : Fp{}) : v[n - 2];
      const r1cs::Lc sl = shape == "bit" ? b.bit(bit) : w[n - 2];
      const Fp d = fp::mul(sv, fp::sub(v[n - 1], v[n - 2]));
      const r1cs::Lc dl = b.wire(d);
      b.assert_mod({{sl, w[n - 1] - w[n - 2]}}, dl);
      v.push_back(fp::mul(fp::add(v[n - 2], d), v[n - 1]));
      w.push_back(b.wire(v.back()));
      b.assert_mod({{w[n - 2] + dl, w[n - 1]}}, w[n]);
    }
  } else if (shape == "wide" || shape == "coef" || shape == "neg" ||
             shape == "const") {
    // Probes of the gadget's node classes: sums of 12 wires (wide), a
    // coefficient on one wire (coef), a negated result (neg), a constant
    // term (const).
    std::vector<Fp> v;
    std::vector<r1cs::Lc> w;
    for (size_t i = 0; i < 13; ++i) {
      v.push_back(random_fp());
      w.push_back(b.wire(v.back()));
    }
    for (size_t i = 0; i < count; ++i) {
      const size_t n = v.size();
      Fp av = v[n - 1], bv = v[n - 2];
      r1cs::Lc al = w[n - 1], bl = w[n - 2];
      if (shape == "wide") {
        for (size_t k = 2; k < 13; ++k) {
          av = fp::add(av, v[n - k]);
          al = al + w[n - k];
          bv = fp::sub(bv, v[n - k - 1]);
          bl = bl - w[n - k - 1];
        }
      } else if (shape == "coef") {
        av = fp::add(av, av);
        al = al * 2;
      } else if (shape == "const") {
        av = fp::add(av, fp::one());
        al = al + r1cs::Lc::constant(1);
      }
      Fp r = fp::mul(av, bv);
      if (shape == "neg") r = fp::neg(r);
      v.push_back(r);
      w.push_back(b.wire(r));
      b.assert_mod({{al, bl}}, shape == "neg" ? -w[n] : w[n]);
    }
  } else if (shape == "sq" || shape == "bb" || shape == "t0" ||
             shape == "t8") {
    // More probes: squares (sq), products and sums of bits (bb), a
    // constraint without products (t0), eight products (t8).
    std::vector<Fp> v = {random_fp(), random_fp()};
    std::vector<r1cs::Lc> w = {b.wire(v[0]), b.wire(v[1])};
    for (size_t i = 0; i < count; ++i) {
      const size_t n = v.size();
      if (shape == "sq") {
        v.push_back(fp::mul(v[n - 1], v[n - 1]));
        w.push_back(b.wire(v.back()));
        b.assert_mod({{w[n - 1], w[n - 1]}}, w[n]);
      } else if (shape == "bb") {
        const bool x = (rng() & 1) != 0, y = (rng() & 2) != 0;
        const r1cs::Lc xl = b.bit(x), yl = b.bit(y), zl = b.bit(x && y);
        b.assert_mod({{xl, yl}}, zl);
        // (1 - x + y - z) w[n-1], the combination being a bit.
        const bool s = !x || y;
        const Fp r = s ? v[n - 1] : Fp{};
        v.push_back(fp::add(r, v[n - 2]));
        w.push_back(b.wire(v.back()));
        b.assert_mod({{r1cs::Lc::constant(1) - xl + zl, w[n - 1]}},
                     w[n] - w[n - 2]);
      } else if (shape == "t0") {
        v.push_back(fp::add(v[n - 1], v[n - 2]));
        w.push_back(b.wire(v.back()));
        b.assert_mod({}, w[n] - w[n - 1] - w[n - 2]);
      } else {
        Fp r{};
        std::vector<r1cs::Prod> pr;
        for (size_t k = 0; k < 8; ++k) {
          r = fp::add(r, fp::mul(v[n - 1], v[n - 2]));
          pr.push_back({w[n - 1], w[n - 2]});
        }
        v.push_back(r);
        w.push_back(b.wire(r));
        b.assert_mod(std::move(pr), w[n]);
      }
    }
  } else {
    throw bench::UsageError("--shape is fp, fp2 or a probe (bit, lc3, wide, "
                            "coef, neg, const, sq, bb, t0, t8)");
  }
  return b;
}

template <class P>
struct MulSystem {
  using Env = HashArithEnv<P, typename P::EmulatedField>;
  using AF = typename Env::AF;
  using Sys = typename Env::Sys;
  Env env;
  Sys sys;
  std::unique_ptr<Emulated<AF>> em;

  MulSystem(std::shared_ptr<const r1cs::Tape> tape,
            std::shared_ptr<const r1cs::Plan> plan)
      : sys("gh-sqisign-mul-v1") {
    param_sets::DomainRounds rounds = P::kFormat.lattice_emulated.odd;
    const uint16_t own = rounds.target_half != 0 ? rounds.target_half
                                                 : P::kTargets.ligero_half;
    // The identities' rho is drawn twice when one draw misses the target
    // (Emulated::register_amplifier), so the domain keeps the set's own.
    rounds.target_half = own;
    target_half = rounds.target_half;
    auto &A = sys.domain(
        domain_profile<P>(env.af, env.rsa.factory(), rounds), "A");
    em = std::make_unique<Emulated<AF>>(A, std::move(tape), std::move(plan),
                                        "r1cs");
    em->register_amplifier(sys, "r1cs.rho");
  }
  uint16_t target_half = 0;
};

int mul(const bench::Flags &f) {
  const std::string profile = bench::apply_common_flags(f);
  const std::string shape = f.str("shape");
  const size_t count = f.num("mults"), reps = f.num("reps");
  r1cs::PlanOptions po;
  po.N = f.num("slots");
  po.S = f.num("products") != 0 ? f.num("products")
                                : po.N * (shape == "fp2" ? 2 : 1);
  const bool multi = default_multithreaded();
  const r1cs::Radix radix = r1cs::Radix::of(unsigned(f.num("digit-bits")));
  auto tape = std::make_shared<const r1cs::Tape>(
      mul_program(shape, count, false, 0, radix).take_tape());
  return param_sets::with_profile(profile, [&](auto p) {
    using P = decltype(p);
    auto plan = std::make_shared<const r1cs::Plan>(
        r1cs::Plan::make(*tape, po, kMultiplierWords<typename P::EmulatedField>));
    const r1cs::GroupClass &g = plan->cls[0];
    auto t0 = Clock::now();
    MulSystem<P> s(tape, plan);
    const double build_ms = ms_since(t0);
    using Sys = typename MulSystem<P>::Sys;
    t0 = Clock::now();
    const auto compiled = compile(s.sys, mac_profile<P>("gh-sqisign-mul"));
    const double compile_ms = ms_since(t0);
    if (f.on("report")) std::printf("%s\n", compiled->report().c_str());
    typename Sys::ProveOptions opts;
    opts.multithreaded = multi;
    SecureRandomEngine rng;
    std::vector<double> prove, verify, witness;
    std::vector<uint8_t> proof;
    for (size_t rep = 0; rep <= reps; ++rep) {
      t0 = Clock::now();
      typename Sys::Assignment w;
      {
        const r1cs::Builder b =
            mul_program(shape, count, true, 7 + rep, radix);
        if (b.first_failure() >= 0)
          throw std::runtime_error("the assignment fails a constraint");
        s.em->assign(w, s.env.af, b.values());
      }
      const double w_ms = ms_since(t0);
      t0 = Clock::now();
      auto prover = compiled->prepare(typename Sys::Assignment{});
      proof = prover.prove(w, rng, opts);
      const double p_ms = ms_since(t0);
      t0 = Clock::now();
      auto verifier = compiled->prepare(typename Sys::Assignment{});
      const bool ok = verifier.verify(proof, nullptr, multi);
      const double v_ms = ms_since(t0);
      if (!ok) throw std::runtime_error("an honest proof rejected");
      if (rep == 0) continue;
      prove.push_back(p_ms);
      verify.push_back(v_ms);
      witness.push_back(w_ms);
    }
    // A changed wire digit must be refused.
    {
      r1cs::Builder b = mul_program(shape, count, true, 99, radix);
      r1cs::Values v = b.values();
      v.digits[v.digits.size() / 2] ^= 1;
      typename Sys::Assignment w;
      s.em->assign(w, s.env.af, v);
      typename Sys::ProveOptions bad = opts;
      bad.require_satisfied = false;
      bool accepted = false;
      try {
        auto prep = compiled->prepare(typename Sys::Assignment{});
        const auto pf = prep.prove(w, rng, bad);
        accepted = prep.verify(pf, nullptr, multi);
      } catch (const std::runtime_error &) {
      }
      if (accepted) throw std::runtime_error("a changed wire accepted");
    }
    std::printf(
        "GH_SQISIGN bench=mul shape=%s profile=%s threads=%s mults=%zu "
        "digit_bits=%u slots=%zu products=%zu groups=%zu wires=%zu nq=%zu nk=%zu "
        "carry_bound=%llu degree=%zu target_half=%u proof=%zu prove_ms=%.3f "
        "verify_ms=%.3f witness_ms=%.3f build_ms=%.1f compile_ms=%.1f "
        "reps=%zu negative=passed\n",
        shape.c_str(), P::kId, multi ? "multi" : "single", count, radix.w,
        g.N, g.S,
        g.groups, tape->wires, g.nq, g.nk,
        static_cast<unsigned long long>(g.carry_bound), g.degree,
        unsigned(s.target_half), proof.size(), median(prove), median(verify),
        median(witness), build_ms, compile_ms, reps);
    std::fflush(stdout);
    return 0;
  });
}

Part part_of(const std::string &name) {
  for (Part p : {Part::kLadder, Part::kChallenge, Part::kGluing,
                 Part::kThetaSteps, Part::kTheta, Part::kCore, Part::kFull})
    if (name == part_name(p)) return p;
  throw bench::UsageError("--part is ladder, challenge, gluing, theta-steps, "
                          "theta, core or full");
}

// One relation of PART on the fixture FX: the timings and, with CHECK, the
// negative cases. The harness of sigpop/bench.h, with a witness that reads
// the key.
template <class P>
void prove_one(Part part, sigpop::Message mode, const sigpop::Fixture &fx,
               const r1cs::PlanOptions &po, const r1cs::Radix &radix,
               size_t reps, bool check, bool report, bool multi) {
  using sigpop::ByteVec;
  using sigpop::flipped;
  auto t0 = Clock::now();
  Core<P> core(part, mode, fx.msg.size(), po, radix);
  const double build_ms = ms_since(t0);
  using Sys = typename Core<P>::Sys;
  t0 = Clock::now();
  const auto compiled = compile(
      core.sys, mac_profile<P>(std::string("gh-sqisign-") + part_name(part) +
                               "-" + sigpop::message_name(mode)));
  const double compile_ms = ms_since(t0);
  if (report) std::printf("%s\n", compiled->report().c_str());
  typename Sys::ProveOptions opts;
  opts.multithreaded = multi;
  SecureRandomEngine rng;
  t0 = Clock::now();
  { auto warm = compiled->prepare(core.statement(fx.pk, fx.msg)); }
  const double key_ms = ms_since(t0);
  std::vector<double> prove, verify, witness;
  std::vector<size_t> sizes;
  std::vector<uint8_t> proof;
  for (size_t rep = 0; rep <= reps; ++rep) {
    t0 = Clock::now();
    auto prover = compiled->prepare(core.statement(fx.pk, fx.msg));
    const auto tw = Clock::now();
    const auto w = core.witness(fx.pk, fx.msg, fx.sig);
    const double w_ms = ms_since(tw);
    proof = prover.prove(w, rng, opts);
    const double p_ms = ms_since(t0);
    t0 = Clock::now();
    auto verifier = compiled->prepare(core.statement(fx.pk, fx.msg));
    const bool ok = verifier.verify(proof, nullptr, multi);
    const double v_ms = ms_since(t0);
    if (!ok) throw std::runtime_error("an honest proof rejected");
    if (rep == 0) continue;
    prove.push_back(p_ms);
    verify.push_back(v_ms);
    witness.push_back(w_ms);
    sizes.push_back(proof.size());
  }
  std::sort(sizes.begin(), sizes.end());
  size_t negatives = 0;
  if (check) {
    auto rejects = [&](const ByteVec &pk, const ByteVec &msg) {
      try {
        return !compiled->prepare(core.statement(pk, msg))
                    .verify(proof, nullptr, multi);
      } catch (const StatementRefused &) {
        return true;
      }
    };
    const bool keyed = core.tape->pubs != 0;
    if (keyed) {
      if (!rejects(flipped(fx.pk, 0), fx.msg) ||
          !rejects(flipped(fx.pk, 8 * fx.pk.size() - 1), fx.msg) ||
          !rejects(flipped(fx.pk, 4 * fx.pk.size() + 1), fx.msg))
        throw std::runtime_error("a changed key accepted");
      negatives += 3;
    }
    if (core.hashes() && mode == sigpop::Message::kPublic) {
      if (!rejects(fx.pk, flipped(fx.msg, 0)) ||
          !rejects(fx.pk, flipped(fx.msg, 8 * fx.msg.size() - 1)))
        throw std::runtime_error("a changed message accepted");
      negatives += 2;
    }
    {
      std::vector<uint8_t> bad = proof;
      bad[bad.size() / 2] ^= 1;
      if (compiled->prepare(core.statement(fx.pk, fx.msg))
              .verify(bad, nullptr, multi))
        throw std::runtime_error("a changed proof accepted");
      ++negatives;
    }
    // A prover whose assignment comes from a changed signature or message:
    // the host verifier's values up to where it rejects, then zeros.
    auto cheats = [&](const ByteVec &msg, const ByteVec &sig) {
      typename Sys::ProveOptions bad = opts;
      bad.require_satisfied = false;
      try {
        auto prep = compiled->prepare(core.statement(fx.pk, fx.msg));
        const auto pf = prep.prove(core.witness(fx.pk, msg, sig, true), rng, bad);
        return prep.verify(pf, nullptr, multi);
      } catch (const std::runtime_error &) {
        return false;
      }
    };
    const size_t sb = 8 * fx.sig.size();
    // The auxiliary curve, the matrix, the challenge and a hint. The parts
    // that read neither the challenge nor the kernel ignore some of them.
    std::vector<size_t> at = {0, sb / 3};
    if (core.hashes()) at = {0, sb / 3, sb / 2, 8 * 190 + 3};
    if (part == Part::kLadder || part == Part::kChallenge) at.clear();
    for (size_t a : at) {
      if (cheats(fx.msg, flipped(fx.sig, a)))
        throw std::runtime_error("a changed signature accepted");
      ++negatives;
    }
    if (core.hashes() && mode == sigpop::Message::kHidden && !fx.msg.empty()) {
      if (cheats(flipped(fx.msg, 3), fx.sig))
        throw std::runtime_error("a changed message's assignment accepted");
      ++negatives;
    }
    // A signature that differs from the fixture's and that the reference
    // accepts (bit 197 of the matrix entry (0, 1) adds a point of order 2
    // to a kernel generator) has a proof.
    if (core.hashes()) {
      const ByteVec other = flipped(fx.sig, 8 * kFp2Bytes + 200 + 197);
      if (sqisign::verify(fx.pk, fx.msg, other)) {
        auto prep = compiled->prepare(core.statement(fx.pk, fx.msg));
        const auto pf =
            prep.prove(core.witness(fx.pk, fx.msg, other), rng, opts);
        if (!prep.verify(pf, nullptr, multi))
          throw std::runtime_error("a second accepted signature's proof "
                                   "rejected");
      }
    }
  }
  size_t groups = 0;
  for (const auto &g : core.plan->cls) groups += g.groups;
  std::printf(
      "GH_SQISIGN bench=prove part=%s relation=%s profile=%s threads=%s "
      "digit_bits=%u slots=%zu products=%zu wires=%zu bits=%zu public=%zu "
      "constraints=%zu groups=%zu target_half=%u proof=%zu proof_min=%zu "
      "proof_max=%zu prove_ms=%.3f verify_ms=%.3f witness_ms=%.3f "
      "key_ms=%.3f build_ms=%.1f compile_ms=%.1f reps=%zu negatives=%s%zu\n",
      part_name(part), sigpop::message_name(mode), P::kId,
      multi ? "multi" : "single", radix.w, po.N, po.S, core.tape->wires,
      core.tape->bits, core.tape->pubs, core.tape->cons.size(), groups,
      unsigned(core.target_half), sizes.empty() ? 0 : sizes[sizes.size() / 2],
      sizes.empty() ? 0 : sizes.front(), sizes.empty() ? 0 : sizes.back(),
      median(prove), median(verify), median(witness), key_ms, build_ms,
      compile_ms, reps, check ? "passed:" : "skipped:", negatives);
  std::fflush(stdout);
}

int host(const bench::Flags &f) {
  using sigpop::ByteVec;
  using sigpop::flipped;
  if (f.str("fixture").empty())
    throw bench::UsageError("--fixture names the fixture");
  const sigpop::Fixture fx = sigpop::Fixture::read(f.str("fixture"));
  auto require = [](bool ok, const std::string &what) {
    if (!ok) throw std::runtime_error("host: " + what);
  };
  Transcript t;
  OpCount ops;
  op_count() = &ops;
  const bool accepted = sqisign::verify(fx.pk, fx.msg, fx.sig, &t);
  op_count() = nullptr;
  require(accepted, "the fixture is rejected");
  const size_t sb = 8 * fx.sig.size();
  for (size_t at : {size_t{0}, sb / 3, sb / 2, size_t{8 * 190 + 3}, sb - 1})
    require(!sqisign::verify(fx.pk, fx.msg, flipped(fx.sig, at)),
            "a changed signature is accepted");
  require(!sqisign::verify(fx.pk, flipped(fx.msg, 0), fx.sig),
          "a changed message is accepted");
  for (size_t at : {size_t{0}, 4 * fx.pk.size() + 1, 8 * fx.pk.size() - 1})
    require(!sqisign::verify(flipped(fx.pk, at), fx.msg, fx.sig),
            "a changed key is accepted");
  const r1cs::Radix radix = r1cs::Radix::of(unsigned(f.num("digit-bits")));
  const Signature sig = signature_from_bytes(fx.sig.data());
  const PublicData pub = PublicData::of(fx.pk);
  require(pub.ok, "the key's public data");
  const Secret sec = Secret::of(sig, t);
  for (Part part : {Part::kLadder, Part::kChallenge, Part::kGluing,
                    Part::kThetaSteps, Part::kTheta, Part::kCore,
                    Part::kFull}) {
    r1cs::Builder shape(false, radix);
    {
      Circuit c(shape);
      PublicData none;
      none.sum.resize(kChallengeBits);
      none.dif.resize(kChallengeBits);
      build(c, part, none, Secret{});
    }
    r1cs::Builder wit(true, radix, false);
    Circuit c(wit);
    const Layout lay = build(c, part, pub, sec);
    require(wit.first_failure() < 0, "a tape is not satisfied");
    require(wit.tape().wires == shape.tape().wires &&
                wit.tape().bits == shape.tape().bits &&
                wit.tape().pubs == shape.tape().pubs,
            "a tape's shape depends on the values");
    if (part == Part::kChallenge || part == Part::kCore)
      require(lay.A_chall == t.E_chall.A, "E_chall differs");
    if (part == Part::kCore || part == Part::kFull)
      require(lay.A_com == t.E_com.A && !lay.outside, "E_com differs");
    // A changed input: another challenge bit for the parts that read the
    // challenge, another abscissa of a kernel generator otherwise.
    Secret bad = sec;
    if (part == Part::kLadder || part == Part::kChallenge) {
      bad.chall.w[0] ^= 2;
    } else if (part == Part::kFull) {
      bad.mat[2].w[0] ^= 4;
    } else {
      bad.R.x = fp2_add_one(bad.R.x);
    }
    r1cs::Builder wb(true, radix, false);
    Circuit cb(wb);
    const Layout lb = build(cb, part, pub, bad);
    // The ladder alone accepts any challenge: its output differs instead.
    if (part != Part::kLadder)
      require(wb.first_failure() >= 0 || !(lb.A_chall == lay.A_chall),
              "a changed input satisfies a tape");
    size_t prods = 0, ints = 0;
    for (const auto &cn : shape.tape().cons) {
      prods += cn.prods.size();
      ints += cn.integer;
    }
    std::printf("GH_SQISIGN bench=host part=%s digit_bits=%u wires=%zu "
                "bits=%zu public=%zu constraints=%zu integer=%zu "
                "products=%zu\n",
                part_name(part), radix.w, shape.tape().wires,
                shape.tape().bits, shape.tape().pubs, shape.tape().cons.size(),
                ints, prods);
  }
  std::printf("GH_SQISIGN bench=host verify=accepted fp2_mul=%llu "
              "fp2_sqr=%llu fp2_inv=%llu fp2_sqrt=%llu biscalar_rounds=%zu+%zu "
              "negatives=passed\n",
              static_cast<unsigned long long>(ops.mul),
              static_cast<unsigned long long>(ops.sqr),
              static_cast<unsigned long long>(ops.inv),
              static_cast<unsigned long long>(ops.sqrt), t.biscalar_steps[0],
              t.biscalar_steps[1]);
  return 0;
}

int prove(const bench::Flags &f) {
  const std::string profile = bench::apply_common_flags(f);
  const Part part = part_of(f.str("part"));
  const std::string rel = f.str("relation");
  if (rel != "both" && rel != "public" && rel != "hidden")
    throw bench::UsageError("--relation is public, hidden or both");
  if (f.str("fixture").empty())
    throw bench::UsageError("--fixture names the fixture");
  const sigpop::Fixture fx = sigpop::Fixture::read(f.str("fixture"));
  if (!verify(fx.pk, fx.msg, fx.sig))
    throw std::runtime_error("the host verifier rejects the fixture");
  r1cs::PlanOptions po;
  po.N = f.num("slots");
  po.S = f.num("products") != 0 ? f.num("products") : po.N * 5 / 2;
  const r1cs::Radix radix = r1cs::Radix::of(unsigned(f.num("digit-bits")));
  const bool multi = default_multithreaded();
  const size_t reps = f.num("reps");
  const bool check = f.on("check"), report = f.on("report");
  for (sigpop::Message mode :
       {sigpop::Message::kPublic, sigpop::Message::kHidden}) {
    if (rel != "both" && rel != sigpop::message_name(mode)) continue;
    // The parts without the hash have one relation.
    if (part != Part::kCore && part != Part::kFull &&
        mode == sigpop::Message::kHidden)
      continue;
    param_sets::with_profile(profile, [&](auto p) {
      prove_one<decltype(p)>(part, mode, fx, po, radix, reps, check, report,
                             multi);
      return 0;
    });
  }
  return 0;
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::sqisign

int main(int argc, char **argv) {
  using namespace proofs;
  namespace sq = gordiehowe::examples::sqisign;
  set_log_level(ERROR);
  return bench::run_commands(
      argc, argv, "SQIsign's emulated arithmetic and verification parts.",
      {{"mul", "a batch of multiplications modulo p",
        [](bench::Flags &f) {
          bench::add_common_flags(f);
          f.flag("mults", "4096", "the constraints")
              .flag("shape", "fp", "fp or fp2")
              .flag("digit-bits", "14", "the width of a wire's digits")
              .flag("slots", "256", "constraints per group")
              .flag("products", "0", "product slots per group (0: as needed)")
              .flag("reps", "3", "the proofs to time, after one warm-up")
              .toggle("report", "print the compile report");
        },
        sq::mul},
       {"host", "the host verifier and the tapes on a fixture",
        [](bench::Flags &f) {
          f.flag("fixture", "", "the reference fixture")
              .flag("digit-bits", "14", "the width of a wire's digits");
        },
        sq::host},
       {"prove", "a part of SQIsign verification on a fixture",
        [](bench::Flags &f) {
          bench::add_common_flags(f);
          f.flag("part", "core", "ladder, challenge, gluing, theta-steps, "
                                 "theta or core")
              .flag("relation", "both", "public, hidden or both")
              .flag("fixture", "", "the reference fixture")
              .flag("digit-bits", "14", "the width of a wire's digits")
              .flag("slots", "256", "constraints per group")
              .flag("products", "0", "product slots per group (0: 2.5 a slot)")
              .flag("reps", "3", "the proofs to time, after one warm-up")
              .toggle("check", "run the negative cases")
              .toggle("report", "print the compile report");
        },
        sq::prove}});
}
