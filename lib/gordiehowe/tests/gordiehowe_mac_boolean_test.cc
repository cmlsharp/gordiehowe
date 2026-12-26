// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the MAC equality needs its odd side X_A Boolean
// (compiler/mac.h, E5), and the odd domain's Boolean checks are what
// rejects a side that is no bit vector. Systems of two domains with one
// equality between a binary domain H and an odd domain A, at the V2
// parameters (the tail by modular masking) and at the published ones (the
// published tail).
//
// The cheating prover: one entry of A's side is X_H[j] + 2 (2 beside a 0,
// 3 beside a 1; among the cases X_H = 0 with X_A = (2, 0, ..., 0)), and
// the tail's other values are the ones its rows ask for: the accumulators
// move by twice column j of the chunk keys' 0/1 matrix, which the
// quotients (the modular tail: quotient and carry; the published tail:
// the accumulator and its digits) absorb at every key. The prover's own
// type checks are off (ProveOptions::tamper_unchecked).
//   - Control: in a system whose side of A is an unchecked Bit over
//     Subfield cells, compiled with CompileProfile::test_mac_unchecked_bits,
//     this prover is ACCEPTED: every check but the side's Boolean checks
//     holds.
//   - With the side a Bit cell, its Boolean checks in the circuit, in a
//     field batch, or where the compiler puts them, the verifier rejects
//     the same prover. The two systems differ by exactly those checks (the
//     report's Boolean group has the side's entries more).
//   - With the side a derive(Bit{}) value over the same cells (the
//     circuit's check per coordinate) the verifier rejects it.
//   - Refused: without the test flag the MAC is a CompileError naming an
//     unchecked side, and one read through a wiring; a Bit cell, a derived
//     Bit and wirings of them are taken.

#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string>
#include <variant>
#include <vector>

#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/mac_tail.h"
#include "gordiehowe/ops/operators.h"
#include "gordiehowe/tests/gordiehowe_proof_format_test.h"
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

constexpr size_t kNone = SIZE_MAX;

// The node named NAME of the compiled system C, kNone when it has none.
template <class C>
size_t node_named(const C &c, const std::string &name) {
  for (size_t id = 0; id < c.nodes().size(); ++id)
    if (c.nodes()[id].name == name) return id;
  return kNone;
}

// How A holds its side of the equality: a Bit cell; a derive(Bit{}) value
// over Subfield cells; an unchecked Bit over Subfield cells.
enum class Side { kCell, kDerived, kUnchecked };

// H over P's hash field with N + EXTEND Bit cells and A over its emulated
// field (a Goldilocks extension) with N entries copying the first N, held
// as SIDE says, A's Boolean checks placed by PIN, and one equality of H's
// cells with A's side (zero-extended by EXTEND entries when EXTEND is not
// 0: a wiring). The witness: a fixed pattern, or all zeros (ZERO), the
// last EXTEND bits zero.
template <class P>
struct BoolSystem {
  using Env = examples::mldsa::emulated::Env<P>;
  using HF = typename Env::HF;
  using AF = typename Env::AF;
  using Sys = typename Env::Sys;
  using HV = std::vector<typename HF::Elt>;
  using AV = std::vector<typename AF::Elt>;
  using Value = typename Sys::Assignment::Value;
  Env env;
  Sys cs{"gh-mac-boolean"};
  Ref<HF, Bit, Committed> xh;
  // A's committed cells behind its side: the Bit value itself, or the
  // Subfield value a derived side reads.
  size_t cells = kNone;
  size_t len, extend;
  bool zero;
  std::unique_ptr<typename Sys::Compiled> c;
  BoolSystem(size_t n, bool zero_witness, Side side, Placement pin,
             const CompileProfile &cp, size_t ext = 0)
      : len(n), extend(ext), zero(zero_witness) {
    auto &H = cs.domain(examples::published_profile<P>(env.hf, env.rsh), "H");
    auto &A =
        cs.domain(examples::published_profile<P>(env.af, env.rsa.factory()), "A");
    A.pin_bit_checks(pin);
    xh = H.priv(Bit{}, "xh", n + ext);
    const AF *pa = &env.af;
    const HF *ph = &env.hf;
    const auto copy = [pa, ph, n](const HV &b) {
      AV out;
      for (size_t i = 0; i < n; ++i)
        out.push_back(b[i] == ph->one() ? pa->one() : pa->zero());
      return out;
    };
    Ref<AF, Bit, Committed> xa;
    if (side == Side::kCell) {
      xa = A.priv(Bit{}, "xa", n, depends_on(xh), copy);
      cells = xa.id;
    } else {
      auto raw = A.priv(Subfield{}, "raw", n, depends_on(xh), copy);
      cells = raw.id;
      xa = side == Side::kDerived ? A.derive(Bit{}, "xa", Lin<AF>(raw))
                                  : A.bit_from_unchecked("xa", raw);
    }
    if (ext != 0)
      assert_same_bits(xh, xa.zero_extend(n + ext));
    else
      assert_same_bits(xh, xa);
    c = compile(cs, cp);
  }
  // H's bits.
  std::vector<uint8_t> bits() const {
    std::vector<uint8_t> b(len + extend, 0);
    if (!zero)
      for (size_t i = 0; i < len; ++i) b[i] = (i * 37) % 5 < 2 ? 1 : 0;
    return b;
  }
  typename Sys::Assignment witness() const {
    HV v;
    for (const uint8_t b : bits()) v.push_back(b ? env.hf.one() : env.hf.zero());
    typename Sys::Assignment w;
    w.set(xh, v);
    return w;
  }
};

// What became of a prover's proof: the verifier accepted it, the verifier
// rejected it, or the prover formed none (it threw).
enum class Outcome { kAccepted, kRejected, kThrew };
const char *name_of(Outcome o) {
  return o == Outcome::kAccepted   ? "accepted"
         : o == Outcome::kRejected ? "rejected by the verifier"
                                   : "the prover threw";
}

// The outcome of M's prover under OPT, made without the prover's own
// checks, on this thread and on the pool.
template <class M>
Outcome run(const M &m, typename M::Sys::ProveOptions opt,
            std::string *why = nullptr) {
  const auto prep = m.c->prepare({});
  SecureRandomEngine rng;
  opt.require_satisfied = false;
  opt.tamper_unchecked = true;
  std::vector<uint8_t> proof;
  try {
    proof = prep.prove(m.witness(), rng, opt);
  } catch (const std::runtime_error &e) {
    if (why != nullptr) *why = e.what();
    return Outcome::kThrew;
  }
  const bool serial = rejects(prep, proof);
  EXPECT_EQ(serial, rejects(prep, proof, /*multithreaded=*/true));
  return serial ? Outcome::kRejected : Outcome::kAccepted;
}

// The outcome of the honest prover through the test seam.
template <class M>
Outcome honest(const M &m) {
  typename M::Sys::ProveOptions opt;
  opt.tamper = [](size_t, typename M::Value &) {};
  return run(m, opt);
}

// The outcome of the prover of the file comment at entry AT of A's side:
// the cell is X_H[AT] + 2, and the tail's values are the ones its rows
// hold for. It reads the chunk keys and the tag's bits (public
// computations after the key) through ProveOptions::observe and the tail's
// phase-0 cells through the tamper hook, and computes the accumulators the
// row reads, u(X_H) + 2 M e_AT with M the keys' 0/1 matrix
// (ops::mac_columns), as integers.
template <class M>
Outcome cheat(const M &m, size_t at) {
  using HF = typename M::HF;
  using AF = typename M::AF;
  using HV = typename M::HV;
  using AV = typename M::AV;
  using Value = typename M::Value;
  const auto &c = *m.c;
  const HF &hf = m.env.hf;
  const AF &f = m.env.af;
  const size_t w = HF::kBits, n = m.len + m.extend;
  const size_t nch = (n + w - 1) / w;
  const uint64_t acc_max = ops::mac_acc_max(hf, nch);
  const uint64_t qbar = mac_tail_modulus(acc_max);
  const size_t powers = node_named(c, "mac.powers");
  const size_t target = node_named(c, "mac.target_bits");
  const size_t cells = node_named(c, "mac.cells");
  const size_t blind = node_named(c, "mac.blind");
  const size_t quotient = node_named(c, "mac.quotient");
  const size_t carry = node_named(c, "mac.carry");
  const size_t acc = node_named(c, "mac.acc");
  const bool modular = cells != kNone;
  EXPECT_NE(powers, kNone);
  EXPECT_NE(target, kNone);
  EXPECT_TRUE(modular ? quotient != kNone && carry != kNone
                      : blind != kNone && acc != kNone);
  HV r;
  AV tbits, copy;
  bool formed = false, in_range = true;
  // The integers 0 .. 2 Qbar - 1 as elements of A's field.
  AV ints;
  for (uint64_t k = 0; k < 2 * qbar; ++k) ints.push_back(f.of_scalar(k));
  const auto integer = [&](const typename AF::Elt &x) -> uint64_t {
    for (uint64_t k = 0; k < ints.size(); ++k)
      if (x == ints[k]) return k;
    in_range = false;
    return 0;
  };
  // u(X_H) + 2 M e_at.
  const auto sums = [&] {
    const auto taps = ops::mac_taps(hf);
    std::vector<uint8_t> xx(nch * w, 0);
    const std::vector<uint8_t> xb = m.bits();
    for (size_t i = 0; i < n; ++i) xx[i] = xb[i];
    std::vector<uint64_t> u = ops::mac_integer_accumulators<HF>(xx, r, taps);
    const auto col =
        ops::mac_columns<HF>(r.at(at / w), ops::mac_reduction(w, taps))
            .at(at % w);
    u.resize(w);
    for (size_t i = 0; i < w; ++i) u[i] += 2 * col[i];
    return u;
  };
  typename M::Sys::ProveOptions opt;
  opt.observe = [&](size_t id, const Value &v) {
    if (id == powers) r = std::get<HV>(v);
    if (id == target) tbits = std::get<AV>(v);
  };
  opt.tamper = [&](size_t id, Value &v) {
    if (id == m.cells) {
      f.add(std::get<AV>(v).at(at), f.of_scalar(2));
      return;
    }
    if (id == cells || id == blind) {
      copy = std::get<AV>(v);
      return;
    }
    if (modular && (id == quotient || id == carry)) {
      // s = u - T + c, even, with s / 2 = m + Qbar carry.
      const auto u = sums();
      auto &out = std::get<AV>(v);
      if (out.size() != w || tbits.size() != w || copy.size() != w) return;
      for (size_t i = 0; i < w; ++i) {
        const uint64_t s =
            u[i] + integer(copy[i]) - (tbits[i] == f.one() ? 1 : 0);
        if (s % 2 != 0 || s / 2 >= 2 * qbar) in_range = false;
        const MacTailSplit sp = mac_tail_split(s, qbar);
        out[i] = id == quotient ? f.of_scalar(sp.m)
                                : sp.carry ? f.one() : f.zero();
      }
      formed = true;
    }
    if (!modular && id == acc) {
      // acc = blind + u.
      const auto u = sums();
      auto &out = std::get<AV>(v);
      if (out.size() != w || copy.size() != w) return;
      for (size_t i = 0; i < w; ++i) {
        const uint64_t a = u[i] + (copy[i] == f.one() ? 1 : 0);
        if (a >= acc_max) in_range = false;
        out[i] = f.of_scalar(a);
      }
      formed = true;
    }
  };
  std::string why;
  const Outcome o = run(m, opt, &why);
  EXPECT_NE(o, Outcome::kThrew) << why;
  EXPECT_TRUE(formed) << "the tail's values were not replaced";
  EXPECT_TRUE(in_range) << "the cheating values left their ranges";
  return o;
}

// The line of C's report on A's Boolean group, "" when it has none.
template <class C>
std::string boolean_line(const C &c) {
  const std::string rep = c.report();
  const size_t at = rep.find("Boolean checks n=");
  if (at == std::string::npos) return "";
  return rep.substr(at, rep.find('\n', at) - at);
}

template <class P>
void non_boolean(bool modular) {
  using M = BoolSystem<P>;
  const size_t w = M::HF::kBits;
  const CompileProfile cp = mac_profile<P>("gh-mac-boolean-test");
  CompileProfile unchecked = cp;
  unchecked.test_mac_unchecked_bits = true;
  // The published tail's blind copy is a Bit pad copy of A, in the
  // Boolean group; the modular tail has none.
  const size_t blind = modular ? 0 : w;
  const auto group = [](size_t k) {
    return "Boolean checks n=" + std::to_string(k) + ":";
  };
  for (const bool zero : {false, true}) {
    SCOPED_TRACE(zero ? "X_H = 0" : "X_H a pattern");
    const size_t n = 96;
    // The pattern has a 1 at entry 0 (the cell is 3) and a 0 at entry 1
    // (the cell is 2).
    const std::vector<size_t> ats =
        zero ? std::vector<size_t>{0, 41} : std::vector<size_t>{0, 1, n - 1};
    // The control: no Boolean check on the side, and the prover is
    // accepted.
    {
      const M ctl(n, zero, Side::kUnchecked, Placement::kAuto, unchecked);
      EXPECT_EQ(node_named(*ctl.c, "mac.cells") != kNone, modular);
      EXPECT_NE(ctl.c->report().find("unchecked Bit 'xa'"), std::string::npos);
      if (blind == 0)
        EXPECT_EQ(boolean_line(*ctl.c), "");
      else
        EXPECT_EQ(boolean_line(*ctl.c).rfind(group(blind), 0), 0u)
            << boolean_line(*ctl.c);
      EXPECT_EQ(honest(ctl), Outcome::kAccepted);
      for (const size_t at : ats) {
        const Outcome o = cheat(ctl, at);
        EXPECT_EQ(o, Outcome::kAccepted)
            << "control, entry " << at << ": " << name_of(o);
      }
    }
    // The side a Bit cell: the Boolean group has its entries, and the
    // verifier rejects.
    for (const Placement pin :
         {Placement::kAuto, Placement::kCircuit, Placement::kBatch}) {
      SCOPED_TRACE(placement_name(pin));
      const M real(n, zero, Side::kCell, pin, cp);
      EXPECT_EQ(node_named(*real.c, "mac.cells") != kNone, modular);
      const std::string line = boolean_line(*real.c);
      EXPECT_EQ(line.rfind(group(n + blind), 0), 0u) << line;
      if (pin != Placement::kAuto)
        EXPECT_NE(line.find(": " + std::string(placement_name(pin)) + " ("),
                  std::string::npos)
            << line;
      EXPECT_EQ(honest(real), Outcome::kAccepted);
      for (const size_t at : ats) {
        const Outcome o = cheat(real, at);
        EXPECT_EQ(o, Outcome::kRejected)
            << "entry " << at << ": " << name_of(o);
      }
    }
    // The side a derived Bit: the circuit's check per coordinate.
    {
      const M derived(n, zero, Side::kDerived, Placement::kAuto, cp);
      EXPECT_EQ(honest(derived), Outcome::kAccepted);
      for (const size_t at : ats) {
        const Outcome o = cheat(derived, at);
        EXPECT_EQ(o, Outcome::kRejected)
            << "derived, entry " << at << ": " << name_of(o);
      }
    }
  }
  // Several chunks (three at GF(2^128), two at GF(2^256)).
  {
    SCOPED_TRACE("several chunks");
    const size_t n = 300;
    const M ctl(n, false, Side::kUnchecked, Placement::kAuto, unchecked);
    const M real(n, false, Side::kCell, Placement::kAuto, cp);
    EXPECT_EQ(honest(ctl), Outcome::kAccepted);
    EXPECT_EQ(honest(real), Outcome::kAccepted);
    for (const size_t at : {size_t(1), size_t(130), n - 1}) {
      EXPECT_EQ(cheat(ctl, at), Outcome::kAccepted) << "control, entry " << at;
      const Outcome o = cheat(real, at);
      EXPECT_EQ(o, Outcome::kRejected) << "entry " << at << ": " << name_of(o);
    }
  }
}
TEST(MacBoolean, ModularTailV2) { non_boolean<V2Params>(true); }
TEST(MacBoolean, ModularTailV2Q) { non_boolean<V2QParams>(true); }
TEST(MacBoolean, PublishedTailRom) { non_boolean<ROMParams>(false); }
TEST(MacBoolean, PublishedTailQrom) { non_boolean<QROMParams>(false); }

// The MAC refuses a side of A without a Boolean constraint, by name.
template <class P>
void refused() {
  const CompileProfile cp = mac_profile<P>("gh-mac-boolean-test");
  const auto thrown = [&cp](Side side, size_t extend) -> std::string {
    try {
      const BoolSystem<P> m(96, false, side, Placement::kAuto, cp, extend);
    } catch (const CompileError &e) {
      return e.what();
    }
    return "";
  };
  {
    const std::string why = thrown(Side::kUnchecked, 0);
    EXPECT_NE(why.find("the side 'xa' of the odd domain A has no Boolean "
                       "constraint: 'xa' is an unchecked Bit "
                       "(bit_from_unchecked)"),
              std::string::npos)
        << why;
  }
  // Read through a wiring (the side zero-extended).
  {
    const std::string why = thrown(Side::kUnchecked, 8);
    EXPECT_NE(why.find("of the odd domain A has no Boolean constraint: 'xa' "
                       "is an unchecked Bit (bit_from_unchecked)"),
              std::string::npos)
        << why;
  }
  // Taken: a Bit cell, a derived Bit, and wirings of them.
  for (const Side side : {Side::kCell, Side::kDerived})
    for (const size_t extend : {size_t(0), size_t(8)})
      EXPECT_EQ(thrown(side, extend), "");
}
TEST(MacBoolean, UncheckedSideRefusedV2) { refused<V2Params>(); }
TEST(MacBoolean, UncheckedSideRefusedRom) { refused<ROMParams>(); }

}  // namespace
}  // namespace proofs::gordiehowe::examples
