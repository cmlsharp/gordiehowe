// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the MAC's tail by modular masking
// (CompileProfile::mac_modular_tail, compiler/mac.h's tail_modular,
// mac_tail.h), which the V2 parameters set, on systems of two domains with
// one equality between a binary domain H and an odd domain A.
//   - Shape: the published parameters keep the published tail; at the V2
//     parameters A commits one cell per tag bit ('mac.cells', a pad copy,
//     so a phase-0 cell), the quotients are 2 bytes each, the carries are
//     late Bits with a prime-field message each, there is no accumulator,
//     digit or histogram message, A draws no lookup challenge, and the key
//     is charged its chunks in H's phase; one seed gives one proof on this
//     thread and on the pool.
//   - Rejected: a quotient at or above the modulus (the reader's range
//     check) and another quotient below it; a carry message plus one; a
//     carry plus one; a cell of the other parity; a cell of the other
//     parity with the carry (u - T + c - 2 m) / (2 Qbar), which satisfies
//     the row and only fails the Boolean check; a cell outside the prime
//     field (its storage is a prime-field coordinate: the proof of a
//     prover without its subfield check is rejected); a bit of A that
//     differs from H's.
//   - The rows bind: in a system compiled without the tail's affine rows
//     (CompileProfile::test_mac_tail_dropped_rows) the prover whose bit of
//     A differs from H's is accepted, and in one without the row of one
//     tag bit the prover whose cell of that bit has the other parity is;
//     the system with its rows rejects both.
//   - The characteristic: over Falcon's F_q (q = 12289) a MAC over the
//     most chunks with q >= 4 Qbar + acc_max - 1 takes the modular tail,
//     and one over a chunk more keeps the published tail, as the compile
//     report says; both prove and verify.

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <stdexcept>
#include <string>
#include <variant>
#include <vector>

#include "gordiehowe/compiler/test_switches.h"
#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/mac_tail.h"
#include "gordiehowe/ops/operators.h"
#include "gordiehowe/proof_bytes.h"
#include "gordiehowe/tests/gordiehowe_proof_format_test.h"
#include "gordiehowe/threads_testing.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples {
namespace {

using format_testing::rejects;
using format_testing::TwoDomains;
using param_sets::QROMParams;
using param_sets::ROMParams;
using param_sets::V2Params;
using param_sets::V2QParams;

static_assert(!ROMParams::kFormat.mac_modular_tail);
static_assert(!QROMParams::kFormat.mac_modular_tail);
static_assert(V2Params::kFormat.mac_modular_tail);
static_assert(V2QParams::kFormat.mac_modular_tail);

constexpr size_t kNone = SIZE_MAX;

// The node named NAME of the compiled system C, kNone when it has none.
template <class C>
size_t node_named(const C &c, const std::string &name) {
  for (size_t id = 0; id < c.nodes().size(); ++id)
    if (c.nodes()[id].name == name) return id;
  return kNone;
}

// The offset of late variable ID's message in a proof of C whose seed
// takes SEED bytes.
template <class C>
size_t message_at(const C &c, size_t seed, size_t id) {
  size_t off = seed;
  for (size_t x : c.messages()) {
    if (x == id) return off;
    off += c.message_bytes(x);
  }
  throw std::logic_error("not a late variable");
}

// The modular tail's nodes of the MAC 'mac' in M's compiled system, and
// its modulus.
template <class M>
struct Tail {
  size_t cells, quotient, carry, w;
  uint64_t qbar;
  explicit Tail(const M &m) {
    cells = node_named(*m.c, "mac.cells");
    quotient = node_named(*m.c, "mac.quotient");
    carry = node_named(*m.c, "mac.carry");
    w = M::HF::kBits;
    const size_t nch = (m.len + w - 1) / w;
    qbar = mac_tail_modulus(ops::mac_acc_max(m.env.hf, nch));
  }
};

// One proof of M at seed 7 with its bytes by component.
template <class M>
std::vector<uint8_t> prove(const M &m, ProofBytes *pb, bool multi = false) {
  const auto prep = m.c->prepare({});
  typename M::Sys::ProveOptions opt;
  opt.multithreaded = multi;
  opt.serial_commitments = true;
  opt.proof_bytes = pb;
  threads_testing::SeededEngine rng(7);
  return prep.prove(m.witness(), rng, opt);
}

// Whether M rejects the proof of a prover that changes its values by
// TAMPER (made without the prover's own checks). A prover that cannot form
// the proof at all (it throws) counts as rejected when MAY_THROW.
template <class M, class Tamper>
bool cheater_rejected(const M &m, Tamper &&tamper, bool may_throw = false) {
  const auto prep = m.c->prepare({});
  SecureRandomEngine rng;
  typename M::Sys::ProveOptions opt;
  opt.require_satisfied = false;
  opt.tamper_unchecked = true;
  opt.tamper = tamper;
  std::vector<uint8_t> bad;
  try {
    bad = prep.prove(m.witness(), rng, opt);
  } catch (const std::runtime_error &) {
    return may_throw;
  }
  return rejects(prep, bad) && rejects(prep, bad, /*multithreaded=*/true);
}

template <class P>
void shape() {
  const TwoDomains<P> m(96);
  using M = TwoDomains<P>;
  const Tail<M> t(m);
  const auto &c = *m.c;
  ASSERT_NE(t.cells, kNone);
  ASSERT_NE(t.quotient, kNone);
  ASSERT_NE(t.carry, kNone);
  EXPECT_NE(c.report().find("modular tail 'mac'"), std::string::npos);
  for (const char *gone : {"mac.blind", "mac.acc", "mac.low", "mac.q"})
    EXPECT_EQ(node_named(c, gone), kNone) << gone;
  // The cells: a pad copy (a phase-0 cell, committed before the key), one
  // per tag bit. The quotients and the carries: late, one per tag bit.
  EXPECT_EQ(c.nodes()[t.cells].kind, Kind::kPadCopy);
  EXPECT_EQ(c.nodes()[t.cells].n, t.w);
  EXPECT_EQ(c.nodes()[t.quotient].n, t.w);
  EXPECT_EQ(c.nodes()[t.carry].n, t.w);
  EXPECT_EQ(c.nodes()[t.carry].type.base, Base::kBit);
  // Their messages: 2 bytes a quotient, one prime-field element a carry;
  // with the tag, every late byte of the proof.
  EXPECT_EQ(c.message_bytes(t.quotient), 2 * t.w);
  EXPECT_EQ(c.message_bytes(t.carry), t.w * M::AF::kSubFieldBytes);
  ASSERT_EQ(c.messages().size(), 3u);
  ProofBytes pb;
  const std::vector<uint8_t> proof = prove(m, &pb);
  EXPECT_EQ(pb.late_total(),
            M::HF::kBytes + 2 * t.w + t.w * M::AF::kSubFieldBytes);
  std::printf("MAC_MODULAR w=%zu qbar=%llu late=%zu proof=%zu\n", t.w,
              static_cast<unsigned long long>(t.qbar), pb.late_total(),
              proof.size());
  const auto prep = c.prepare({});
  EXPECT_TRUE(prep.verify(proof));
  EXPECT_TRUE(prep.verify(proof, nullptr, /*multithreaded=*/true));
  EXPECT_TRUE(proof == prove(m, nullptr, /*multi=*/true))
      << "serial and pool proofs";
  // Every quotient the proof holds is below the modulus.
  const size_t at = message_at(c, pb.seed, t.quotient);
  for (size_t i = 0; i < t.w; ++i)
    EXPECT_LT(uint64_t(proof[at + 2 * i]) | (uint64_t(proof[at + 2 * i + 1]) << 8),
              t.qbar);
  // The rounds: H is charged the key's one chunk in its phase; A draws no
  // challenge of a phase (the published tail's lookups are gone).
  const DomainPlan h = c.compiled_domain(0).plan();
  const DomainPlan a = c.compiled_domain(1).plan();
  size_t h_phases = 0;
  for (const auto &x : h.own_rounds)
    if (x.name.rfind("phase", 0) == 0) {
      ++h_phases;
      EXPECT_EQ(x.num, 1u);
      EXPECT_EQ(x.nonzero, 0u);
    }
  EXPECT_EQ(h_phases, 1u);
  for (const auto &x : a.own_rounds)
    EXPECT_NE(x.name.rfind("phase", 0), 0u) << x.name;
}
TEST(MacModular, ShapeV2) { shape<V2Params>(); }
TEST(MacModular, ShapeV2Q) { shape<V2QParams>(); }

// The modular tail with the powers of one key, which no parameter set
// has (the V2 formats' keys are independent): a hand-built profile, on a
// MAC of two chunks. The key is one challenge element; the system proves
// and verifies, and rejects a quotient at the modulus and a changed bit of
// the odd side. A MAC of one chunk at the V2 format keeps the powers'
// form too (its one key is the same under either form).
template <class P>
void power_keys() {
  using M = TwoDomains<P>;
  CompileProfile cp = mac_profile<P>("gh-mac-modular-powers");
  ASSERT_TRUE(cp.mac_modular_tail);
  ASSERT_TRUE(cp.independent_mac_keys);
  cp.independent_mac_keys = false;
  const size_t n = M::HF::kBits + 40;
  const M m(n, cp);
  const Tail<M> t(m);
  const auto &c = *m.c;
  ASSERT_NE(t.cells, kNone);
  ASSERT_EQ(c.records().mac_keys.size(), 1u);
  EXPECT_EQ(c.records().mac_keys[0].nch, 2u);
  EXPECT_FALSE(c.records().mac_keys[0].independent);
  EXPECT_EQ(c.nodes()[node_named(c, "mac.beta")].n, 1u);
  ProofBytes pb;
  const std::vector<uint8_t> proof = prove(m, &pb);
  const auto prep = c.prepare({});
  ASSERT_TRUE(prep.verify(proof));
  const size_t qat = message_at(c, pb.seed, t.quotient);
  auto bad = proof;
  bad[qat] = uint8_t(t.qbar & 0xff);
  bad[qat + 1] = uint8_t(t.qbar >> 8);
  EXPECT_TRUE(rejects(prep, bad));
  const size_t xa = m.xa.id;
  EXPECT_TRUE(cheater_rejected(
      m, [&m, xa](size_t id, typename M::Sys::Value &x) {
        if (id != xa) return;
        auto &v = std::get<std::vector<typename M::AF::Elt>>(x);
        v[5] = v[5] == m.env.af.one() ? m.env.af.zero() : m.env.af.one();
      }));
  // One chunk at the format's own profile: the powers' form.
  const M one(96);
  ASSERT_EQ(one.c->records().mac_keys.size(), 1u);
  EXPECT_EQ(one.c->records().mac_keys[0].nch, 1u);
  EXPECT_FALSE(one.c->records().mac_keys[0].independent);
}
TEST(MacModular, PowerKeysV2) { power_keys<V2Params>(); }
TEST(MacModular, PowerKeysV2Q) { power_keys<V2QParams>(); }

// The published parameters keep the published tail.
template <class P>
void published() {
  const TwoDomains<P> m(96);
  EXPECT_EQ(node_named(*m.c, "mac.cells"), kNone);
  EXPECT_EQ(node_named(*m.c, "mac.quotient"), kNone);
  EXPECT_NE(node_named(*m.c, "mac.blind"), kNone);
  EXPECT_EQ(m.c->report().find("modular tail"), std::string::npos);
}
TEST(MacModular, PublishedRom) { published<ROMParams>(); }
TEST(MacModular, PublishedQrom) { published<QROMParams>(); }

template <class P>
void rejected_messages() {
  const TwoDomains<P> m(96);
  using M = TwoDomains<P>;
  const Tail<M> t(m);
  const auto &c = *m.c;
  ProofBytes pb;
  const std::vector<uint8_t> proof = prove(m, &pb);
  const auto prep = c.prepare({});
  ASSERT_TRUE(prep.verify(proof));
  const size_t qat = message_at(c, pb.seed, t.quotient);
  for (const size_t i : {size_t(0), size_t(37), t.w - 1}) {
    const uint64_t mi =
        uint64_t(proof[qat + 2 * i]) | (uint64_t(proof[qat + 2 * i + 1]) << 8);
    auto put = [&](uint64_t v) {
      auto bad = proof;
      bad[qat + 2 * i] = uint8_t(v & 0xff);
      bad[qat + 2 * i + 1] = uint8_t(v >> 8);
      return bad;
    };
    // At the modulus, above it, the largest two bytes hold, and the
    // quotient moved by the modulus (the same residue).
    for (const uint64_t v : {t.qbar, t.qbar + 1, uint64_t(0xffff), mi + t.qbar})
      EXPECT_TRUE(rejects(prep, put(v))) << "quotient " << i << " = " << v;
    // Another quotient below the modulus.
    EXPECT_TRUE(rejects(prep, put((mi + 1) % t.qbar))) << "quotient " << i;
    EXPECT_TRUE(rejects(prep, put((mi + t.qbar - 1) % t.qbar)))
        << "quotient " << i;
    // The quotient itself, written back.
    EXPECT_FALSE(rejects(prep, put(mi)));
  }
  // A carry message plus one (the prime field's elements are written low
  // byte first; a low byte below 255 has no carry into the next).
  const size_t cat = message_at(c, pb.seed, t.carry);
  const size_t eb = M::AF::kSubFieldBytes;
  size_t changed = 0;
  for (size_t i = 0; i < t.w && changed < 4; ++i) {
    if (proof[cat + i * eb] == 0xff) continue;
    auto bad = proof;
    ++bad[cat + i * eb];
    EXPECT_TRUE(rejects(prep, bad)) << "carry message " << i;
    ++changed;
  }
  EXPECT_EQ(changed, 4u);
}
TEST(MacModular, RejectedMessagesV2) { rejected_messages<V2Params>(); }
TEST(MacModular, RejectedMessagesV2Q) { rejected_messages<V2QParams>(); }

template <class P>
void cheaters() {
  const TwoDomains<P> m(96);
  using M = TwoDomains<P>;
  using AV = typename M::AV;
  using Value = typename M::Sys::Assignment::Value;
  const Tail<M> t(m);
  ASSERT_NE(t.cells, kNone);
  ASSERT_NE(t.carry, kNone);
  const auto &f = m.env.af;
  const auto inv2q = f.invertf(f.of_scalar(2 * t.qbar));
  // The honest prover of the test seam is accepted.
  EXPECT_FALSE(cheater_rejected(m, [](size_t, Value &) {}));
  for (const size_t at : {size_t(0), size_t(61), t.w - 1}) {
    SCOPED_TRACE("tag bit " + std::to_string(at));
    // A carry plus one.
    EXPECT_TRUE(cheater_rejected(m, [&](size_t id, Value &v) {
      if (id == t.carry) f.add(std::get<AV>(v)[at], f.one());
    }));
    // A carry that is 2: no bit.
    EXPECT_TRUE(cheater_rejected(m, [&](size_t id, Value &v) {
      if (id == t.carry) std::get<AV>(v)[at] = f.of_scalar(2);
    }));
    // A cell of the other parity: the prover's quotient and carry are the
    // floor's, and the row is off by one.
    EXPECT_TRUE(cheater_rejected(m, [&](size_t id, Value &v) {
      if (id == t.cells) f.add(std::get<AV>(v)[at], f.one());
    }));
    // The same cell with the carry (u - T + c - 2 m) / (2 Qbar) = floor +
    // 1 / (2 Qbar): the row holds and the carry is no bit.
    EXPECT_TRUE(cheater_rejected(m, [&](size_t id, Value &v) {
      if (id == t.cells) f.add(std::get<AV>(v)[at], f.one());
      if (id == t.carry) f.add(std::get<AV>(v)[at], inv2q);
    }));
    // A cell shifted by the modulus's double keeps its parity: the row is
    // off by 2 Qbar, or the carry leaves {0, 1}.
    EXPECT_TRUE(cheater_rejected(m, [&](size_t id, Value &v) {
      if (id == t.cells)
        f.add(std::get<AV>(v)[at], f.of_scalar(2 * t.qbar));
    }));
    // A bit of A that differs from H's.
    EXPECT_TRUE(cheater_rejected(m, [&](size_t id, Value &v) {
      if (id != m.xa.id) return;
      auto &x = std::get<AV>(v);
      const size_t bit = at % m.len;
      x[bit] = x[bit] == f.one() ? f.zero() : f.one();
    }));
  }
  // A cell outside the prime field: an element with a second coordinate.
  // The cell's storage is a prime-field coordinate of a packed word, so
  // no commitment holds such a value: the prover's own subfield check
  // (test_switches.h) stops on it, and without that check the word takes
  // one coordinate of it and the proof is rejected.
  {
    // A fixed seed, so the cheater's proof repeats across runs.
    threads_testing::SeededEngine rng(7);
    auto outside = rng.elt(f);
    while (f.in_subfield(outside)) outside = rng.elt(f);
    const bool was = compiler::test_switches().subfield_check;
    compiler::test_switches().subfield_check = false;
    for (const size_t at : {size_t(5), t.w - 1})
      EXPECT_TRUE(cheater_rejected(
          m,
          [&](size_t id, Value &v) {
            if (id == t.cells) std::get<AV>(v)[at] = outside;
          },
          /*may_throw=*/true))
          << "cell " << at;
    compiler::test_switches().subfield_check = was;
  }
}
TEST(MacModular, CheatersV2) { cheaters<V2Params>(); }
TEST(MacModular, CheatersV2Q) { cheaters<V2QParams>(); }

// The rows are what binds: without them the Boolean checks and the range
// check accept a prover whose sides differ.
template <class P>
void rows_bind() {
  using M = TwoDomains<P>;
  using AV = typename M::AV;
  using Value = typename M::Sys::Assignment::Value;
  const M real(96);
  const Tail<M> t(real);
  const auto &f = real.env.af;
  auto flip_xa = [&](const M &m) {
    return [&m, &f](size_t id, Value &v) {
      if (id != m.xa.id) return;
      auto &x = std::get<AV>(v);
      x[7] = x[7] == f.one() ? f.zero() : f.one();
    };
  };
  // Every row left out: the prover with another bit in A is accepted.
  {
    CompileProfile cp = mac_profile<P>("gh-proof-format-test");
    for (size_t i = 0; i < t.w; ++i)
      cp.test_mac_tail_dropped_rows.push_back(i);
    const M hooked(96, cp);
    EXPECT_FALSE(cheater_rejected(hooked, flip_xa(hooked)));
    EXPECT_TRUE(cheater_rejected(real, flip_xa(real)));
    // The two systems differ (the rows are in the digest).
    EXPECT_NE(hooked.c->digest(), real.c->digest());
  }
  // One row left out: the prover whose cell of that tag bit has the other
  // parity is accepted; with a cell of another tag bit it is not.
  {
    const size_t at = 61;
    CompileProfile cp = mac_profile<P>("gh-proof-format-test");
    cp.test_mac_tail_dropped_rows = {at};
    const M hooked(96, cp);
    const Tail<M> th(hooked);
    auto flip_cell = [&](const Tail<M> &tl, size_t i) {
      return [&tl, &f, i](size_t id, Value &v) {
        if (id == tl.cells) f.add(std::get<AV>(v)[i], f.one());
      };
    };
    EXPECT_FALSE(cheater_rejected(hooked, flip_cell(th, at)));
    EXPECT_TRUE(cheater_rejected(hooked, flip_cell(th, at + 1)));
    EXPECT_TRUE(cheater_rejected(real, flip_cell(t, at)));
    // With one row left out the prover with another bit in A is still
    // rejected: the other rows hold its tag's other bits.
    EXPECT_TRUE(cheater_rejected(hooked, flip_xa(hooked)));
  }
}
TEST(MacModular, RowsBindV2) { rows_bind<V2Params>(); }
TEST(MacModular, RowsBindV2Q) { rows_bind<V2QParams>(); }

// H and A over Falcon's native field (characteristic 12289) with one
// equality of N bits.
template <class P>
struct SmallPrime {
  using Env = examples::falcon::native::Env<P>;
  using HF = typename Env::HF;
  using AF = typename Env::AF;
  using Sys = typename Env::Sys;
  using HV = std::vector<typename HF::Elt>;
  using AV = std::vector<typename AF::Elt>;
  Env env;
  Sys cs{"gh-mac-modular-small-prime"};
  Ref<HF, Bit, Committed> xh;
  Ref<AF, Bit, Committed> xa;
  size_t len;
  std::unique_ptr<typename Sys::Compiled> c;
  explicit SmallPrime(size_t n) : len(n) {
    auto &H = cs.domain(examples::published_profile<P>(env.hf, env.rsh), "H");
    auto &A = cs.domain(examples::published_profile<P>(env.af, env.rsa), "A");
    xh = H.priv(Bit{}, "xh", n);
    const AF *pa = &env.af;
    const HF *ph = &env.hf;
    xa = A.priv(Bit{}, "xa", n, depends_on(xh), [pa, ph](const HV &b) {
      AV out;
      for (const auto &x : b)
        out.push_back(x == ph->one() ? pa->one() : pa->zero());
      return out;
    });
    assert_same_bits(xh, xa);
    c = compile(cs, examples::falcon::native::compile_profile<P>());
  }
  typename Sys::Assignment witness() const {
    HV v;
    for (size_t i = 0; i < len; ++i)
      v.push_back((i * 37) % 5 < 2 ? env.hf.one() : env.hf.zero());
    typename Sys::Assignment w;
    w.set(xh, v);
    return w;
  }
};

template <class P>
void characteristic() {
  using HF = typename P::HashField;
  const HF hf;
  const WideUint q(12289);
  // The most chunks the characteristic admits.
  size_t nch = 1;
  while (mac_tail_fits(q, ops::mac_acc_max(hf, nch + 1))) ++nch;
  ASSERT_TRUE(mac_tail_fits(q, ops::mac_acc_max(hf, nch)));
  ASSERT_FALSE(mac_tail_fits(q, ops::mac_acc_max(hf, nch + 1)));
  // The published tail's one-group form still holds a chunk more.
  ASSERT_LT(ops::mac_acc_max(hf, nch + 1), 12289u);
  std::printf("MAC_MODULAR_CHARACTERISTIC w=%zu nch=%zu acc_max=%llu\n",
              size_t(HF::kBits), nch,
              static_cast<unsigned long long>(ops::mac_acc_max(hf, nch)));
  {
    const SmallPrime<P> m(nch * HF::kBits);
    EXPECT_NE(m.c->report().find("modular tail 'mac'"), std::string::npos);
    EXPECT_NE(node_named(*m.c, "mac.cells"), kNone);
    const auto prep = m.c->prepare({});
    SecureRandomEngine rng;
    EXPECT_TRUE(prep.verify(prep.prove(m.witness(), rng)));
  }
  {
    const SmallPrime<P> m((nch + 1) * HF::kBits);
    EXPECT_NE(m.c->report().find("the published tail (the modular tail "
                                 "needs p >= "),
              std::string::npos);
    EXPECT_EQ(m.c->report().find("modular tail 'mac'"), std::string::npos);
    EXPECT_EQ(node_named(*m.c, "mac.cells"), kNone);
    EXPECT_NE(node_named(*m.c, "mac.blind"), kNone);
    const auto prep = m.c->prepare({});
    SecureRandomEngine rng;
    EXPECT_TRUE(prep.verify(prep.prove(m.witness(), rng)));
  }
}
TEST(MacModular, CharacteristicV2) { characteristic<V2Params>(); }
TEST(MacModular, CharacteristicV2Q) { characteristic<V2QParams>(); }

}  // namespace
}  // namespace proofs::gordiehowe::examples
