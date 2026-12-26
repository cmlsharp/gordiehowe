// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: batched forms of sums of products, of many operands and
// monomials, and the compiler's degree cuts, in domain H of every published
// profile:
//   - two Keccak rounds as one plain expression (theta's column parities
//     of the first round's chi products) have a batched form of degree 4
//     with more operands than the small bit-sliced kernel holds; pinned to
//     a batch, it proves, and a changed committed bit is rejected;
//   - a hashed multiplexer (a 16-bit selector times a state, then a Keccak
//     round, degree 34) and a 24-bit ripple-carry sum (degree 25) have no
//     batched form as written; pinned to a batch and compiled under a
//     profile, the degree cuts commit parts of them, the proof verifies,
//     and a changed cut bit is rejected;
//   - the same sum left automatic keeps no cut: its circuit's least work is
//     below its cuts'.

#include <cstddef>
#include <cstdint>
#include <memory>
#include <random>
#include <string>
#include <vector>

#include "gordiehowe/compiler/batch_form.h"
#include "gordiehowe/compiler/bit_skip.h"
#include "gordiehowe/compiler/runtime_file.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/tests/gordiehowe_sha256_test.h"
#include "params/param_sets_testing.h"
#include "random/secure_random_engine.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe {
namespace {

namespace kc = lib::keccak;

template <class P>
class GordieHoweBatchCuts : public ::testing::Test {};
TYPED_TEST_SUITE(GordieHoweBatchCuts, param_sets::Profiles,
                 param_sets::ProfileName);

// Whether PREP accepts a proof of W whose committed node NAME (or its
// GF(2^16) words, NAME.words) has its first bit flipped when FLIP.
template <class Sys, class Comp, class R>
bool accepts_flipped(const Comp &comp, const R &ref, const std::string &name,
                     const typename Sys::Assignment &w, bool flip) {
  using Elt = typename Sys::Value;
  const auto &N = ref.g->nodes;
  const auto &f = *ref.f;
  auto prep = comp->prepare(typename Sys::Assignment{});
  typename Sys::ProveOptions opt;
  opt.require_satisfied = false;
  size_t hits = 0;
  opt.tamper = [&](size_t id, Elt &x) {
    const std::string &nm = N.at(id).name;
    if (nm != name && nm != name + ".words") return;
    ++hits;
    if (!flip) return;
    auto &v = std::get<std::vector<typename std::decay_t<decltype(f)>::Elt>>(x);
    if (nm == name)
      v.at(0) = v.at(0) == f.one() ? f.zero() : f.one();
    else
      f.add(v.at(0), f.beta(0));
  };
  SecureRandomEngine rng;
  const bool ok = prep.verify(prep.prove(w, rng, opt));
  EXPECT_EQ(1u, hits) << name;
  return ok;
}

// Random bits, one byte per bit's coordinate.
std::vector<uint8_t> random_bits(size_t n, uint32_t seed) {
  std::mt19937 g(seed);
  std::vector<uint8_t> out(n);
  for (auto &b : out) b = uint8_t(g() & 1);
  return out;
}
template <class E>
std::vector<typename E::Elt> elts(const E &env, const std::vector<uint8_t> &b) {
  std::vector<typename E::Elt> out;
  for (uint8_t x : b) out.push_back(x ? env.f.one() : env.f.zero());
  return out;
}

// Two Keccak rounds as one expression, committed after the second round
// and pinned to a batch.
TYPED_TEST(GordieHoweBatchCuts, PlainTwoRoundsBatch) {
  // It writes a runtime file of its own: compiled, not loaded.
  const compiler::RuntimeRoundtripOff compiled;
  using E = ShaEnv<TypeParam>;
  using HF = typename E::HF;
  E env;
  typename E::Sys cs{"gh-two-rounds"};
  auto &H = cs.domain(env.profile(), "H");
  const auto s = H.priv(Bit{}, "s", Shape{5, 5, 64});
  const Expr<HF, Bit> two =
      kc::keccak_round(kc::keccak_round(Expr<HF, Bit>(s), 0), 1);
  // Its batched form: degree 4, more operands than the small bit-sliced
  // kernel's, theta's parities of the chi products distributed.
  {
    std::string why;
    const auto q = compiler::batch_form<HF>(two.node, why);
    ASSERT_TRUE(q.has_value()) << why;
    EXPECT_EQ(4u, q->degree());
    EXPECT_GT(q->atoms.size(), size_t(compiler::kSmallBitOperands));
    EXPECT_LE(q->atoms.size(), size_t(compiler::kMaxBitOperands));
  }
  HostStep<HF> step;
  step.base = Expr<HF, Bit>(s).node;
  step.fn = [](const uint64_t *in, uint64_t *out) {
    std::copy(in, in + 25, out);
    kc::keccak_round_lanes(out, 0);
    kc::keccak_round_lanes(out, 1);
  };
  const auto y = H.priv("pair", two, step, Placement::kBatch);
  auto comp = compile(cs);
  // Its operand map, of more than 64 operands, through a runtime file.
  {
    CompileOptions o;
    o.runtime = std::make_shared<const compiler::RuntimeFile>(
        compiler::RuntimeFile::parse(runtime_file(*comp).bytes()));
    EXPECT_EQ(comp->digest(), compile(cs, CompileProfile{}, o)->digest());
  }
  typename E::Sys::Assignment w;
  w.set(s, elts(env, random_bits(1600, 3)));
  using Sys = typename E::Sys;
  EXPECT_TRUE(accepts_flipped<Sys>(comp, y, "pair.value", w, false));
  EXPECT_FALSE(accepts_flipped<Sys>(comp, y, "pair.value", w, true));
}

// A hashed multiplexer: sel ? a : b for sel the AND of 16 bits, then a
// Keccak round, committed as one value pinned to a batch.
TYPED_TEST(GordieHoweBatchCuts, HashedMuxIsCut) {
  using E = ShaEnv<TypeParam>;
  using HF = typename E::HF;
  E env;
  typename E::Sys cs{"gh-mux-cut"};
  auto &H = cs.domain(env.profile(), "H");
  constexpr size_t kSel = 16;
  const auto d = H.priv(Bit{}, "d", kSel);
  const auto a = H.priv(Bit{}, "a", Shape{5, 5, 64});
  const auto b = H.priv(Bit{}, "b", Shape{5, 5, 64});
  const Expr<HF, Bit> dv(d);
  Expr<HF, Bit> sel = dv.at(0);
  for (size_t i = 1; i < kSel; ++i) sel = sel & dv.at(i);
  const Expr<HF, Bit> m = sel.mux(a, b);
  const Expr<HF, Bit> round = kc::keccak_round(m, 0);
  EXPECT_EQ(34u, expr_degree(round.node));
  EXPECT_GT(expr_degree(round.node), compiler::kMaxBatchDegree);
  const auto y = H.priv("round", round, Placement::kBatch);
  auto comp = compile(cs, CompileProfile{});
  node_named(y, "round.cut0.value");
  typename E::Sys::Assignment w;
  w.set(d, elts(env, std::vector<uint8_t>(kSel, 1)));
  w.set(a, elts(env, random_bits(1600, 4)));
  w.set(b, elts(env, random_bits(1600, 5)));
  using Sys = typename E::Sys;
  EXPECT_TRUE(accepts_flipped<Sys>(comp, y, "round.cut0.value", w, false));
  EXPECT_FALSE(accepts_flipped<Sys>(comp, y, "round.cut0.value", w, true));
}

// The 24-bit ripple-carry sum of X and Y (its carry chain has degree 25,
// above any batch's), with its carry out.
template <class HF, class R>
Expr<HF, Bit> ripple_sum(const R &x, const R &y, size_t bits) {
  const Expr<HF, Bit> xv(x), yv(y);
  Expr<HF, Bit> carry = xv.at(0) & yv.at(0);
  Expr<HF, Bit> sum = xv.at(0) ^ yv.at(0);
  for (size_t i = 1; i < bits; ++i) {
    const auto prop = xv.at(i) ^ yv.at(i);
    sum = sum.concat(prop ^ carry);
    carry = (xv.at(i) & yv.at(i)) ^ (prop & carry);
  }
  return sum.concat(carry);
}

// The sum committed as one value pinned to a batch.
TYPED_TEST(GordieHoweBatchCuts, CarryChainIsCut) {
  using E = ShaEnv<TypeParam>;
  using HF = typename E::HF;
  E env;
  typename E::Sys cs{"gh-carry-cut"};
  auto &H = cs.domain(env.profile(), "H");
  constexpr size_t kBits = 24;
  const auto x = H.priv(Bit{}, "x", kBits);
  const auto y = H.priv(Bit{}, "y", kBits);
  const auto s = H.priv("sum", ripple_sum<HF>(x, y, kBits), Placement::kBatch);
  auto comp = compile(cs, CompileProfile{});
  node_named(s, "sum.cut0.value");
  typename E::Sys::Assignment w;
  w.set(x, elts(env, random_bits(kBits, 6)));
  w.set(y, elts(env, random_bits(kBits, 7)));
  using Sys = typename E::Sys;
  EXPECT_TRUE(accepts_flipped<Sys>(comp, s, "sum.value", w, false));
  EXPECT_FALSE(accepts_flipped<Sys>(comp, s, "sum.value", w, true));
  EXPECT_FALSE(accepts_flipped<Sys>(comp, s, "sum.cut0.value", w, true));
}

// The sum left automatic: no cut, and the proof verifies.
TYPED_TEST(GordieHoweBatchCuts, AutomaticCarryChainKept) {
  using E = ShaEnv<TypeParam>;
  using HF = typename E::HF;
  E env;
  typename E::Sys cs{"gh-carry-kept"};
  auto &H = cs.domain(env.profile(), "H");
  constexpr size_t kBits = 24;
  const auto x = H.priv(Bit{}, "x", kBits);
  const auto y = H.priv(Bit{}, "y", kBits);
  const auto s = H.priv("sum", ripple_sum<HF>(x, y, kBits));
  auto comp = compile(cs, CompileProfile{});
  for (const auto &nd : s.g->nodes)
    EXPECT_EQ(std::string::npos, nd.name.find(".cut")) << nd.name;
  typename E::Sys::Assignment w;
  w.set(x, elts(env, random_bits(kBits, 8)));
  w.set(y, elts(env, random_bits(kBits, 9)));
  using Sys = typename E::Sys;
  EXPECT_TRUE(accepts_flipped<Sys>(comp, s, "sum.value", w, false));
  EXPECT_FALSE(accepts_flipped<Sys>(comp, s, "sum.value", w, true));
}

}  // namespace
}  // namespace proofs::gordiehowe
