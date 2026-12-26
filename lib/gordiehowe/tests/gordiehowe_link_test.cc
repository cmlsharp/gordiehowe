// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the link in the exponent in its exact case (link.h: K p
// < 2^m - 1, one product tree per coordinate of the odd field over F_p, no
// rescaling and no conversion round), at the V2 parameters, on a system of
// two domains (gordiehowe_link_testing.h):
//   - Goldilocks^2 against GF(2^128) and Goldilocks^4 against GF(2^256)
//     (the emulated lattice statements' fields): 2 and 4 trees;
//   - F_q^6 against GF(2^128) and F_q^11 against GF(2^256), q = 8380417
//     (ML-DSA-44 native's fields): 6 and 11 trees.
// Per pair: the shape and the zero-knowledge layout, the MAC without the
// flag, the cheaters, the tampered messages and proof bytes, and link.h's
// arithmetic. The shape rule: a shape in neither case is refused by name.
// The rescaled case (F_p256) is mdoc_link_test's.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "circuits/compiler/compiler.h"
#include "circuits/logic/compiler_backend.h"
#include "circuits/logic/logic.h"
#include "gf2k/gf2_128.h"
#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/plan_program.h"
#include "gordiehowe/compiler/plan_proofs.h"
#include "gordiehowe/compiler/recipes.h"
#include "gordiehowe/compiler/test_switches.h"
#include "gordiehowe/compiler/v2_export.h"
#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/instances.h"
#include "gordiehowe/tests/gordiehowe_link_testing.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples {
namespace {

using param_sets::V2Params;
using param_sets::V2QParams;

static_assert(V2Params::kFormat.mdoc_exponent_link &&
              !param_sets::ROMParams::kFormat.mdoc_exponent_link &&
              !V2Params::kFormat.lattice_exponent_link &&
              !V2Params::kFormat.lattice_native_exponent_link &&
              !V2QParams::kFormat.lattice_exponent_link &&
              !V2QParams::kFormat.lattice_native_exponent_link &&
              !param_sets::ROMParams::kFormat.lattice_exponent_link &&
              !param_sets::QROMParams::kFormat.lattice_exponent_link,
              "the link in the exponent is the ECDSA mDL's at the V2 "
              "parameters and off everywhere else");

// The fields of the emulated arm (a Goldilocks extension) and of the native
// arm (an extension of F_q) at the parameter set P, with the two systems,
// with and without the link.
template <class P>
struct Emulated {
  using Env = mldsa::emulated::Env<P>;
  using M = link_testing::LinkTwo<typename Env::Sys, typename Env::HF,
                                  typename Env::AF>;
  Env env;
  std::unique_ptr<M> on, off;
  Emulated() {
    for (const bool link : {true, false}) {
      CompileProfile cp = mac_profile<P>("gh-link-test");
      cp.exponent_link = link;
      (link ? on : off) = std::make_unique<M>(
          env.hf, env.af, published_profile<P>(env.hf, env.rsh),
          published_profile<P>(env.af, env.rsa.factory()), 96, cp);
    }
  }
};
template <class P>
struct Native {
  using Env = mldsa::Env<P>;
  using M = link_testing::LinkTwo<typename Env::Sys, typename Env::HF,
                                  typename Env::AF>;
  Env env;
  std::unique_ptr<M> on, off;
  Native() {
    for (const bool link : {true, false}) {
      CompileProfile cp = mac_profile<P>("gh-link-test");
      cp.exponent_link = link;
      (link ? on : off) = std::make_unique<M>(
          env.hf, env.af, published_profile<P>(env.hf, env.rsh),
          published_profile<P>(env.af, env.rsa), 96, cp);
    }
  }
};

template <class T>
const T &systems() {
  static const T *t = new T();
  return *t;
}
// The same for the exports: compiled, not loaded.
template <class T>
const T &exported() {
  const compiler::RuntimeRoundtripOff compiled;
  static const T *t = new T();
  return *t;
}

template <class T>
class ExponentLinkExact : public ::testing::Test {};
using Cases = ::testing::Types<Emulated<V2Params>, Emulated<V2QParams>,
                               Native<V2Params>, Native<V2QParams>>;
TYPED_TEST_SUITE(ExponentLinkExact, Cases);

TYPED_TEST(ExponentLinkExact, Shape) {
  const auto &s = systems<TypeParam>();
  const link::Shape sh = s.on->shape();
  // The exact case: one tree per coordinate, no rescaling.
  EXPECT_TRUE(sh.exact);
  EXPECT_EQ(sh.trees, sh.coords);
  EXPECT_EQ(sh.rescalings(), 0u);
  EXPECT_GT(sh.coords, 1u);
  link_testing::expect_shape(*s.on, *s.off);
}
// The plan export and the program export take a linked system: the
// program states the link's cross equal with its realization, the linked
// block of A's circuit and the link circuit, a second circuit of H.
TYPED_TEST(ExponentLinkExact, ExportAccepted) {
  const auto &s = exported<TypeParam>();
  link_testing::expect_export(*s.on->c, 0, 1,
                              {"link-two", "v2", "test", "test", 0, 0});
}
// The full export of the smallest exact case, formal's fixture
// GordieHoweCerts/Generated/Test/LinkExact/V2Params (export_fixture;
// GH_V2_EXPORT_DIR's v2-link-exact/).
TEST(ExponentLinkExactFixture, Export) {
  using S = Native<V2Params>;
  link_testing::export_fixture(*exported<S>().on->c,
                               {"link-exact", V2Params::kId, "test", "test", 0, 0},
                               "v2-link-exact");
}
// The link circuit's GKR export: an entry per tree whose product tree the
// C++ mirror of the Lean check accepts, and tampered records refused.
TYPED_TEST(ExponentLinkExact, LinkCircuitCertificate) {
  link_testing::expect_link_gkr(*exported<TypeParam>().on->c, 0,
                                {"link-two", "v2", "test", "test", 0, 0});
}
TYPED_TEST(ExponentLinkExact, OffKeepsTheMac) {
  link_testing::expect_mac(*systems<TypeParam>().off);
}
// The exported program names the link's mask and one-time pad as key pads,
// and the honest nodes (compiler::proof_module_data's one_nodes, the
// Honest/Nodes certificate) hold each owned key pad's node in its domain's
// field: the mask's node of A, which no other value of A has.
TEST(ExponentLinkExactKeyPads, KindAndHonestNode) {
  const auto &cs = *exported<Native<V2Params>>().on->c;
  const compiler::ExportMeta meta{"link-two", "v2", "test", "test", 0, 0};
  const compiler::ProgramData p = compiler::build_program(cs, meta);
  const compiler::ProofModuleData d = compiler::proof_module_data(cs, meta, p);
  size_t pads = 0;
  for (const auto &v : p.values) {
    if (v.name != "link.mask" && v.name != "link.otp") continue;
    ++pads;
    EXPECT_EQ(v.kind, "keyPad") << v.name;
    ASSERT_FALSE(v.node_name.empty()) << v.name;
    const std::pair<size_t, std::string> n{p.domain_fields.at(v.domain), v.node_name};
    EXPECT_NE(std::find(d.one_nodes.begin(), d.one_nodes.end(), n), d.one_nodes.end())
        << v.name << " " << v.node_name;
  }
  EXPECT_EQ(pads, 2u);
}
// A link's shape has padding after EXACT: whatever it holds, a recipe
// writes the same bytes, and they read back as the shape.
TEST(ExponentLinkExactRuntimeFile, ShapeWithoutPadding) {
  using F = GF2_128<>;
  using link::Shape;
  const F f;
  auto written = [&](uint8_t padding) {
    Shape s;
    s.shared = 5;
    s.trees = 3;
    s.exact = true;
    s.stride = 7;
    constexpr size_t kFirst = offsetof(Shape, exact) + sizeof(bool);
    static_assert(offsetof(Shape, group_bits) > kFirst);
    std::memset(reinterpret_cast<uint8_t *>(&s) + kFirst, padding,
                offsetof(Shape, group_bits) - kFirst);
    std::vector<uint8_t> out;
    compiler::RecipeTables t;
    compiler::RecipeIo<F> a(out, t, f);
    a(s);
    return out;
  };
  const std::vector<uint8_t> b = written(0x55);
  EXPECT_EQ(b, written(0xaa));
  compiler::ByteReader in(b);
  compiler::RecipeTables t;
  compiler::RecipeIo<F> a(in, t, f);
  Shape s;
  a(s);
  EXPECT_TRUE(in.done());
  EXPECT_EQ(s.shared, 5u);
  EXPECT_EQ(s.trees, 3u);
  EXPECT_TRUE(s.exact);
  EXPECT_EQ(s.group_bits, 0u);
  EXPECT_EQ(s.stride, 7u);
}
TYPED_TEST(ExponentLinkExact, Cheaters) {
  link_testing::expect_cheaters(*systems<TypeParam>().on);
}
TYPED_TEST(ExponentLinkExact, RejectedMessages) {
  link_testing::expect_messages(*systems<TypeParam>().on);
}
TYPED_TEST(ExponentLinkExact, RejectedProofBytes) {
  link_testing::expect_bytes(*systems<TypeParam>().on);
}
TYPED_TEST(ExponentLinkExact, Arithmetic) {
  const auto &s = systems<TypeParam>();
  link_testing::expect_arithmetic(s.env.hf, s.env.af);
}

// The shape rule (link::shape_of, link::shape_error): exact iff 2^q p <
// 2^m - 1; otherwise rescaled for a prime field, and no link for an
// extension field.
// Recording the product trees (link::TreeLog) changes no gate: the link
// circuit built with the record has the id of the one built by
// Logic::mul, and the record's tree spans the leaves.
TEST(ExponentLinkTree, RecordKeepsTheCircuit) {
  using F = GF2_128<>;
  const F f;
  link::Shape sh;
  sh.shared = 5;
  sh.mask_bits = 3;
  sh.coords = 2;
  sh.trees = 2;
  sh.qbits = 4;
  sh.exact = true;
  sh.group_bits = 128;
  std::vector<F::Elt> qc;
  for (size_t j = 0; j < sh.qbits; ++j) qc.push_back(f.of_scalar_field(uint64_t(3 + j)));
  auto build = [&](std::vector<link::TreeLog> *logs) {
    QuadCircuit<F> q(f);
    const CompilerBackend<F> cbk(&q);
    const Logic<F, CompilerBackend<F>> lc(&cbk, f);
    std::vector<size_t> pub(sh.publics()), x(sh.shared), mask(sh.mask_total()),
        pad(sh.pad_bits());
    for (auto &w : pub) w = lc.eltw_input();
    q.private_input();
    q.begin_full_field();
    for (auto &w : x) w = lc.eltw_input();
    for (auto &w : mask) w = lc.eltw_input();
    for (auto &w : pad) w = lc.eltw_input();
    link::link_tree(lc, sh, x, mask, pad, pub, qc, logs);
    const auto c = q.template mkcircuit<UpstreamHash>(1);
    return std::vector<uint8_t>(c->id, c->id + sizeof(c->id));
  };
  std::vector<link::TreeLog> logs;
  EXPECT_EQ(build(nullptr), build(&logs));
  ASSERT_EQ(logs.size(), sh.trees);
  const size_t nl = sh.leaves() + sh.qbits;
  for (const auto &g : logs) {
    EXPECT_EQ(g.leaves.size(), nl);
    EXPECT_EQ(g.prods.size(), nl - 1);
    EXPECT_NE(g.z, SIZE_MAX);
    // The last inner node spans every leaf.
    std::vector<std::pair<size_t, size_t>> sp;
    for (size_t i = 0; i < nl; ++i) sp.push_back({i, i + 1});
    for (const auto &p : g.prods) {
      ASSERT_LT(p.l, sp.size());
      ASSERT_LT(p.r, sp.size());
      EXPECT_EQ(sp[p.l].second, sp[p.r].first);
      sp.push_back({sp[p.l].first, sp[p.r].second});
    }
    EXPECT_EQ(sp.back(), std::make_pair(size_t(0), nl));
  }
}

// The order certificate of the generator: the prime factors of 2^m - 1
// multiply to it, and their Pratt certificate checks; a certificate with a
// wrong witness, a step missing or a factor changed does not.
TEST(ExponentLinkOrder, PrattCertificate) {
  for (size_t m : {size_t(128), size_t(256)}) {
    const std::vector<WideUint> fs = link::group_order_factors(m);
    WideUint prod(1);
    for (const WideUint &f : fs) prod = prod * f;
    EXPECT_TRUE(prod == link::group_order(m)) << m;
    const std::vector<link::PrattStep> &c = link::group_order_certificate(m);
    EXPECT_TRUE(link::pratt_ok(c, fs)) << m;
    for (const link::PrattStep &st : c) {
      WideUint q(1);
      for (const WideUint &x : st.factors) q = q * x;
      EXPECT_TRUE(q == st.p - WideUint(1)) << st.p.str();
    }
    // A witness of a smaller order: 1.
    auto bad = c;
    bad.back().a = WideUint(1);
    EXPECT_FALSE(link::pratt_ok(bad, fs)) << m;
    // A step whose prime a later step needs, dropped.
    bad = c;
    bad.erase(bad.begin());
    EXPECT_FALSE(link::pratt_ok(bad, fs)) << m;
    // A factor of the last step's p - 1 replaced by a composite.
    bad = c;
    bad.back().factors.back() = bad.back().factors.back() * WideUint(4);
    EXPECT_FALSE(link::pratt_ok(bad, fs)) << m;
    // A prime the certificate does not cover.
    std::vector<WideUint> more = fs;
    more.push_back(WideUint(13));
    EXPECT_FALSE(link::pratt_ok(c, more)) << m;
  }
  // 2^256 - 1's certificate covers 2^128 - 1's factors and two more.
  EXPECT_GT(link::group_order_certificate(256).size(),
            link::group_order_certificate(128).size());
}

TEST(ExponentLinkShape, Cases) {
  const WideUint gold = WideUint(uint64_t{0xffffffff00000001ull});
  const WideUint q = WideUint(uint64_t{8380417});
  const WideUint p256 = WideUint::pow2(256) - WideUint::pow2(224) +
                        WideUint::pow2(192) + WideUint::pow2(96) - WideUint(1);
  {
    // 6,656 bits over Goldilocks^2 into GF(2^128): 2^13 p < 2^128 - 1.
    const link::Shape sh = link::shape_of(6656, gold, 2, 128);
    EXPECT_TRUE(sh.exact);
    EXPECT_EQ(sh.trees, 2u);
    EXPECT_EQ(sh.mask_bits, 64u);
    EXPECT_EQ(sh.qbits, 13u);
    EXPECT_EQ(sh.mask_total(), 128u);
    EXPECT_EQ(sh.pad_bits(), 26u);
    EXPECT_EQ(sh.publics(), 2 * (6656 + 64 + 13 + 1));
    EXPECT_EQ(link::shape_error(sh), "");
  }
  {
    const link::Shape sh = link::shape_of(6656, q, 11, 256);
    EXPECT_TRUE(sh.exact);
    EXPECT_EQ(sh.trees, 11u);
    EXPECT_EQ(sh.mask_bits, 23u);
    EXPECT_EQ(sh.stride, 24u);
    EXPECT_EQ(link::shape_error(sh), "");
    // Coordinates packed 23 bits apart hold the 23 bits; 22 do not.
    EXPECT_EQ(link::shape_error(link::shape_of(6656, q, 11, 256, 23)), "");
    EXPECT_NE(link::shape_error(link::shape_of(6656, q, 11, 256, 22)), "");
  }
  {
    // 768 bits over F_p256 into GF(2^128): rescaled, two trees.
    const link::Shape sh = link::shape_of(768, p256, 1, 128);
    EXPECT_FALSE(sh.exact);
    EXPECT_EQ(sh.trees, 2u);
    EXPECT_EQ(sh.rescalings(), 2u);
    EXPECT_EQ(sh.mask_bits, 256u);
    EXPECT_EQ(sh.qbits, 10u);
    EXPECT_EQ(link::shape_error(sh), "");
    // Into GF(2^256): still rescaled (2^10 p >= 2^256 - 1).
    EXPECT_FALSE(link::shape_of(768, p256, 1, 256).exact);
  }
  {
    // The boundary: 2^q p against 2^m - 1, for p = 2^61 - 1 and m = 128
    // with q = 67 (exact) and a quadratic extension of a prime near 2^127
    // (neither case).
    const WideUint m61 = WideUint::pow2(61) - WideUint(1);
    EXPECT_TRUE(link::shape_of((size_t(1) << 20), m61, 2, 128).exact);
    const WideUint m127 = WideUint::pow2(127) - WideUint(1);
    const link::Shape bad = link::shape_of(1000, m127, 2, 128);
    EXPECT_FALSE(bad.exact);
    const std::string err = link::shape_error(bad);
    EXPECT_NE(err.find("neither the exact case"), std::string::npos) << err;
    // The same characteristic as a prime field is the rescaled case.
    EXPECT_EQ(link::shape_error(link::shape_of(1000, m127, 1, 128)), "");
    // Another binary field is no link's.
    EXPECT_NE(link::shape_error(link::shape_of(1000, q, 6, 64)), "");
  }
}

}  // namespace
}  // namespace proofs::gordiehowe::examples
