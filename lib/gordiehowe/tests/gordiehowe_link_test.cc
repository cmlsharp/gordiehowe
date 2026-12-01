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

#include <cstddef>
#include <memory>
#include <stdexcept>
#include <string>

#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/plan_program.h"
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
          env.hf, env.af, domain_profile<P>(env.hf, env.rsh),
          domain_profile<P>(env.af, env.rsa.factory()), 96, cp);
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
          env.hf, env.af, domain_profile<P>(env.hf, env.rsh),
          domain_profile<P>(env.af, env.rsa), 96, cp);
    }
  }
};

template <class T>
const T &systems() {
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
// The plan export and the program export refuse a linked system, naming
// the link, and export the same system without it.
TYPED_TEST(ExponentLinkExact, ExportRefused) {
  const auto &s = systems<TypeParam>();
  const compiler::ExportMeta meta{"link-two", "v2", "test", "test", 0, 0};
  for (const bool program : {false, true}) {
    std::string why;
    try {
      if (program)
        compiler::build_program(*s.on->c, meta);
      else
        compiler::export_lean_plan(*s.on->c, meta);
    } catch (const std::exception &e) {
      why = e.what();
    }
    EXPECT_NE(why.find("the system has a link in the exponent "
                       "(CompileProfile::exponent_link), which the program "
                       "export does not model"),
              std::string::npos)
        << why;
  }
  EXPECT_EQ(compiler::v2_system_unsupported(*s.on->c),
            "the system has a link in the exponent "
            "(CompileProfile::exponent_link), which the program export does "
            "not model");
}
TYPED_TEST(ExponentLinkExact, OffKeepsTheMac) {
  link_testing::expect_mac(*systems<TypeParam>().off);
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
