// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the V2 program export of a batch of degree 4 under the
// linear terminal (compiler/field_skip.h, compiler/v2_export.h).
//
//   Quartic   one domain at V2Params with cells x, y, z, u, v and w of a
//             subfield: x y z u - v as a batched zero check (degree 4,
//             which ends in the linear terminal with D - 1 = 3 masked
//             middles d_k) and x y - w in the GKR circuit; every cell 0
//             or 1. The domain is A over the emulated field (a Goldilocks
//             extension, whose skip domains are the integers) or H over
//             GF(2^128) (cells of GF(2^16); skip points of its byte
//             subfield), with bit cells s, t and r = s + t in the GKR
//             circuit (a GF(2) squaring-chain edge and the Frobenius
//             response) or without (product-free with no squaring-chain
//             stage and no response)
//   Export    an honest proof is accepted; the export covers the system
//             (v2_system_unsupported is empty); the batch's record places
//             p_top D - 1 cells after p_D, charges D at the terminal and
//             sends the middles as D - 1 messages of one element; the
//             plan's text holds that record. The full export
//             (examples::write_plan) is written into GH_V2_EXPORT_DIR's
//             v2-quartic/ (A, the module Test.Quartic.V2Params) or
//             v2-quartic-gf128/ (H, Test.QuarticGF128.V2Params), or a
//             temporary directory: formal's fixtures of the degree-D
//             terminal (scripts/regenerate_exports.py)

#include <cstddef>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/v2_export.h"
#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/program_testing.h"
#include "gordiehowe/examples/shared/proof_layout_testing.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/tests/compiled_test.h"
#include "gordiehowe/tests/scratch_dir.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples {
namespace {

// The suite's tests export or read the realized program.
using DegreeDExport = CompiledTest;

using param_sets::V2Params;

// The domain of a fixture: A over the emulated field (a Goldilocks
// extension) or H over the hash field GF(2^128).
template <class P>
struct EmulatedSide {
  using Env = examples::HashArithEnv<P, typename P::EmulatedField>;
  using F = typename Env::AF;
  using Sys = typename Env::Sys;
  static constexpr char kDomain[] = "A";
  static const F &field(const Env &e) { return e.af; }
  static auto &domain(Sys &cs, const Env &e) {
    return cs.domain(examples::published_profile<P>(e.af, e.rsa.factory()),
                     kDomain);
  }
  // No cells besides the quartic's.
  struct Extra {};
  template <class Dom>
  static Extra extra(Dom &) {
    return {};
  }
  static void set_extra(typename Sys::Assignment &, const Extra &, const F &,
                        size_t) {}
};
// H over GF(2^128) with GF(2^16) cells; with BITS, bit cells s, t and
// r = s + t (XOR) in the GKR circuit, which give the domain a GF(2)
// squaring-chain edge and the Frobenius response; without, the domain is
// product-free with no squaring-chain stage and no response.
template <class P, bool kBits>
struct BinarySide {
  using Env = examples::HashEnv<P>;
  using F = typename Env::HF;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  static constexpr char kDomain[] = "H";
  static const F &field(const Env &e) { return e.hf; }
  static auto &domain(Sys &cs, const Env &e) {
    return cs.domain(examples::published_profile<P>(e.hf, e.rsh), kDomain);
  }
  struct Extra {
    Ref<F, Bit, Committed> s, t, r;
  };
  template <class Dom>
  static Extra extra(Dom &H) {
    if constexpr (!kBits) return {};
    else {
      Extra x{H.priv(Bit{}, "s", 32), H.priv(Bit{}, "t", 32),
              H.priv(Bit{}, "r", 32)};
      assert_zero(x.s + x.t - x.r, "xor").pin(Placement::kCircuit);
      return x;
    }
  }
  static void set_extra(typename Sys::Assignment &a, const Extra &x,
                        const F &f, size_t n) {
    if constexpr (kBits) {
      std::vector<typename F::Elt> sv(n), tv(n), rv(n);
      for (size_t i = 0; i < n; ++i) {
        const bool b = (i * 5) % 3 == 0, c = (i * 7) % 4 < 2;
        sv[i] = b ? f.one() : f.zero();
        tv[i] = c ? f.one() : f.zero();
        rv[i] = (b != c) ? f.one() : f.zero();
      }
      a.set(x.s, sv).set(x.t, tv).set(x.r, rv);
    }
  }
};

// One domain (SIDE's) with a batch of degree 4 and a GKR circuit.
template <class Side>
struct Quartic {
  using Env = typename Side::Env;
  using F = typename Side::F;
  using Sys = typename Side::Sys;
  using V = std::vector<typename F::Elt>;
  static constexpr size_t kCells = 32;
  Env env;
  Sys cs{"gh-degree-d-export"};
  Ref<F, Subfield<>, Committed> x, y, z, u, v, w;
  typename Side::Extra extra;
  std::unique_ptr<typename Sys::Compiled> c;
  Quartic() {
    auto &A = Side::domain(cs, env);
    x = A.priv(Subfield{}, "x", kCells);
    y = A.priv(Subfield{}, "y", kCells);
    z = A.priv(Subfield{}, "z", kCells);
    u = A.priv(Subfield{}, "u", kCells);
    v = A.priv(Subfield{}, "v", kCells);
    w = A.priv(Subfield{}, "w", kCells);
    assert_zero(x * y * z * u - v, "quartic").pin(Placement::kBatch);
    assert_zero(x * y - w, "product").pin(Placement::kCircuit);
    extra = Side::extra(A);
    c = compile(cs, examples::mac_profile<V2Params>("gh-degree-d-export"));
  }
  typename Sys::Assignment witness() const {
    const F &f = Side::field(env);
    V xv(kCells), yv(kCells), zv(kCells), uv(kCells), vv(kCells), wv(kCells);
    auto bit = [&](size_t i, size_t m) {
      return (i * 37) % m < m / 2 + 1 ? f.one() : f.zero();
    };
    for (size_t i = 0; i < kCells; ++i) {
      xv[i] = bit(i, 3);
      yv[i] = bit(i + 1, 5);
      zv[i] = bit(i + 2, 7);
      uv[i] = bit(i + 3, 11);
      wv[i] = f.mulf(xv[i], yv[i]);
      vv[i] = f.mulf(f.mulf(wv[i], zv[i]), uv[i]);
    }
    typename Sys::Assignment a;
    a.set(x, xv).set(y, yv).set(z, zv).set(u, uv).set(v, vv).set(w, wv);
    Side::set_extra(a, extra, f, kCells);
    return a;
  }
};

std::string env_or(const char *name, const std::string &other) {
  const char *e = std::getenv(name);
  return e != nullptr && *e != 0 ? std::string(e) : other;
}

std::string slurp(const std::string &path) {
  std::ifstream in(path, std::ios::binary);
  std::stringstream s;
  s << in.rdbuf();
  return s.str();
}

// TEXT with each line break and the next line's indentation as one space.
std::string flattened(std::string text) {
  for (size_t i = 0; (i = text.find("\n", i)) != std::string::npos;) {
    size_t j = i + 1;
    while (j < text.size() && text[j] == ' ') ++j;
    text.replace(i, j - i, " ");
  }
  return text;
}

// The fixture SIDE: the checks above, and its full export as CONFIG into
// GH_V2_EXPORT_DIR's SUB/, at the Lean path LEAN.
template <class Side>
void exports_quartic(const std::string &config, const std::string &sub,
                     const std::string &lean) {
  const Quartic<Side> m;
  const auto &cs = *m.c;
  {
    const auto prep = cs.prepare({});
    SecureRandomEngine rng;
    ASSERT_TRUE(prep.verify(prep.prove(m.witness(), rng)));
    // The proof's layout is the system's (proof_layout.h).
    expect_proof_layout(cs, prep, m.witness(),
                        typename Quartic<Side>::Sys::ProveOptions{});
  }
  EXPECT_EQ(compiler::v2_system_unsupported(cs), "");
  const V2DomainRecord r = cs.compiled_domain(0).v2_record();
  ASSERT_EQ(r.batches.size(), 1u);
  const V2DomainRecord::BatchShape &b = r.batches[0];
  EXPECT_EQ(b.degree, 4u);
  EXPECT_TRUE(b.linear_terminal);
  EXPECT_TRUE(b.selector_free);
  EXPECT_EQ(b.parts, 1u);
  EXPECT_EQ(compiler::v2_batch_unsupported(Side::kDomain, b), "");
  EXPECT_EQ(b.skip_pads, (b.degree - 1) * (b.width - 1));
  EXPECT_EQ(b.round_pads, b.degree * b.rounds);
  EXPECT_EQ(b.terminal_pad, b.skip_pads + b.round_pads);
  EXPECT_EQ(b.d_pad, b.terminal_pad + b.operands);
  EXPECT_EQ(b.top_pad, b.d_pad + b.degree - 1);
  EXPECT_EQ(b.pads, b.top_pad + b.top_pads + b.bit_pads);
  // The middles: D - 1 messages of one element; the sent elements are the
  // pads but the top cells.
  size_t middles = 0, elements = 0;
  for (const auto &x : b.messages) {
    elements += x.elements * x.count;
    if (x.name != "batch.terminal.d") continue;
    ++middles;
    EXPECT_EQ(x.elements, 1u);
    EXPECT_EQ(x.count, b.degree - 1);
  }
  EXPECT_EQ(middles, 1u);
  EXPECT_EQ(elements, b.pads - b.top_pads);
  size_t terminals = 0;
  for (const auto &x : b.charges) {
    if (x.name != "batch.terminal") continue;
    ++terminals;
    EXPECT_EQ(x.count, 1u);
    EXPECT_EQ(x.num, "0");
    EXPECT_EQ(x.nonzero, b.degree);
  }
  EXPECT_EQ(terminals, 1u);

  // The full export, as formal's fixture.
  compiler::ExportMeta meta{config, V2Params::kId,
                            env_or("GH_V2_EXPORT_COMMIT", "test"),
                            env_or("GH_V2_EXPORT_RUN", "test"), 0, 0};
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", scratch_dir() + "gh_v2_export") +
      "/" + sub;
  std::string path, why;
  try {
    path = write_plan(cs, root, meta);
  } catch (const std::exception &ex) {
    why = ex.what();
  }
  ASSERT_EQ(why, "");
  check_program(compiler::build_program(cs, meta));
  const std::string plan = flattened(slurp(path));
  EXPECT_NE(path.find(lean + "/Plan.lean"), std::string::npos)
      << path;
  const std::string term =
      "terminal := .linear { operands := " + std::to_string(b.operands) +
      ", degree := 4, parts := 1, padInput := " + std::to_string(b.pad_input) +
      ", padStart := " + std::to_string(b.pad_start) +
      ", skipPads := " + std::to_string(b.skip_pads) +
      ", roundPads := " + std::to_string(b.round_pads) +
      ", operandPads := " + std::to_string(b.terminal_pad) +
      ", pD := " + std::to_string(b.d_pad) +
      ", pTop := " + std::to_string(b.top_pad) +
      ", topCells := 1, bitPads := " + std::to_string(b.bit_pads) + " }";
  EXPECT_NE(plan.find(term), std::string::npos) << term;
  const std::string middle =
      ".message { name := \"batch.terminal.d\", elements := 1, count := 3 }";
  EXPECT_NE(plan.find(middle), std::string::npos) << middle;
}

TEST_F(DegreeDExport, Export) {
  exports_quartic<EmulatedSide<V2Params>>("quartic", "v2-quartic",
                                          "Test/Quartic/V2Params");
}
TEST_F(DegreeDExport, ExportGF128) {
  exports_quartic<BinarySide<V2Params, true>>(
      "quartic-gf128", "v2-quartic-gf128", "Test/QuarticGF128/V2Params");
}
// Product-free over GF(2^128) without bit cells: no squaring-chain stage,
// so no Frobenius response is sent or charged.
TEST_F(DegreeDExport, ExportGF128Free) {
  using Side = BinarySide<V2Params, false>;
  exports_quartic<Side>("quartic-gf128-free", "v2-quartic-gf128-free",
                        "Test/QuarticGF128Free/V2Params");
  const Quartic<Side> m;
  const V2DomainRecord r = m.c->compiled_domain(0).v2_record();
  EXPECT_FALSE(r.frobenius.on);
}

}  // namespace
}  // namespace proofs::gordiehowe::examples
