// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include "gordiehowe/examples/sigpop/aes_lanes.h"

#include <cstdint>
#include <vector>

#include "gordiehowe/threads_testing.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::examples::sigpop {
namespace {

// Exercise the committed gates, including their fused linear terms.
// The folded and step evaluators and both thread modes must agree on
// every block weight and produce identical proofs from the same seed.
template <class P>
void check_sbox() {
  using F = typename P::HashField;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Bits = Expr<F, Bit>;
  HashEnv<P> env;
  Sys sys("aes-sbox-test");
  auto &h = sys.domain(hash_profile<P>(env), "H");
  const Shape shape{1, 8, 256};
  const auto x = h.priv(Bit{}, "in", shape);
  const auto y = h.pub(Bit{}, "out", shape);
  const Bits z = AesLanes<F>::sbox(h, "sbox", Bits(x));
  assert_zero(z + Bits(y), "result").pin(Placement::kBatch);
  const auto c = compile(sys, mac_profile<P>("aes-sbox-test"));
  std::vector<typename F::Elt> in(8 * 256), out(8 * 256);
  for (unsigned v = 0; v < 256; ++v) {
    const uint8_t want = aes::affine(aes::inverse(uint8_t(v)));
    for (unsigned b = 0; b < 8; ++b) {
      in[b * 256 + v] = env.hf.of_scalar((v >> b) & 1);
      out[b * 256 + v] = env.hf.of_scalar((want >> b) & 1);
    }
  }
  typename Sys::Assignment st, w, bad;
  st.set(y, out);
  w.set(x, in);
  const auto prep = c->prepare(st);
  threads_testing::expect_adjoint_paths_same_proof(prep, w);
  in[31] = env.hf.addf(in[31], env.hf.one());
  bad.set(x, in);
  typename Sys::ProveOptions opts;
  opts.require_satisfied = false;
  SecureRandomEngine rng;
  EXPECT_FALSE(prep.verify(prep.prove(bad, rng, opts)));
}

TEST(SigPopAes, AllInputsV2) { check_sbox<param_sets::V2Params>(); }
TEST(SigPopAes, AllInputsV2Q) { check_sbox<param_sets::V2QParams>(); }

}  // namespace
}  // namespace proofs::gordiehowe::examples::sigpop
