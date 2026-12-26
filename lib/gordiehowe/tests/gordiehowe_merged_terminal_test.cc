// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: a merged batch (Domain::merge_batch) under the V2
// format's linear terminal (compiler/field_skip.h: one pad p_top per merged
// relation, combined in the terminal row with the merging challenge's
// powers). Two relations of one domain, a b = c and a a = e, merged into one
// batch of degree 2, at both V2 parameter sets and at the published ROM set
// (product cells):
//   - the plan: one batch of two parts; at the V2 sets it ends in the linear
//     terminal and keeps the selector-free claim, and the domain has no
//     product constraint;
//   - honest proofs are accepted, on this thread and on the pool, and one
//     seed gives the same proof on either;
//   - a wrong operand in either part is rejected: a coordinate of c (the
//     first relation's output) or of e (the second's) changed;
//   - a flipped byte of the batch's messages is rejected.

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <stdexcept>
#include <variant>
#include <vector>

#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/instances.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/system.h"
#include "gordiehowe/threads_testing.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples {
namespace {

template <class P>
struct MergedBatch {
  using Env = examples::HashEnv<P>;
  using HF = typename Env::HF;
  using Sys = ConstraintSystem<typename P::ProtocolHash, HF>;
  using HV = std::vector<typename HF::Elt>;
  static constexpr size_t kWords = 16;
  Env env;
  Sys cs{"gh-merged-terminal"};
  Ref<HF, Subfield<>, Committed> a, b, c, e;
  std::unique_ptr<typename Sys::Compiled> compiled;
  MergedBatch() {
    const HF *pf = &env.hf;
    auto &H = cs.domain(examples::published_profile<P>(env.hf, env.rsh), "H");
    a = H.priv(Subfield{}, "a", kWords);
    b = H.priv(Subfield{}, "b", kWords);
    c = H.priv(Subfield{}, "c", kWords, depends_on(a, b),
               [pf](const HV &x, const HV &y) {
                 HV out;
                 for (size_t i = 0; i < x.size(); ++i)
                   out.push_back(pf->mulf(x[i], y[i]));
                 return out;
               });
    e = H.priv(Subfield{}, "e", kWords, depends_on(a), [pf](const HV &x) {
      HV out;
      for (size_t i = 0; i < x.size(); ++i)
        out.push_back(pf->mulf(x[i], x[i]));
      return out;
    });
    H.merge_batch("merged", {assert_zero(a * b - c, "product"),
                             assert_zero(a * a - e, "square")});
    compiled = compile(cs, examples::mac_profile<P>("gh-merged-terminal-test"));
  }
  typename Sys::Assignment witness() const {
    HV x, y;
    for (size_t i = 0; i < kWords; ++i) {
      x.push_back(env.hf.of_scalar(3 * i + 1));
      y.push_back(env.hf.of_scalar(1000 + 7 * i));
    }
    typename Sys::Assignment w;
    w.set(a, x).set(b, y);
    return w;
  }
};

template <class Prep>
bool rejects(const Prep &prep, const std::vector<uint8_t> &proof) {
  try {
    return !prep.verify(proof);
  } catch (const std::runtime_error &) {
    return true;
  }
}

template <class P>
void merged_terminal(bool linear) {
  const MergedBatch<P> m;
  using M = MergedBatch<P>;
  using Value = typename M::Sys::Assignment::Value;
  const DomainPlan p = m.compiled->compiled_domain(0).plan();
  ASSERT_EQ(p.batches.size(), 1u);
  const auto &bt = p.batches[0];
  EXPECT_EQ(bt.parts.size(), 2u);
  EXPECT_TRUE(bt.merged);
  EXPECT_EQ(bt.degree, 2u);
  EXPECT_EQ(bt.linear_terminal, linear);
  EXPECT_EQ(bt.selector_free, linear);
  if (linear) EXPECT_EQ(p.nq, 0u);
  const auto prep = m.compiled->prepare({});
  SecureRandomEngine rng;
  size_t accepted = 0;
  for (int i = 0; i < 8; ++i) {
    const auto proof = prep.prove(m.witness(), rng);
    accepted += prep.verify(proof) ? 1 : 0;
    EXPECT_TRUE(prep.verify(proof, nullptr, /*multithreaded=*/true));
  }
  EXPECT_EQ(accepted, 8u);
  std::printf("GH_MERGED_TERMINAL profile=%s linear=%d accepted=%zu of 8\n",
              P::kId, int(linear), accepted);
  // One seed, one proof.
  std::vector<std::vector<uint8_t>> proofs;
  for (const bool multi : {false, true}) {
    typename M::Sys::ProveOptions opt;
    opt.multithreaded = multi;
    opt.serial_commitments = true;
    threads_testing::SeededEngine seeded(7);
    proofs.push_back(prep.prove(m.witness(), seeded, opt));
  }
  EXPECT_TRUE(proofs[0] == proofs[1]) << "serial and pool proofs";
  ASSERT_TRUE(prep.verify(proofs[0]));
  // A wrong operand in either part.
  size_t cheats = 0;
  for (const size_t id : {m.c.id, m.e.id})
    for (const size_t at : {size_t(0), M::kWords - 1}) {
      typename M::Sys::ProveOptions opt;
      opt.require_satisfied = false;
      opt.tamper_unchecked = true;
      opt.tamper = [&m, id, at](size_t x, Value &v) {
        if (x != id) return;
        auto &w = std::get<typename M::HV>(v);
        w[at] = m.env.hf.addf(w[at], m.env.hf.one());
      };
      std::vector<uint8_t> bad;
      bool formed = true;
      try {
        bad = prep.prove(m.witness(), rng, opt);
      } catch (const std::runtime_error &) {
        formed = false;
      }
      cheats += formed ? 1 : 0;
      if (formed)
        EXPECT_TRUE(rejects(prep, bad)) << "value " << id << " at " << at;
    }
  EXPECT_EQ(cheats, 4u);
  // A flipped byte of the batch's messages.
  const auto sp = m.compiled->batch_message_span(0);
  for (size_t at : {sp.offset, sp.offset + sp.length / 2,
                    sp.offset + sp.length - 1}) {
    auto bad = proofs[0];
    bad[at] ^= 1;
    EXPECT_TRUE(rejects(prep, bad)) << "message byte " << at - sp.offset;
  }
}

TEST(MergedTerminal, PublishedROM) {
  merged_terminal<param_sets::ROMParams>(false);
}
TEST(MergedTerminal, LinearV2) { merged_terminal<param_sets::V2Params>(true); }
TEST(MergedTerminal, LinearV2Q) {
  merged_terminal<param_sets::V2QParams>(true);
}

}  // namespace
}  // namespace proofs::gordiehowe::examples
