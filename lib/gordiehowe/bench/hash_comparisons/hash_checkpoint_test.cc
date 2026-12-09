// SPDX-License-Identifier: Apache-2.0
#include "gordiehowe/bench/hash_comparisons/keccak_compare_test.h"
#include "gordiehowe/examples/shared/setup.h"

namespace proofs::gordiehowe::examples::keccak_compare {
namespace {
template <class P>
void round_trip(Checkpoint mode) {
  using T = KeccakSystem<P>;
  Env<P> env;
  T app(env, Preset::kPerms, Mode::kBatched, false, 0, 1, mode);
  auto c = compile(app.cs, mac_profile<P>("check-keccak-pairs"));
  bool found = false;
  size_t batch = 0;
  const auto plan = c->compiled_domain(0).plan();
  for (size_t i = 0; i < plan.batches.size(); ++i) {
    const auto &b = plan.batches[i];
    if (b.degree != 4) continue;
    batch = i;
    found = true;
    EXPECT_EQ(b.linear_terminal, P::kFormat.evaluation_test);
  }
  ASSERT_TRUE(found);
  auto pre = c->prepare(app.statement());
  SecureRandomEngine rng;
  const auto honest = pre.prove(app.witness(), rng);
  EXPECT_TRUE(pre.verify(honest));
  EXPECT_FALSE(c->prepare(app.statement(true)).verify(honest));
  typename T::Sys::ProveOptions damaged;
  damaged.require_satisfied = false;
  damaged.tamper = [&](size_t id, typename T::Sys::Value &v) {
    if (id == app.tamper_node)
      env.hf.add(std::get<std::vector<typename T::Elt>>(v)[app.tamper_at],
                 env.hf.one());
  };
  EXPECT_FALSE(pre.verify(pre.prove(app.witness(), rng, damaged)));
  // Alter a skip value, a coefficient, and an opened operand.
  std::vector<size_t> edits{0, 1, SIZE_MAX};
  const auto &q = plan.batches[batch];
  if (q.linear_terminal) {
    const auto first_middle =
        (q.degree - 1) * (q.width - 1) + q.degree * q.rounds;
    for (size_t j = 0; j < q.degree - 1; ++j) edits.push_back(first_middle + j);
  }
  for (auto at : edits) {
    typename T::Sys::ProveOptions opt;
    opt.batch_tamper = [&](size_t d, size_t b, typename T::Sys::Value &v) {
      if (d == 0 && b == batch) {
        auto &m = std::get<std::vector<typename T::Elt>>(v);
        env.hf.add(m.at(at == SIZE_MAX ? m.size() - 1 : at), env.hf.one());
      }
    };
    EXPECT_FALSE(pre.verify(pre.prove(app.witness(), rng, opt)));
  }
}
TEST(KeccakQuartic, PublishedFormat) {
  round_trip<param_sets::ROMParams>(Checkpoint::kPair);
  round_trip<param_sets::ROMParams>(Checkpoint::kPairParity);
}
TEST(KeccakQuartic, V2) {
  round_trip<param_sets::V2Params>(Checkpoint::kPair);
  round_trip<param_sets::V2Params>(Checkpoint::kPairParity);
}

TEST(KeccakQuartic, ProductFreeDegreeFiveRouting) {
  using P = param_sets::V2Params;
  using Sys = Env<P>::Sys;
  Env<P> env;
  for (bool force_batch : {false, true}) {
    Sys system{"degree-five-routing"};
    auto &h = system.domain(h_profile(env), "H");
    const auto bits = h.priv(Bit{}, "operands", Shape{5, 128});
    const auto output = h.pub(Bit{}, "product", 128);
    const Expr<P::HashField, Bit> x(bits);
    auto predicate = assert_equal(x.at(0) & x.at(1) & x.at(2) & x.at(3) & x.at(4),
                                  output, "five-way-selector");
    if (force_batch) {
      predicate.pin(Placement::kBatch);
      EXPECT_THROW(compile(system), CompileError);
      continue;
    }
    auto compiled = compile(system);
    Sys::Assignment statement, witness;
    statement.set(output, std::vector(128, env.hf.one()));
    witness.set(bits, std::vector(5 * 128, env.hf.one()));
    SecureRandomEngine rng;
    const auto prepared = compiled->prepare(statement);
    const auto proof = prepared.prove(witness, rng);
    EXPECT_TRUE(prepared.verify(proof));
    statement.set(output, std::vector(128, env.hf.zero()));
    EXPECT_FALSE(compiled->prepare(statement).verify(proof));
  }
}
}  // namespace
}  // namespace proofs::gordiehowe::examples::keccak_compare
