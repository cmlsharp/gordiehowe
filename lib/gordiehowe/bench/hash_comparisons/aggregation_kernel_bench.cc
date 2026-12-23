// SPDX-License-Identifier: Apache-2.0
// Unit costs for two other operations in a recursive GordieHowe verifier.

#include <random>
#include <string>
#include <vector>

#include "bench/bench_hook.h"
#include "gordiehowe/bench/hash_comparisons/keccak_compare_test.h"
#include "gordiehowe/examples/shared/setup.h"

namespace proofs::gordiehowe::examples {
namespace {

template <class P>
bool products(const bench::Flags &flags, size_t count, size_t reps) {
  HashEnv<P> env;
  using F = typename P::HashField;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  Sys sys{"aggregation-products"};
  auto &domain = sys.domain(domain_profile<P>(env.hf, env.rsh), "H");
  auto x = domain.priv(Field{}, "x", count);
  auto y = domain.priv(Field{}, "y", count);
  auto z = domain.priv(Field{}, "z", count);
  assert_zero(x * y - z, "products").pin(Placement::kBatch);
  auto compiled = compile(sys, mac_profile<P>("aggregation-products"));

  // Independent full-width inputs model a materialized multiplication trace.
  // Feed the same deterministic witness to every repetition.
  std::mt19937_64 rng(41);
  auto fill = [&](size_t len, uint8_t *out) {
    for (size_t i = 0; i < len; ++i) out[i] = static_cast<uint8_t>(rng());
  };
  std::vector<typename F::Elt> a(count), b(count), c(count);
  for (size_t i = 0; i < count; ++i) {
    a[i] = env.hf.sample(fill);
    b[i] = env.hf.sample(fill);
    c[i] = env.hf.mulf(a[i], b[i]);
  }
  typename Sys::Assignment statement, witness;
  witness.set(x, a);
  witness.set(y, b);
  witness.set(z, c);
  return bench_hook::run(*compiled, statement, [&] { return witness; },
                         {"aggregation-products", P::kId},
                         bench_hook::hook_options(flags), flags.num("warmups"), reps);
}

int measure(const bench::Flags &flags) {
  const auto profile = bench::apply_common_flags(flags);
  const size_t count = flags.num("count");
  const size_t reps = flags.num("reps");
  if (count == 0 || reps == 0)
    throw bench::UsageError("count and reps must be positive");
  const auto op = flags.str("op");
  if (op != "products" && op != "keccak")
    throw bench::UsageError("unknown operation " + op);
  return param_sets::with_profile(profile, [&](auto p) {
    using P = decltype(p);
    if (op == "products") return products<P>(flags, count, reps) ? 0 : 1;
    keccak_compare::Env<P> env;
    keccak_compare::KeccakSystem<P> app(
        env, keccak_compare::Preset::kPerms, keccak_compare::Mode::kBatched,
        false, 0, count);
    auto compiled = compile(app.cs, mac_profile<P>("aggregation-keccak"));
    const bool ok = bench_hook::run(
        *compiled, app.statement(), [&] { return app.witness(); },
        {"aggregation-keccak", P::kId}, bench_hook::hook_options(flags), flags.num("warmups"),
        reps);
    return ok ? 0 : 1;
  });
}

}  // namespace
}  // namespace proofs::gordiehowe::examples

int main(int argc, char **argv) {
  namespace app = proofs::gordiehowe::examples;
  return proofs::bench::run_commands(
      argc, argv, "Aggregation kernel calibration.",
      {{"bench", "prove and verify a batch of identical operations",
        [](proofs::bench::Flags &f) {
          app::bench_hook::add_bench_flags(f);
          f.flag("op", "products", "products or keccak")
              .flag("count", "4096", "full-field products or Keccak-f permutations");
        },
        app::measure}});
}
