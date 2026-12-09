// SPDX-License-Identifier: Apache-2.0
// One wallet proof of a SHA-256 payment proxy and authorization on its public
// ID.

#include <random>

#include "bench/bench_hook.h"
#include "gordiehowe/bench/hash_comparisons/signed_payment.h"
#include "gordiehowe/instances.h"

namespace proofs::gordiehowe::examples::signed_payment_bench {

PaymentMode payment_mode(const bench::Flags &flags) {
  const bool sha3 = flags.on("sha3-payment"), raw = flags.on("compress-parents");
  const bool batched = flags.on("batch-sha256-paths");
  if ((sha3 && (batched || raw)) || (batched && raw))
    throw bench::UsageError("choose one of SHA3, batched SHA-256, or single-compression parents");
  if (raw) return PaymentMode::kCompressionPaths;
  if (batched) return PaymentMode::kBatchedSHA256Paths;
  if (flags.on("path-payment"))
    return sha3 ? PaymentMode::kSHA3Paths : PaymentMode::kSHA256Paths;
  return sha3 ? PaymentMode::kSHA3 : PaymentMode::kSHA256;
}

template <class P> bool payment_bench(const bench::Flags &flags) {
  using Sys = typename emu::Env<P>::Sys;
  emu::Env<P> env;
  const auto mode = payment_mode(flags);
  const char *name = payment_name(mode);
  const auto fixture = make_payment(0, mode);
  const auto &[st, w, seed, ex] = fixture;
  const auto choice = flags.str("sha3-checkpoint");
  if (choice != "round" && !uses_sha3(mode))
    throw bench::UsageError("--sha3-checkpoint requires --sha3-payment");
  std::optional<kc::PairMode> checkpoint;
  if (choice == "parity") checkpoint = kc::PairMode::kParity;
  else if (choice == "pair") checkpoint = kc::PairMode::kFull;
  else if (choice != "round") throw bench::UsageError("SHA3 checkpoint must be round, parity or pair");
  const auto rel = compile_payment<P>(env, fixture, mode, checkpoint);
  const auto &typed = rel.template typed<Sys>();
  const auto statement = typed.statement(st);
  if (flags.on("check-binding")) {
    SecureRandomEngine rng;
    const auto prep = typed.compiled().prepare(statement);
    const auto proof = prep.prove(typed.witness(w), rng);
    if (!prep.verify(proof))
      return false;
    auto wrong_id = st, wrong_key = st;
    wrong_id.id[0] ^= 1;
    wrong_key.pk[0] ^= 1;
    if (rel.verify(wrong_id, proof) || rel.verify(wrong_key, proof))
      return false;
    // Keep the correct payment preimage, key and public ID. Give the prover a
    // genuine signature on a different ID and ask the verifier to reject it.
    auto other = ex;
    other.msg[0] ^= 1;
    other.sig = mldsa::support::mldsa_sign<S>(mldsa::support::mldsa_key<S>(seed), other.msg, other.ctx);
    const mldsa::support::Existing<S> wrong(other);
    if (!wrong.ok)
      return false;
    auto bad = w;
    mldsa::set_signature<S>(bad, wrong.signature());
    typename Sys::ProveOptions options;
    options.require_satisfied = false;
    if (prep.verify(prep.prove(typed.witness(bad), rng, options)))
      return false;
  }
  return bench_hook::run(
      typed.compiled(), statement, [&] { return typed.witness(w); },
      {name, P::kId}, bench_hook::hook_options(flags),
      flags.num("reps"));
}

// Price a full-width odd-field verifier operation using the same compilation,
// random full-width operands, and commitment pass as the binary product kernel.
template <class P> bool odd_bench(const bench::Flags &flags) {
  emu::Env<P> env;
  using F = typename P::EmulatedField;
  using Sys = typename emu::Env<P>::Sys;
  Sys cs{"aggregation-odd-products"};
  auto &A = cs.domain(domain_profile<P>(env.af, env.rsa.factory(),
                                        P::kFormat.lattice_emulated.odd),
                      "A");
  constexpr size_t n = 131072;
  const auto x = A.priv(Field{}, "x", n);
  const auto y = A.priv(Field{}, "y", n);
  const auto z = A.priv(Field{}, "z", n);
  assert_zero(x * y - z, "products").pin(Placement::kBatch);
  const auto circuit = compile(cs, mac_profile<P>("aggregation-odd-products"));
  std::mt19937_64 rng(41);
  auto fill = [&](size_t len, uint8_t *buf) {
    for (size_t i = 0; i < len; ++i)
      buf[i] = static_cast<uint8_t>(rng());
  };
  std::vector<typename F::Elt> a(n), b(n), c(n);
  for (size_t i = 0; i < n; ++i) {
    a[i] = env.af.sample(fill);
    b[i] = env.af.sample(fill);
    c[i] = env.af.mulf(a[i], b[i]);
  }
  typename Sys::Assignment statement, witness;
  witness.set(x, a);
  witness.set(y, b);
  witness.set(z, c);
  return bench_hook::run(
      *circuit, statement, [&] { return witness; },
      {"aggregation-odd-products", P::kId}, bench_hook::hook_options(flags),
      flags.num("reps"));
}

int measure(const bench::Flags &flags) {
  const auto profile = bench::apply_common_flags(flags);
  if (!flags.num("reps"))
    throw bench::UsageError("supply a positive repetition count");
  return param_sets::with_profile(profile, [&](auto p) {
    if (flags.on("odd-products"))
      return odd_bench<decltype(p)>(flags) ? 0 : 1;
    return payment_bench<decltype(p)>(flags) ? 0 : 1;
  });
}
} // namespace proofs::gordiehowe::examples::signed_payment_bench

int main(int argc, char **argv) {
  namespace ex = proofs::gordiehowe::examples;
  return proofs::bench::run_commands(
      argc, argv, "Payment with inner ML-DSA-44 authorization.",
      {{"bench", "prove and verify the calibrated relation",
        [](proofs::bench::Flags &f) {
          ex::bench_hook::add_bench_flags(f);
          f.toggle("sha3-payment", "hash the payment preimage with SHA3-256")
              .flag("sha3-checkpoint", "round", "SHA3 checkpoints: round, parity or pair")
              .toggle("compress-parents", "use one unpadded SHA-256 compression per parent")
              .toggle("batch-sha256-paths", "batch all SHA-256 parent checks of the two paths")
              .toggle("path-payment", "hash two depth-32 Merkle paths into the signed ID")
              .toggle("check-binding",
                   "also check altered key, ID and authorization")
              .toggle("odd-products",
                      "calibrate 131072 odd-field products instead");
        },
        ex::signed_payment_bench::measure}});
}
