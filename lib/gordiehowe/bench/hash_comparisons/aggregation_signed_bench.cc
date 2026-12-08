// SPDX-License-Identifier: Apache-2.0
// One wallet proof of a SHA-256 payment proxy and authorization on its public
// ID.

#include <algorithm>
#include <array>
#include <cstdint>
#include <numeric>
#include <random>
#include <vector>

#include "bench/bench_hook.h"
#include "gordiehowe/bench/hash_comparisons/sha256_compare_test.h"
#include "gordiehowe/examples/mldsa/mldsa_builders.h"
#include "gordiehowe/examples/mldsa/mldsa_emulated.h"
#include "gordiehowe/examples/mldsa/mldsa_native_testing.h"
#include "gordiehowe/examples/mldsa/mldsa_openssl_testing.h"
#include "gordiehowe/instances.h"

namespace proofs::gordiehowe::examples::signed_payment_bench {

using S = mldsa::MLDSA44;
namespace kc = lib::keccak;
namespace emu = mldsa::emulated;

template <template <class> class F> struct PaymentStatement {
  F<std::array<uint8_t, S::kPkBytes>> pk;
  F<std::array<uint8_t, 32>> id;
};

template <template <class> class F> struct PaymentWitness {
  F<std::vector<uint8_t>> payload;
  F<std::array<std::array<int32_t, mldsa::kN>, S::kL>> z;
  F<std::array<std::array<bool, mldsa::kN>, S::kK>> h;
  F<std::array<uint8_t, S::kCTildeBytes>> c_tilde;
};

template <class P>
void signed_payment(typename emu::Env<P>::Sys &cs, emu::Env<P> &env,
                    PaymentStatement<In> st, PaymentWitness<In> w) {
  using F = typename P::HashField;
  auto &A = cs.domain(domain_profile<P>(env.af, env.rsa.factory(),
                                        P::kFormat.lattice_emulated.odd),
                      "A");
  auto &H = cs.domain(
      domain_profile<P>(env.hf, env.rsh, P::kFormat.lattice_emulated.hash),
      "H");
  const auto id = st.id.bits(H).flat();
  const auto preimage =
      kc::sponge_input(st.pk.bits(H).flat(), H.priv(w.payload).flat());
  assert_equal(lib::sha256::sha256(cs, H, "payment", preimage), id,
               "payment.id");

  const auto key =
      mldsa::mldsa_key_of<S, F>(cs, A, st.pk, ops::Form::kCoefficients);
  key.a_hat.bounded(mldsa::kQ);
  key.t1.bounded(emu::kT1Bound);
  const auto z = A.priv(Subfield{}, w.z);
  const auto h = A.priv(Bit{}, w.h);
  const auto c = mldsa::challenge<S>(cs.scope("challenge"), A, w.c_tilde);
  const auto w_prime =
      emu::signature_relation<S>(cs.scope("signature"), A, key, z, c);
  const auto w1 =
      mldsa::signature_checks<S>(cs, A, z, h, w_prime, mldsa::UseHintArm{true});
  const auto hash = mldsa::mldsa_hash_domain<S>(
      cs, H, st.pk, w1, kc::SpongeInput<F>{}, kc::sponge_input(id));
  mldsa::crossing(cs.scope("crossing"), hash, c);
}

template <class P> bool payment_bench(const bench::Flags &flags) {
  using Sys = typename emu::Env<P>::Sys;
  emu::Env<P> env;
  std::array<uint8_t, 32> seed;
  std::iota(seed.begin(), seed.end(), 0);
  const auto key = mldsa::support::mldsa_key<S>(seed);
  ml_dsa::MlDsa44SignatureExample ex;
  ex.pkey = mldsa::support::mldsa_public<S>(key);
  auto preimage = sha256_compare::workload(150);
  std::copy(ex.pkey.begin(), ex.pkey.end(), preimage.begin());
  ex.msg = sha256_compare::openssl_sha256(preimage);
  ex.sig = mldsa::support::mldsa_sign<S>(key, ex.msg, ex.ctx);
  const mldsa::support::Existing<S> decoded(ex);
  check(decoded.ok, "signed payment: reference verification failed");
  PaymentStatement<Value> st;
  std::copy(ex.pkey.begin(), ex.pkey.end(), st.pk.begin());
  std::copy(ex.msg.begin(), ex.msg.end(), st.id.begin());
  PaymentWitness<Value> w;
  w.payload.assign(preimage.begin() + S::kPkBytes, preimage.end());
  mldsa::set_signature<S>(w, decoded.signature());

  const auto rel = compile<PaymentStatement, PaymentWitness>(
      mac_profile<P>("aggregation-signed-payment",
                     P::kFormat.lattice_exponent_link),
      [&](Sys &cs, PaymentStatement<In> statement, PaymentWitness<In> witness) {
        signed_payment<P>(cs, env, statement, witness);
      },
      "aggregation-signed-payment", st, w);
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
    other.sig = mldsa::support::mldsa_sign<S>(key, other.msg, other.ctx);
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
      {"aggregation-signed-payment", P::kId}, bench_hook::hook_options(flags),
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
          f.toggle("check-binding",
                   "also check altered key, ID and authorization")
              .toggle("odd-products",
                      "calibrate 131072 odd-field products instead");
        },
        ex::signed_payment_bench::measure}});
}
