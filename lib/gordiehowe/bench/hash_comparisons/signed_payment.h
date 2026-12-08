// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SIGNED_PAYMENT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SIGNED_PAYMENT_H_

#include <numeric>

#include "gordiehowe/bench/hash_comparisons/payment_paths.h"

#include "gordiehowe/bench/hash_comparisons/sha256_compare_test.h"
#include "gordiehowe/examples/mldsa/mldsa_builders.h"
#include "gordiehowe/examples/mldsa/mldsa_emulated.h"
#include "gordiehowe/examples/mldsa/mldsa_native_testing.h"
#include "gordiehowe/examples/mldsa/mldsa_openssl_testing.h"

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
                    PaymentStatement<In> st, PaymentWitness<In> w,
                    bool sha3_payment, bool path_payment, bool batched_paths) {
  using F = typename P::HashField;
  auto &A = cs.domain(domain_profile<P>(env.af, env.rsa.factory(),
                                        P::kFormat.lattice_emulated.odd),
                      "A");
  auto &H = cs.domain(
      domain_profile<P>(env.hf, env.rsh, P::kFormat.lattice_emulated.hash),
      "H");
  const auto id = st.id.bits(H).flat();
  const auto pk_bits = st.pk.bits(H).flat();
  const auto payload = H.priv(w.payload).flat();
  const auto payment_id = [&] {
    if (batched_paths) return payment_paths::batched_sha256_id<F>(cs, H, pk_bits, payload);
    if (path_payment) return payment_paths::payment_id<F>(cs, H, pk_bits, payload, sha3_payment);
    return payment_paths::hash(cs, H, "payment", kc::sponge_input(pk_bits, payload), sha3_payment);
  }();
  assert_equal(payment_id, id, "payment.id");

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

struct PaymentFixture {
  PaymentStatement<Value> statement;
  PaymentWitness<Value> witness;
  std::array<uint8_t, 32> seed;
  ml_dsa::MlDsa44SignatureExample example;
};

inline const char *payment_name(bool sha3_payment, bool path_payment = false,
                                bool batched_paths = false) {
  if (batched_paths) return "signed-payment-paths-batched-sha256";
  if (path_payment) return sha3_payment ? "signed-payment-paths-sha3" : "signed-payment-paths-sha256";
  return sha3_payment ? "aggregation-signed-payment-sha3" : "aggregation-signed-payment";
}

inline PaymentFixture make_payment(uint32_t lane, bool sha3_payment, bool path_payment = false) {
  PaymentFixture data;
  auto &[st, w, seed, ex] = data;
  std::iota(seed.begin(), seed.end(), 0);
  for (size_t j = 0; j < sizeof(lane); ++j)
    seed[j] ^= static_cast<uint8_t>(lane >> (8 * j));
  const auto key = mldsa::support::mldsa_key<S>(seed);
  ex.pkey = mldsa::support::mldsa_public<S>(key);
  auto preimage = sha256_compare::workload(150);
  if (path_payment) preimage.resize(S::kPkBytes + payment_paths::kPayload);
  std::copy(ex.pkey.begin(), ex.pkey.end(), preimage.begin());
  ex.msg = path_payment
      ? payment_paths::reference(ex.pkey, std::span(preimage).subspan(S::kPkBytes),
                                 sha3_payment)
      : payment_paths::digest(preimage, sha3_payment);
  ex.sig = mldsa::support::mldsa_sign<S>(key, ex.msg, ex.ctx);
  const mldsa::support::Existing<S> decoded(ex);
  check(decoded.ok, "signed payment: reference verification failed");
  std::copy(ex.pkey.begin(), ex.pkey.end(), st.pk.begin());
  std::copy(ex.msg.begin(), ex.msg.end(), st.id.begin());
  w.payload.assign(preimage.begin() + S::kPkBytes, preimage.end());
  mldsa::set_signature<S>(w, decoded.signature());

  return data;
}

template <class P>
auto compile_payment(emu::Env<P> &env, const PaymentFixture &example,
                     bool sha3_payment, bool path_payment = false,
                     bool batched_paths = false) {
  using Sys = typename emu::Env<P>::Sys;
  const char *name = payment_name(sha3_payment, path_payment, batched_paths);
  return compile<PaymentStatement, PaymentWitness>(
      mac_profile<P>(name, P::kFormat.lattice_exponent_link),
      [&](Sys &cs, PaymentStatement<In> statement, PaymentWitness<In> witness) {
        signed_payment<P>(cs, env, statement, witness, sha3_payment, path_payment, batched_paths);
      },
      name, example.statement, example.witness);
}

}  // namespace proofs::gordiehowe::examples::signed_payment_bench
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SIGNED_PAYMENT_H_
