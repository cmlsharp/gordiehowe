// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the ML-DSA proof of possession, native arm, at a parameter
// set S (mldsa_params.h). The prover
// shows that it holds a message of private length and a signature on it
// that verifies under a public key and context (FIPS 204 Algorithm 8).
// Domain H hashes the key, the context, the message and w1 into the
// challenge (mldsa_hash.h). Domain A, the profile's MLDSANativeField
// F_{q^m} over F_q (q = 8380417), decodes the key and proves the
// signature's algebra; since A computes mod q, w' = A z - 2^d t1 c is one
// affine row per coefficient. A MAC equates w1 and the challenge across
// the two domains.
//
//   mldsa_native<P, S>(env, max_bytes, ctx_bytes)  the compiled relation
//
// mldsa_native_signature, domain A's part, also serves the composite
// signature. Shared gadgets: mldsa_gadgets.h.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MLDSA_MLDSA_NATIVE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MLDSA_MLDSA_NATIVE_H_

#include <cstddef>
#include <cstdint>
#include <string>
#include <type_traits>

#include "gordiehowe/examples/mldsa/mldsa_shape_inputs.h"
#include "gordiehowe/examples/mldsa/mldsa_source_roles.h"
#include "gordiehowe/examples/mldsa/mldsa_gadgets.h"
#include "gordiehowe/examples/mldsa/mldsa_hash.h"
#include "gordiehowe/examples/mldsa/mldsa_params.h"
#include "gordiehowe/examples/mldsa/mldsa_witness.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/expr.h"
#include "gordiehowe/ops/operators.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/relation.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::mldsa {

// --------------------------------------------------------------- gadgets --

// The signature relation w' = A z - 2^d t1 c (FIPS 204 Algorithm 8, line
// 9) as K N affine rows: w' is advice, A_hat
// enters in NTT form through PolyMatVec, t1 in coefficient form through
// PolyBroadcast, and c = support - 2 sign. Returns w'.
template <class S, class D, class KF, class AF, class PZ>
Ref<AF, Subfield<>, Committed> signature_relation(
    const Scope &s, D &A, const Key<KF, AF> &k,
    const Ref<AF, Subfield<>, PZ> &z, const Ref<AF, Bit, Committed> &c) {
  const auto w = s[A].priv(Subfield{}, "w", Shape{S::kK, kN},
                             depends_on(k.a_hat, k.t1, z, c),
                             host::w_prime<S>);
  const auto cpoly = challenge_poly(s, c);
  const auto psi = A.field().of_scalar(kPsi);
  assert_zero(w - ops::PolyMatVec(k.a_hat, ops::Form::kNtt, psi)(z) +
                    (uint64_t(1) << kD) *
                        ops::PolyBroadcast(k.t1, ops::Form::kCoefficients,
                                           psi)(cpoly),
                s.name("relation"));
  return w;
}

// ---------------------------------------------------------------- system --

// Domain A's values that cross into domain H: UseHint's output w1
// ([K][N][r1 bits] Bits, w1Encode's bit order), which H copies and hashes, and the
// challenge's (support, sign) bits ([N][2]), which the crossing equates
// with H's challenge.
template <class AF>
struct MLDSANativeSignature {
  Ref<AF, Bit, Committed> w1, c;
};

// ML-DSA.Verify's algebra (FIPS 204 Algorithm 8, lines 5, 8-9 and 13) in
// domain A of system CS: the key's public parts from PK (KF the field the
// key's bytes are absorbed in), the members z, h and c_tilde of the witness
// W committed, the challenge, w', the norm of z, UseHint and the hint's
// weight. The caller hashes w1 and crosses w1 and c (crossing).
template <class S, class KF, class Sys, class DA, class PK, class W>
auto mldsa_native_signature(Sys &cs, DA &A, const PK &pk, const W &w) {
  using AF = std::decay_t<decltype(A.field())>;
  const auto key = mldsa_key_of<S, KF>(cs, A, pk);
  const auto z = A.priv(Subfield{}, w.z);
  const auto h = A.priv(Bit{}, w.h);
  const auto c = challenge<S>(cs.scope("challenge"), A, w.c_tilde);
  const auto w_prime =
      signature_relation<S>(cs.scope("signature"), A, key, z, c);
  const auto w1 = signature_checks<S>(cs, A, z, h, w_prime, UseHintArm{});
  return MLDSANativeSignature<AF>{w1, c};
}

// The relation over the statement ST (MLDSAInputs<S>::Statement: the
// key's bytes and the context) and the witness W (MLDSAInputs<S>::Witness:
// the message and the signature), declared into CS. Domain A is declared
// before domain H because H commits a copy of A's w1 (H.copy_of). PACKING
// is the packing ablation.
// The system's domains, A then H, under the packing ablation PACKING: the
// relation declares them, and so does a verifier that loads the system
// without it (load_verifier).
template <class P>
auto mldsa_native_domains(typename Env<P>::Sys &cs, const Env<P> &env,
                          PackingAblation packing) {
  auto ap = domain_profile<P>(env.af, env.rsa,
                              P::kFormat.mldsa_native.odd);
  auto hp =
      domain_profile<P>(env.hf, env.rsh, P::kFormat.mldsa_native.hash);
  apply_packing_ablation(ap, packing);
  apply_packing_ablation(hp, packing);
  auto &A = cs.domain(ap, "A");
  auto &H = cs.domain(hp, "H");
  return std::tie(A, H);
}
// The system's name.
template <class S>
std::string mldsa_native_name() {
  return std::string(S::kName) + "-possession";
}

template <class P, class S>
void mldsa_native_relation(
    typename Env<P>::Sys &cs, const Env<P> &env,
    typename MLDSAInputs<S>::template Statement<In> st,
    typename MLDSAInputs<S>::template Witness<In> w, size_t max_bytes,
    PackingAblation packing = PackingAblation::kNone) {
  using HF = typename Env<P>::HF;
  auto [A, H] = mldsa_native_domains<P>(cs, env, packing);
  const auto pk = st.pk;
  const auto sig = mldsa_native_signature<S, HF>(cs, A, pk, w);
  const auto hash = mldsa_hash_domain<S>(cs, H, pk, sig.w1, st.ctx, w.msg,
                                         w.msg_length, max_bytes);
  crossing(cs.scope("crossing"), hash, sig.c);
  pin_full_system_placement(H, packing);
  if constexpr (std::is_same_v<S, MLDSA44>) {
    auto shapes = mldsa_native_shape_inputs(cs);
    shapes.phase_count = true;
    shapes.naming = mldsa_native_names;
    shapes.families.push_back(mldsa_keccak_rounds(cs));
    for (size_t p = 2; p <= 7; ++p)
      shapes.exprs.push_back("h2c.c_tilde.r" + std::to_string(24 * (p - 1)) + ".shape.absorbed");
    shapes.source_predicate_ranges.emplace_back("h2c.mu.blocks.r0", "h2c.sample.mem.fresh");
    mldsa_source_roles<S>(cs, shapes, SourceFamily::kPossession,
      mu_layout(st.ctx.dims().at(0), max_bytes).buffer() / 136, st.ctx.dims().at(0));
    cs.shape_inputs(shapes);
  }
}

// The relation over messages of at most MAX_BYTES bytes under contexts of
// CTX_BYTES bytes, compiled under BUILD; PACKING is the packing ablation.
template <class P, class S>
Relation<typename MLDSAInputs<S>::template Statement<Value>,
         typename MLDSAInputs<S>::template Witness<Value>>
mldsa_native(const Env<P> &env, size_t max_bytes, size_t ctx_bytes,
             PackingAblation packing = PackingAblation::kNone,
             const BuildOptions &build = {}) {
  using I = MLDSAInputs<S>;
  return compile<I::template Statement, I::template Witness>(
      build.profile(compile_profile<P, S>(packing)),
      [&env, max_bytes, packing](typename Env<P>::Sys &cs,
                                 typename I::template Statement<In> st,
                                 typename I::template Witness<In> w) {
        mldsa_native_relation<P, S>(cs, env, st, w, max_bytes, packing);
      },
      mldsa_native_name<S>(), I::statement_shape(ctx_bytes),
      I::witness_shape(max_bytes, ctx_bytes), build.compile);
}

}  // namespace proofs::gordiehowe::examples::mldsa

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MLDSA_MLDSA_NATIVE_H_
