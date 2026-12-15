// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: a proof of possession of a SQIsign signature (round-3
// package, parameter set p324_3, p = 3 2^324 - 1): Pop<P>, the relation of
// Part::kFull. The statement is the public key pk, and the message for the
// public-message relation; the witness is a signature, and for the
// hidden-message relation a message of at most MAX bytes. Every satisfying
// witness is a signature that the reference verifier (protocols_verify;
// sqisign_host.h is its port) accepts under pk on the message.
//
// The witness is the decoded signature: the residue A_aux, the four matrix
// entries as 198 bits each, the challenge's 128 bits and the two hints'
// bits. Its canonical encoding is the signature. (The reference reads an
// encoding of an integer that is not below p as 0 and rejects an entry of
// 2^198 or more; a signature with such an encoding has no witness of its
// own.) The relation, each value as the reference computes it:
//   1. check_canonical_basis_change_matrix (circuit.h's c_matrix);
//   2. A_aux is not +-2 (pk's coefficient is checked by the verifier);
//   3. K = P + [c] Q for the basis (P, Q) of E_pk[2^130] that pk's hint
//      names (ec_ladder3pt; the basis and the doublings of Q are public
//      computations by the host port, whatever branch pk takes);
//   4. E_chall, the codomain of the 2^130-isogeny of kernel <K> in the
//      normal form of ec_theta_to_montgomery (iso_isogeny_2chain);
//   5. the bases of E_chall[2^198] and E_aux[2^198] from the hints
//      (ec_curve_to_basis_2f_from_hint, with difference_point's square
//      root as fp2_sqrt chooses it: c_basis_from_hint, c_sqrt);
//   6. R = [m00] P + [m10] Q and S = [m01] P + [m11] Q on E_chall
//      (ec_biscalar_mul_verif with its rejections: c_biscalar);
//   7. theta_chain_compute_and_eval_verify(196, E_chall x E_aux,
//      ((R, P_aux), (S, Q_aux))) accepts, with every check of the gluing,
//      the 195 steps and the splitting, and its first curve in normal form
//      is E_com (c_theta_chain);
//   8. c is the first 16 bytes of SHAKE256("SQI" || pk || A(E_com) ||
//      message) (hash_to_challenge; pk re-encoded as the reference does).
//
// Where the reference branches on data, and what the relation does:
//   - the public key's branches (A = 0, the hint's fallback search, the
//     ladder's preconditions): public computation; a key the reference
//     rejects is a refused statement;
//   - the ladder's 128 challenge bits: one conditional swap per bit;
//   - the six Montgomery coefficients' maximum: committed selection bits
//     and comparisons of canonical representatives;
//   - a curve with A = 0 (the precomputed basis of E_0) and a hint with
//     hint_P = 0 (the search for a point): NOT COVERED, see below;
//   - hint_A: a committed bit selects between the two forms of the point;
//   - fp2_sqrt's choice of root: c_sqrt's residuosity conditions;
//   - the biscalar chain (its length, its four branches, its rejections of
//     a zero coordinate, the trailing doublings and the ladder by the odd
//     rest): followed round by round under a cap (c_biscalar);
//   - the gluing's canonical 4-torsion points: committed zero-test bits,
//     the reference's selection; its other tests, and those of the steps
//     and the splitting, are stated as they must hold.
// The two-dimensional strategy and the isogeny chain's are fixed.
//
// Completeness. The relation holds for the signatures the reference
// accepts except those with (witness() throws for them):
//   - A(E_chall) = 0 or A_aux = 0, or a hint with hint_P = 0 (the signer
//     writes it with probability about 2^-128);
//   - a square root in difference_point whose argument has imaginary part
//     0;
//   - a biscalar chain of more than kBiscalarRounds = 352 rounds, or whose
//     last scalar (the odd part of the scalars' gcd times a power of two)
//     has more than 64 bits. The reference's 100 known-answer signatures
//     and three fresh ones need at most 302 rounds (mean 287) and all lie
//     inside;
//   - a zero where the relation states an inverse and the reference would
//     continue (the z of a kernel point before the gluing, a double the
//     reference does not test in the first branch of the chain is not
//     among them: untested values are not constrained).
// The reference accepts signatures that differ from an honest one in bit
// 197 of the matrix entries 01, 10, 11 (a point of order 2 added to a
// kernel generator); they are signatures, and they have witnesses.
//
// The other parts (Part::kCore and before) are this relation's pieces with
// free inputs in place of the steps before them, for measurements; none
// of them is a proof of possession.
//
// Domains. A is F_p for the native proof (native.h), or a Goldilocks
// extension for the emulation benchmark (emulated.h). H, a binary field,
// hashes.
// The bits of A(E_com) cross from A to H and the challenge's bits from H
// to A under the MAC.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_SQISIGN_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_SQISIGN_H_

#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <vector>

#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/examples/sqisign/emulated.h"
#include "gordiehowe/examples/sqisign/native.h"
#include "gordiehowe/examples/sqisign/program.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/message.h"
#include "gordiehowe/lib/message_builders.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::sqisign {

using sigpop::Message;

inline const char *part_name(Part p) {
  switch (p) {
    case Part::kLadder:
      return "ladder";
    case Part::kChallenge:
      return "challenge";
    case Part::kGluing:
      return "gluing";
    case Part::kThetaSteps:
      return "theta-steps";
    case Part::kTheta:
      return "theta";
    case Part::kCore:
      return "core";
    default:
      return "full";
  }
}

// The relation of PART: Part::kFull is the file comment's; Part::kCore is
// it with the kernel of the two-dimensional isogeny as a free input; the
// other parts are pieces of the arithmetic alone, in domain A (those that
// do not start from the public key take E_chall as a free input).
template <class P, bool kNative = false>
struct Core {
  using Arithmetic = std::conditional_t<kNative, Fp326, typename P::EmulatedField>;
  using Env = HashArithEnv<P, Arithmetic>;
  using HF = typename P::HashField;
  using AF = typename Env::AF;
  using HE = typename HF::Elt;
  using AE = typename AF::Elt;
  using Sys = typename Env::Sys;
  using Assignment = typename Sys::Assignment;
  using Ints = std::vector<NatInt>;

  // The bytes hashed before A(E_com): "SQI" and the public key.
  static constexpr size_t kPrefixBytes = 3 + kPkBytes;
  // The bits of an encoded F_p element.
  static constexpr size_t kFpBits = 8 * kFpBytes;

  Part part;
  Message mode;
  size_t msg_bytes;
  r1cs::Radix radix;
  Env env;
  Sys sys;
  std::shared_ptr<const r1cs::Tape> tape;
  std::shared_ptr<const r1cs::Plan> plan;
  Layout lay;
  std::unique_ptr<std::conditional_t<kNative, Native, Emulated<AF>>> arithmetic;
  lib::message::Layout layout;  // hidden messages
  uint16_t target_half = 0;
  Ref<HF, Bytes, Public> pk_h, msg;
  Ref<AF, Bytes, Public> pk_a;
  Ref<AF, Subfield<>, Public> pubd;
  Ref<AF, Bit, Committed> com_a;
  Ref<HF, Bit, Committed> x, flags;

  bool hashes() const { return part == Part::kCore || part == Part::kFull; }

  Core(Part pt, Message message, size_t bytes, const r1cs::PlanOptions &po,
       const r1cs::Radix &rx)
      : part(pt),
        mode(message),
        msg_bytes(bytes),
        radix(rx),
        sys(std::string("gh-sqisign-") + part_name(pt) + "-" +
            sigpop::message_name(message) + (kNative ? "-native-v2" : "-v1")) {
    using namespace lib::keccak;
    // The tape, from a run without values.
    {
      r1cs::Builder b(false, rx);
      Circuit c(b);
      PublicData none;
      none.sum.resize(kChallengeBits);
      none.dif.resize(kChallengeBits);
      lay = build(c, part, none, Secret{});
      tape = std::make_shared<const r1cs::Tape>(b.take_tape());
    }
    if constexpr (!kNative)
      plan = std::make_shared<const r1cs::Plan>(
          r1cs::Plan::make(*tape, po, kMultiplierWords<AF>));

    param_sets::DomainRounds rounds = P::kFormat.lattice_emulated.odd;
    const uint16_t own = rounds.target_half != 0 ? rounds.target_half
                                                 : P::kTargets.ligero_half;
    // The identities' rho is drawn twice when one draw misses the target
    // (Emulated::register_amplifier), so the domain keeps the set's own.
    rounds.target_half = own;
    target_half = rounds.target_half;

    const HF *ph = &env.hf;
    Domain<HF> *hp = nullptr;
    if (hashes()) {
      hp = &sys.domain(sigpop::hash_profile<P>(env), "H");
      pk_h = hp->pub_bytes("pk", kPkBytes);
    }
    auto &A =
        sys.domain(domain_profile<P>(env.af, env.rsa.factory(), rounds), "A");
    const size_t NP = tape->pubs, L = rx.L;
    const Part part_id = part;
    // The public wires: the program's public values under the key.
    auto public_wires = [part_id, rx](const std::vector<uint8_t> &keyb) {
      const PublicData d = PublicData::of(keyb);
      if (!d.ok)
        throw StatementRefused("sqisign: the reference rejects the key");
      r1cs::Builder b(false, rx, false, true);
      Circuit c(b);
      build(c, part_id, d, Secret{});
      const auto &pd = b.values().pub_digits;
      return Ints(pd.begin(), pd.end());
    };
    if (NP != 0) {
      if (hashes()) {
        pubd = A.pub(Subfield{}, "pk.wires", Shape{NP, L}, depends_on(pk_h),
                     computes("sqisign-public-wires", {rx.w, size_t(part)}),
                     public_wires)
                   .cache();
      } else {
        pk_a = A.pub_bytes("pk", kPkBytes);
        pubd = A.pub(Subfield{}, "pk.wires", Shape{NP, L}, depends_on(pk_a),
                     computes("sqisign-public-wires", {rx.w, size_t(part)}),
                     public_wires)
                   .cache();
      }
    }
    if constexpr (kNative) {
      arithmetic = std::make_unique<Native>(A, tape, pubd);
    } else {
      arithmetic = std::make_unique<Emulated<AF>>(A, tape, plan, "r1cs",
                                                  NP != 0 ? &pubd : nullptr);
      arithmetic->register_amplifier(sys, "r1cs.rho");
    }
    if (!hashes()) return;
    auto &h = *hp;

    // A(E_com)'s encoding: 41 bytes of each coordinate's canonical integer.
    com_a = A.priv(Bit{}, "com.bits", Shape{2 * kFpBits});
    {
      std::vector<size_t> idx(2 * kFpBits);
      for (size_t k = 0; k < 2; ++k)
        for (size_t i = 0; i < kFpBits; ++i)
          idx[k * kFpBits + i] = lay.com_bits + k * rx.bits() + i;
      assert_zero(Expr<AF>(arithmetic->bits).reindex(idx) - Expr<AF>(com_a),
                  "com.bits.def")
          .pin(Placement::kCircuit);
    }
    const auto com_h = com_a.to(h, "com.bits");

    const auto prefix =
        h.pub(Bit{}, "hash.prefix", 8 * kPrefixBytes, depends_on(pk_h),
              computes("sqisign-hash-prefix", {kPrefixBytes}),
              [ph](const std::vector<uint8_t> &keyb) {
                const PublicData d = PublicData::of(keyb);
                if (!d.ok)
                  throw StatementRefused(
                      "sqisign: the reference rejects the key");
                sigpop::ByteVec in = {'S', 'Q', 'I'};
                in.insert(in.end(), d.pk_bytes.begin(), d.pk_bytes.end());
                return sigpop::byte_bits(*ph, in);
              });
    const auto keccak = keccak_batch(h, "keccak");
    Ref<HF, Bit, Committed> digest;
    if (mode == Message::kPublic) {
      msg = h.pub_bytes("msg", msg_bytes);
      const auto msg_bits =
          h.pub(Bit{}, "msg.bits", 8 * msg_bytes, depends_on(msg),
                computes("bytes-bits", {msg_bytes}),
                [ph](const std::vector<uint8_t> &mb) {
                  return sigpop::byte_bits(*ph, mb);
                });
      digest = shake256(keccak, "hash", sponge_input(prefix, com_h, msg_bits),
                        kChallengeBytes)
                   .out;
    } else {
      layout =
          lib::message::shake256_layout(kPrefixBytes + kFp2Bytes, msg_bytes);
      x = h.priv(Bit{}, "msg", 8 * layout.part);
      flags = h.priv(Bit{}, "msg.in_message", layout.buffer());
      digest = lib::message::shake256_message(
          keccak, "hash", layout, sponge_input(prefix, com_h, x), flags,
          kChallengeBytes);
    }
    // The hash is the challenge that the ladder read.
    const auto chall_a = digest.to(A, "chall");
    {
      std::vector<size_t> idx(kChallengeBits);
      for (size_t i = 0; i < kChallengeBits; ++i) idx[i] = lay.chall_bits + i;
      assert_zero(Expr<AF>(arithmetic->bits).reindex(idx) - Expr<AF>(chall_a),
                  "chall.def")
          .pin(Placement::kCircuit);
    }
  }

  Assignment statement(const sigpop::ByteVec &key,
                       const sigpop::ByteVec &message) const {
    Assignment st;
    if (hashes()) {
      st.set(pk_h, key);
    } else if (tape->pubs != 0) {
      st.set(pk_a, key);
    }
    if (hashes() && mode == Message::kPublic) {
      if (message.size() != msg_bytes)
        throw std::runtime_error("sqisign: the public message's length");
      st.set(msg, message);
    }
    return st;
  }

  // The assignment of the signature SIG of MESSAGE under KEY. A signature
  // the host verifier rejects has no witness: with ALLOW_REJECTED the
  // values the program computes from it are assigned anyway (the negative
  // tests' cheating prover), and otherwise the call throws. A signature
  // the host verifier accepts outside the relation's completeness subset
  // (the file comment) throws.
  Assignment witness(const sigpop::ByteVec &key, const sigpop::ByteVec &message,
                     const sigpop::ByteVec &sig,
                     bool allow_rejected = false) const {
    if (key.size() != kPkBytes || sig.size() != kSigBytes)
      throw std::runtime_error("sqisign: the key's or the signature's length");
    const PublicData pub = PublicData::of(key);
    if (!pub.ok) throw std::runtime_error("sqisign: the reference rejects the key");
    const Signature s = signature_from_bytes(sig.data());
    Transcript t;
    const bool ok =
        protocols_verify(s, public_key_from_bytes(key.data()), message, &t);
    if (!ok && !allow_rejected)
      throw std::runtime_error("sqisign: the host verifier rejects");
    if (part == Part::kFull) {
      // The encoding is the witness's own: canonical, entries below 2^198.
      Fp2 a;
      bool own = fp2_decode(a, sig.data());
      for (size_t i = 0; i < 2; ++i)
        for (size_t j = 0; j < 2; ++j)
          own = own && s.mat[i][j].less(Scalar::pow2(kResponseTorsion));
      if (!own)
        throw std::runtime_error("sqisign: not a canonical encoding");
    }
    r1cs::Builder b(true, radix, false);
    Circuit c(b);
    const Layout l = build(c, part, pub, Secret::of(s, t));
    if (ok && l.outside)
      throw std::runtime_error(
          "sqisign: a signature outside the relation's completeness subset");
    if (b.first_failure() >= 0 && (ok || !allow_rejected))
      throw std::runtime_error("sqisign: the assignment fails a constraint");
    Assignment w;
    arithmetic->assign(w, env.af, b.values());
    if (!hashes()) return w;
    const HF &hf = env.hf;
    const AF &af = env.af;
    std::vector<AE> cb(2 * kFpBits);
    for (size_t k = 0; k < 2; ++k)
      for (size_t i = 0; i < kFpBits; ++i)
        cb[k * kFpBits + i] =
            b.values().bits[l.com_bits + k * radix.bits() + i] ? af.one()
                                                               : af.zero();
    w.set(com_a, cb);
    if (mode == Message::kHidden) {
      if (message.size() > msg_bytes)
        throw std::runtime_error("sqisign: a message beyond the maximum");
      w.set(x, sigpop::byte_bits(
                   hf, lib::message::shake256_part(layout, message)));
      w.set(flags, lib::message::length_flags(hf, layout.buffer(),
                                              layout.head + message.size()));
    }
    return w;
  }
};

// The proof of possession: Core at Part::kFull, with the witness the
// harness of sigpop/bench.h asks for. A signature that the host verifier
// rejects yields the assignment its values give, which satisfies no tape
// (the prover's own check refuses it; the harness's cheating prover sends
// it to the verifier).
template <class P, bool kNative = true>
struct Pop : Core<P, kNative> {
  using Assignment = typename Core<P, kNative>::Assignment;
  Pop(Message mode, size_t msg_bytes)
      : Core<P, kNative>(Part::kFull, mode, msg_bytes,
                         r1cs::PlanOptions{1024, 2560},
                         r1cs::Radix::of(kNative ? Native::kWidth : 14)) {}
  Assignment witness_for(const sigpop::ByteVec &key,
                         const sigpop::ByteVec &message,
                         const sigpop::ByteVec &sig) const {
    return this->witness(key, message, sig, true);
  }
};

}  // namespace proofs::gordiehowe::examples::sqisign

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_SQISIGN_H_
