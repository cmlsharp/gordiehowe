// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the SQIsign verification programs (circuit.h) as one tape,
// on the host: what both parties compute from the public key
// (PublicData), what the prover supplies (Secret) and the tape's layout
// (Layout). sqisign.h states which relation the tape of each Part proves.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_PROGRAM_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_PROGRAM_H_

#include <cstddef>
#include <cstdint>
#include <vector>

#include "gordiehowe/examples/sqisign/circuit.h"

namespace proofs::gordiehowe::examples::sqisign {

// What verification computes from the public key alone: the curve, the
// basis of E_pk[2^130] its hint names, and the doublings of the basis
// point Q that ec_ladder3pt performs whatever the challenge.
struct PublicData {
  // Whether the reference can accept a signature under the key: A is not
  // +-2 and the basis's difference point has no zero coordinate.
  bool ok = false;
  Fp2 A, a24;
  Point P, PmQ;
  std::vector<Fp2> sum, dif;  // x + z and x - z of [2^i]Q, i < 128
  ByteVec pk_bytes;           // public_key_to_bytes

  static PublicData of(const ByteVec &pk) {
    PublicData d;
    d.sum.resize(kChallengeBits);
    d.dif.resize(kChallengeBits);
    d.pk_bytes.assign(kPkBytes, 0);
    if (pk.size() != kPkBytes) return d;
    PublicKey key = public_key_from_bytes(pk.data());
    d.pk_bytes = public_key_to_bytes(key);
    if (!ec_curve_verify_A(key.curve.A)) return d;
    Basis basis;
    ec_curve_to_basis_2f_from_hint(basis, key.curve, int(kChallengeLength),
                                   key.hint_pk);
    d.A = key.curve.A;
    d.a24 = key.curve.A24.x;
    d.P = basis.P;
    d.PmQ = basis.PmQ;
    if (!fp2_is_one(key.curve.A24.z) || ec_has_zero_coordinate(basis.PmQ))
      return d;
    Point X0 = basis.Q;
    for (size_t i = 0; i < kChallengeBits; ++i) {
      d.sum[i] = fp2_add(X0.x, X0.z);
      d.dif[i] = fp2_sub(X0.x, X0.z);
      Point R, S;
      ec_xDBLADD(R, S, X0, X0, X0, key.curve.A24);
      X0 = R;
    }
    d.ok = true;
    return d;
  }
};

// The prover's inputs: the challenge, the auxiliary curve's coefficient
// and the kernel of the two-dimensional isogeny, ((R, P_aux), (S, Q_aux))
// as the reference computes it (the images of the basis of E_chall under
// the signature's matrix, and the basis of E_aux).
struct Secret {
  Scalar chall;
  Fp2 A_aux;
  Point R, S, P_aux, Q_aux;
  // The challenge curve, read only by the parts that do not compute it.
  Fp2 A_chall;
  // The rest of the signature, read by Part::kFull (which reads no point
  // above): the matrix in the order 00, 01, 10, 11 and the hints.
  Scalar mat[4];
  uint8_t hint_aux = 0, hint_chall = 0;

  static Secret of(const Signature &sig, const Transcript &t) {
    return {sig.chall_coeff, sig.E_aux_A, t.R,           t.S,
            t.B_aux_can.P,   t.B_aux_can.Q, t.E_chall.A,
            {sig.mat[0][0], sig.mat[0][1], sig.mat[1][0], sig.mat[1][1]},
            sig.hint_aux,    sig.hint_chall};
  }
};

// The parts of verification a tape covers (for the measurements of parts;
// kCore is all of them).
enum class Part {
  kLadder,     // the challenge kernel P + [chall] Q
  kChallenge,  // and the 2^130-isogeny: E_chall
  kGluing,     // the gluing isogeny from free inputs
  kThetaSteps, // the gluing and eight (2, 2)-steps
  kTheta,      // the whole two-dimensional chain from free inputs: E_com
  kCore,       // kChallenge, then kTheta from E_chall: E_com and its bits
  kFull,       // kCore with the kernel computed from the signature
};

// Where a tape's interface lies.
struct Layout {
  uint32_t chall_bits = 0;  // the first of the 128 challenge bits
  bool has_com = false;
  uint32_t com_bits = 0;    // the first bit of A(E_com): re then im, w L each
  // The honest values of the outputs (with a witness).
  Fp2 A_chall, A_com;
  // With a witness: the signature lies outside the subset the relation is
  // complete on (sqisign.h), and the assignment satisfies no tape.
  bool outside = false;
};

inline CPoint wire_point(Circuit &c, const Point &P) {
  return {c.wire(P.x), c.wire(P.z)};
}

inline Layout build(Circuit &c, Part part, const PublicData &pub,
                    const Secret &sec) {
  Layout lay;
  r1cs::Builder &b = c.builder();
  const bool chall_part = part == Part::kLadder || part == Part::kChallenge ||
                          part == Part::kCore || part == Part::kFull;
  CCurve E_chall;
  if (chall_part) {
    const Fe2 A = c.pub(pub.A), a24 = c.pub(pub.a24);
    const CPoint P = {c.pub(pub.P.x), c.pub(pub.P.z)};
    const CPoint PmQ = {c.pub(pub.PmQ.x), c.pub(pub.PmQ.z)};
    std::vector<Fe2> sum, dif;
    for (size_t i = 0; i < kChallengeBits; ++i) {
      sum.push_back(c.pub(pub.sum[i]));
      dif.push_back(c.pub(pub.dif[i]));
    }
    lay.chall_bits = uint32_t(b.tape().bits);
    std::vector<Bt> bits;
    for (size_t i = 0; i < kChallengeBits; ++i)
      bits.push_back(c.bit(sec.chall.bit(i)));
    const CPoint kernel = c_ladder3pt(c, bits, P, PmQ, sum, dif);
    if (part == Part::kLadder) return lay;
    E_chall = c_isogeny_2chain(c, kernel, A, a24, int(kChallengeLength));
    lay.A_chall = Circuit::val(E_chall.A);
    if (part == Part::kChallenge) return lay;
  } else {
    // A free curve for the measurements of the two-dimensional parts.
    E_chall.A = c.wire(sec.A_chall);
    E_chall.a24 =
        c.wire(fp2_half(fp2_half(fp2_add_one(fp2_add_one(sec.A_chall)))));
  }
  // The auxiliary curve: A is not +-2 (ec_curve_verify_A), a24 = (A + 2)/4.
  CCurve E_aux;
  E_aux.A = c.wire(sec.A_aux);
  c.inv(c.sub(c.sqr(E_aux.A), Circuit::constant2(4)));
  E_aux.a24 = c.wire(fp2_half(fp2_half(fp2_add_one(fp2_add_one(sec.A_aux)))));
  c.assert_zero(c.sub(Circuit::scale(E_aux.a24, 4),
                      c.add(E_aux.A, Circuit::constant2(2))));
  CPoint R, S, Pa, Qa;
  if (part == Part::kFull) {
    // The signature's remaining fields, and the kernel from them.
    Zn mat[4];
    c_matrix(c, sec.mat, mat, lay.outside);
    std::vector<Bt> hint_aux, hint_chall;
    for (unsigned k = 0; k < 8; ++k)
      hint_aux.push_back(c.bit((sec.hint_aux >> k) & 1));
    for (unsigned k = 0; k < 8; ++k)
      hint_chall.push_back(c.bit((sec.hint_chall >> k) & 1));
    const CBasis Bc = c_basis_from_hint(c, E_chall, hint_chall,
                                        int(kResponseTorsion), lay.outside);
    const CBasis Ba = c_basis_from_hint(c, E_aux, hint_aux,
                                        int(kResponseTorsion), lay.outside);
    R = c_biscalar(c, Bc, mat[0], mat[2], E_chall.a24, lay.outside);
    S = c_biscalar(c, Bc, mat[1], mat[3], E_chall.a24, lay.outside);
    Pa = Ba.P;
    Qa = Ba.Q;
  } else {
    R = wire_point(c, sec.R);
    S = wire_point(c, sec.S);
    Pa = wire_point(c, sec.P_aux);
    Qa = wire_point(c, sec.Q_aux);
  }
  const unsigned steps =
      part == Part::kGluing ? 1 : part == Part::kThetaSteps ? 8 : 0;
  const CCurve E_com = c_theta_chain(c, unsigned(kResponseBits), E_chall, E_aux,
                                     {R, Pa}, {S, Qa}, steps);
  if (steps != 0) return lay;
  lay.A_com = Circuit::val(E_com.A);
  // The bits of A(E_com)'s canonical integers.
  const r1cs::Radix &rx = b.radix();
  lay.has_com = true;
  lay.com_bits = uint32_t(b.tape().bits);
  for (const Fe *x : {&E_com.A.re, &E_com.A.im}) {
    const Limbs v = fp::canonical(x->v);
    const uint32_t first = uint32_t(b.tape().bits);
    for (size_t i = 0; i < rx.bits(); ++i)
      b.bit(b.witness() && ((v[i / 64] >> (i % 64)) & 1));
    b.tie_bits(x->lc, first);
  }
  return lay;
}

}  // namespace proofs::gordiehowe::examples::sqisign

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_PROGRAM_H_
