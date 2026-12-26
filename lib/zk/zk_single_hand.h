// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The verifier's rows of the masked single-hand sumcheck
// (sumcheck/single_hand.h): the checks the sumcheck verifier applies to the
// transcript, as linear constraints on the committed pads.
//
// The running claim is an expression affine in the pads,
// known + sum coef * pad. Per layer, with the round messages (m0, m1) =
// (c0 - s0, c1 - s1), the cross message d and the terminal messages m_A,
// m_B:
//
//   round      claim <- z^2 claim + (1 - z^2) (m0 + s0) + z (m1 + s1)
//   terminal   claim + r (d + p_D) + r^2 p_AB - m_A m_B = 0   (the row)
//   next       claim = (m_A + alpha m_B) - r p_A - alpha r p_B
//
// and after the last layer the input row
//
//   sum_i weights[i] X[i] + r p_A + alpha r p_B = m_A + alpha m_B.
//
// Every row is linear in the pads: the terminal's product m_A m_B is of
// sent values, and p_AB enters with the public coefficient r^2. The rows
// are over the pads at witness index PI on (the first pad of layer 0), in
// the layout of SingleHand: layer after layer.

#ifndef PRIVACY_PROOFS_ZK_LIB_ZK_ZK_SINGLE_HAND_H_
#define PRIVACY_PROOFS_ZK_LIB_ZK_ZK_SINGLE_HAND_H_

#include <cstddef>
#include <utility>
#include <vector>

#include "algebra/mul_batch.h"
#include "ligero/ligero_param.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "sumcheck/single_hand.h"
#include "util/panic.h"

namespace proofs {

template <class Field>
class ZkSingleHand {
 public:
  using Elt = typename Field::Elt;
  using Llc = LigeroLinearConstraint<Field>;
  using SH = SingleHand<Field>;

  // The input claim the layers end with:
  //   sum_i weights[i] X[i] + sum pads.second * W[pads.first] = known,
  // X the circuit's inputs (public ones included).
  // The weights (InputWeights) are AUX's when the rows were built on the
  // prover's own weights (constraints), read in place.
  struct InputClaim {
    InputWeights<Field> weights;
    const InputWeights<Field> *aux = nullptr;
    std::vector<std::pair<size_t, Elt>> pads;
    Elt known;
    const InputWeights<Field> &input_weights() const {
      return aux != nullptr ? *aux : weights;
    }
  };

  // The layer rows on the messages MSG, appended to (A, B) as rows CI on
  // (advanced), and the input claim. AUX: the prover's input weights
  // (SingleHand::prove), with which the replay computes none. WORK: the
  // replay's working vectors, when the caller keeps them.
  template <class Hash>
  static InputClaim constraints(const Circuit<Field> &c,
                                const typename SH::Index &ix, const Elt *msg,
                                const InputWeights<Field> *aux,
                                std::vector<Llc> &a, std::vector<Elt> &b,
                                BasicTranscript<Hash> &ts, size_t pi,
                                const Field &F, size_t &ci,
                                typename SH::Work *work = nullptr,
                                IssuedRounds *cut = nullptr) {
    std::vector<typename SH::LayerChallenges> ch;
    InputClaim in;
    in.aux = aux;
    SH::replay(c, ix, msg, ts, ch, aux != nullptr ? nullptr : &in.weights, F,
               work, cut);
    // The claim: zero on the circuit's outputs. Its pad terms: pad
    // TERM_PAD[i] with coefficient TERM_COEF[i], apart so that a round
    // scales the coefficients in one batch (algebra/mul_batch.h).
    Elt known = F.zero();
    std::vector<size_t> term_pad;
    std::vector<Elt> term_coef;
    size_t at = 0;
    for (size_t ly = 0; ly < c.nl; ++ly) {
      const size_t logw = c.l[ly].logw;
      const auto &lc = ch[ly];
      for (size_t j = 0; j < logw; ++j) {
        const Elt &z = lc.z[j];
        const Elt z2 = F.mulf(z, z);
        const Elt k0 = F.subf(F.one(), z2);
        F.mul(known, z2);
        scale_batch(F, term_coef.data(), z2, term_coef.size());
        F.add(known, F.mulf(k0, msg[at]));
        F.add(known, F.mulf(z, msg[at + 1]));
        term_pad.push_back(pi + 2 * j);
        term_coef.push_back(k0);
        term_pad.push_back(pi + 2 * j + 1);
        term_coef.push_back(z);
        at += 2;
      }
      const Elt &d = msg[at], &ma = msg[at + 1], &mb = msg[at + 2];
      at += 3;
      // sum coef pad + r p_D + r^2 p_AB = m_A m_B - r d - known.
      for (size_t i = 0; i < term_pad.size(); ++i)
        a.push_back(Llc{ci, term_pad[i], term_coef[i]});
      a.push_back(Llc{ci, pi + SH::pad_d(logw), lc.r});
      a.push_back(Llc{ci, pi + SH::pad_ab(logw), F.mulf(lc.r, lc.r)});
      b.push_back(F.subf(F.subf(F.mulf(ma, mb), F.mulf(lc.r, d)), known));
      ++ci;
      // The next claim.
      known = F.addf(ma, F.mulf(lc.alpha, mb));
      term_pad.assign({pi + SH::pad_a(logw), pi + SH::pad_b(logw)});
      term_coef.assign({F.negf(lc.r), F.negf(F.mulf(lc.alpha, lc.r))});
      pi += SH::pads(logw);
    }
    in.known = known;
    for (size_t i = 0; i < term_pad.size(); ++i)
      in.pads.push_back({term_pad[i], F.negf(term_coef[i])});
    return in;
  }
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_ZK_ZK_SINGLE_HAND_H_
