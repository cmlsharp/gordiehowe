// Copyright 2026 Google LLC.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
// Modified 2026 by Chad Sharp and Paul Grubbs: Hash-templated transcript helpers, LDT challenge draw of ldt_reps * nldt elements, point-budget extension for constraint challenges, the polynomial opening test's batching challenge and the evaluation test's gamma

#ifndef PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_TRANSCRIPT_H_
#define PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_TRANSCRIPT_H_

#include <stddef.h>

#include <array>

#include "ligero/ligero_param.h"
#include "random/transcript.h"

namespace proofs {
template <class Field>
class LigeroTranscript {
 public:
  using Elt = typename Field::Elt;

  template <class Hash>
  static void write_commitment(const LigeroCommitment<Field, Hash>& commitment,
                               BasicTranscript<Hash>& ts) {
    ts.write(commitment.root.data, commitment.root.kLength);
  }

  // The low-degree challenges: LDT_REPS x NLDT elements, repetition-major,
  // in one draw (one verifier message).
  template <class Hash>
  static void gen_uldt(Elt u[/*ldt_reps, nldt*/],
                       const LigeroParam<Field, Hash>& p,
                       BasicTranscript<Hash>& ts, const Field& F) {
    ts.elt(u, p.mode.ldt_reps * p.nldt, F);
  }

  // The polynomial opening test's batching challenge (LigeroMasking::
  // kPolynomial): per repetition and batched row, the POLY_S + 1
  // coefficients of the row's polynomial in Y, constant term first;
  // repetition-major, in one draw (one verifier message).  The point grows
  // with the rows.
  template <class Hash>
  static void gen_batch(Elt b[/*ldt_reps, nldt, poly_s + 1*/],
                        const LigeroParam<Field, Hash>& p,
                        BasicTranscript<Hash>& ts, const Field& F) {
    const size_t n = p.mode.ldt_reps * p.nldt * (p.mode.poly_s + 1);
    ts.extend_point_budget_for(n, F);
    ts.elt(b, n, F);
  }

  // The evaluation test's gamma (LigeroMode::poly_evaluation): one element
  // of the field per witness row (LigeroParam::ngamma), each drawn on its
  // own (never from the subfield, never as powers of one element).  It
  // opens the challenge point that alphal continues, so the two are one
  // verifier message; the point grows with the rows.  The caller draws it
  // after the response H of the commit round is absorbed.  Nothing without
  // the evaluation test.
  template <class Hash>
  static void gen_gamma(Elt gamma[/*ngamma*/], const LigeroParam<Field, Hash>& p,
                        BasicTranscript<Hash>& ts, const Field& F) {
    if (p.ngamma() > 0) {
      ts.extend_point_budget_for(p.ngamma(), F);
      ts.elt(gamma, p.ngamma(), F);
    }
  }

  // One scalar challenge of the evaluation test (rho, or a round's r_j):
  // one element of the whole field, a challenge point of its own after the
  // prover's message before it.
  template <class Hash>
  static void gen_eval_scalar(Elt& x, BasicTranscript<Hash>& ts,
                              const Field& F) {
    ts.elt(&x, 1, F);
  }

  // A challenge uniform in K without 1, by rejection, as 1 + d for d the
  // first nonzero element of RNG's draws: one whole field draw (rng.elt)
  // per attempt, on consecutive bytes of RNG's stream, which for a
  // transcript is one challenge point (no write falls between the
  // attempts).  The attempts are bounded by the stream's bound (random/
  // transcript.h's BoundedStream; a transcript's challenge point has its
  // stream budget, k + kFSStreamExtraBytes bytes with the point's grants):
  // the read that passes it marks the stream exhausted, the sampler stops
  // drawing, and the proof is then refused by the prover and rejected by
  // the verifier, whatever the element returned.  There is no fallback
  // element: an exhausted sampler's value decides nothing.
  static Elt outside_one(RandomEngine& rng, const Field& F) {
    Elt d = rng.elt(F);
    while (d == F.zero() && !stream_bound_exhausted(rng)) d = rng.elt(F);
    return F.addf(d, F.one());
  }

  // The evaluation test's first round challenge.  RESTRICTED (the cube is
  // no power of two): uniform in K without 1 (outside_one, on the round's
  // challenge point); otherwise uniform in K.
  template <class Hash>
  static void gen_eval_first(Elt& x, bool restricted,
                             BasicTranscript<Hash>& ts, const Field& F) {
    if (!restricted) {
      ts.elt(&x, 1, F);
    } else {
      x = outside_one(ts, F);
    }
    // The test seam: the challenge 1, on both sides.
    if (eval_first_is_one()) x = F.one();
  }
  // A test seam (false but in a test that sets it): the first round's
  // challenge of the evaluation test is 1 for the prover and the verifier.
  static bool& eval_first_is_one() {
    static bool forced = false;
    return forced;
  }

  // The stream bytes granted to the constraint point (the challenge point
  // of the linear test) of parameters P with NL linear rows, as the
  // generators below grant them, all on that one point: the evaluation
  // test's gamma (gen_gamma), alphal (gen_alphal), alphaq (gen_alphaq, but
  // under the evaluation test, which draws none) and, under the published
  // opening, uquad (gen_uquad). The verifier checks its point's
  // grant against it, and the compiler exports it (DomainPlan::
  // constraint_grant).
  template <class Hash>
  static size_t constraint_grant(const LigeroParam<Field, Hash>& p, size_t nl) {
    size_t n = nl;
    if (p.mode.evaluation()) {
      n += p.ngamma();
    } else if (p.mode.polynomial()) {
      n += 3 * p.nq;
    } else {
      n += 3 * p.nq + p.nqtriples;
    }
    return 4 * n * Field::kBytes;
  }

  template <class Hash>
  static void gen_alphal(size_t nl, Elt alpha[/*nl*/],
                         BasicTranscript<Hash>& ts, const Field& F) {
    if (nl > 0) {
      // One challenge per linear row: the point grows with the rows.
      ts.extend_point_budget_for(nl, F);
      ts.elt(alpha, nl, F);
    }
  }

  template <class Hash>
  static void gen_alphaq(std::array<Elt, 3> alpha[/*nq*/],
                         const LigeroParam<Field, Hash>& p,
                         BasicTranscript<Hash>& ts, const Field& F) {
    if (p.nq > 0) {
      // Three challenges per quadratic constraint, from the linear test's
      // point: the point grows with them as with its rows.
      ts.extend_point_budget_for(3 * p.nq, F);
      ts.elt(&alpha[0][0], 3 * p.nq, F);
    }
  }

  template <class Hash>
  static void gen_uquad(Elt u[/*nqtriples*/],
                        const LigeroParam<Field, Hash>& p,
                        BasicTranscript<Hash>& ts, const Field& F) {
    if (p.nqtriples > 0) {
      // One challenge per row triple of the quadratic test, from the same
      // point as alphal and alphaq.
      ts.extend_point_budget_for(p.nqtriples, F);
      ts.elt(u, p.nqtriples, F);
    }
  }

  // Choose p.nreq distinct naturals in [0, p.block_enc - p.dblock)
  template <class Hash>
  static void gen_idx(size_t idx[/*p.nreq*/],
                      const LigeroParam<Field, Hash>& p,
                      BasicTranscript<Hash>& ts, const Field& F) {
    check(p.block_enc >= p.dblock, "p.block_enc >= p.dblock");
    check(p.block_enc - p.dblock >= p.nreq, "p.block_enc - p.dblock >= p.nreq");
    ts.choose(idx, p.block_enc - p.dblock, p.nreq);
  }
};
}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_TRANSCRIPT_H_
