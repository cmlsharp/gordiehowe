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
// Modified 2026 by Chad Sharp and Paul Grubbs: hash-generic verifier with list-radius low-degree test, subfield-row check and caller-supplied constraint accumulator, the polynomial opening test and its evaluation test, a trace of what the verification computed (LigeroTrace) with the Merkle check deferrable to the caller, H and E absorbed as SHA-256 segments (captured or deferred)

#ifndef PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_VERIFIER_H_
#define PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_VERIFIER_H_

#include <stddef.h>

#include <array>
#include <functional>
#include <iterator>
#include <memory>
#include <vector>

#include "algebra/blas.h"
#include "ligero/ligero_param.h"
#include "ligero/ligero_trace.h"
#include "ligero/ligero_transcript.h"
#include "merkle/merkle_commitment.h"
#include "random/transcript.h"
#include "util/crypto.h"
#include "util/parallel.h"
#include "util/prover_profile.h"

namespace proofs {
template <class Field, class InterpolatorFactory, class Hash = UpstreamHash>
class LigeroVerifier {
  using Elt = typename Field::Elt;
  // The phase timers (util/prover_profile.h) name each part
  // of verify() by the field's characteristic, bin.v.ligero.<part> or
  // odd.v.ligero.<part>. The parts are disjoint and cover verify(): the
  // transcript replay (transcript); the checks at the opened columns, which
  // are the Merkle paths (merkle), the subfield rows' entries (subfield),
  // the low-degree combination of the columns (ldt.columns), the masks
  // (masks), the linear test's combination of the columns (dot.columns)
  // and the quadratic test's (quad.columns); the linear constraints'
  // combination (rows) and its rows evaluated at the opened columns
  // (dot.encode); and the responses evaluated at the opened columns and
  // compared (ldt.response, dot.response, quad.response).
  static const char* key(const char* bin, const char* odd) {
    return Field::kCharacteristicTwo ? bin : odd;
  }

 public:
  static void receive_commitment(
      const LigeroCommitment<Field, Hash>& commitment,
      BasicTranscript<Hash>& ts) {
    // P -> V
    LigeroTranscript<Field>::write_commitment(commitment, ts);
  }

  // See LigeroProver::Accumulator -- the verifier applies the identical one.
  using Accumulator = std::function<void(Elt* A, const Elt* alphal)>;

  // List-radius Ligero: the commit round after the commitment, as
  // LigeroProver::ldt_commit.  Draws u_ldt (LDT_REPS x NLDT elements,
  // repetition-major) into U_LDT and absorbs the proof's y_ldt (LDT_REPS x
  // BLOCK elements); verify() then takes U_LDT.  TRACE, when set, receives
  // the batching challenge's point if it asks for it (LigeroTrace::
  // BatchSeedRecord).
  static void receive_ldt(const LigeroParam<Field, Hash>& p,
                          const LigeroProof<Field, Hash>& proof,
                          BasicTranscript<Hash>& ts, std::vector<Elt>& u_ldt,
                          const Field& F, LigeroTrace<Hash>* trace = nullptr) {
    check(p.mode.list_radius, "receive_ldt needs list-radius Ligero");
    if (p.mode.polynomial()) {
      // The polynomial opening test: V -> P the batching challenge (U_LDT
      // holds it), P -> V every repetition's H.  verify() rejects a proof
      // whose H is not LDT_REPS x (BLOCK + POLY_S) values.
      u_ldt.resize(p.mode.ldt_reps * p.nldt * (p.mode.poly_s + 1));
      // The batch's point, when the batch opens it: its key is the
      // transcript's digest now (get takes a copy).
      if (trace != nullptr && trace->options.batch_seed && !ts.point_open()) {
        auto& rec = trace->batch_seed.emplace();
        rec.key.resize(Hash::kDigestSize);
        ts.get(rec.key.data());
        const auto& seed = ts.seed();
        rec.seed.assign(std::begin(seed.bytes), std::end(seed.bytes));
      }
      LigeroTranscript<Field>::gen_batch(u_ldt.data(), p, ts, F);
      ts.write_segment(proof.y_ldt.data(), proof.y_ldt.size(), F,
                       response_segment(trace, 0));
      return;
    }
    check(proof.y_ldt.size() == p.mode.ldt_reps * p.ny_ldt,
          "receive_ldt: the proof's low-degree responses");
    u_ldt.resize(p.mode.ldt_reps * p.nldt);

    // V -> P
    LigeroTranscript<Field>::gen_uldt(u_ldt.data(), p, ts, F);

    // P -> V
    ts.write(&proof.y_ldt[0], 1, p.mode.ldt_reps * p.block, F);
  }

  // SUBFIELD_WROWS, if nonzero, makes subfield membership of the first
  // SUBFIELD_WROWS witness rows part of the statement: every opened entry of
  // those rows must lie in the subfield.  Without it, a subfield row is only a
  // serialization convenience and the prover may commit any field values
  // there.  With it, a row that is not a subfield codeword is caught unless
  // every opened column lands where it happens to take subfield values: the
  // evaluation domain lies in the subfield, so such a row agrees with a
  // subfield codeword on fewer than BLOCK positions (the subfield subcode of a
  // Reed-Solomon code over a subfield domain is Reed-Solomon over the
  // subfield).  Callers that rely on subfield values for soundness, such as
  // packed bits, must set it; everyone else leaves it zero.
  //
  // TRACE, when set, receives the records its options ask for and the
  // opened columns' Merkle opening (LigeroTrace); under MerkleCheck::kDefer
  // the opening is not authenticated here, and the verdict holds only once
  // trace->merkle holds.
  static bool verify(const char** why, const LigeroParam<Field, Hash>& p,
                     const LigeroCommitment<Field, Hash>& commitment,
                     const LigeroProof<Field, Hash>& proof,
                     BasicTranscript<Hash>& ts, size_t nl, size_t nllterm,
                     const LigeroLinearConstraint<Field> llterm[/*nllterm*/],
                     const Elt b[/*nl*/],
                     const LigeroQuadraticConstraint lqc[/*nq*/],
                     const InterpolatorFactory& interpolator, const Field& F,
                     const Accumulator* accum = nullptr,
                     size_t subfield_wrows = 0,
                     const std::vector<Elt>* u_ldt_received = nullptr,
                     LigeroTrace<Hash>* trace = nullptr,
                     parallel::Buffer<Elt>* a_buffer = nullptr) {
    if (why == nullptr) {
      return false;
    }
    // The positions' evaluation points are distinct (LigeroParam::
    // points_ok): parameters without it are refused, whatever the proof.
    if (!p.points_ok(F)) {
      *why = p.kPointsError;
      return false;
    }
    if (p.mode.polynomial()) {
      return verify_polynomial(why, p, commitment, proof, ts, nl, nllterm,
                               llterm, b, lqc, interpolator, F, accum,
                               subfield_wrows, u_ldt_received, trace);
    }
    auto transcript = std::make_unique<profiling::Scope>(
        key("bin.v.ligero.transcript", "odd.v.ligero.transcript"));
    // List-radius Ligero takes u_ldt from receive_ldt.
    if (p.mode.list_radius != (u_ldt_received != nullptr) ||
        (u_ldt_received != nullptr &&
         u_ldt_received->size() != p.mode.ldt_reps * p.nldt) ||
        proof.y_ldt.size() != p.mode.ldt_reps * p.block) {
      *why = "low-degree commit round missing or unexpected";
      return false;
    }

    std::vector<Elt> u_ldt(p.mode.ldt_reps * p.nldt);
    std::vector<Elt> alphal(nl);
    std::vector<std::array<Elt, 3>> alphaq(p.nq);
    std::vector<Elt> u_quad(p.nqtriples);
    std::vector<size_t> idx(p.nreq);

    // Replay the protocol first in order to compute all the
    // challenges.  In particular, we need IDX before we can do
    // anything useful.

    // The enclosing protocol has already bound the statement into ts.

    // V -> P
    if (u_ldt_received != nullptr) {
      u_ldt = *u_ldt_received;
    } else {
      LigeroTranscript<Field>::gen_uldt(&u_ldt[0], p, ts, F);
    }

    // V -> P
    LigeroTranscript<Field>::gen_alphal(nl, &alphal[0], ts, F);
    LigeroTranscript<Field>::gen_alphaq(&alphaq[0], p, ts, F);

    // V -> P
    LigeroTranscript<Field>::gen_uquad(&u_quad[0], p, ts, F);
    check(ts.point_grant() ==
              LigeroTranscript<Field>::constraint_grant(p, nl),
          "Ligero: the constraint point's grant");

    // P -> V (y_ldt is already absorbed with list-radius Ligero)
    if (u_ldt_received == nullptr) ts.write(&proof.y_ldt[0], 1, p.block, F);
    ts.write(&proof.y_dot[0], 1, p.dblock, F);
    ts.write(&proof.y_quad_0[0], 1, p.r, F);
    ts.write(&proof.y_quad_2[0], 1, p.dblock - p.block, F);

    // V -> P
    LigeroTranscript<Field>::gen_idx(&idx[0], p, ts, F);

    // The last challenge point: reject if any point overran its stream
    // budget.
    if (ts.exhausted()) {
      *why = "Fiat-Shamir challenge stream budget exceeded";
      return false;
    }

    transcript.reset();

    {
      profiling::Scope sc(key("bin.v.ligero.merkle", "odd.v.ligero.merkle"));
      if (!merkle_check(p, commitment, proof, &idx[0], F, trace)) {
        *why = "merkle_check failed";
        return false;
      }
    }

    {
      profiling::Scope sc(
          key("bin.v.ligero.subfield", "odd.v.ligero.subfield"));
      if (!subfield_check(p, proof, subfield_wrows, F)) {
        *why = "subfield_check failed";
        return false;
      }
    }

    if (!low_degree_check(p, proof, &idx[0], &u_ldt[0], interpolator, F)) {
      *why = "low_degree_check failed";
      return false;
    }

    // The masks at the opened columns: the IDOT and IQUAD rows, or the
    // recombined split pieces.
    std::vector<Elt> mask_dot(p.nreq), mask_quad(p.nreq);
    {
      profiling::Scope sc(key("bin.v.ligero.masks", "odd.v.ligero.masks"));
      open_masks(p, proof, &idx[0], &mask_dot[0], &mask_quad[0], interpolator,
                 F);
    }

    {
      // linear check
      // Written in full by inner_product_vector, which clears it first: a
      // parallel::Buffer, on whole huge pages when large. A_BUFFER, when
      // set, lends its storage (the caller's scratch): its old storage goes
      // back first when it is too small, so that the two never coexist.
      parallel::Buffer<Elt> own_A;
      parallel::Buffer<Elt>& A = a_buffer != nullptr ? *a_buffer : own_A;
      if (A.capacity() < p.nwqrow * p.w) parallel::Buffer<Elt>().swap(A);
      A.resize(p.nwqrow * p.w);

      {
        profiling::Scope sc(key("bin.v.ligero.rows", "odd.v.ligero.rows"));
        LigeroCommon<Field>::inner_product_vector(&A[0], p, nl, nllterm,
                                                  llterm, &alphal[0], lqc,
                                                  &alphaq[0], F);
        if (accum != nullptr) {
          // Nested in the rows phase; its key has no ".v." so that the
          // outermost verifier keys still add up (VerifyPhases.SumToTotal).
          profiling::Scope acc(key("bin.ligero_rows.accumulate",
                                    "odd.ligero_rows.accumulate"));
          (*accum)(&A[0], &alphal[0]);
        }
      }

      if (!dot_check(p, proof, &idx[0], &A[0], &mask_dot[0], interpolator,
                     F)) {
        *why = "dot_check failed";
        return false;
      }

      // check the putative value of the inner product
      profiling::Scope sc(
          key("bin.v.ligero.dot.response", "odd.v.ligero.dot.response"));
      Elt want_dot = Blas<Field>::dot(nl, b, 1, &alphal[0], 1, F);
      Elt proof_dot = Blas<Field>::dot1(p.w, &proof.y_dot[p.r], 1, F);
      if (want_dot != proof_dot) {
        *why = "wrong dot product";
        return false;
      }
    }

    if (!quadratic_check(p, proof, &idx[0], &u_quad[0], &mask_quad[0],
                         interpolator, F)) {
      *why = "quadratic_check failed";
      return false;
    }

    *why = "ok";
    return true;
  }

  // The polynomial opening test's Z at the positions [0, 2 BLOCK) from
  // the proof's sent values and the claimed inner product WANT_DOT
  // (<b, alphal>): zero at the blinding positions [0, R), the sent values
  // at [R, BLOCK - 1) and [BLOCK, 2 BLOCK), and at BLOCK - 1 the value that
  // makes the witness positions [R, BLOCK) sum to WANT_DOT.  So whatever
  // the proof holds, Z has degree < 2 BLOCK, vanishes at the blinding
  // positions and has the claimed sum.
  static std::vector<Elt> arithmetic_response(
      const LigeroParam<Field, Hash>& p,
      const LigeroProof<Field, Hash>& proof, const Elt& want_dot,
      const Field& F) {
    check(proof.y_dot.size() == 2 * p.block - p.r - 1,
          "arithmetic_response: the sent values of Z");
    std::vector<Elt> z(2 * p.block, F.zero());
    Elt last = want_dot;
    for (size_t j = 0; j + 1 < p.w; ++j) {
      z[p.r + j] = proof.y_dot[j];
      F.sub(last, proof.y_dot[j]);
    }
    z[p.block - 1] = last;
    Blas<Field>::copy(p.block, &z[p.block], 1, &proof.y_dot[p.w - 1], 1);
    return z;
  }

 private:
  // The polynomial opening test (LigeroMasking::kPolynomial; see
  // ligero_param.h).  BATCH is the batching challenge of receive_ldt.  The
  // proof's entries of the rows fstar and u are not read: the verifier
  // computes u's from Z (arithmetic_solve), then fstar's from H
  // (batch_solve), and checks the Merkle path of the completed columns.
  static bool verify_polynomial(
      const char** why, const LigeroParam<Field, Hash>& p,
      const LigeroCommitment<Field, Hash>& commitment,
      const LigeroProof<Field, Hash>& proof, BasicTranscript<Hash>& ts,
      size_t nl, size_t nllterm,
      const LigeroLinearConstraint<Field> llterm[/*nllterm*/],
      const Elt b[/*nl*/], const LigeroQuadraticConstraint lqc[/*nq*/],
      const InterpolatorFactory& interpolator, const Field& F,
      const Accumulator* accum, size_t subfield_wrows,
      const std::vector<Elt>* batch, LigeroTrace<Hash>* trace) {
    if (p.mode.evaluation())
      return verify_evaluation(why, p, commitment, proof, ts, nl, nllterm,
                               llterm, b, lqc, interpolator, F, accum,
                               subfield_wrows, batch, trace);
    auto transcript = std::make_unique<profiling::Scope>(
        key("bin.v.ligero.transcript", "odd.v.ligero.transcript"));
    const size_t reps = p.mode.ldt_reps, s1 = p.mode.poly_s + 1;
    // The shapes: each H has exactly BLOCK + POLY_S values, Z's sent part
    // exactly 2 BLOCK - R - 1 (so Z has 2 BLOCK), nothing else is sent, and
    // the opening has NREQ entries of each committed row.  The parameters'
    // dimensions are the ones its analysis reads.
    p.check_polynomial_masks();
    if (batch == nullptr || batch->size() != reps * p.nldt * s1 ||
        proof.y_ldt.size() != reps * (p.block + p.mode.poly_s) ||
        proof.y_dot.size() != 2 * p.block - p.r - 1 ||
        !proof.y_quad_0.empty() || !proof.y_quad_2.empty() ||
        proof.req.size() != p.nrow * p.nreq ||
        proof.merkle.nonce.size() != p.nreq) {
      *why = "polynomial test: a response of the wrong length";
      return false;
    }

    std::vector<Elt> alphal(nl);
    std::vector<std::array<Elt, 3>> alphaq(p.nq);
    std::vector<size_t> idx(p.nreq);

    polynomial_challenges(p, proof, ts, nl, alphal.data(), alphaq.data(),
                          idx.data(), F);

    // The last challenge point: reject if any point overran its stream
    // budget.
    if (ts.exhausted()) {
      *why = "Fiat-Shamir challenge stream budget exceeded";
      return false;
    }
    transcript.reset();

    // The sent entries of the subfield rows, before anything is computed
    // from them.
    {
      profiling::Scope sc(
          key("bin.v.ligero.subfield", "odd.v.ligero.subfield"));
      if (!subfield_check(p, proof, subfield_wrows, F)) {
        *why = "subfield_check failed";
        return false;
      }
    }

    // The tableau's public tables; the points Y, V and z_R at the opened
    // leaves (YOPEN, VOPEN, ZOPEN); and the batched rows' entries at the
    // opened leaves, row-major [nldt][nreq]: u (computed below), then the
    // sent rows m, the witness, left and right rows, then each triple's
    // output row, the product of its left and right entries.
    std::shared_ptr<const LigeroPolynomialTables<Field>> tab;
    std::vector<Elt> yopen(p.nreq), vopen(p.nreq), zopen(p.nreq);
    parallel::Buffer<Elt> all_rows(p.nldt * p.nreq, F.zero());
    Elt* const rows = all_rows.data();
    {
      profiling::Scope sc(key("bin.v.ligero.masks", "odd.v.ligero.masks"));
      tab = LigeroCommon<Field>::polynomial_tables(p, interpolator, F);
      for (size_t j = 0; j < p.nreq; ++j) {
        const size_t pos = p.dblock + idx[j];
        yopen[j] = tab->y[pos];
        vopen[j] = tab->v[pos];
        zopen[j] = tab->zr[pos];
      }
      const size_t committed = 2 + p.nwrow + 2 * p.nqtriples;
      Blas<Field>::copy((committed - 1) * p.nreq, &rows[p.nreq], 1,
                        &proof.req_at(p.im, 0), 1);
      for (size_t i = 0; i < p.nqtriples; ++i)
        for (size_t j = 0; j < p.nreq; ++j)
          rows[(committed + i) * p.nreq + j] =
              F.mulf(proof.req_at(p.iq + i, j),
                     proof.req_at(p.iq + p.nqtriples + i, j));
    }

    // u at the opened leaves, from Z.
    {
      // Written in full by inner_product_vector, which clears it first: a
      // parallel::Buffer, on whole huge pages when large.
      parallel::Buffer<Elt> A(p.nwqrow * p.w);
      {
        profiling::Scope sc(key("bin.v.ligero.rows", "odd.v.ligero.rows"));
        LigeroCommon<Field>::inner_product_vector(&A[0], p, nl, nllterm,
                                                  llterm, &alphal[0], lqc,
                                                  &alphaq[0], F);
        if (accum != nullptr) {
          // Nested in the rows phase; its key has no ".v." so that the
          // outermost verifier keys still add up (VerifyPhases.SumToTotal).
          profiling::Scope acc(key("bin.ligero_rows.accumulate",
                                    "odd.ligero_rows.accumulate"));
          (*accum)(&A[0], &alphal[0]);
        }
      }
      const Elt want_dot = Blas<Field>::dot(nl, b, 1, &alphal[0], 1, F);
      if (!arithmetic_solve(&rows[0], p, proof, &idx[0], &A[0], rows,
                            want_dot, vopen, zopen, interpolator, F)) {
        *why = "polynomial test: V vanishes at an opened leaf";
        return false;
      }
    }

    // The opened columns as the tree holds them: the sent entries, u, and
    // each repetition's fstar from its H.
    parallel::Buffer<Elt> req(proof.req.begin(), proof.req.end());
    Blas<Field>::copy(p.nreq, &req[p.iu * p.nreq], 1, &rows[0], 1);
    batch_solve(&req[p.ildt * p.nreq], p, proof, &idx[0], batch->data(),
                all_rows.data(), *tab, yopen, vopen, interpolator, F);

    {
      profiling::Scope sc(key("bin.v.ligero.merkle", "odd.v.ligero.merkle"));
      if (!merkle_check(p, commitment, req.data(), proof.merkle, &idx[0],
                        F, trace)) {
        *why = "merkle_check failed";
        return false;
      }
    }

    *why = "ok";
    return true;
  }

 public:
  // The polynomial opening test's challenges and the responses' writes
  // after the commit round (receive_ldt, which absorbed H), on TS: V -> P
  // in one message ALPHAL and ALPHAQ; P -> V the proof's Z; V -> P the
  // leaves IDX.  So IDX is a function of the transcript through Z.
  static void polynomial_challenges(const LigeroParam<Field, Hash>& p,
                                    const LigeroProof<Field, Hash>& proof,
                                    BasicTranscript<Hash>& ts, size_t nl,
                                    Elt alphal[/*nl*/],
                                    std::array<Elt, 3> alphaq[/*nq*/],
                                    size_t idx[/*nreq*/], const Field& F) {
    // V -> P
    LigeroTranscript<Field>::gen_alphal(nl, alphal, ts, F);
    LigeroTranscript<Field>::gen_alphaq(alphaq, p, ts, F);
    check(ts.point_grant() ==
              LigeroTranscript<Field>::constraint_grant(p, nl),
          "Ligero: the constraint point's grant");

    // P -> V
    ts.write(&proof.y_dot[0], 1, p.ny_dot, F);

    // V -> P
    LigeroTranscript<Field>::gen_idx(idx, p, ts, F);
  }

  // The evaluation test's challenges (LigeroMode::poly_evaluation).
  struct EvaluationChallenges {
    std::vector<Elt> alphal;  // [nl]
    Elt rho;
    std::vector<Elt> r;       // [nk], the high bit's first
    std::vector<Elt> gamma;   // [ngamma], one per witness row
    std::vector<size_t> idx;  // [nreq]
    // Whether the column round's grind passed (true without one).
    bool ground = true;
  };

  // The evaluation test's challenges and the responses' writes after the
  // commit round (receive_ldt, which absorbed H), on TS, in the protocol's
  // order: V -> P gamma and alphal (one message, after H); P -> V sigma;
  // V -> P rho; per round P -> V its two coefficients, V -> P r_j (the
  // first from K without 1 when the cube is no power of two); P -> V E;
  // V -> P the leaves.  So gamma is a function of the transcript through
  // H, rho through sigma, r_j through round j's coefficients, and the
  // leaves through every round message and E; no verifier message follows
  // the last round's challenge but the leaves.  The proof's Y_DOT has
  // 1 + 2 NK + BLOCK values (the caller checks).
  // TRACE, when set, as receive_ldt's (E's segment).
  static void evaluation_challenges(const LigeroParam<Field, Hash>& p,
                                    const LigeroProof<Field, Hash>& proof,
                                    BasicTranscript<Hash>& ts, size_t nl,
                                    EvaluationChallenges& d, const Field& F,
                                    LigeroTrace<Hash>* trace = nullptr) {
    const size_t k = p.block, nk = p.nk;
    d.alphal.resize(nl);
    d.r.resize(nk);
    d.gamma.resize(p.ngamma());
    d.idx.resize(p.nreq);
    // V -> P
    LigeroTranscript<Field>::gen_gamma(d.gamma.data(), p, ts, F);
    LigeroTranscript<Field>::gen_alphal(nl, d.alphal.data(), ts, F);
    check(ts.point_grant() ==
              LigeroTranscript<Field>::constraint_grant(p, nl),
          "evaluation test: the constraint point's grant");
    // P -> V sigma, V -> P rho
    ts.write(&proof.y_dot[0], 1, 1, F);
    LigeroTranscript<Field>::gen_eval_scalar(d.rho, ts, F);
    for (size_t j = 0; j < nk; ++j) {
      // P -> V round j's coefficients, V -> P r_j
      ts.write(&proof.y_dot[1 + 2 * j], 1, 2, F);
      if (j == 0)
        LigeroTranscript<Field>::gen_eval_first(
            d.r[0], p.evaluation_first_restricted(), ts, F);
      else
        LigeroTranscript<Field>::gen_eval_scalar(d.r[j], ts, F);
    }
    // P -> V E
    ts.write_segment(&proof.y_dot[1 + 2 * nk], k, F, response_segment(trace, 1));
    // P -> V the column round's nonce, and its test on the leaves' point
    // (LigeroMode::grind_bits); the leaves follow on the same point.
    d.ground = ts.ground(proof.grind_nonce.data(), p.mode.grind_bits);
    // V -> P
    LigeroTranscript<Field>::gen_idx(d.idx.data(), p, ts, F);
  }

  // Response I's segment (H for 0, E for 1) under TRACE's responses option,
  // or none (an ordinary write). Under kCapture a fresh record; under
  // kDefer the caller's outgoing state and suffix (SHA256Segment::
  // deferred; an unset record replays two empty segments, which no SHA-256
  // chain proves).
  static SHA256Segment* response_segment(LigeroTrace<Hash>* trace, size_t i) {
    if (trace == nullptr || trace->options.responses == SegmentCheck::kAbsorb)
      return nullptr;
    if (!trace->responses.has_value()) trace->responses.emplace();
    auto& segment = (*trace->responses)[i];
    segment = trace->options.responses == SegmentCheck::kDefer
                  ? segment.deferred()
                  : SHA256Segment{};
    return &segment;
  }

  // The canonical bytes of X[0, n) (Field::to_bytes_field), Field::kBytes
  // each, as LigeroTrace records elements.
  static std::vector<uint8_t> encode(const Elt x[/*n*/], size_t n,
                                     const Field& F) {
    std::vector<uint8_t> out(n * Field::kBytes);
    for (size_t i = 0; i < n; ++i)
      F.to_bytes_field(out.data() + i * Field::kBytes, x[i]);
    return out;
  }

  // 1 / X[i] for every i < N, in place, by one inversion; false, with X
  // unchanged, when some X[i] is zero.
  static bool invert_all(Elt x[/*n*/], size_t n, const Field& F) {
    std::vector<Elt> prefix(n + 1);
    prefix[0] = F.one();
    for (size_t i = 0; i < n; ++i) {
      if (x[i] == F.zero()) return false;
      prefix[i + 1] = F.mulf(prefix[i], x[i]);
    }
    Elt inv = F.invertf(prefix[n]);
    for (size_t i = n; i-- > 0;) {
      const Elt xi = x[i];
      x[i] = F.mulf(inv, prefix[i]);
      inv = F.mulf(inv, xi);
    }
    return true;
  }

 private:
  // The evaluation test (LigeroMode::poly_evaluation; see ligero_param.h).
  // BATCH is the batching challenge of receive_ldt.  The proof's entries of
  // the rows fstar and R are not read: the verifier computes R's from E's
  // equation at every opened leaf, then fstar's from H (batch_solve), and
  // checks the Merkle path of the completed columns.  The two responses'
  // interpolations (E and H's part of degree < BLOCK) are independent of
  // one another and run one per task under the calling thread's runner
  // (response_extensions); the entries computed from them are the same
  // elements on one thread.
  static bool verify_evaluation(
      const char** why, const LigeroParam<Field, Hash>& p,
      const LigeroCommitment<Field, Hash>& commitment,
      const LigeroProof<Field, Hash>& proof, BasicTranscript<Hash>& ts,
      size_t nl, size_t nllterm,
      const LigeroLinearConstraint<Field> llterm[/*nllterm*/],
      const Elt b[/*nl*/], const LigeroQuadraticConstraint lqc[/*nq*/],
      const InterpolatorFactory& interpolator, const Field& F,
      const Accumulator* accum, size_t subfield_wrows,
      const std::vector<Elt>* batch, LigeroTrace<Hash>* trace) {
    auto transcript = std::make_unique<profiling::Scope>(
        key("bin.v.ligero.transcript", "odd.v.ligero.transcript"));
    const size_t s1 = p.mode.poly_s + 1, k = p.block, nk = p.nk;
    const size_t t = p.r, kappa = p.w;
    const size_t nrows = 2 + p.nwrow;
    p.check_polynomial_masks();
    p.check_evaluation();
    // The shapes: H has exactly BLOCK + POLY_S values; sigma, the rounds'
    // two coefficients each and E are exactly 1 + 2 NK + BLOCK values, so E
    // is BLOCK values, the logical positions and no more; the opening has
    // NREQ entries of each committed row.
    if (batch == nullptr || batch->size() != p.nldt * s1 ||
        proof.y_ldt.size() != k + p.mode.poly_s ||
        proof.y_dot.size() != 1 + 2 * nk + k ||
        !proof.y_quad_0.empty() || !proof.y_quad_2.empty() ||
        proof.req.size() != p.nrow * p.nreq ||
        proof.merkle.nonce.size() != p.nreq ||
        proof.grind_nonce.size() != p.grind_nonce_bytes()) {
      *why = "evaluation test: a response of the wrong length";
      return false;
    }

    EvaluationChallenges ch;
    evaluation_challenges(p, proof, ts, nl, ch, F, trace);
    if (!ch.ground) {
      *why = "evaluation test: the column round's nonce fails its grind";
      return false;
    }
    if (trace != nullptr && trace->options.evaluation) {
      auto& rec = trace->evaluation.emplace();
      rec.rho = encode(&ch.rho, 1, F);
      rec.coefficients = encode(ch.alphal.data(), nl, F);
      rec.targets = encode(b, nl, F);
      rec.point = encode(ch.r.data(), nk, F);
    }
    // The last challenge point: reject if any point overran its stream
    // budget.
    if (ts.exhausted()) {
      *why = "Fiat-Shamir challenge stream budget exceeded";
      return false;
    }
    transcript.reset();

    {
      profiling::Scope sc(
          key("bin.v.ligero.subfield", "odd.v.ligero.subfield"));
      if (!subfield_check(p, proof, subfield_wrows, F)) {
        *why = "subfield_check failed";
        return false;
      }
    }

    // The tableau's public tables, the points and V at the opened leaves,
    // and the batched rows' entries at the opened leaves, row-major
    // [nldt][nreq]: R (computed below), then the sent rows R' and the
    // witness rows.
    std::shared_ptr<const LigeroPolynomialTables<Field>> tab;
    std::vector<Elt> yopen(p.nreq), vopen(p.nreq);
    parallel::Buffer<Elt> all_rows(p.nldt * p.nreq, F.zero());
    Elt* const rows = all_rows.data();
    {
      profiling::Scope sc(key("bin.v.ligero.masks", "odd.v.ligero.masks"));
      tab = LigeroCommon<Field>::polynomial_tables(p, interpolator, F);
      for (size_t j = 0; j < p.nreq; ++j) {
        const size_t pos = p.dblock + ch.idx[j];
        yopen[j] = tab->y[pos];
        vopen[j] = tab->v[pos];
      }
      Blas<Field>::copy((nrows - 1) * p.nreq, &rows[p.nreq], 1,
                        &proof.req_at(p.im, 0), 1);
    }

    // Written in full by inner_product_vector, which clears it first: a
    // parallel::Buffer, on whole huge pages when large.
    parallel::Buffer<Elt> A(p.nwqrow * p.w);
    {
      profiling::Scope sc(key("bin.v.ligero.rows", "odd.v.ligero.rows"));
      LigeroCommon<Field>::inner_product_vector(
          &A[0], p, nl, nllterm, llterm, &ch.alphal[0], lqc,
          static_cast<const std::array<Elt, 3>*>(nullptr), F);
      if (accum != nullptr) {
        // Nested in the rows phase; its key has no ".v." so that the
        // outermost verifier keys still add up (VerifyPhases.SumToTotal).
        profiling::Scope acc(key("bin.ligero_rows.accumulate",
                                  "odd.ligero_rows.accumulate"));
        (*accum)(&A[0], &ch.alphal[0]);
      }
    }

    // The rows' coefficients in E, the verifier's own: b[m] = eq(r, m) at
    // the cube's positions (the positions from KAPPA to 2^NK hold zero in
    // every row); R has 1, R' has Lambda(r) = sum_j r_j, and witness row i
    // gamma_i + rho <b, its row of A>: gamma_i is its weight on the whole
    // cube, whose extension is gamma_i at r.  One chunk of rows per task
    // (util/parallel.h).
    std::vector<Elt> a(nrows);
    std::vector<Elt> bq;
    {
      profiling::Scope sc(
          key("bin.v.ligero.dot.encode", "odd.v.ligero.dot.encode"));
      bq = LigeroCommon<Field>::eq_table(ch.r.data(), nk, F);
      a[0] = F.one();
      a[1] = F.zero();
      for (size_t j = 0; j < nk; ++j) F.add(a[1], ch.r[j]);
      parallel::for_chunks(
          p.nwrow, parallel::grain_for(p.nwrow, parallel::kChunks),
          [&](size_t b0, size_t e0) {
            for (size_t i = b0; i < e0; ++i)
              a[2 + i] = F.addf(
                  ch.gamma[i],
                  F.mulf(ch.rho, Blas<Field>::dot(kappa, &bq[0], 1,
                                                  &A[i * p.w], 1, F)));
          });
    }

    // The rounds: the claim rho <b, alphal> + sigma, then each round's
    // polynomial c0 + c1 X + c2 X^2 with c1 = claim - 2 c0 - c2 (its values
    // at 0 and 1 sum to the claim), at the round's challenge; and
    // <b, E[t..k)> against the last round's value.
    const Elt* const e = &proof.y_dot[1 + 2 * nk];
    {
      profiling::Scope sc(
          key("bin.v.ligero.dot.response", "odd.v.ligero.dot.response"));
      Elt claim =
          F.mulf(ch.rho, Blas<Field>::dot(nl, b, 1, &ch.alphal[0], 1, F));
      F.add(claim, proof.y_dot[0]);
      for (size_t j = 0; j < nk; ++j) {
        const Elt c0 = proof.y_dot[1 + 2 * j], c2 = proof.y_dot[2 + 2 * j];
        const Elt c1 = F.subf(F.subf(claim, F.addf(c0, c0)), c2);
        claim = F.addf(c0, F.mulf(ch.r[j], F.addf(c1, F.mulf(ch.r[j], c2))));
      }
      // Deferred responses leave this equation to the caller
      // (LigeroTrace::Options::responses).
      const bool deferred =
          trace != nullptr && trace->options.responses == SegmentCheck::kDefer;
      if (!deferred && Blas<Field>::dot(kappa, &bq[0], 1, &e[t], 1, F) != claim) {
        *why = "evaluation test: wrong evaluation";
        return false;
      }
    }

    // E and H's part of degree < BLOCK at every position.
    const Elt* const responses[2] = {e, &proof.y_ldt[0]};
    const std::array<parallel::Buffer<Elt>, 2> ext =
        response_extensions(p, responses, interpolator, F);

    // R at the opened leaves, from E's equation there: E, the polynomial of
    // degree < BLOCK through the proof's BLOCK values, minus Lambda(r) R'
    // and each witness row's entry times its coefficient.  R's coefficient
    // is 1.
    {
      std::vector<Elt> yc(p.nreq, F.zero());
      {
        profiling::Scope sc(
            key("bin.v.ligero.dot.columns", "odd.v.ligero.dot.columns"));
        const size_t n1 = nrows - 1;
        const size_t grain = parallel::grain_for(n1, parallel::kChunks);
        std::vector<std::vector<Elt>> part(parallel::chunks(n1, grain));
        parallel::for_chunks(n1, grain, [&](size_t b0, size_t e0) {
          auto &v = part[b0 / grain];
          v.assign(p.nreq, F.zero());
          for (size_t i = b0; i < e0; ++i)
            Blas<Field>::axpy(p.nreq, v.data(), 1, a[1 + i],
                              &rows[(1 + i) * p.nreq], 1, F);
        });
        for (const auto &v : part)
          for (size_t j = 0; j < p.nreq; ++j) F.add(yc[j], v[j]);
      }
      profiling::Scope sc(
          key("bin.v.ligero.dot.response", "odd.v.ligero.dot.response"));
      std::vector<Elt> yp(p.nreq);
      Blas<Field>::gather(p.nreq, &yp[0], &ext[0][p.dblock], ch.idx.data());
      for (size_t j = 0; j < p.nreq; ++j) rows[j] = F.subf(yp[j], yc[j]);
    }

    // The opened columns as the tree holds them: the sent entries, R, and
    // fstar from H.
    parallel::Buffer<Elt> req(proof.req.begin(), proof.req.end());
    Blas<Field>::copy(p.nreq, &req[p.iu * p.nreq], 1, &rows[0], 1);
    batch_solve(&req[p.ildt * p.nreq], p, proof, ch.idx.data(), batch->data(),
                all_rows.data(), *tab, yopen, vopen, interpolator, F,
                ext[1].data());
    if (trace != nullptr && trace->options.columns) {
      auto& rec = trace->columns.emplace();
      rec.positions = ch.idx;
      rec.row_coefficients = encode(a.data() + 2, a.size() - 2, F);
      rec.batch = encode(batch->data(), batch->size(), F);
      rec.r = encode(rows, p.nreq, F);
      rec.fstar = encode(req.data() + p.ildt * p.nreq, p.nreq, F);
    }

    {
      profiling::Scope sc(key("bin.v.ligero.merkle", "odd.v.ligero.merkle"));
      if (!merkle_check(p, commitment, req.data(), proof.merkle,
                        ch.idx.data(), F, trace)) {
        *why = "merkle_check failed";
        return false;
      }
    }

    *why = "ok";
    return true;
  }

  // The polynomials of degree < BLOCK through two responses' BLOCK values
  // at the logical positions (Y[i], BLOCK values each), at every position:
  // BLOCK_ENC values each.  The two interpolations read one interpolator
  // and write a vector each, so they run one per task under the calling
  // thread's runner (util/parallel.h), and in order without one; the values
  // are the same either way.
  // The two vectors are sized on the calling thread, so that they take its
  // workspace (util/parallel.h) when it has one.
  static std::array<parallel::Buffer<Elt>, 2> response_extensions(
      const LigeroParam<Field, Hash>& p, const Elt* const y[2],
      const InterpolatorFactory& interpolator, const Field& F) {
    profiling::Scope sc(
        key("bin.v.ligero.interpolate", "odd.v.ligero.interpolate"));
    std::array<parallel::Buffer<Elt>, 2> ext;
    for (auto& e : ext) e.resize(p.block_enc, F.zero());
    const auto interp = interpolator.make(p.block, p.block_enc);
    parallel::for_each(2, 1, [&](size_t i) {
      Blas<Field>::copy(p.block, ext[i].data(), 1, y[i], 1);
      interp->interpolate(ext[i].data());
    });
    return ext;
  }

  // Each repetition's entry of fstar at every opened leaf, into FSTAR
  // [ldt_reps, nreq]: H at the leaf minus each batched row's entry (u and m
  // among them) times its polynomial at
  // the leaf's point.  H is the
  // polynomial of degree < BLOCK + POLY_S through the proof's values at the
  // positions [0, BLOCK + POLY_S), L + V Q: L of degree < BLOCK through the
  // first BLOCK values, and Q of degree < POLY_S with Q = (H - L) / V at
  // the positions [BLOCK, BLOCK + POLY_S), in Newton form on those
  // positions' points.  LOW_EXT, when given (one repetition), is L at
  // every position (response_extensions), which is then not interpolated
  // here.
  static void batch_solve(Elt fstar[/*ldt_reps, nreq*/],
                          const LigeroParam<Field, Hash>& p,
                          const LigeroProof<Field, Hash>& proof,
                          const size_t idx[/*nreq*/],
                          const Elt batch[/*ldt_reps, nldt, poly_s + 1*/],
                          const Elt rows[/*nldt, nreq*/],
                          const LigeroPolynomialTables<Field>& tab,
                          const std::vector<Elt>& yopen,
                          const std::vector<Elt>& vopen,
                          const InterpolatorFactory& interpolator,
                          const Field& F, const Elt* low_ext = nullptr) {
    const size_t s = p.mode.poly_s, s1 = s + 1, k = p.block;
    check(low_ext == nullptr || p.mode.ldt_reps == 1,
          "batch_solve: L at every position is one repetition's");
    // The points, 1 / (Y_{k+i} - Y_{k+j}) for j < i < s, and 1 / V at
    // [k, k + s).
    const std::vector<Elt> &y = tab.y, &dinv = tab.dinv, &vinv = tab.vinv;
    for (size_t rep = 0; rep < p.mode.ldt_reps; ++rep) {
      const Elt* u = &batch[rep * p.nldt * s1];
      std::vector<Elt> yc(p.nreq, F.zero());
      {
        profiling::Scope sc(
            key("bin.v.ligero.ldt.columns", "odd.v.ligero.ldt.columns"));
        // Each batched row's polynomial at the opened leaves' points, then
        // times the row's entries: one partial per fixed chunk of rows,
        // summed in chunk order (util/parallel.h), as the prover's H.
        const size_t grain = parallel::grain_for(p.nldt, parallel::kChunks);
        std::vector<std::vector<Elt>> part(parallel::chunks(p.nldt, grain));
        parallel::for_chunks(p.nldt, grain, [&](size_t b, size_t e2) {
          auto &v = part[b / grain];
          v.assign(p.nreq, F.zero());
          std::vector<Elt> e(p.nreq);
          for (size_t i = b; i < e2; ++i) {
            LigeroCommon<Field>::horner_points(e.data(), &u[i * s1], s1,
                                               yopen.data(), p.nreq, F);
            for (size_t j = 0; j < p.nreq; ++j)
              F.add(v[j], F.mulf(e[j], rows[i * p.nreq + j]));
          }
        });
        for (const auto &v : part)
          for (size_t j = 0; j < p.nreq; ++j) F.add(yc[j], v[j]);
      }

      profiling::Scope response(
          key("bin.v.ligero.ldt.response", "odd.v.ligero.ldt.response"));
      const Elt* h = &proof.y_ldt[rep * p.ny_ldt];
      // L at every position.
      std::vector<Elt> own_low;
      if (low_ext == nullptr) {
        own_low.resize(p.block_enc);
        Blas<Field>::copy(k, &own_low[0], 1, h, 1);
        interpolator.make(k, p.block_enc)->interpolate(&own_low[0]);
      }
      const Elt* const low = low_ext != nullptr ? low_ext : own_low.data();
      // Q's Newton coefficients on the points of [k, k + s).
      std::vector<Elt> q(s);
      for (size_t i = 0; i < s; ++i)
        q[i] = F.mulf(F.subf(h[k + i], low[k + i]), vinv[i]);
      for (size_t l = 1; l < s; ++l)
        for (size_t i = s - 1; i >= l; --i)
          q[i] = F.mulf(F.subf(q[i], q[i - 1]), dinv[i * s + (i - l)]);
      for (size_t j = 0; j < p.nreq; ++j) {
        const size_t pos = p.dblock + idx[j];
        Elt qv = F.zero();
        for (size_t i = s; i-- > 0;) {
          qv = F.mulf(qv, F.subf(y[pos], y[k + i]));
          F.add(qv, q[i]);
        }
        const Elt hv = F.addf(low[pos], F.mulf(vopen[j], qv));
        fstar[rep * p.nreq + j] = F.subf(hv, yc[j]);
      }
    }
  }

  // u's entry at every opened leaf, into U: Z at the leaf, the polynomial
  // of degree < 2 BLOCK through arithmetic_response's values, minus z_R m
  // and each row of A (as the polynomial of degree < BLOCK that is zero at
  // the blinding positions) at the leaf times the entry of its row (batched
  // row 2 + i), divided by V at the leaf.  False when V vanishes at an
  // opened leaf.  U may be ROWS' first row, which is not read.
  static bool arithmetic_solve(Elt u[/*nreq*/],
                               const LigeroParam<Field, Hash>& p,
                               const LigeroProof<Field, Hash>& proof,
                               const size_t idx[/*nreq*/],
                               const Elt A[/*nwqrow, w*/],
                               const Elt rows[/*nldt, nreq*/],
                               const Elt& want_dot,
                               const std::vector<Elt>& vopen,
                               const std::vector<Elt>& zopen,
                               const InterpolatorFactory& interpolator,
                               const Field& F) {
    std::vector<Elt> vinv = vopen;
    if (!invert_all(vinv.data(), p.nreq, F)) return false;
    std::vector<Elt> yc(p.nreq);
    std::vector<Elt> Areq(p.nwqrow * p.nreq);
    const size_t grain = parallel::grain_for(p.nwqrow, parallel::kChunks);
    {
      profiling::Scope sc(
          key("bin.v.ligero.dot.encode", "odd.v.ligero.dot.encode"));
      const auto interpA = interpolator.make(p.block, p.block_enc);
      parallel::for_chunks(p.nwqrow, grain, [&](size_t b, size_t e) {
        std::vector<Elt> Aext(p.block_enc);
        for (size_t i = b; i < e; ++i) {
          LigeroCommon<Field>::layout_Aext(&Aext[0], p, i, &A[0], F);
          interpA->interpolate(&Aext[0]);
          Blas<Field>::gather(p.nreq, &Areq[i * p.nreq], &Aext[p.dblock], idx);
        }
      });
    }

    {
      profiling::Scope sc(
          key("bin.v.ligero.dot.columns", "odd.v.ligero.dot.columns"));
      // z_R m
      for (size_t j = 0; j < p.nreq; ++j)
        yc[j] = F.mulf(zopen[j], rows[p.nreq + j]);
      std::vector<std::vector<Elt>> part(parallel::chunks(p.nwqrow, grain));
      parallel::for_chunks(p.nwqrow, grain, [&](size_t b, size_t e) {
        auto &v = part[b / grain];
        v.assign(p.nreq, F.zero());
        for (size_t i = b; i < e; ++i) {
          Blas<Field>::vaxpy(p.nreq, v.data(), 1, &Areq[i * p.nreq], 1,
                             &rows[(2 + i) * p.nreq], 1, F);
        }
      });
      for (const auto &v : part)
        for (size_t j = 0; j < p.nreq; ++j) F.add(yc[j], v[j]);
    }

    profiling::Scope sc(
        key("bin.v.ligero.dot.response", "odd.v.ligero.dot.response"));
    const std::vector<Elt> z = arithmetic_response(p, proof, want_dot, F);
    std::vector<Elt> yp(p.nreq);
    interpolate_req_columns(&yp[0], p, 2 * p.block, &z[0], idx, interpolator,
                            F);
    for (size_t j = 0; j < p.nreq; ++j)
      u[j] = F.mulf(F.subf(yp[j], yc[j]), vinv[j]);
    return true;
  }

  static void interpolate_req_columns(Elt yp[/*nreq*/],
                                      const LigeroParam<Field, Hash>& p,
                                      size_t ylen,
                                      const Elt y[/*ylen*/],
                                      const size_t idx[/*nreq*/],
                                      const InterpolatorFactory& interpolator,
                                      const Field& F) {
    const auto interpy = interpolator.make(ylen, p.block_enc);
    std::vector<Elt> yext(p.block_enc);
    Blas<Field>::copy(ylen, &yext[0], 1, y, 1);
    interpy->interpolate(&yext[0]);
    Blas<Field>::gather(p.nreq, &yp[0], &yext[p.dblock], idx);
  }

  // The dot-product and quadratic masks at the opened columns.  Split masks
  // recombine A_j + Y_j^(BLOCK - NREQ) C_j + Y_j^BLOCK B_j from the opened
  // piece rows at the column's normalized point Y_j.
  static void open_masks(const LigeroParam<Field, Hash>& p,
                         const LigeroProof<Field, Hash>& proof,
                         const size_t idx[/*nreq*/], Elt dot[/*nreq*/],
                         Elt quad[/*nreq*/],
                         const InterpolatorFactory& interpolator,
                         const Field& F) {
    if (!p.mode.split()) {
      Blas<Field>::copy(p.nreq, dot, 1, &proof.req_at(p.idot, 0), 1);
      Blas<Field>::copy(p.nreq, quad, 1, &proof.req_at(p.iquad, 0), 1);
      return;
    }
    const std::vector<Elt> y =
        LigeroCommon<Field>::split_points(p, interpolator, F);
    for (size_t j = 0; j < p.nreq; ++j) {
      Elt lo, hi;
      LigeroCommon<Field>::split_shifts(lo, hi, y[p.dblock + idx[j]], p, F);
      for (size_t m = 0; m < 2; ++m) {
        const size_t ia = p.ipiece + 3 * m;
        Elt v = proof.req_at(ia, j);
        F.add(v, F.mulf(lo, proof.req_at(ia + 1, j)));
        F.add(v, F.mulf(hi, proof.req_at(ia + 2, j)));
        (m == 0 ? dot : quad)[j] = v;
      }
    }
  }

  static bool merkle_check(const LigeroParam<Field, Hash>& p,
                           const LigeroCommitment<Field, Hash>& commitment,
                           const LigeroProof<Field, Hash>& proof,
                           const size_t idx[/*nreq*/], const Field& F,
                           LigeroTrace<Hash>* trace = nullptr) {
    return merkle_check(p, commitment, proof.req.data(), proof.merkle, idx, F,
                        trace);
  }
  // The Merkle path of the opened columns REQ [nrow, nreq]. With TRACE the
  // opening goes to trace->merkle, and under MerkleCheck::kDefer it is not
  // authenticated here.
  static bool merkle_check(const LigeroParam<Field, Hash>& p,
                           const LigeroCommitment<Field, Hash>& commitment,
                           const Elt req[/*nrow, nreq*/],
                           const BasicMerkleProof<Hash>& merkle,
                           const size_t idx[/*nreq*/], const Field& F,
                           LigeroTrace<Hash>* trace = nullptr) {
    auto updhash = [&](size_t r, Hash& sha) {
      LigeroCommon<Field>::column_hash(p.nrow, &req[r], p.nreq, sha, F);
    };

    auto opening = BasicMerkleCommitmentVerifier<Hash>::open(
        p.block_enc - p.dblock, commitment.root, merkle, idx, p.nreq, updhash,
        p.salt_bytes());
    if (!opening.has_value()) return false;
    if (trace == nullptr) return opening->holds();
    trace->merkle = std::move(*opening);
    if (trace->options.merkle == MerkleCheck::kDefer) return true;
    return trace->merkle->holds();
  }

  static bool subfield_check(const LigeroParam<Field, Hash>& p,
                             const LigeroProof<Field, Hash>& proof,
                             size_t subfield_wrows, const Field& F) {
    if (subfield_wrows > p.nwrow) {
      return false;
    }
    for (size_t i = 0; i < subfield_wrows; ++i) {
      for (size_t j = 0; j < p.nreq; ++j) {
        if (!F.in_subfield(proof.req_at(i + p.iw, j))) {
          return false;
        }
      }
    }
    return true;
  }

  static bool low_degree_check(const LigeroParam<Field, Hash>& p,
                               const LigeroProof<Field, Hash>& proof,
                               const size_t idx[/*nreq*/],
                               const Elt u_ldt[/*ldt_reps, nldt*/],
                               const InterpolatorFactory& interpolator,
                               const Field& F) {
    // Every repetition j at every opened column: ILDT_j with coefficient 1
    // and the low-degree rows with u_ldt[j], against response j.
    for (size_t j = 0; j < p.mode.ldt_reps; ++j) {
      const Elt* u = &u_ldt[j * p.nldt];
      std::vector<Elt> yc(p.nreq);
      auto sc = std::make_unique<profiling::Scope>(
          key("bin.v.ligero.ldt.columns", "odd.v.ligero.ldt.columns"));

      // the ILDT_j blinding row with coefficient 1
      Blas<Field>::copy(p.nreq, &yc[0], 1, &proof.req_at(p.ildt + j, 0), 1);

      // all remaining rows with coefficient u[]
      for (size_t i = 0; i < p.nldt; ++i) {
        Blas<Field>::axpy(p.nreq, &yc[0], 1, u[i], &proof.req_at(i + p.iw, 0),
                          1, F);
      }
      sc.reset();

      profiling::Scope response(
          key("bin.v.ligero.ldt.response", "odd.v.ligero.ldt.response"));
      std::vector<Elt> yp(p.nreq);
      interpolate_req_columns(&yp[0], p, p.block, &proof.y_ldt[j * p.block],
                              idx, interpolator, F);

      if (!Blas<Field>::equal(p.nreq, &yp[0], 1, &yc[0], 1, F)) {
        return false;
      }
    }

    return true;
  }

  static bool dot_check(const LigeroParam<Field, Hash>& p,
                        const LigeroProof<Field, Hash>& proof,
                        const size_t idx[/*nreq*/], const Elt A[/*nwqrow, w*/],
                        const Elt mask[/*nreq*/],
                        const InterpolatorFactory& interpolator,
                        const Field& F) {
    std::vector<Elt> yc(p.nreq);
    // The linear test's rows evaluated at the opened columns, row-major
    // [nwqrow][nreq]: each row encoded, then gathered at IDX.
    std::vector<Elt> Areq(p.nwqrow * p.nreq);
    // One partial per fixed chunk of rows (util/parallel.h); the chunks
    // share one interpolator (interpolate is const).
    const size_t grain = parallel::grain_for(p.nwqrow, parallel::kChunks);

    {
      profiling::Scope sc(
          key("bin.v.ligero.dot.encode", "odd.v.ligero.dot.encode"));
      const auto interpA = interpolator.make(p.block, p.block_enc);
      parallel::for_chunks(p.nwqrow, grain, [&](size_t b, size_t e) {
        std::vector<Elt> Aext(p.block_enc);
        for (size_t i = b; i < e; ++i) {
          LigeroCommon<Field>::layout_Aext(&Aext[0], p, i, &A[0], F);
          interpA->interpolate(&Aext[0]);
          Blas<Field>::gather(p.nreq, &Areq[i * p.nreq], &Aext[p.dblock], idx);
        }
      });
    }

    {
      profiling::Scope sc(
          key("bin.v.ligero.dot.columns", "odd.v.ligero.dot.columns"));
      // the dot-product mask with coefficient 1
      Blas<Field>::copy(p.nreq, &yc[0], 1, mask, 1);

      // Accumulate z += A[j] \otimes W[j], one partial per chunk of rows,
      // summed in chunk order.
      std::vector<std::vector<Elt>> part(parallel::chunks(p.nwqrow, grain));
      parallel::for_chunks(p.nwqrow, grain, [&](size_t b, size_t e) {
        auto &v = part[b / grain];
        v.assign(p.nreq, F.zero());
        for (size_t i = b; i < e; ++i) {
          Blas<Field>::vaxpy(p.nreq, v.data(), 1, &Areq[i * p.nreq], 1,
                             &proof.req_at(i + p.iw, 0), 1, F);
        }
      });
      for (const auto &v : part)
        for (size_t j = 0; j < p.nreq; ++j) F.add(yc[j], v[j]);
    }

    profiling::Scope sc(
        key("bin.v.ligero.dot.response", "odd.v.ligero.dot.response"));
    std::vector<Elt> yp(p.nreq);
    interpolate_req_columns(&yp[0], p, p.dblock, &proof.y_dot[0], idx,
                            interpolator, F);

    if (!Blas<Field>::equal(p.nreq, &yp[0], 1, &yc[0], 1, F)) {
      return false;
    }
    return true;
  }

  static bool quadratic_check(const LigeroParam<Field, Hash>& p,
                              const LigeroProof<Field, Hash>& proof,
                              const size_t idx[/*nreq*/],
                              const Elt u_quad[/*nqtriples*/],
                              const Elt mask[/*nreq*/],
                              const InterpolatorFactory& interpolator,
                              const Field& F) {
    std::vector<Elt> yc(p.nreq);

    {
      profiling::Scope sc(
          key("bin.v.ligero.quad.columns", "odd.v.ligero.quad.columns"));
      // the quadratic-test mask with coefficient 1
      Blas<Field>::copy(p.nreq, &yc[0], 1, mask, 1);

      std::vector<Elt> tmp(p.nreq);
      size_t iqx = p.iq;
      size_t iqy = iqx + p.nqtriples;
      size_t iqz = iqy + p.nqtriples;

      // all quadratic triples with coefficient u_ldt[]
      for (size_t i = 0; i < p.nqtriples; ++i) {
        // yc += u_quad[i] * (z[i] - x[i] * y[i])

        // tmp = z[i]
        Blas<Field>::copy(p.nreq, &tmp[0], 1, &proof.req_at(iqz + i, 0), 1);

        // tmp -= x[i] \otimes y[i]
        Blas<Field>::vymax(p.nreq, &tmp[0], 1, &proof.req_at(iqx + i, 0), 1,
                           &proof.req_at(iqy + i, 0), 1, F);

        // yc += u_quad[i] * tmp
        Blas<Field>::axpy(p.nreq, &yc[0], 1, u_quad[i], &tmp[0], 1, F);
      }
    }

    profiling::Scope sc(
        key("bin.v.ligero.quad.response", "odd.v.ligero.quad.response"));
    // reconstruct y_quad from the two parts in the proof
    std::vector<Elt> yquad(p.dblock);
    Blas<Field>::copy(p.r, &yquad[0], 1, &proof.y_quad_0[0], 1);
    Blas<Field>::clear(p.w, &yquad[p.r], 1, F);
    Blas<Field>::copy(p.dblock - p.block, &yquad[p.block], 1,
                      &proof.y_quad_2[0], 1);

    // interpolate y_quad at the opened columns
    std::vector<Elt> yp(p.nreq);
    interpolate_req_columns(&yp[0], p, p.dblock, &yquad[0], idx, interpolator,
                            F);

    if (!Blas<Field>::equal(p.nreq, &yp[0], 1, &yc[0], 1, F)) {
      return false;
    }
    return true;
  }
};
}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_VERIFIER_H_
