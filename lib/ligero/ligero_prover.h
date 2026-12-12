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
// Modified 2026 by Chad Sharp and Paul Grubbs: hash-templated prover with list-radius LDT commit round, split masks, LDT repetitions, parallel row encoding and Merkle build, a caller's inner-product buffer, the polynomial opening test and its evaluation test, the column commitment and Goldilocks row extension on the device backend

#ifndef PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_PROVER_H_
#define PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_PROVER_H_

#include <stddef.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cstring>
#include <functional>
#include <utility>
#include <vector>

#include "algebra/blas.h"
#include "gpu/field_encoding.h"
#include "ligero/ligero_param.h"
#include "ligero/ligero_transcript.h"
#include "merkle/merkle_commitment.h"
#include "util/prover_profile.h"
#include "random/random.h"
#include "random/transcript.h"
#include "util/crypto.h"
#include "util/panic.h"
#include "util/parallel.h"

namespace proofs {
template <class Field, class InterpolatorFactory, class Hash = UpstreamHash>
class LigeroProver {
  using Elt = typename Field::Elt;

public:
  explicit LigeroProver(const LigeroParam<Field, Hash> &p)
      : p_(p),
        mc_(p.block_enc - p.dblock, p.salt_bytes()),
        tableau_(p.nrow * p.block_enc) {}

  // The SUBFIELD_BOUNDARY parameter is kind of a hack.
  //
  // Most, but not all, witnesses in W[] are known statically to be in
  // the subfield of Field, for example because they are bits or
  // bit-plucked values in the subfield.  For zero-knowledge, for
  // these witnesses, it suffices to choose blinding randomness in the
  // subfield, which yields a shorter proof since most column openings
  // are fully in the subfield.  The problem is now to distinguish
  // subfield witnesses from field witnesses.
  //
  // In the fullness of time we should have a compiler with typing
  // information (field vs subfield) of all input wires.  For now
  // we implement the following hack: W[i] is in the subfield for
  // i < SUBFIELD_BOUNDARY, and in the full field otherwise.
  // If you don't know better, set SUBFIELD_BOUNDARY = 0 which
  // trivially works for any input.
  void commit(LigeroCommitment<Field, Hash> &commitment,
              BasicTranscript<Hash> &ts, const Elt W[/*p_.nw*/], const size_t subfield_boundary,
              const LigeroQuadraticConstraint lqc[/*nq*/],
              const InterpolatorFactory &interpolator, RandomEngine &rng,
              const Field &F) {
    commit_compute(commitment, W, subfield_boundary, lqc, interpolator, rng,
                   F);
    commit_write(commitment, ts);
  }

  // The commitment's computation (layout, encoding, Merkle tree), which
  // touches no transcript.
  void commit_compute(LigeroCommitment<Field, Hash> &commitment,
                      const Elt W[/*p_.nw*/], const size_t subfield_boundary,
                      const LigeroQuadraticConstraint lqc[/*nq*/],
                      const InterpolatorFactory &interpolator,
                      RandomEngine &rng, const Field &F) {
    // One commitment per prover: every row of the tableau is laid out here
    // and hashed into the one tree whose root the transcript absorbs before
    // any challenge.
    check(!committed_, "commit runs once");
    p_.check_points(F);
    // Paranoid check on the SUBFIELD_BOUNDARY correctness condition
    for (size_t i = 0; i < subfield_boundary; ++i) {
      check(F.in_subfield(W[i]), "element not in subfield");
    }

    // The phase timers (util/prover_profile.h) name each
    // part by the field's characteristic.
    {
      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.encode" : "odd.ligero.encode");
      layout(W, subfield_boundary, lqc, interpolator, rng, F);
    }
    if (tamper) tamper(tableau_, masks_);

    // Merkle commitment
    auto updhash = [&](size_t j, Hash &sha) {
      LigeroCommon<Field>::column_hash(p_.nrow, &tableau_at(0, j + p_.dblock),
                                       p_.block_enc, sha, F);
    };
    {
      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.merkle" : "odd.ligero.merkle");
      // On the device backend (gpu/gpu_backend.h) when the field's elements
      // are their encodings in memory and the table is past the crossover:
      // the same nonces, leaves and tree, so the same root and openings.
      const size_t ncol = p_.block_enc - p_.dblock;
      if (mc_.device_hash() &&
          gpu::use_for_commit(p_.nrow * ncol * Field::kBytes,
                              parallel::current != nullptr) &&
          gpu::memory_is_encoding(F)) {
        commitment.root = mc_.commit_table(
            gpu::row_major_view<Field>(tableau_.data(), p_.nrow, p_.block_enc,
                                       p_.dblock, ncol),
            rng);
      } else if (mc_.device_hash() &&
                 gpu::use_for_serialized_commit(
                     p_.nrow * ncol * Field::kBytes,
                     parallel::current != nullptr)) {
        // Any other field: the host writes each column's canonical bytes
        // (the stream of column_hash), the device hashes them.
        commitment.root = mc_.commit_serialized(
            p_.nrow * Field::kBytes,
            [&](size_t j, uint8_t *dst) {
              const Elt *col = &tableau_at(0, j + p_.dblock);
              for (size_t i = 0; i < p_.nrow; ++i)
                F.to_bytes_field(dst + i * Field::kBytes,
                                 col[i * p_.block_enc]);
            },
            rng);
      } else {
        commitment.root = mc_.commit(updhash, rng);
      }
    }
    committed_ = true;
  }

  // P -> V: the commitment's root.
  void commit_write(const LigeroCommitment<Field, Hash> &commitment,
                    BasicTranscript<Hash> &ts) const {
    LigeroTranscript<Field>::write_commitment(commitment, ts);
  }

  // The enclosing protocol binds its statement into TS before entering this
  // layer. ZkProver does so before GKR; Ligero continues the same transcript.
  // ACCUM, if non-null, adds a caller's contribution directly to the
  // inner-product vector A, instead of the caller materialising its constraints
  // as sparse LLTERM triples.  For a structured family (e.g. an NTT matrix) the
  // triple list is enormous -- n^2 per transform, tens of MB of 32-byte structs
  // written then re-read with random A[] writes -- while the same contribution
  // accumulates with a streaming dense loop.  The caller knows its own row
  // offsets, so the signature is just (A, alphal).
  using Accumulator = std::function<void(Elt *A, const Elt *alphal)>;

  // A test seam (a cheating prover; unset for an honest one): runs between
  // the layout and the commitment, on the tableau [NROW, BLOCK_ENC] and,
  // with split masks, the two masks [DBLOCK] the responses use (the
  // recombination of the piece rows).
  using TamperFn = std::function<void(std::vector<Elt> &tableau,
                                      std::vector<Elt> (&masks)[2])>;
  TamperFn tamper;
  // A test seam (unset for an honest prover): changes the low-degree
  // response before ldt_commit writes it.
  std::function<void(std::vector<Elt> &y_ldt)> tamper_ldt;
  // Test seams of the polynomial opening test (a cheating prover; unset for
  // an honest one).  TAMPER_Z changes Z's values at the positions
  // [0, 2 BLOCK) before prove takes the sent ones from them (and skips the
  // prover's own check of them).  OMIT_OUTPUT_H and OMIT_OUTPUT_Z leave the
  // output rows out of H and out of Z.
  std::function<void(std::vector<Elt> &z)> tamper_z;
  bool omit_output_h = false;
  bool omit_output_z = false;
  // Test seams of the evaluation test (LigeroMode::poly_evaluation; a
  // cheating prover).  Each changes a message before prove writes it, and
  // the prover goes on from the changed message.  TAMPER_SIGMA changes
  // sigma; TAMPER_ROUND the two coefficients C of round J; TAMPER_E the
  // response E, given the rounds' challenges R.  TAMPER_GAMMA changes the
  // challenge gamma the prover computes with (sigma, the rounds and E),
  // not the transcript's.  With any of them set the prover skips its own
  // check of the last round's value.
  // EVAL_SWAP runs on the tableau before sigma is computed (BEFORE true)
  // and again after E is computed (BEFORE false): a prover whose sumcheck
  // and E are those of other logical cells than the committed rows hold.
  std::function<void(Elt &sigma)> tamper_sigma;
  std::function<void(std::vector<Elt> &gamma)> tamper_gamma;
  std::function<void(size_t j, Elt c[2])> tamper_round;
  std::function<void(std::vector<Elt> &e, const std::vector<Elt> &r)>
      tamper_e;
  std::function<void(std::vector<Elt> &tableau, bool before)> eval_swap;
  // The inner-product vector's storage, when set: a caller's buffer that
  // keeps its capacity from proof to proof
  // (gordiehowe/compiler/prover_scratch.h).
  parallel::Buffer<Elt> *a_buffer = nullptr;

  // List-radius Ligero (LigeroMode::list_radius): the commit round after the
  // commitment.  V -> P the low-degree challenges u_ldt (LDT_REPS x NLDT
  // elements, repetition-major, one message), then P -> V the low-degree
  // responses y_ldt (LDT_REPS x BLOCK elements, repetition-major, one
  // message), before any other challenge.  An enclosing protocol with
  // several commitments writes every commitment first, then runs each
  // commitment's ldt_commit in order.
  void ldt_commit(LigeroProof<Field, Hash> &proof, BasicTranscript<Hash> &ts,
                  const Field &F) {
    check(p_.mode.list_radius, "ldt_commit needs list-radius Ligero");
    check(committed_, "ldt_commit after the commitment");
    check(!ldt_done_, "ldt_commit runs once");
    profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.ldt" : "odd.ligero.ldt");
    const size_t reps = p_.mode.ldt_reps;
    if (p_.mode.polynomial()) {
      // V -> P the batching challenge, then P -> V every repetition's H.
      const size_t nb = p_.nldt * (p_.mode.poly_s + 1);
      std::vector<Elt> batch(reps * nb);
      LigeroTranscript<Field>::gen_batch(batch.data(), p_, ts, F);
      for (size_t j = 0; j < reps; ++j)
        batch_proof(&proof.y_ldt[j * p_.ny_ldt], &batch[j * nb], j, F);
      if (tamper_ldt) tamper_ldt(proof.y_ldt);
      ts.write(&proof.y_ldt[0], 1, reps * p_.ny_ldt, F);
      ldt_done_ = true;
      return;
    }
    std::vector<Elt> u_ldt(reps * p_.nldt);

    // V -> P
    LigeroTranscript<Field>::gen_uldt(u_ldt.data(), p_, ts, F);
    for (size_t j = 0; j < reps; ++j)
      low_degree_proof(&proof.y_ldt[j * p_.block], &u_ldt[j * p_.nldt], j, F);
    if (tamper_ldt) tamper_ldt(proof.y_ldt);

    // P -> V
    ts.write(&proof.y_ldt[0], 1, reps * p_.block, F);
    ldt_done_ = true;
  }

  void prove(LigeroProof<Field, Hash> &proof, BasicTranscript<Hash> &ts,
             size_t nl, size_t nllterm,
             const LigeroLinearConstraint<Field> llterm[/*nllterm*/],
             const LigeroQuadraticConstraint lqc[/*nq*/],
             const InterpolatorFactory &interpolator, const Field &F,
             const Accumulator *accum = nullptr) {
    check(committed_, "prove after the commitment");
    if (p_.mode.evaluation()) {
      check(ldt_done_, "evaluation test: ldt_commit before prove");
      prove_evaluation(proof, ts, nl, nllterm, llterm, lqc, F, accum);
      return;
    }
    if (p_.mode.polynomial()) {
      check(ldt_done_, "polynomial test: ldt_commit before prove");
      prove_polynomial(proof, ts, nl, nllterm, llterm, lqc, interpolator, F,
                       accum);
      return;
    }
    if (p_.mode.list_radius) {
      check(ldt_done_, "list-radius Ligero: ldt_commit before prove");
    } else {
      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.ldt" : "odd.ligero.ldt");
      std::vector<Elt> u_ldt(p_.nldt);

      // V -> P
      LigeroTranscript<Field>::gen_uldt(u_ldt.data(), p_, ts, F);
      low_degree_proof(proof.y_ldt.data(), u_ldt.data(), 0, F);
    }

    {
      std::vector<Elt> alphal(nl);
      std::vector<std::array<Elt, 3>> alphaq(p_.nq);
      parallel::Buffer<Elt> own_A;
      parallel::Buffer<Elt> &A = a_buffer != nullptr ? *a_buffer : own_A;
      A.assign(p_.nwqrow * p_.w, Elt{});

      // V -> P
      LigeroTranscript<Field>::gen_alphal(nl, alphal.data(), ts, F);
      LigeroTranscript<Field>::gen_alphaq(alphaq.data(), p_, ts, F);

      {
        profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.rows" : "odd.ligero.rows");
        LigeroCommon<Field>::inner_product_vector(A.data(), p_, nl, nllterm,
                                                  llterm, alphal.data(), lqc,
                                                  alphaq.data(), F);
        if (accum != nullptr) {
          (*accum)(A.data(), alphal.data());
        }
      }

      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.dot" : "odd.ligero.dot");
      dot_proof(proof.y_dot.data(), A.data(), interpolator, F);
    }

    {
      std::vector<Elt> u_quad(p_.nqtriples);

      // V -> P
      LigeroTranscript<Field>::gen_uquad(u_quad.data(), p_, ts, F);
      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.quad" : "odd.ligero.quad");
      quadratic_proof(proof.y_quad_0.data(), proof.y_quad_2.data(),
                      u_quad.data(), F);
    }

    {
      // P -> V (y_ldt is already written with list-radius Ligero)
      if (!p_.mode.list_radius) ts.write(&proof.y_ldt[0], 1, p_.block, F);
      ts.write(&proof.y_dot[0], 1, p_.dblock, F);
      ts.write(&proof.y_quad_0[0], 1, p_.r, F);
      ts.write(&proof.y_quad_2[0], 1, p_.dblock - p_.block, F);
    }

    {
      std::vector<size_t> idx(p_.nreq);
      // V -> P
      LigeroTranscript<Field>::gen_idx(idx.data(), p_, ts, F);

      // The last challenge point: abort if any point overran its stream
      // budget, before opening any column.
      check(!ts.exhausted(), "Fiat-Shamir challenge stream budget exceeded");

      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.open" : "odd.ligero.open");
      compute_req(proof, idx.data());

      mc_.open(proof.merkle, idx.data(), p_.nreq);
    }
  }

private:
  // The polynomial opening test's second part: V -> P alphal and alphaq,
  // P -> V the sent values of Z, V -> P the leaves, P -> V their opening.
  void prove_polynomial(LigeroProof<Field, Hash> &proof,
                        BasicTranscript<Hash> &ts, size_t nl, size_t nllterm,
                        const LigeroLinearConstraint<Field> llterm[/*nllterm*/],
                        const LigeroQuadraticConstraint lqc[/*nq*/],
                        const InterpolatorFactory &interpolator,
                        const Field &F, const Accumulator *accum) {
    {
      std::vector<Elt> alphal(nl);
      std::vector<std::array<Elt, 3>> alphaq(p_.nq);
      parallel::Buffer<Elt> own_A;
      parallel::Buffer<Elt> &A = a_buffer != nullptr ? *a_buffer : own_A;
      A.assign(p_.nwqrow * p_.w, Elt{});

      // V -> P: alphal and alphaq, one message.
      LigeroTranscript<Field>::gen_alphal(nl, alphal.data(), ts, F);
      LigeroTranscript<Field>::gen_alphaq(alphaq.data(), p_, ts, F);

      {
        profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.rows" : "odd.ligero.rows");
        LigeroCommon<Field>::inner_product_vector(A.data(), p_, nl, nllterm,
                                                  llterm, alphal.data(), lqc,
                                                  alphaq.data(), F);
        if (accum != nullptr) {
          (*accum)(A.data(), alphal.data());
        }
      }

      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.dot" : "odd.ligero.dot");
      std::vector<Elt> z(2 * p_.block);
      arithmetic_proof(z.data(), A.data(), interpolator, F);
      if (tamper_z) {
        tamper_z(z);
      } else {
        // Z is zero at the blinding positions.
        check(Blas<Field>::equal0(p_.r, &z[0], 1, F),
              "Z is nonzero at a blinding position");
      }
      // The sent values: positions [R, BLOCK - 1), then [BLOCK, 2 BLOCK).
      Blas<Field>::copy(p_.w - 1, &proof.y_dot[0], 1, &z[p_.r], 1);
      Blas<Field>::copy(p_.block, &proof.y_dot[p_.w - 1], 1, &z[p_.block], 1);
    }

    // P -> V: Z; the leaves are drawn after it.
    ts.write(&proof.y_dot[0], 1, p_.ny_dot, F);

    {
      std::vector<size_t> idx(p_.nreq);
      // V -> P
      LigeroTranscript<Field>::gen_idx(idx.data(), p_, ts, F);

      // The last challenge point: abort if any point overran its stream
      // budget, before opening any column.
      check(!ts.exhausted(), "Fiat-Shamir challenge stream budget exceeded");

      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.open" : "odd.ligero.open");
      compute_req(proof, idx.data());

      mc_.open(proof.merkle, idx.data(), p_.nreq);
    }
  }

  // The evaluation test's second part (ligero_param.h, "The evaluation
  // test"): V -> P gamma and alphal (one message); P -> V sigma; V -> P
  // rho; NK sumcheck rounds over the witness positions, the high bit first,
  // each P -> V two coefficients then V -> P r_j; P -> V E; V -> P the
  // leaves; P -> V their opening.
  //
  // The rows of the sumcheck and of E, in order: R (the row IU), R' (the
  // row IM), the witness rows; row B is the tableau's row IU + B, and
  // position m of the cube its logical position R + m.  The sums over rows
  // (sigma, each round's two coefficients, E) run as reduce_rows: one
  // partial per fixed chunk of rows, summed in chunk order
  // (util/parallel.h), as H and Z.
  void prove_evaluation(LigeroProof<Field, Hash> &proof,
                        BasicTranscript<Hash> &ts, size_t nl, size_t nllterm,
                        const LigeroLinearConstraint<Field> llterm[/*nllterm*/],
                        const LigeroQuadraticConstraint lqc[/*nq*/],
                        const Field &F, const Accumulator *accum) {
    p_.check_evaluation();
    const size_t k = p_.block, t = p_.r, kappa = p_.w, nk = p_.nk;
    const size_t nrows = 2 + p_.nwrow;
    const size_t half = size_t{1} << (nk - 1);
    const bool cheating =
        tamper_sigma || tamper_round || tamper_e || eval_swap || tamper_gamma;
    std::vector<Elt> alphal(nl);
    parallel::Buffer<Elt> own_A;
    parallel::Buffer<Elt> &A = a_buffer != nullptr ? *a_buffer : own_A;
    A.assign(p_.nwqrow * p_.w, Elt{});

    // V -> P: gamma, drawn after ldt_commit wrote H, then alphal, one
    // message.
    std::vector<Elt> gamma(p_.ngamma());
    LigeroTranscript<Field>::gen_gamma(gamma.data(), p_, ts, F);
    LigeroTranscript<Field>::gen_alphal(nl, alphal.data(), ts, F);
    if (tamper_gamma) {
      tamper_gamma(gamma);
      check(gamma.size() == p_.ngamma(), "tamper_gamma keeps gamma's length");
    }

    {
      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.rows" : "odd.ligero.rows");
      LigeroCommon<Field>::inner_product_vector(
          A.data(), p_, nl, nllterm, llterm, alphal.data(), lqc,
          static_cast<const std::array<Elt, 3> *>(nullptr), F);
      if (accum != nullptr) {
        (*accum)(A.data(), alphal.data());
      }
    }
    if (eval_swap) eval_swap(tableau_, true);

    Elt *const y = proof.y_dot.data();
    std::vector<Elt> a(nrows), r(nk);
    {
      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.dot" : "odd.ligero.dot");
      // ones[j] = j, the number of one bits of a position, as an element.
      std::vector<Elt> ones(nk + 1);
      ones[0] = F.zero();
      for (size_t j = 1; j <= nk; ++j) ones[j] = F.addf(ones[j - 1], F.one());
      auto bits = [](size_t m) { return size_t(__builtin_popcountll(m)); };

      // P -> V: sigma = sum_m R[t + m] + sum_m ones(m) R'[t + m] +
      // sum_i gamma_i sum_m T_i[m], before rho.
      Elt sigma = F.zero();
      reduce_rows(&sigma, 1, nrows, F, [&](size_t b, Elt *v) {
        const Elt *row = &tableau_at(p_.iu + b, t);
        if (b >= 2) {
          Elt sum = F.zero();
          for (size_t m = 0; m < kappa; ++m) F.add(sum, row[m]);
          F.add(v[0], F.mulf(gamma[b - 2], sum));
          return;
        }
        for (size_t m = 0; m < kappa; ++m)
          F.add(v[0], b == 0 ? row[m] : F.mulf(ones[bits(m)], row[m]));
      });
      if (tamper_sigma) tamper_sigma(sigma);
      y[0] = sigma;
      ts.write(&y[0], 1, 1, F);

      // V -> P: rho.  The witness rows' weights are rho times their rows
      // of A, in place.
      Elt rho;
      LigeroTranscript<Field>::gen_eval_scalar(rho, ts, F);
      parallel::for_chunks(
          p_.nwrow, parallel::grain_for(p_.nwrow, parallel::kChunks),
          [&](size_t b0, size_t e0) {
            for (size_t i = b0 * p_.w; i < e0 * p_.w; ++i)
              A[i] = F.mulf(rho, A[i]);
          });

      // Row B's weight and value at the position M < 2^NK.  The weights of
      // R and R' are the constant 1 and the bit count on the whole cube; a
      // witness row's weight is its gamma on the WHOLE cube plus rho times
      // its row of A, which is zero from KAPPA on; every row's value is
      // zero from KAPPA on.  (gamma on the positions [0, KAPPA) only would
      // give E the coefficient gamma MLE([m < KAPPA])(r), not the gamma the
      // verifier reads.)
      auto c0 = [&](size_t b, size_t m) -> Elt {
        if (b == 0) return F.one();
        if (b == 1) return ones[bits(m)];
        const Elt g = gamma[b - 2];
        return m < kappa ? F.addf(g, A[(b - 2) * p_.w + m]) : g;
      };
      auto t0 = [&](size_t b, size_t m) -> Elt {
        return m < kappa ? tableau_at(p_.iu + b, t + m) : F.zero();
      };
      // The rows' tables after the rounds so far: [nrows][half], row B's
      // first 2^(NK - j) entries after j rounds (j >= 1).
      std::vector<Elt> ct(nrows * half), tt(nrows * half);
      for (size_t j = 0; j < nk; ++j) {
        // The tables' length after round j's challenge.
        const size_t h = size_t{1} << (nk - 1 - j);
        Elt c[2] = {F.zero(), F.zero()};
        // Round j: each row folds its tables by the challenge of round
        // j - 1 (none for j = 0), then adds its part of the round
        // polynomial's coefficients: c0 = sum lo lo', c2 = sum (hi - lo)
        // (hi' - lo') over the pairs (m, m + h).
        reduce_rows(c, 2, nrows, F, [&](size_t b, Elt *v) {
          Elt *cb = &ct[b * half], *tb = &tt[b * half];
          if (j == 1) {
            for (size_t m = 0; m < half; ++m) {
              const Elt cl = c0(b, m), tl = t0(b, m);
              cb[m] = F.addf(cl, F.mulf(r[0], F.subf(c0(b, m + half), cl)));
              tb[m] = F.addf(tl, F.mulf(r[0], F.subf(t0(b, m + half), tl)));
            }
          } else if (j > 1) {
            for (size_t m = 0; m < 2 * h; ++m) {
              cb[m] = F.addf(cb[m], F.mulf(r[j - 1],
                                           F.subf(cb[m + 2 * h], cb[m])));
              tb[m] = F.addf(tb[m], F.mulf(r[j - 1],
                                           F.subf(tb[m + 2 * h], tb[m])));
            }
          }
          for (size_t m = 0; m < h; ++m) {
            const Elt cl = j == 0 ? c0(b, m) : cb[m];
            const Elt ch = j == 0 ? c0(b, m + h) : cb[m + h];
            const Elt tl = j == 0 ? t0(b, m) : tb[m];
            const Elt th = j == 0 ? t0(b, m + h) : tb[m + h];
            F.add(v[0], F.mulf(cl, tl));
            F.add(v[1], F.mulf(F.subf(ch, cl), F.subf(th, tl)));
          }
        });
        if (tamper_round) tamper_round(j, c);
        y[1 + 2 * j] = c[0];
        y[2 + 2 * j] = c[1];
        // P -> V the round's two coefficients, then V -> P r_j: the first
        // round's from K without 1 when the cube is no power of two.
        ts.write(&y[1 + 2 * j], 1, 2, F);
        if (j == 0)
          LigeroTranscript<Field>::gen_eval_first(
              r[0], p_.evaluation_first_restricted(), ts, F);
        else
          LigeroTranscript<Field>::gen_eval_scalar(r[j], ts, F);
      }
      // The last challenge: row B's coefficient a_b in E (its weight at r)
      // and <eq(r, .), T_b>, whose products sum to the last round's value.
      Elt last = F.zero();
      reduce_rows(&last, 1, nrows, F, [&](size_t b, Elt *v) {
        Elt cl, ch, tl, th;
        if (nk == 1) {
          cl = c0(b, 0), ch = c0(b, 1), tl = t0(b, 0), th = t0(b, 1);
        } else {
          cl = ct[b * half], ch = ct[b * half + 1];
          tl = tt[b * half], th = tt[b * half + 1];
        }
        a[b] = F.addf(cl, F.mulf(r[nk - 1], F.subf(ch, cl)));
        const Elt tv = F.addf(tl, F.mulf(r[nk - 1], F.subf(th, tl)));
        F.add(v[0], F.mulf(a[b], tv));
      });
      // R's coefficient is 1 and R''s the sum of the challenges, at every
      // challenge.
      Elt lam = F.zero();
      for (size_t j = 0; j < nk; ++j) F.add(lam, r[j]);
      check(a[0] == F.one() && a[1] == lam,
            "evaluation test: the mask rows' coefficients");
      // A witness row's coefficient is gamma_i + rho <eq(r, .), A_i>, the
      // verifier's (A holds rho A in place).
      {
        const std::vector<Elt> bq =
            LigeroCommon<Field>::eq_table(r.data(), nk, F);
        for (size_t i = 0; i < p_.nwrow; ++i)
          check(a[2 + i] == F.addf(gamma[i],
                                   Blas<Field>::dot(kappa, bq.data(), 1,
                                                    &A[i * p_.w], 1, F)),
                "evaluation test: a witness row's coefficient");
      }

      // E = sum_b a_b W_b at the logical positions.
      Elt *const e = &y[1 + 2 * nk];
      Blas<Field>::clear(k, e, 1, F);
      reduce_rows(e, k, nrows, F, [&](size_t b, Elt *v) {
        Blas<Field>::axpy(k, v, 1, a[b], &tableau_at(p_.iu + b, 0), 1, F);
      });
      if (tamper_e) {
        std::vector<Elt> ev(e, e + k);
        tamper_e(ev, r);
        check(ev.size() == k, "tamper_e keeps E's length");
        Blas<Field>::copy(k, e, 1, ev.data(), 1);
      } else if (!cheating) {
        // <eq(r, .), E[t..k)> is the last round's value.
        const std::vector<Elt> bq =
            LigeroCommon<Field>::eq_table(r.data(), nk, F);
        check(Blas<Field>::dot(kappa, bq.data(), 1, &e[t], 1, F) == last,
              "evaluation test: E against the last round's value");
      }
    }
    if (eval_swap) eval_swap(tableau_, false);

    // P -> V: E; the leaves are drawn after it.
    ts.write(&y[1 + 2 * nk], 1, k, F);

    {
      std::vector<size_t> idx(p_.nreq);
      // V -> P
      LigeroTranscript<Field>::gen_idx(idx.data(), p_, ts, F);

      // The last challenge point: abort if any point overran its stream
      // budget, before opening any column.
      check(!ts.exhausted(), "Fiat-Shamir challenge stream budget exceeded");

      profiling::Scope sc(Field::kCharacteristicTwo ? "bin.ligero.open" : "odd.ligero.open");
      compute_req(proof, idx.data());

      mc_.open(proof.merkle, idx.data(), p_.nreq);
    }
  }

  Elt &tableau_at(size_t i, size_t j) {
    size_t ld = p_.block_enc;
    return tableau_[i * ld + j];
  }

  // fill t_[i, [0,n)] with random elements
  // If the base_only flag is true, then the random element is chosen from
  // the base field if F is a field extension.
  void random_row(size_t i, size_t n, RandomEngine &rng, const Field &F) {
    if constexpr (Field::kCharacteristicTwo) {
      // Binary-field sampling consumes fixed-width uniform strings. Batch the
      // entropy request, preserving fresh independent randomness for every
      // cell.
      std::vector<uint8_t> bytes(n * Field::kBytes);
      rng.bytes(bytes.data(), bytes.size());
      size_t at = 0;
      for (size_t j = 0; j < n; ++j)
        tableau_at(i, j) = F.sample([&](size_t count, uint8_t *out) {
          check(count <= bytes.size() - at, "binary sample width");
          std::memcpy(out, bytes.data() + at, count);
          at += count;
        });
      check(at == bytes.size(), "binary sample consumption");
    } else {
      for (size_t j = 0; j < n; ++j)
        tableau_at(i, j) = rng.elt(F);
    }
  }

  void random_subfield_row(size_t i, size_t n, RandomEngine &rng,
                           const Field &F) {
    if constexpr (Field::kCharacteristicTwo) {
      std::vector<uint8_t> bytes(n * Field::kSubFieldBytes);
      rng.bytes(bytes.data(), bytes.size());
      size_t at = 0;
      for (size_t j = 0; j < n; ++j)
        tableau_at(i, j) = F.sample_subfield([&](size_t count, uint8_t *out) {
          check(count <= bytes.size() - at, "binary subfield sample width");
          std::memcpy(out, bytes.data() + at, count);
          at += count;
        });
      check(at == bytes.size(), "binary subfield sample consumption");
    } else {
      for (size_t j = 0; j < n; ++j)
        tableau_at(i, j) = rng.subfield_elt(F);
    }
  }

  // generate the ILDT and IDOT blinding rows
  void layout_blinding_rows(const InterpolatorFactory &interpolator,
                            RandomEngine &rng, const Field &F) {
    {
      // blinds of size [BLOCK]
      const auto interp = interpolator.make(p_.block, p_.block_enc);

      // the low-degree blinding rows ILDT_0, ..., ILDT_{LDT_REPS - 1}, in
      // that order (ILDT_0 first, so one repetition draws as before)
      for (size_t j = 0; j < p_.mode.ldt_reps; ++j) {
        random_row(p_.ildt + j, p_.block, rng, F);
        interp->interpolate(&tableau_at(p_.ildt + j, 0));
      }
    }

    // Split masks have no IDOT or IQUAD row (layout_piece_rows).
    if (p_.mode.split()) return;

    {
      // blinds of size [DBLOCK]
      const auto interp = interpolator.make(p_.dblock, p_.block_enc);

      // dot-product blinding row constrained to SUM(W) = 0. First
      // randomize the dblock:
      random_row(p_.idot, p_.dblock, rng, F);

      // Then constrain to sum(W) = 0
      Elt sum = Blas<Field>::dot1(p_.w, &tableau_at(p_.idot, p_.r), 1, F);
      F.sub(tableau_at(p_.idot, p_.r), sum);

      interp->interpolate(&tableau_at(p_.idot, 0));

      // quadratic-test blinding row constrained to W = 0.  First
      // randomize the entire dblock:
      random_row(p_.iquad, p_.dblock, rng, F);

      // Then constrain to W = 0
      Blas<Field>::clear(p_.w, &tableau_at(p_.iquad, p_.r), 1, F);

      interp->interpolate(&tableau_at(p_.iquad, 0));
    }
  }

  // Extends rows FIRST .. FIRST + N - 1 from their first K entries to
  // BLOCK_ENC, SUB[i] (when given) marking a row of the subfield, in
  // parallel chunks of rows (util/parallel.h). The chunks share one
  // interpolator: interpolate is const and keeps its scratch local.
  void interpolate_rows(size_t first, size_t n, size_t k,
                        const InterpolatorFactory &interpolator,
                        const std::vector<char> *sub = nullptr) {
    const auto interp = interpolator.make(k, p_.block_enc);
    if (device_extend(*interp, first, n, k, sub)) return;
    if (device_extend_binary(*interp, first, n)) return;
    parallel::for_chunks(
        n, parallel::grain_for(n, parallel::kChunks), [&](size_t b, size_t e) {
          for (size_t i = b; i < e; ++i) {
            if (sub != nullptr)
              interp->interpolate(&tableau_at(first + i, 0), (*sub)[i] != 0);
            else
              interp->interpolate(&tableau_at(first + i, 0));
          }
        });
  }

  // The same extension on the device backend (gpu/gpu_backend.h,
  // extend_rows), when the interpolator has a device description (the
  // Goldilocks subgroup code) and the batch is past the crossover: every
  // row's coordinates in one pass. A subfield row's other coordinates are
  // then zeroed, as the interpolator leaves them. Returns false when the
  // rows are still to be extended on the CPU.
  template <class Interp>
  bool device_extend(const Interp &interp, size_t first, size_t n, size_t k,
                     const std::vector<char> *sub) {
    if constexpr (requires { interp.device_code(); }) {
      const auto code = interp.device_code();
      if (!code || n == 0 || code->n != k || code->m != p_.block_enc ||
          sizeof(Elt) != 8 * code->comps ||
          !gpu::use_for_extend(n * p_.block_enc * code->comps,
                               parallel::current != nullptr))
        return false;
      gpu::extend_rows(*code,
                       reinterpret_cast<uint64_t *>(&tableau_at(first, 0)), n,
                       p_.block_enc);
      if (sub != nullptr && code->comps > 1) {
        for (size_t i = 0; i < n; ++i) {
          if ((*sub)[i] == 0) continue;
          uint64_t *row =
              reinterpret_cast<uint64_t *>(&tableau_at(first + i, 0));
          for (size_t t = k; t < p_.block_enc; ++t)
            for (size_t c = 1; c < code->comps; ++c)
              row[t * code->comps + c] = 0;
        }
      }
      return true;
    } else {
      return false;
    }
  }

  // The binary-field rows on the device backend (gpu/gpu_backend.h,
  // binary_coset_fft), when the interpolator is the additive transform's
  // (gf2k/lch14_reed_solomon.h) and the device's binary arithmetic pays: the
  // host computes each row's first block and coefficients, the device every
  // later coset. Returns false when the rows are still to be extended on the
  // CPU.
  template <class Interp>
  bool device_extend_binary(const Interp &interp, size_t first, size_t n) {
    if constexpr (Field::kCharacteristicTwo &&
                  gpu::MemoryIsEncoding<Field>::value &&
                  requires(Elt *y) { interp.first_block(y, y); }) {
      const size_t fftn = interp.fft_size(), m = p_.block_enc;
      if (n == 0 || fftn >= m) return false;
      const size_t nc = (m + fftn - 1) / fftn - 1;
      if (!gpu::use_for_binary(n * nc * fftn, parallel::current != nullptr))
        return false;
      const size_t L = sizeof(Elt) / 4;
      std::vector<Elt> coeffs(n * fftn), out(n * nc * fftn);
      parallel::for_each(n, parallel::grain_for(n, parallel::kChunks),
                         [&](size_t i) {
        interp.first_block(&tableau_at(first + i, 0), &coeffs[i * fftn]);
      });
      gpu::BinaryCode code;
      code.limbs = L;
      code.l = interp.log_size();
      code.first = 1;
      code.nc = nc;
      code.bits = static_cast<unsigned>(std::bit_width(m - 1));
      if (code.bits <= code.l) code.bits = code.l + 1;
      const std::vector<Elt> what = interp.device_table(code.bits);
      code.what = reinterpret_cast<const uint32_t *>(what.data());
      gpu::binary_coset_fft(code,
                            reinterpret_cast<const uint32_t *>(coeffs.data()),
                            fftn * L, n,
                            reinterpret_cast<uint32_t *>(out.data()),
                            nc * fftn * L);
      for (size_t i = 0; i < n; ++i)
        std::copy_n(&out[i * nc * fftn], m - fftn,
                    &tableau_at(first + i, fftn));
      return true;
    } else {
      return false;
    }
  }

  void layout_witness_rows(const Elt W[/*nw*/], size_t subfield_boundary,
                           const InterpolatorFactory &interpolator,
                           RandomEngine &rng, const Field &F) {
    // The rows' random and witness entries first, in row order (the RNG's
    // order), then their extensions in parallel.
    std::vector<char> sub(p_.nwrow);
    // witness row EXTEND([RANDOM[R], WITNESS[W]], BLOCK)
    for (size_t i = 0; i < p_.nwrow; ++i) {
      // TRUE if the entire row is in the subfield
      bool subfield_only = ((i + 1) * p_.w <= subfield_boundary);

      if (subfield_only) {
        random_subfield_row(i + p_.iw, p_.r, rng, F);
      } else {
        random_row(i + p_.iw, p_.r, rng, F);
      }

      // Set the WITNESS columns to zero first, and then
      // overwrite with the witnesses that actually exist
      Blas<Field>::clear(p_.w, &tableau_at(i + p_.iw, p_.r), 1, F);
      size_t max_col = std::min(p_.w, p_.nw - i * p_.w);
      Blas<Field>::copy(max_col, &tableau_at(i + p_.iw, p_.r), 1, &W[i * p_.w],
                        1);
      sub[i] = subfield_only ? 1 : 0;
    }
    interpolate_rows(p_.iw, p_.nwrow, p_.block, interpolator, &sub);
  }

  void layout_quadratic_rows(const Elt W[/*nw*/],
                             const LigeroQuadraticConstraint lqc[/*nq*/],
                             const InterpolatorFactory &interpolator,
                             RandomEngine &rng, const Field &F) {
    // copy the multiplicand witnesses into the quadratic rows
    size_t iqx = p_.iq;
    size_t iqy = iqx + p_.nqtriples;
    size_t iqz = iqy + p_.nqtriples;

    for (size_t i = 0; i < p_.nqtriples; ++i) {
      random_row(iqx + i, p_.r, rng, F);
      random_row(iqy + i, p_.r, rng, F);
      random_row(iqz + i, p_.r, rng, F);

      // clear everything first, then overwrite the witnesses that
      // actually exist
      Blas<Field>::clear(p_.w, &tableau_at(iqx + i, p_.r), 1, F);
      Blas<Field>::clear(p_.w, &tableau_at(iqy + i, p_.r), 1, F);
      Blas<Field>::clear(p_.w, &tableau_at(iqz + i, p_.r), 1, F);

      for (size_t j = 0; j < p_.w && j + i * p_.w < p_.nq; ++j) {
        const auto *l = &lqc[j + i * p_.w];
        check(l->x < p_.nw, "l->x < p_.nw");
        check(l->y < p_.nw, "l->y < p_.nw");
        check(l->z < p_.nw, "l->z < p_.nw");
        check(W[l->z] == F.mulf(W[l->x], W[l->y]),
              "invalid quadratic constraints");
        tableau_at(iqx + i, j + p_.r) = W[l->x];
        tableau_at(iqy + i, j + p_.r) = W[l->y];
        tableau_at(iqz + i, j + p_.r) = W[l->z];
      }
    }
    // The x, y and z rows are consecutive: their extensions in parallel.
    interpolate_rows(iqx, 3 * p_.nqtriples, p_.block, interpolator);
  }

  // The mask of split piece rows IA, IA + 1, IA + 2 (A, C, B) at position
  // i < DBLOCK: A_i + LO_i C_i + HI_i B_i, with LO = Y^(BLOCK - NREQ) and
  // HI = Y^BLOCK.
  Elt split_mask(size_t ia, size_t i, const std::vector<Elt> &lo,
                 const std::vector<Elt> &hi, const Field &F) {
    Elt m = tableau_at(ia, i);
    F.add(m, F.mulf(lo[i], tableau_at(ia + 1, i)));
    F.add(m, F.mulf(hi[i], tableau_at(ia + 2, i)));
    return m;
  }

  // The split piece rows (LigeroMasking::kSplit).  For each mask, the
  // triple (A, C, B) is uniform among the triples whose recombination
  // M = A + Y^(BLOCK - NREQ) C + Y^BLOCK B satisfies the mask's constraint
  // on the witness positions [R, BLOCK): sum zero for IDOT, zero for IQUAD.
  // The map (A, C, B) -> M is linear and onto the polynomials of degree
  // <= 2 BLOCK - 2, so M is distributed as the untested mask row and, given
  // M, the triple is M's block split plus a uniform kernel element.  C and B
  // are uniform; A is uniform except at the witness positions, which the
  // constraint fixes.
  void layout_piece_rows(const InterpolatorFactory &interpolator,
                         RandomEngine &rng, const Field &F) {
    const std::vector<Elt> y =
        LigeroCommon<Field>::split_points(p_, interpolator, F);
    std::vector<Elt> lo(p_.dblock), hi(p_.dblock);
    for (size_t i = 0; i < p_.dblock; ++i)
      LigeroCommon<Field>::split_shifts(lo[i], hi[i], y[i], p_, F);

    const auto interp = interpolator.make(p_.block, p_.block_enc);
    const auto interpB = interpolator.make(p_.block - 1, p_.block_enc);
    for (size_t m = 0; m < 2; ++m) {
      const size_t ia = p_.ipiece + 3 * m, ic = ia + 1, ib = ia + 2;
      random_row(ic, p_.block, rng, F);
      interp->interpolate(&tableau_at(ic, 0));
      random_row(ib, p_.block - 1, rng, F);
      interpB->interpolate(&tableau_at(ib, 0));
      random_row(ia, p_.block, rng, F);
      if (m == 0) {
        // IDOT: the mask sums to zero over the witness positions.
        Elt sum = F.zero();
        for (size_t j = 0; j < p_.w; ++j)
          F.add(sum, split_mask(ia, p_.r + j, lo, hi, F));
        F.sub(tableau_at(ia, p_.r), sum);
      } else {
        // IQUAD: the mask is zero at the witness positions.
        for (size_t j = 0; j < p_.w; ++j) {
          const size_t i = p_.r + j;
          Elt c = F.mulf(lo[i], tableau_at(ic, i));
          F.add(c, F.mulf(hi[i], tableau_at(ib, i)));
          Elt a = F.zero();
          F.sub(a, c);
          tableau_at(ia, i) = a;
        }
      }
      interp->interpolate(&tableau_at(ia, 0));

      // The mask the responses use, at positions [0, DBLOCK).
      masks_[m].resize(p_.dblock);
      for (size_t i = 0; i < p_.dblock; ++i)
        masks_[m][i] = split_mask(ia, i, lo, hi, F);
    }
  }

  // The polynomial opening test's mask rows, in the order fstar_0, ...,
  // fstar_{LDT_REPS - 1}, u, m (R and R' under the evaluation test).  A
  // row fstar is
  // f + Y^BLOCK g for f uniform of degree < BLOCK (its values at
  // [0, BLOCK)) and g uniform of degree < POLY_S (its coefficients in Y):
  // uniform among the polynomials of degree < BLOCK + POLY_S.
  void layout_polynomial_masks(const InterpolatorFactory &interpolator,
                               RandomEngine &rng, const Field &F) {
    const auto interp = interpolator.make(p_.block, p_.block_enc);
    const size_t s = p_.mode.poly_s;
    for (size_t j = 0; j < p_.mode.ldt_reps; ++j) {
      const size_t row = p_.ildt + j;
      random_row(row, p_.block, rng, F);
      interp->interpolate(&tableau_at(row, 0));
      std::vector<Elt> g(s);
      for (size_t i = 0; i < s; ++i) g[i] = rng.elt(F);
      if (s == 0) continue;
      const Elt *ypts = tab_->y.data(), *yk = tab_->yk.data();
      parallel::for_each(
          p_.block_enc, parallel::grain_for(p_.block_enc, parallel::kChunks),
          [&](size_t i) {
            F.add(tableau_at(row, i),
                  LigeroCommon<Field>::mul_point(
                      LigeroCommon<Field>::horner(g.data(), s, ypts[i], F),
                      yk[i], F));
          });
    }

    // u: uniform of degree < BLOCK.
    random_row(p_.iu, p_.block, rng, F);
    interp->interpolate(&tableau_at(p_.iu, 0));

    // m: uniform of degree < BLOCK with its witness positions summing to 0.
    // Under the evaluation test the rows IU and IM are the mask rows R and
    // R': BLOCK uniform cells each, drawn for that row alone, with no
    // condition.
    random_row(p_.im, p_.block, rng, F);
    if (!p_.mode.evaluation()) {
      Elt sum = Blas<Field>::dot1(p_.w, &tableau_at(p_.im, p_.r), 1, F);
      F.sub(tableau_at(p_.im, p_.r), sum);
    }
    interp->interpolate(&tableau_at(p_.im, 0));
  }

  // The polynomial opening test's left and right rows: triple i's left row
  // [RANDOM[R], the constraints' W[x]] and right row [RANDOM[R], the
  // constraints' W[y]], HBLOCK elements each, extended as polynomials of
  // degree < HBLOCK.
  void layout_operand_rows(const Elt W[/*nw*/],
                           const LigeroQuadraticConstraint lqc[/*nq*/],
                           const InterpolatorFactory &interpolator,
                           RandomEngine &rng, const Field &F) {
    if (p_.nqtriples == 0) return;
    size_t iql = p_.iq;
    size_t iqr = iql + p_.nqtriples;
    for (size_t i = 0; i < p_.nqtriples; ++i) {
      random_row(iql + i, p_.r, rng, F);
      random_row(iqr + i, p_.r, rng, F);
      Blas<Field>::clear(p_.wq, &tableau_at(iql + i, p_.r), 1, F);
      Blas<Field>::clear(p_.wq, &tableau_at(iqr + i, p_.r), 1, F);
      for (size_t j = 0; j < p_.wq && j + i * p_.wq < p_.nq; ++j) {
        const auto *l = &lqc[j + i * p_.wq];
        check(l->x < p_.nw, "l->x < p_.nw");
        check(l->y < p_.nw, "l->y < p_.nw");
        check(l->z < p_.nw, "l->z < p_.nw");
        check(W[l->z] == F.mulf(W[l->x], W[l->y]),
              "invalid quadratic constraints");
        tableau_at(iql + i, j + p_.r) = W[l->x];
        tableau_at(iqr + i, j + p_.r) = W[l->y];
      }
    }
    interpolate_rows(iql, 2 * p_.nqtriples, p_.hblock, interpolator);
  }

  void layout(const Elt W[/*nw*/], size_t subfield_boundary,
              const LigeroQuadraticConstraint lqc[/*nq*/],
              const InterpolatorFactory &interpolator, RandomEngine &rng,
              const Field &F) {
    // The tableau's rows are written here, before the tree, and read after.
    check(!committed_, "the tableau is laid out before the commitment");
    if (p_.mode.polynomial()) {
      // Every witness row holds R = NREQ blinding cells (the witness rows
      // of layout_witness_rows, the operand rows of layout_operand_rows).
      check(p_.r == p_.nreq, "polynomial test: blinding cells per row");
      // The mask rows are rows of their own before every witness row, and
      // the evaluation test's dimensions.
      p_.check_polynomial_masks();
      p_.check_evaluation();
      tab_ = LigeroCommon<Field>::polynomial_tables(p_, interpolator, F);
      // A polynomial of degree POLY_S at the first LDT_DIRECT positions,
      // extended to the low-degree response's positions (batch_proof).
      ldt_direct_ = std::bit_ceil(p_.mode.poly_s + 1);
      if (ldt_direct_ < p_.ny_ldt)
        ldt_ext_ = interpolator.make(ldt_direct_, p_.ny_ldt);
      layout_polynomial_masks(interpolator, rng, F);
      layout_witness_rows(W, subfield_boundary, interpolator, rng, F);
      layout_operand_rows(W, lqc, interpolator, rng, F);
      return;
    }
    layout_blinding_rows(interpolator, rng, F);
    layout_witness_rows(W, subfield_boundary, interpolator, rng, F);
    layout_quadratic_rows(W, lqc, interpolator, rng, F);
    if (p_.mode.split()) layout_piece_rows(interpolator, rng, F);
  }

  // The mask of the dot-product (M = 0) or quadratic (M = 1) response at
  // positions [0, DBLOCK): the IDOT or IQUAD row, or the split pieces'
  // recombination.
  void mask_row(Elt y[/*dblock*/], size_t m, const Field &F) {
    if (!p_.mode.split()) {
      Blas<Field>::copy(p_.dblock, y, 1,
                        &tableau_at(m == 0 ? p_.idot : p_.iquad, 0), 1);
      return;
    }
    Blas<Field>::copy(p_.dblock, y, 1, masks_[m].data(), 1);
  }

  // ACC (N entries) += sum over rows i in [0, NROWS) of ROW(i, part),
  // ROW adding row i's contribution to the partial PART: one partial per
  // fixed chunk of rows, summed in chunk order (util/parallel.h).
  template <class RowFn>
  void reduce_rows(Elt acc[/*n*/], size_t n, size_t nrows, const Field &F,
                   RowFn row) {
    const size_t grain = parallel::grain_for(nrows, parallel::kChunks);
    const size_t nc = parallel::chunks(nrows, grain);
    std::vector<std::vector<Elt>> part(nc);
    parallel::for_chunks(nrows, grain, [&](size_t b, size_t e) {
      auto &v = part[b / grain];
      v.assign(n, F.zero());
      for (size_t i = b; i < e; ++i) row(i, v.data());
    });
    for (const auto &v : part)
      for (size_t j = 0; j < n; ++j) F.add(acc[j], v[j]);
  }

  // Repetition REP's response: its blinding row ILDT_REP with coefficient
  // 1, and the low-degree rows with its challenge U_LDT.
  void low_degree_proof(Elt y[/*block*/], const Elt u_ldt[/*nldt*/],
                        size_t rep, const Field &F) {
    // ILDT_REP blinding row with coefficient 1
    Blas<Field>::copy(p_.block, y, 1, &tableau_at(p_.ildt + rep, 0), 1);

    // all witness, quadratic and piece rows with coefficient u_ldt[]
    reduce_rows(y, p_.block, p_.nldt, F, [&](size_t i, Elt *v) {
      Blas<Field>::axpy(p_.block, v, 1, u_ldt[i], &tableau_at(i + p_.iw, 0), 1,
                        F);
    });
  }

  // The polynomial opening test: row B of the rows u, m, the witness, left,
  // right and output rows (the batched rows of a repetition) at
  // position J, for a row of the tableau its entry and for an output row
  // the product of its triple's left and right entries.
  Elt batched_at(size_t b, size_t j, const Field &F) {
    const size_t committed = 2 + p_.nwrow + 2 * p_.nqtriples;
    if (b < committed) return tableau_at(p_.iu + b, j);
    const size_t i = b - committed;
    return F.mulf(tableau_at(p_.iq + i, j),
                  tableau_at(p_.iq + p_.nqtriples + i, j));
  }

  // Repetition REP's H at the positions [0, BLOCK + POLY_S): its row fstar
  // with coefficient 1, and each batched row times its polynomial of
  // BATCH (POLY_S + 1 coefficients in Y per row).
  void batch_proof(Elt y[/*block + poly_s*/],
                   const Elt batch[/*nldt, poly_s + 1*/], size_t rep,
                   const Field &F) {
    const size_t n = p_.ny_ldt, s1 = p_.mode.poly_s + 1;
    Blas<Field>::copy(n, y, 1, &tableau_at(p_.ildt + rep, 0), 1);
    const size_t rows = omit_output_h ? p_.nldt - p_.nqtriples : p_.nldt;
    const Elt *ypts = tab_->y.data();
    // A row's polynomial at the first LDT_DIRECT positions (Horner), then
    // at the rest by the encoder's extension: the same values as Horner at
    // all N positions, for about N / LDT_DIRECT times fewer
    // multiplications.
    const size_t direct = ldt_ext_ ? ldt_direct_ : n;
    reduce_rows(y, n, rows, F, [&](size_t b, Elt *v) {
      // The row's polynomial at every position, then times the row.
      std::vector<Elt> e(n);
      LigeroCommon<Field>::horner_points(e.data(), &batch[b * s1], s1, ypts,
                                         direct, F);
      if (direct < n) ldt_ext_->interpolate(e.data());
      for (size_t j = 0; j < n; ++j)
        F.add(v[j], F.mulf(e[j], batched_at(b, j, F)));
    });
  }

  // The polynomial opening test's Z at the positions [0, 2 BLOCK): each
  // row of A as the polynomial of degree < BLOCK that is zero at the
  // blinding positions, times its row (a witness, left, right or output
  // row), plus V u + z_R m.
  void arithmetic_proof(Elt z[/*2 block*/], const Elt A[/*nwqrow, w*/],
                        const InterpolatorFactory &interpolator,
                        const Field &F) {
    const size_t n = 2 * p_.block;
    const Elt *vv = tab_->v.data(), *zr = tab_->zr.data();
    for (size_t j = 0; j < n; ++j) {
      z[j] = F.mulf(vv[j], tableau_at(p_.iu, j));
      F.add(z[j], F.mulf(zr[j], tableau_at(p_.im, j)));
    }
    // One interpolator for every chunk (interpolate is const).
    const auto interpA = interpolator.make(p_.block, n);
    const size_t rows = omit_output_z ? p_.nwqrow - p_.nqtriples : p_.nwqrow;
    reduce_rows(z, n, rows, F, [&](size_t i, Elt *acc) {
      std::vector<Elt> Aext(n);
      LigeroCommon<Field>::layout_Aext(&Aext[0], p_, i, &A[0], F);
      interpA->interpolate(&Aext[0]);
      // Row i of A is batched row 2 + i.
      for (size_t j = 0; j < n; ++j)
        F.add(acc[j], F.mulf(Aext[j], batched_at(2 + i, j, F)));
    });
  }

  void dot_proof(Elt y[/*dblock*/], const Elt A[/*nwqrow, w*/],
                 const InterpolatorFactory &interpolator, const Field &F) {
    // One interpolator for every chunk (interpolate is const).
    const auto interpA = interpolator.make(p_.block, p_.dblock);

    // the dot-product mask with coefficient 1
    mask_row(y, 0, F);

    const size_t grain = parallel::grain_for(p_.nwqrow, parallel::kChunks);
    const size_t nc = parallel::chunks(p_.nwqrow, grain);
    std::vector<std::vector<Elt>> part(nc);
    parallel::for_chunks(p_.nwqrow, grain, [&](size_t b, size_t e) {
      std::vector<Elt> Aext(p_.dblock);
      auto &v = part[b / grain];
      v.assign(p_.dblock, F.zero());
      for (size_t i = b; i < e; ++i) {
        LigeroCommon<Field>::layout_Aext(&Aext[0], p_, i, &A[0], F);
        interpA->interpolate(&Aext[0]);

        // Accumulate y += A \otimes W.
        Blas<Field>::vaxpy(p_.dblock, v.data(), 1, &Aext[0], 1,
                           &tableau_at(i + p_.iw, 0), 1, F);
      }
    });
    for (const auto &v : part)
      for (size_t j = 0; j < p_.dblock; ++j) F.add(y[j], v[j]);
  }

  void quadratic_proof(Elt y0[/*r*/], Elt y2[/*dblock - block*/],
                       const Elt u_quad[/*nqtriples*/], const Field &F) {
    std::vector<Elt> y(p_.dblock);
    std::vector<Elt> tmp(p_.dblock);

    // the quadratic-test mask with coefficient 1
    mask_row(&y[0], 1, F);

    size_t iqx = p_.iq;
    size_t iqy = iqx + p_.nqtriples;
    size_t iqz = iqy + p_.nqtriples;

    (void)tmp;
    reduce_rows(&y[0], p_.dblock, p_.nqtriples, F, [&](size_t i, Elt *v) {
      // y += u_quad[i] * (z[i] - x[i] * y[i])
      std::vector<Elt> t(&tableau_at(iqz + i, 0), &tableau_at(iqz + i, 0) + p_.dblock);

      // t -= x[i] \otimes y[i]
      Blas<Field>::vymax(p_.dblock, &t[0], 1, &tableau_at(iqx + i, 0), 1,
                         &tableau_at(iqy + i, 0), 1, F);

      // y += u_quad[i] * t
      Blas<Field>::axpy(p_.dblock, v, 1, u_quad[i], &t[0], 1, F);
    });

    // sanity check: the W part of Y is zero
    bool ok = Blas<Field>::equal0(p_.w, &y[p_.r], 1, F);
    check(ok, "W part is nonzero");

    // extract the first and last parts
    Blas<Field>::copy(p_.r, y0, 1, &y[0], 1);
    Blas<Field>::copy(p_.dblock - p_.block, y2, 1, &y[p_.block], 1);
  }

  void compute_req(LigeroProof<Field, Hash> &proof,
                   const size_t idx[/*nreq*/]) {
    parallel::for_each(p_.nrow, parallel::grain_for(p_.nrow, parallel::kChunks),
                       [&](size_t i) {
      Blas<Field>::gather(p_.nreq, &proof.req_at(i, 0),
                          &tableau_at(i, p_.dblock), idx);
    });
  }

  const LigeroParam<Field, Hash> p_; /* safer to make copy */
  BasicMerkleCommitment<Hash> mc_;
  std::vector<Elt> tableau_ /*[nrow, block_enc]*/;
  // The commitment's tree is built (commit_compute), and the commit round
  // has run (ldt_commit).
  bool committed_ = false;
  bool ldt_done_ = false;
  // Split masks: the dot-product and quadratic masks at [0, DBLOCK).
  std::vector<Elt> masks_[2];
  // The polynomial opening test: the tableau's public tables
  // (LigeroCommon::polynomial_tables).
  std::shared_ptr<const LigeroPolynomialTables<Field>> tab_;
  // The encoder's extension from LDT_DIRECT positions to NY_LDT (set with
  // TAB_): the points are the encoder's own (subfield_points), so it
  // extends a polynomial of degree POLY_S < LDT_DIRECT exactly.
  // LDT_DIRECT is POLY_S + 1 rounded up to a power of two, a count every
  // encoder extends from (SubgroupReedSolomon takes no other).
  size_t ldt_direct_ = 0;
  decltype(std::declval<const InterpolatorFactory &>().make(0, 0)) ldt_ext_;
};
} // namespace proofs

#endif // PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_PROVER_H_
