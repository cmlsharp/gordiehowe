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
// Modified 2026 by Chad Sharp and Paul Grubbs: LigeroMode (list radius, split masks, LDT repetitions), Hash-templated sizes and layout, extra piece rows, chunked column_hash, the polynomial opening test (LigeroMasking::kPolynomial), its public tables per tableau and the evaluation test (LigeroMode::poly_evaluation)

#ifndef PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_PARAM_H_
#define PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_PARAM_H_

#include <stddef.h>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <map>
#include <memory>
#include <mutex>
#include <utility>
#include <vector>

#include "algebra/blas.h"
#include "algebra/utility.h"
#include "merkle/merkle_commitment.h"
#include "merkle/merkle_tree.h"
#include "random/transcript.h"
#include "util/parallel.h"
#include "util/ceildiv.h"
#include "util/crypto.h"
#include "util/panic.h"

/*

  This is an implementation of the Ligero protocol described in

    Ligero: Lightweight Sublinear Arguments
            Without a Trusted Setup,

    Scott Ames and Carmit Hazay and Yuval Ishai and
    Muthuramakrishnan Venkitasubramaniam,
    https://eprint.iacr.org/2022/1608
    doi = {10.1145/3133956},

  The main data structure in the prover is a 2D array which we call a
  tableau organized as follows.

  Fix a block size BLOCK and let DBLOCK = 2 * BLOCK - 1.  Fix another
  quantity BLOCK_EXT >= 0.

  Each row in the tableau has the form [X XD XEXT], where X is a row
  of BLOCK elements, XD is a row of BLOCK - 1 elements, and XEXT is a
  row of BLOCK_EXT elements.  We call the X part the "block" and the
  XEXT part the "extension".

  Let BLOCK_ENC = 2 * BLOCK - 1 + BLOCK_EXT = DBLOCK + BLOCK_EXT be
  the total size of the row.

  A "witness block" has the form [RANDOM[R], WITNESS[W]], where R + W
  = BLOCK.  The randomess (of size R) is used for zero-knowledge
  blinding. Although not strictly required by Ligero, we require W >=
  R to avoid wasting too much space, so that a witness block is at
  least half full.

  A block is interpreted as evaluations of some polynomial at point
  INJ(j) for 0 <= j < BLOCK, where INJ(.) is some field-specific
  injection that injects small natural numbers into distinct field
  elements.  With the condition that the degree of the polynomial be
  less than BLOCK, the polynomial is uniquely determined, and the rest
  [XD XEXT] of the row is then computed as the evaluations of that
  polynomial for BLOCK <= j < BLOCK_ENC.

  To the extent that Ligero is based on Reed-Solomon codes, X is the
  "message" and XEXT is the "codeword". The "rate" is thus BLOCK /
  BLOCK_EXT.

  However, Ligero also needs products of two polynomials of degree
  less than BLOCK, so that the product has degree less than 2 * BLOCK
  - 1 = DBLOCK.  XD exists in the tableau to facilitate the
  computation of these products.  For zero knowledge, the indices of
  XD must be distinct from the indices of BLOCK_EXT.

  We now discuss the row structure of the tableau.  The first three
  rows are special and used for zero-knowledge blinding purposes.

  The first row, row ILDT for ILDT = 0, used for the low-degree test,
  consists of BLOCK random field elements, extended to BLOCK_ENC.

  The second row, row IDOT for IDOT = 1, used in the linear test,
  consists of DBLOCK random field elements, with the additional
  constraint that its WITNESS portion (indices R through R + W - 1)
  sum to 0.  As usual, the row is extended to BLOCK_ENC by interpolation.

  The third row, row IQUAD for IQUAD = 2, used in the quadratic test,
  consists of DBLOCK random field elements, with the additional
  constraint that the WITNESS portion of the block be zero.  Thus, the
  structure is really [RANDOM[R] ZERO[W] RANDOM[BLOCK-1]], extended to
  BLOCK_ENC by interpolation.

  The next group of "witness rows" IW <= I < IQ for IW = 3, stores
  witnesses.  Each row is a witness block extended to BLOCK_ENC.

  The next group of "quadratic" rows IQ <= I < NROW, has the same
  syntactic structure as the "witness" rows, but they are used in the
  quadratic check in addition to the linear check.  In Ligero, a
  quadratic constraint induces three entries in three quadratic rows.
  Thus, for NQ total quadratic constraints and W useful entries per
  row, we have a total of 3 * (NQ / W) quadratic rows.  To enforce
  this structure, the code stores NQTRIPLES = (NQ / W) instead of the
  number 3 * NQTRIPLES of rows.

 */

namespace proofs {

// The masking of the dot-product and quadratic-test responses.
//
//   kUntested: the IDOT and IQUAD rows above, of DBLOCK random elements,
//     outside the low-degree test.
//   kSplit: each mask M (degree <= 2 BLOCK - 2, distributed as the IDOT or
//     IQUAD row) is committed as three rows of block BLOCK, A, C and B, with
//     M = A + Y^(BLOCK - NREQ) C + Y^BLOCK B (deg A, deg C < BLOCK,
//     deg B < BLOCK - 1).  The split is uniform among all such triples.  The
//     six piece rows (IDOT's A, C, B, then IQUAD's A, C, B) are the last six
//     rows of the tableau; they join the low-degree test and the column
//     openings, and the verifier evaluates each mask at an opened column from
//     the piece rows.  Y is the evaluation point, normalized by the affine map
//     that sends the first two block points to 0 and 1 (the identity where
//     those points are 0 and 1).  Needs 2 NREQ <= BLOCK.
//   kPolynomial: the polynomial opening test, a different tableau and test
//     (see "The polynomial opening test" below).  Needs LIST_RADIUS.
enum class LigeroMasking { kUntested, kSplit, kPolynomial };

// The polynomial opening test (LigeroMasking::kPolynomial).
//
// Row positions.  A row has BLOCK_ENC = BLOCK + N positions: the logical
// positions [0, BLOCK), never opened, then the N leaves at positions
// [BLOCK, BLOCK + N).  There is no extension region: DBLOCK, the position of
// the first leaf, is BLOCK.  Y_i is the evaluation point of position i under
// the affine map that sends the points of positions 0 and 1 to 0 and 1
// (LigeroCommon::split_points); a polynomial "in Y" below is a polynomial in
// the evaluation point of the same degree.
//
// Committed rows, k = BLOCK, t = NREQ, s = POLY_S, h = HBLOCK = (k + 1) / 2,
// rho = LDT_REPS:
//
//   IFSTAR + j  rho rows  a uniform polynomial of degree < k + s
//   IU          1 row     a uniform polynomial of degree < k
//   IM          1 row     degree < k, uniform at [0, k) but for the sum of
//                         its values at [t, k), which is zero
//   IW ...      NWROW     [t uniform | k - t witnesses], degree < k; a row
//                         wholly below the subfield boundary has subfield
//                         blinding
//   IQ ...      2 NQTRIPLES  the left rows then the right rows:
//                         [t uniform | h - t operand copies], encoded from
//                         its h values, degree < h
//
// A triple's output row is not committed: it is the pointwise product of
// its left and right rows (degree <= 2h - 2 < k).  Every committed row that
// holds a witness holds t blinding cells (LigeroParam::sanity checks the
// dimensions).
//
// The batched rows of a repetition, in order: IU, IM, the witness rows, the
// left rows, the right rows, the output rows; NLDT = 2 + NWROW +
// 3 NQTRIPLES of them.
//
// Protocol (LigeroProver, LigeroVerifier):
//   1. after the commitment (ldt_commit): V -> P the batching challenge,
//      rho x NLDT x (s + 1) elements, B_i the polynomial in Y with the s + 1
//      coefficients of batched row i (constant term first); P -> V per
//      repetition H = fstar + sum_i B_i W_i, as its k + s values at
//      positions [0, k + s);
//   2. at the end (prove): V -> P alphal, one element per linear
//      constraint, and alphaq, three per quadratic constraint; P -> V
//      Z = sum_i C_i W_i + V u + z_R m over the witness, left, right and
//      output rows i, where C_i is the polynomial of degree < k that is 0 at
//      positions [0, t) and row i of the inner-product vector A at [t, k), V
//      is the monic polynomial in Y of degree k that vanishes at the logical
//      positions, and z_R the polynomial of degree < k that is 0 at [0, t)
//      and 1 at [t, k).  Z has degree < 2k, is 0 at positions [0, t), and
//      its values at [t, k) sum to <b, alphal>; it is sent as its values at
//      positions [t, k - 1) and [k, 2k), 2k - t - 1 elements;
//   3. V -> P t distinct leaves; P -> V the entries there of the committed
//      rows but the rows fstar and u (m, the witness, left and right rows),
//      the leaves' nonces and the Merkle path.
// The verifier sets Z to 0 at [0, t) and to <b, alphal> minus the sent
// values of [t, k - 1) at position k - 1.  At each opened leaf it computes
// the output rows' entries as the products of their left and right
// entries, then the entry of u from Z's equation there,
//   u = (Z - z_R m - sum_i C_i W_i) / V
// (V is nonzero at a leaf), then each repetition's entry of fstar from H's,
//   fstar = H - sum_i B_i W_i   over the batched rows i, u and m among them,
// and checks the Merkle path of the columns so completed: the sent entries
// with the computed ones at the rows fstar and u, in the leaf's encoding.
// The two equations hold on the completed column by construction, so the
// path is what binds them to the commitment; a proof is accepted exactly
// when the proof with those entries written out passes the Merkle check
// and both equations at every opened leaf.
//
// The evaluation test (LigeroMode::poly_evaluation; one repetition and a
// tableau without products).  The linear response Z is replaced by a
// sumcheck over the witness positions of a row and one row combination E of
// degree < k, the one response in which the rows are combined after H.  The tableau
// is the polynomial test's, with the rows IU and IM two mask rows R and R'
// of k uniform cells each (no sum condition): fstar 0, R 1, R' 2, the
// witness rows from 3, and NLDT = 2 + NWROW batched rows (R, R', the
// witness rows).
//
// The cube.  kappa = k - t = W positions, NK = ceil(log2 kappa) variables;
// position m < kappa is the logical position t + m of a row, so the t
// blinding positions [0, t) of every row, the mask rows among them, are no
// positions of the cube.  T_i[m] is row i's value at the logical position
// t + m, and zero for kappa <= m < 2^NK.  The weights, as multilinear
// polynomials on the cube: R has the constant 1; R' has Lambda(x) = x_1 +
// ... + x_NK, the number of one bits of the position, as an element of K;
// witness row i has gamma_i on the whole cube plus rho c_i, c_i row i of
// the inner-product vector A (zero from kappa on).  The layout requires
// kappa = 2^NK or kappa >= 2^(NK - 1) + 2.  The second part of the protocol
// becomes
//   2a. V -> P, in one message, gamma (one element per witness row), then
//       alphal.
//   2b. P -> V sigma = sum_m R[t + m] + sum_m ones(m) R'[t + m] +
//       sum_i gamma_i sum_m T_i[m];  V -> P rho.  The claim is
//       rho <b, alphal> + sigma.
//   2c. NK rounds of the sumcheck of
//         sum_m ( T_R[m] + ones(m) T_R'[m] +
//                 sum_i (gamma_i + rho c_i[m]) T_i[m] )
//       over m in {0,1}^NK, the HIGH bit of m bound first: P -> V the
//       round polynomial's coefficients c0 and c2 (c1 is the claim minus
//       2 c0 + c2); V -> P r_j.  When kappa is no power of two the first
//       round's challenge is uniform in K without 1 (LigeroTranscript::
//       gen_eval_first), and that round's error is 2 / (|K| - 1); every
//       other challenge is uniform in K.
//   2d. P -> V E = R + Lambda(r) R' + sum_i (gamma_i + rho MLE(c_i)(r)) W_i
//       as its k values at the logical positions (all k: none is left for
//       the verifier to derive).  No verifier message follows the last
//       round's challenge but the leaves.
//   3.  V -> P t distinct leaves; P -> V the entries there of the
//       committed rows but fstar and R.
// A witness row's coefficient in E is gamma_i + rho MLE(c_i)(r): gamma_i's
// part of the weight is the constant on the whole cube, whose multilinear
// extension is gamma_i at every point (on the positions [0, kappa) only it
// would not be).  The verifier computes b[m] = eq(r, m) (m < kappa),
// Lambda(r) = sum_j r_j and each coefficient gamma_i + rho <b, c_i> itself,
// checks <b, E[t..k)> against the last round's value, and at each opened
// leaf computes R's entry from E's equation,
//   R = E - Lambda(r) R' - sum_i (gamma_i + rho MLE(c_i)(r)) W_i
// (R's coefficient is the constant 1: no division), then fstar's from H,
// and checks the Merkle path of the columns so completed.  A proof is
// accepted exactly when the proof with the two rows' entries written out
// passes the Merkle check and both equations at every opened leaf.
// Y_DOT holds sigma, the rounds' two coefficients each, then E: 1 + 2 NK +
// BLOCK elements.  The cutoff of the column round is k + 2s + 1
// (compiler/ligero_choice.h).  The masking has the blinding cells outside
// the cube; this file states its dimensions (LigeroParam::check_evaluation)
// and no hiding claim.

// Options of the protocol, all off by default (the original protocol).
//
//   LIST_RADIUS: the low-degree challenge u_ldt is drawn right after the
//     commitment and the low-degree response y_ldt is written before any
//     other challenge (LigeroProver::ldt_commit), so the commitment is bound
//     at list-decoding radius before the constraint challenges.  NREQ is then
//     the per-tableau query count t, and the blinding width r = t.
//   MASKING: see LigeroMasking.  kSplit needs LIST_RADIUS.
//   LDT_REPS: the low-degree test's repetitions rho >= 1 (rho > 1 needs
//     LIST_RADIUS).  The commit round draws rho challenges of NLDT
//     elements in one message, repetition-major, and the prover answers
//     with rho responses of BLOCK elements in one message, repetition-major.
//     Repetition j has its own mask row ILDT_j at tableau row j, with
//     coefficient 1 in repetition j only; the other rows follow in their
//     rho = 1 order.  The verifier checks every repetition at every opened
//     column.  The commit-round error is (B / (|K| - 1))^rho.
//   POLY_BLOCK, POLY_S: with kPolynomial, the row dimension k (BLOCK;
//     BLOCK_ENC is then k + N, whatever RATEINV) and the batching degree s;
//     LDT_REPS is the repetitions rho of the batching round.  Unread
//     otherwise.
//   POLY_EVALUATION: with kPolynomial, the evaluation test (see "The
//     evaluation test" above).  Needs LDT_REPS = 1 and no products.
//   SALT_BYTES: the length of a leaf's salt (its Merkle nonce,
//     merkle/merkle_commitment.h), at most two digests; 0 is two digests.
//   GRIND_BITS: with the evaluation test, the column round's grind w in
//     [0, kMaxGrindBits] (random/transcript.h; 0: none): after E the prover
//     writes a nonce of grind_nonce_bytes(w, k) bytes, the leaves' point
//     reads its first ceil(w / 8) stream bytes first, the verifier rejects
//     unless their first w bits are zero, and the leaves are drawn from the
//     stream bytes after them (LigeroProof::grind_nonce). The column
//     round's error is then its bound times 2^-w (compiler/
//     ligero_choice.h). Unread without the evaluation test, where it must
//     be 0.
struct LigeroMode {
  bool list_radius = false;
  LigeroMasking masking = LigeroMasking::kUntested;
  size_t ldt_reps = 1;
  size_t poly_block = 0;
  size_t poly_s = 0;
  size_t salt_bytes = 0;
  bool poly_evaluation = false;
  unsigned grind_bits = 0;
  bool split() const { return masking == LigeroMasking::kSplit; }
  bool polynomial() const { return masking == LigeroMasking::kPolynomial; }
  bool evaluation() const { return polynomial() && poly_evaluation; }
};

// The expected number of digests of the compressed Merkle path
// (merkle/merkle_tree.h) of T distinct uniform leaves among N: over the
// tree's sibling pairs (c, c'), the probability that no opened leaf lies
// under c and one does under c', (N - m_c)_T / (N)_T - (N - m_c - m_c')_T /
// (N)_T with m_x the leaves under x.  The tree is the heap of 2N nodes,
// leaf i at N + i and the parent of node i at i / 2.
inline double merkle_frontier_expected(size_t n, size_t t) {
  if (n == 0 || t == 0 || t > n) return 0;
  // Remembered for the process: a size search asks for the same (N, T)
  // across repetitions and domains.
  static std::mutex mu;
  static std::map<std::pair<size_t, size_t>, double> memo;
  {
    std::lock_guard<std::mutex> lock(mu);
    const auto it = memo.find({n, t});
    if (it != memo.end()) return it->second;
  }
  std::vector<uint32_t> m(2 * n, 1);
  for (size_t i = n - 1; i >= 1; --i) m[i] = m[2 * i] + m[2 * i + 1];
  const double lgn = std::lgamma(double(n) + 1) - std::lgamma(double(n - t) + 1);
  // (N - x)_T / (N)_T, computed once per x: the tree has few distinct
  // subtree sizes. Negative: not computed.
  std::vector<double> known(n + 1, -1.0);
  auto none = [&](size_t x) -> double {
    if (n - x < t) return 0;
    double &v = known[x];
    if (v < 0)
      v = std::exp(std::lgamma(double(n - x) + 1) -
                   std::lgamma(double(n - x - t) + 1) - lgn);
    return v;
  };
  double e = 0;
  for (size_t i = 1; i < n; ++i) {
    const size_t a = m[2 * i], b = m[2 * i + 1];
    const double both = none(a + b);
    e += (none(a) - both) + (none(b) - both);
  }
  std::lock_guard<std::mutex> lock(mu);
  memo.emplace(std::make_pair(n, t), e);
  return e;
}

// The polynomial opening test's public tables of one tableau
// (LigeroCommon::polynomial_tables): functions of the parameters, the field
// and the encoder alone, the same for every proof.
//   Y     the point of every position [0, BLOCK_ENC) (subfield_points)
//   V     at every position, the monic polynomial in Y of degree BLOCK that
//         vanishes at the logical positions (zero there)
//   ZR    at every position, the polynomial of degree < BLOCK that is 0 at
//         [0, R) and 1 at [R, BLOCK)
//   VINV  1 / V at the positions [BLOCK, BLOCK + POLY_S)
//   DINV  1 / (Y_{BLOCK + i} - Y_{BLOCK + j}) at [i POLY_S + j], j < i <
//         POLY_S: the denominators of the Newton form on those positions
template <class Field>
struct LigeroPolynomialTables {
  using Elt = typename Field::Elt;
  std::vector<Elt> y, v, zr, vinv, dinv;
};

// Hash is the protocol hash policy (util/crypto.h); it sizes the Merkle
// digests and nonces in the proof-size estimate.
template <class Field, class Hash = UpstreamHash>
struct LigeroParam {
  using Elt = typename Field::Elt;

  // The polynomial opening test's public tables, built by the first prover
  // or verifier that reads them (LigeroCommon::polynomial_tables) and
  // shared by the copies of the parameters: a parameter object and its
  // copies serve one field and one encoder.  Null until a constructor that
  // lays the tableau out has run under kPolynomial (a LayoutOnly object
  // has none).
  // The prover's Y^BLOCK at every position (LigeroCommon::point_powers)
  // has a flag of its own: no verifier reads it.
  struct TableCache {
    std::once_flag once;
    LigeroPolynomialTables<Field> tables;
    std::once_flag powers_once;
    std::vector<Elt> powers;
  };
  std::shared_ptr<TableCache> table_cache;

  // parameters passed by the user
  size_t nw;       // total number of witnesses
  size_t nq;       // total number of quadratic constraints
  size_t rateinv;  // inverse rate of the error-correcting code
  size_t nreq;     // number of opened columns
  LigeroMode mode;  // protocol options (LigeroMode)

  // computed parameters
  size_t block_enc;   // total number of elts per row
  size_t block;       // number of elts per block
  size_t dblock;      // the position of the first leaf: 2 * BLOCK - 1, or
                      // BLOCK with kPolynomial
  size_t block_ext;   // BLOCK_ENC - DBLOCK (number of leaves in the
                      // Merkle tree).
  size_t r;           // number of random elts in a witness block
  size_t w;           // number of witnesses in a witness block
  size_t nwrow;       // number of witness rows
  size_t nqtriples;   // number of triples of quadratic-check rows
  size_t wq;          // quadratic constraints per triple: W, or
                      // HBLOCK - R with kPolynomial
  size_t hblock;      // kPolynomial: the dimension (BLOCK + 1) / 2 of the
                      // left and right rows (0 otherwise)
  size_t nwqrow;      // rows of the inner-product vector: nwrow + 3 *
                      // nqtriples
  size_t npiece;      // split-mask piece rows (6 with kSplit, else 0)
  size_t nldt;        // rows in the low-degree test: nwqrow + npiece;
                      // kPolynomial: the batched rows of a repetition,
                      // 2 + nwqrow
  size_t nrow;        // total number of rows (nldt + the LDT_REPS rows
                      // ILDT_j, and IDOT and IQUAD with untested masks);
                      // kPolynomial: the committed rows, LDT_REPS + 2 +
                      // nwrow + 2 * nqtriples
  // The evaluation test (0 without it): the sumcheck's rounds NK =
  // ceil(log2 W), the cube being the W = BLOCK - R witness positions.
  // NY_DOT is then 1 + 2 NK + BLOCK: sigma, the rounds' two coefficients
  // each, and E.
  size_t nk = 0;
  // The lengths of the proof's responses (LigeroProof), in elements: one
  // repetition's y_ldt, then y_dot, y_quad_0 and y_quad_2.  kPolynomial:
  // one repetition's H (BLOCK + POLY_S), Z's sent values (2 BLOCK - R - 1),
  // and none.
  size_t ny_ldt, ny_dot, ny_quad_0, ny_quad_2;
  size_t mc_pathlen;  // length of a Merkle-tree proof
                      // with BLOCK_ENC-BLOCK leaves

  // layout of rows
  size_t ildt;   // blinding for the low-degree test: ILDT_j = ildt + j
  size_t idot;   // blinding row for the dot-product check
  size_t iquad;  // blinding row for the quadratic check
  size_t iw;     // first witness row
  size_t iq;     // first quadratic row
  size_t ipiece; // first piece row (kSplit; IDOT's A, C, B, IQUAD's A, C, B)
  // kPolynomial: IFSTAR_j = ildt + j, then the rows u and m (R and R'
  // under the evaluation test); iw and iq as above, iq the first left row
  // and iq + nqtriples the first right row.
  size_t iu;
  size_t im;

  // Deprecated version of the constructor attempts to optimize the block_enc
  // parameter. This optimization can now be performed offline and stored as
  // a parameter in ZkSpecStruct.
  // TODO(shelat): Remove this constructor once version 3 is deprecated.
  LigeroParam(size_t nw, size_t nq, size_t rateinv, size_t nreq,
              LigeroMode mode = {})
      : nw(nw), nq(nq), rateinv(rateinv), nreq(nreq), mode(mode) {
    r = nreq;

    size_t min_proof_size = SIZE_MAX;
    size_t best_block_enc = 1;
    for (size_t e = 1; e <= (1 << 28); e *= 2) {
      size_t proof_size = layout(e);
      if (proof_size < min_proof_size) {
        min_proof_size = proof_size;
        best_block_enc = e;
      }
    }

    // recompute parameters
    layout(best_block_enc);
    sanity();
  }

  // The parameters before any layout, for a size search that calls
  // layout() itself (each call lays the parameters out again; a search
  // reads the estimate and the row counts, and builds the tableau's
  // parameters with the constructor below).
  struct LayoutOnly {};
  LigeroParam(LayoutOnly, size_t nw, size_t nq, size_t rateinv, size_t nreq,
              LigeroMode mode)
      : nw(nw), nq(nq), rateinv(rateinv), nreq(nreq), mode(mode),
        block_enc(0) {
    r = nreq;
  }

  // Constructor that accepts a pre-computed block_enc.
  LigeroParam(size_t nw, size_t nq, size_t rateinv, size_t nreq,
              size_t be, LigeroMode mode = {})
      : nw(nw), nq(nq), rateinv(rateinv), nreq(nreq), mode(mode),
        block_enc(be) {
    r = nreq;
    // Without layout()'s size estimate: the polynomial test's sums over the
    // Merkle tree.
    check(mode.polynomial() ? lay_out_polynomial(block_enc)
                            : layout(block_enc) < SIZE_MAX,
          "block_enc too large");
    sanity();
  }

  // The row's positions have distinct evaluation points in F: BLOCK_ENC is
  // at most the field's Reed-Solomon domain (Field::max_rs_domain: the
  // characteristic of a prime field or of an extension's base field, the
  // subfield's size in GF(2^k), the 2-power subgroup for Goldilocks), which
  // the layout cannot test itself (it has the field's type, not the
  // field). The code is Reed-Solomon, and the tests' column rounds count
  // distinct points, only within it. The prover checks it before it lays
  // out a tableau, the verifier refuses parameters without it, and the
  // compiler refuses a domain without it.
  static constexpr char kPointsError[] =
      "Ligero layout: the row is longer than the field's distinct evaluation "
      "points";
  bool points_ok(const Field& F) const {
    return block_enc <= F.max_rs_domain();
  }
  void check_points(const Field& F) const {
    proofs::check(points_ok(F), kPointsError);
  }

  // The committed rows whose opened entries the proof holds: all of them,
  // or with kPolynomial all but the first LDT_REPS + 1, the rows fstar and
  // u, whose entries the verifier computes.  Under the evaluation test the
  // row IU is the mask row R, computed from E.
  size_t solved_rows() const {
    if (!mode.polynomial()) return 0;
    return mode.ldt_reps + 1;
  }
  // The evaluation test's gamma: one element per witness row (none
  // without the test).
  size_t ngamma() const { return mode.evaluation() ? nwrow : 0; }
  size_t sent_rows() const { return nrow - solved_rows(); }

  // The length of a leaf's salt: the mode's, two digests by default.
  size_t salt_bytes() const {
    return mode.salt_bytes != 0 ? mode.salt_bytes
                                : BasicMerkleNonce<Hash>::kLength;
  }
  // The column round's nonce: grind_nonce_bytes(GRIND_BITS, k) bytes, none
  // without a grind (LigeroMode::grind_bits).
  size_t grind_nonce_bytes() const {
    return proofs::grind_nonce_bytes(mode.grind_bits, Hash::kDigestSize);
  }

  static constexpr size_t kMaxLgSize = 28;

  // Return an estimate of the proof size.
  //
  // This function is kind of a hack in that it breaks abstraction
  // boundaries, e.g. it knows about the size and layout of the Merkle
  // commitment.  Punt on this wart until we have a better theory.
  size_t layout(size_t e) {
    // Maximum size we are prepared to handle.  All dimensions will be
    // required to be < MAX_SIZE.  In principle we could handle all
    // size_t, but we want 64-bit code to fail if it would fail on a
    // 32-bit machine, and for maximum paranoia we restrict to 28
    // bits, since one cannot malloc 2^{28} Elts on a 32-bit machine
    // anyway.
    constexpr size_t max_lg_size = kMaxLgSize;
    constexpr size_t max_size = static_cast<size_t>(1) << max_lg_size;
    if (mode.polynomial()) {
      return lay_out_polynomial(e) ? polynomial_size() : SIZE_MAX;
    }
    block_enc = e;
    hblock = 0;

    // Coarse static screen on the Reed-Solomon evaluation domain.
    //
    // The real bound is the field's max_rs_domain() -- the characteristic for
    // a prime field, the subfield for GF(2^k) -- and it is enforced where the
    // field object exists, in algebra/reed_solomon.h.  We cannot apply it here
    // because LigeroParam is templated on the field TYPE, while the modulus is
    // a constructor argument (Fp24 and Fp14 are width classes, instantiated at
    // 8380417 and 12289 respectively), so the type does not know it.
    //
    // kSubFieldBytes is the only static proxy available, and it is a byte-
    // rounded OVER-estimate for a prime subfield: it admits e up to 2^24 for
    // Fp24_6 (domain 8380417) and 2^16 for Fp14_8 (domain 12289).  It is exact
    // only for GF(2^128), where of_scalar() is a subfield-basis decomposition
    // and the domain genuinely is 2^16.  Values in the gap are rejected later
    // by reed_solomon.h rather than skipped here, so the deprecated tuning
    // constructor above may pick one and fail loudly at proving time.
    size_t subfield_bits = 8 * Field::kSubFieldBytes;
    if (subfield_bits <= max_lg_size) {
      if (block_enc >= (static_cast<size_t>(1) << subfield_bits)) {
        return SIZE_MAX;
      }
    }

    // limit block_enc to avoid overflow in the computation
    // of the proof size
    if (block_enc > max_size || rateinv > max_size ||
        (block_enc + 1) < (2 + rateinv)) {
      return SIZE_MAX;
    }

    block = (block_enc + 1) / (2 + rateinv);
    // now 1 <= BLOCK < MAX_SIZE / 2

    // Ensure BLOCK = R + W (syntactic property)
    if (block < r) {
      return SIZE_MAX;
    }
    w = block - r;

    // now r <= BLOCK < MAX_SIZE / 2
    //     0 <= W < MAX_SIZE / 2
    //     0 <= W <= BLOCK
    //     0 <= R <= BLOCK
    //     W + R == BLOCK

    // Ensure W >= R (needed for reasonable space utilization).
    if (w < r) {
      return SIZE_MAX;
    }

    // Split masks: the piece C is shifted by Y^(BLOCK - NREQ), which hides
    // NREQ opened columns only when 2 NREQ <= BLOCK.
    if (mode.split() && (r == 0 || 2 * r > block)) {
      return SIZE_MAX;
    }
    // now R <= W < MAX_SIZE

    // Finish the layout of a row
    dblock = 2 * block - 1;
    // now DBLOCK < MAX_SIZE

    // Ensure BLOCK_ENC >= 0 (syntactic property).  Should be true
    // for any reasonable rateinv, but check anyway.
    if (block_enc < dblock) {
      return SIZE_MAX;
    }
    // now DBLOCK <= BLOCK_ENC

    block_ext = block_enc - dblock;
    // now 0 <= BLOCK_EXT < MAX_SIZE

    nwrow = ceildiv(nw, w);
    nqtriples = ceildiv(nq, w);
    wq = w;

    nwqrow = nwrow + 3 * nqtriples;
    npiece = mode.split() ? 6 : 0;
    nldt = nwqrow + npiece;
    if (mode.ldt_reps == 0 || (mode.ldt_reps > 1 && !mode.list_radius)) {
      return SIZE_MAX;
    }
    nrow = nldt + /*blinding rows=*/mode.ldt_reps + (mode.split() ? 0 : 2);

    // The total number of elements (NROW * BLOCK_ENC) in the tableau
    // must fit in MAX_SIZE.
    if (nrow >= max_size / block_enc) {
      return SIZE_MAX;
    }

    mc_pathlen = merkle_commitment_len(block_ext);

    ny_ldt = block;
    ny_dot = dblock;
    ny_quad_0 = r;
    ny_quad_2 = dblock - block;

    /* proof+commitment size.  */
    // Compute the size in uint64_t instead of size_t since
    // I am too lazy to worry about overflow.
    uint64_t sz = 0;

    // commitment
    sz += Hash::kDigestSize;

    // Merkle openings, approximated because the exact # of leaves depends
    // on the random coins.
    sz += static_cast<uint64_t>(mc_pathlen) / 2 * static_cast<uint64_t>(nreq) *
          static_cast<uint64_t>(Hash::kDigestSize);

    // y_ldt: one block per repetition
    sz += static_cast<uint64_t>(mode.ldt_reps) * static_cast<uint64_t>(block) *
          static_cast<uint64_t>(Field::kBytes);

    // y_dot
    sz += static_cast<uint64_t>(dblock) * static_cast<uint64_t>(Field::kBytes);

    // y_quad
    // The quadratic-test response has size DBLOCK, but W elements
    // are expected to be zero and not serialized.
    sz += static_cast<uint64_t>(dblock - w) *
          static_cast<uint64_t>(Field::kBytes);

    // nonces
    sz += static_cast<uint64_t>(nreq) *
          static_cast<uint64_t>(Hash::kDigestSize);

    // req.   Assume optimistically that all elements are in the subfield.
    sz += static_cast<uint64_t>(nrow) * static_cast<uint64_t>(nreq) *
          static_cast<uint64_t>(Field::kSubFieldBytes);

    sz = std::min<uint64_t>(sz, SIZE_MAX);
    return static_cast<size_t>(sz);
  }

  // Lays out the polynomial opening test (LigeroMasking::kPolynomial) at the
  // row length E = BLOCK + N, BLOCK = mode.poly_block; false when it admits
  // no layout there.
  bool lay_out_polynomial(size_t e) {
    constexpr size_t max_size = static_cast<size_t>(1) << kMaxLgSize;
    block_enc = e;
    size_t subfield_bits = 8 * Field::kSubFieldBytes;
    if (subfield_bits < 8 * sizeof(size_t) &&
        block_enc >= (static_cast<size_t>(1) << subfield_bits)) {
      return false;
    }
    block = mode.poly_block;
    if (!mode.list_radius || mode.ldt_reps == 0 || block < 2 ||
        block_enc >= max_size || mode.poly_s >= max_size || r == 0 ||
        r >= block) {
      return false;
    }
    // The evaluation test: one repetition of the batching round, and no
    // products.
    const bool eval = mode.poly_evaluation;
    if (eval && (mode.ldt_reps != 1 || nq != 0)) {
      return false;
    }
    w = block - r;
    hblock = (block + 1) / 2;
    // The leaves start at position BLOCK.
    dblock = block;
    if (block_enc <= block) {
      return false;
    }
    block_ext = block_enc - dblock;
    // H is sent at positions [0, BLOCK + POLY_S) and Z at [0, 2 BLOCK); the
    // opened leaves are distinct.
    if (block_ext < block || block_ext < mode.poly_s || block_ext < nreq) {
      return false;
    }
    nk = 0;
    if (eval) {
      // The cube is the W witness positions: W = 2^NK or W >= 2^(NK - 1) + 2.
      if (!evaluation_cube_ok(w)) {
        return false;
      }
      nk = evaluation_rounds(w);
    }
    nwrow = ceildiv(nw, w);
    if (nq > 0) {
      // A left or right row holds R blinding cells and HBLOCK - R operands.
      if (hblock <= r) {
        return false;
      }
      wq = hblock - r;
      nqtriples = ceildiv(nq, wq);
    } else {
      wq = w;
      nqtriples = 0;
    }
    nwqrow = nwrow + 3 * nqtriples;
    npiece = 0;
    nldt = 2 + nwqrow;
    nrow = mode.ldt_reps + 2 + nwrow + 2 * nqtriples;
    if (nrow >= max_size / block_enc || nldt >= max_size / (mode.poly_s + 1)) {
      return false;
    }
    mc_pathlen = merkle_commitment_len(block_ext);
    ny_ldt = block + mode.poly_s;
    ny_dot = eval ? 1 + 2 * nk + block : 2 * block - r - 1;
    ny_quad_0 = 0;
    ny_quad_2 = 0;
    return true;
  }

  // layout()'s estimate for the polynomial opening test, once laid out:
  // the root; the responses, LDT_REPS (BLOCK + POLY_S) + 2 BLOCK - R - 1
  // elements, or LDT_REPS (BLOCK + POLY_S) + 1 + 2 NK + BLOCK under the
  // evaluation test; the opened entries of the committed rows but fstar and
  // u (sent_rows), at the subfield's
  // width (the caller corrects the rows outside the subfield, as for the
  // other maskings); the nonces at their length (salt_bytes()); and the
  // compressed Merkle path at its expected number of digests with its
  // 4-byte count.
  size_t polynomial_size() const {
    uint64_t sz = 0;
    // commitment
    sz += Hash::kDigestSize;
    // H, every repetition, and Z (or sigma, the rounds and E)
    sz += (static_cast<uint64_t>(mode.ldt_reps) * ny_ldt + ny_dot) *
          static_cast<uint64_t>(Field::kBytes);
    // the column round's grind nonce, then the leaves' salts
    sz += grind_nonce_bytes();
    sz += static_cast<uint64_t>(nreq) * static_cast<uint64_t>(salt_bytes());
    // req, every element in the subfield
    sz += static_cast<uint64_t>(sent_rows()) * static_cast<uint64_t>(nreq) *
          static_cast<uint64_t>(Field::kSubFieldBytes);
    // the Merkle path
    sz += 4 + static_cast<uint64_t>(std::llround(
                  merkle_frontier_expected(block_ext, nreq) *
                  static_cast<double>(Hash::kDigestSize)));
    sz = std::min<uint64_t>(sz, SIZE_MAX);
    return static_cast<size_t>(sz);
  }

  // The polynomial opening test's mask rows, checked when the parameters
  // are laid out, by the prover before it lays out a tableau and by the
  // verifier: the rows fstar (one per repetition), u and m are pairwise
  // distinct rows, the first rows of the
  // tableau, and every row that holds a witness (the witness rows from IW,
  // the left and right rows from IQ) comes after them.  So u and m are two
  // rows, and no witness cell lies in a mask row: the prover fills a mask
  // row with elements drawn from the whole field for that row alone
  // (LigeroProver::layout_polynomial_masks; m's are then shifted at one
  // position so that its values at [R, BLOCK) sum to zero).
  void check_polynomial_masks() const {
    proofs::check(mode.polynomial(), "check_polynomial_masks: the test");
    proofs::check(ildt == 0, "polynomial test: fstar is the first row");
    proofs::check(iu == mode.ldt_reps,
                  "polynomial test: u is a mask row of its own");
    proofs::check(im == iu + 1 && im != iu,
                  "polynomial test: m is a mask row of its own");
    proofs::check(iw == im + 1 && iq == iw + nwrow,
                  "polynomial test: the witness rows follow the mask rows");
  }

  // The evaluation test's cube of KAPPA positions: its variables
  // ceil(log2 KAPPA), and whether the layout admits it: KAPPA >= 2, and
  // KAPPA a power of two or at least 2^(NK - 1) + 2 (so one more than a
  // power of two is refused).  FIRST_RESTRICTED: KAPPA is no power of two,
  // and the first round's challenge is drawn from K without 1.
  static size_t evaluation_rounds(size_t kappa) {
    size_t n = 0;
    while ((static_cast<size_t>(1) << n) < kappa) ++n;
    return n;
  }
  static bool evaluation_cube_ok(size_t kappa) {
    if (kappa < 2) return false;
    const size_t n = evaluation_rounds(kappa);
    return kappa == (static_cast<size_t>(1) << n) ||
           kappa >= (static_cast<size_t>(1) << (n - 1)) + 2;
  }
  bool evaluation_first_restricted() const {
    return mode.evaluation() && w != (static_cast<size_t>(1) << nk);
  }

  // The dimensions of the evaluation test, checked when the parameters are
  // laid out, by the prover before it lays out a tableau and by the
  // verifier (nothing without the evaluation test):
  //   - one repetition of the batching round, and every row of E (R, R'
  //     and the witness rows) a batched row of H with its own polynomial;
  //   - no products;
  //   - the two mask rows R (the row IU) and R' (the row IM) are distinct
  //     rows of BLOCK cells each, after fstar and before every witness row;
  //   - the cube is the W = BLOCK - R positions after the R blinding
  //     positions of every row (R = NREQ), NK = ceil(log2 W) rounds, and W
  //     is a power of two or at least 2^(NK - 1) + 2 (so W >= 2 NK);
  //   - E has BLOCK values (the logical positions only), after sigma and
  //     the rounds' two coefficients each;
  //   - gamma has one element per witness row;
  //   - the rows whose opened entries are computed are fstar and R;
  //   - the cutoff of the column round, BLOCK + 2 POLY_S + 1 (compiler/
  //     ligero_choice.h), is at most the number of leaves: the round's
  //     bound counts sets of that many columns.
  static constexpr char kCutoffError[] =
      "evaluation test: the cutoff k + 2s + 1 exceeds the leaves";
  void check_evaluation() const {
    proofs::check(mode.grind_bits <= kMaxGrindBits,
                  "the column round's grind: w above kMaxGrindBits");
    if (!mode.evaluation()) {
      proofs::check(!mode.poly_evaluation,
                    "evaluation test: needs the polynomial test");
      proofs::check(nk == 0, "polynomial test: no evaluation test");
      proofs::check(mode.grind_bits == 0,
                    "the column round's grind needs the evaluation test");
      return;
    }
    proofs::check(mode.ldt_reps == 1,
                  "evaluation test: one repetition of the batching round");
    proofs::check(nq == 0 && nqtriples == 0, "evaluation test: no products");
    proofs::check(ildt == 0 && iu == 1 && im == 2 && iu != im && iw == 3,
                  "evaluation test: two mask rows of their own");
    proofs::check(r == nreq && r + w == block,
                  "evaluation test: the blinding cells are outside the cube");
    proofs::check(evaluation_cube_ok(w) && nk == evaluation_rounds(w) &&
                      w >= 2 * nk,
                  "evaluation test: the cube and its rounds");
    proofs::check(ny_dot == 1 + 2 * nk + block,
                  "evaluation test: the length of sigma, the rounds and E");
    proofs::check(nldt == 2 + nwrow && ngamma() == nwrow,
                  "evaluation test: one batching polynomial per row of E "
                  "and one gamma per witness row");
    proofs::check(solved_rows() == 2 && sent_rows() == 1 + nwrow,
                  "evaluation test: the sent rows");
    proofs::check(block + 2 * mode.poly_s + 1 <= block_ext, kCutoffError);
  }

 private:
  void sanity() {
    proofs::check(block_enc > block, "block_enc > block");
    proofs::check(mode.salt_bytes <= BasicMerkleNonce<Hash>::kLength,
                  "a leaf's salt is at most two digests");
    if (mode.polynomial()) {
      // Every committed row that holds a witness holds NREQ blinding cells:
      // a witness row is [R | W] of dimension BLOCK and a left or right row
      // [R | WQ] of dimension HBLOCK, with R = NREQ.
      proofs::check(r == nreq && r + w == block && w >= 1,
                    "polynomial test: a witness row's blinding cells");
      proofs::check(nq == 0 || (r + wq == hblock && wq >= 1),
                    "polynomial test: an operand row's blinding cells");
      proofs::check(2 * hblock <= block + 1,
                    "polynomial test: an output row's degree");
      ildt = 0;
      iu = mode.ldt_reps;
      im = iu + 1;
      iw = im + 1;
      iq = iw + nwrow;
      idot = iquad = ipiece = SIZE_MAX;
      proofs::check(nrow == iq + 2 * nqtriples, "nrow == iq + 2 nqtriples");
      check_polynomial_masks();
      check_evaluation();
      table_cache = std::make_shared<TableCache>();
      return;
    }
    iu = im = SIZE_MAX;
    proofs::check(!mode.split() || mode.list_radius,
                  "split masks need list-radius Ligero");
    proofs::check(mode.ldt_reps >= 1 &&
                      (mode.ldt_reps == 1 || mode.list_radius),
                  "low-degree repetitions need list-radius Ligero");
    // ILDT_j = ildt + j for j < ldt_reps.
    ildt = 0;
    if (mode.split()) {
      idot = iquad = SIZE_MAX;  // no mask rows: the masks are the pieces
      iw = mode.ldt_reps;
    } else {
      idot = mode.ldt_reps;
      iquad = mode.ldt_reps + 1;
      iw = mode.ldt_reps + 2;
    }
    iq = iw + nwrow;
    ipiece = iq + 3 * nqtriples;
    proofs::check(nrow == ipiece + npiece, "nrow == ipiece + npiece");
  }
};

template <class Field, class Hash = UpstreamHash>
struct LigeroCommitment {
  BasicDigest<Hash> root;
};

template <class Field, class Hash = UpstreamHash>
struct LigeroProof {
  using Elt = typename Field::Elt;
  explicit LigeroProof(const LigeroParam<Field, Hash> *p)
      : block(p->block),
        dblock(p->dblock),
        r(p->r),
        block_enc(p->block_enc),
        nrow(p->nrow),
        nreq(p->nreq),
        mc_pathlen(p->mc_pathlen),
        ldt_reps(p->mode.ldt_reps),
        y_ldt(p->mode.ldt_reps * p->ny_ldt),
        y_dot(p->ny_dot),
        y_quad_0(p->ny_quad_0),
        y_quad_2(p->ny_quad_2),
        grind_nonce(p->grind_nonce_bytes()),
        req(p->nrow * p->nreq),
        merkle(p->nreq) {}

  // The proof stores a copy of all parameters relevant to the proof.
  size_t block;
  size_t dblock;
  size_t r;
  size_t block_enc;
  size_t nrow;
  size_t nreq;
  size_t mc_pathlen;
  size_t ldt_reps;

  // The responses, of the parameters' lengths (LigeroParam::ny_ldt, ny_dot,
  // ny_quad_0, ny_quad_2).  With LigeroMasking::kPolynomial y_ldt holds the
  // repetitions' H, y_dot the sent values of Z, and the other two nothing.
  // [ldt_reps, block]: the responses, repetition-major
  std::vector<Elt> y_ldt;
  std::vector<Elt> y_dot;     // [dblock]
  std::vector<Elt> y_quad_0;  // [r] first part of y_quad.
  // The middle part [w] of y_quad is zero and not transmitted.
  std::vector<Elt> y_quad_2;  // [dblock - block] last part of y_quad
  // The evaluation test's column-round nonce (LigeroMode::grind_bits):
  // LigeroParam::grind_nonce_bytes() bytes, written after E; empty
  // without a grind.
  std::vector<uint8_t> grind_nonce;
  // [nrow, nreq].  With kPolynomial the entries of the rows fstar and u
  // (the first LigeroParam::solved_rows() rows) are no part of the proof:
  // the serialization leaves them out and the verifier computes them.
  std::vector<Elt> req;
  BasicMerkleProof<Hash> merkle;

  Elt &req_at(size_t i, size_t j) { return req[i * nreq + j]; }
  const Elt &req_at(size_t i, size_t j) const { return req[i * nreq + j]; }
};

// a nonzero entry in the matrix A that defines
// the linear constraints A w = b.  The term
// states that A[c, w] = k, where the "row"
// c is interpreted as the constraint index, and
// the "column" w is interpreted as the witness
// index
template <class Field>
struct LigeroLinearConstraint {
  using Elt = typename Field::Elt;
  size_t c;
  size_t w;
  Elt k;
};

// encode W[X] * W[Y] - W[Z] = 0
struct LigeroQuadraticConstraint {
  size_t x;
  size_t y;
  size_t z;
};

template <class Field>
class LigeroCommon {
  using Elt = typename Field::Elt;

 public:
  // create a grand dot product by A given the user-provided
  // linear-constraint terms LLTERM, the quadratic constraints LQC,
  // and their random challenges ALPHAL, ALPHAQ.
  template <class Hash>
  static void inner_product_vector(
      Elt A[/*nwqrow, w*/], const LigeroParam<Field, Hash> &p, size_t nl,
      size_t nllterm, const LigeroLinearConstraint<Field> llterm[/*nllterm*/],
      const Elt alphal[/*nl*/], const LigeroQuadraticConstraint lqc[/*nq*/],
      const std::array<Elt, 3> alphaq[/*nq*/], const Field &F) {
    // clear A and overwrite it later.
    Blas<Field>::clear(p.nwqrow * p.w, A, 1, F);

    // random linear combinations of the linear constraints
    for (size_t l = 0; l < nllterm; ++l) {
      const auto &term = llterm[l];
      proofs::check(term.w < p.nw, "term.w < p.nw");
      proofs::check(term.c < nl, "term.c < nl");
      F.add(A[term.w], F.mulf(term.k, alphal[term.c]));
    }

    // routing terms for quadratic constraints
    Elt *Ax = &A[p.nwrow * p.w];
    Elt *Ay = Ax + (p.nqtriples * p.w);
    Elt *Az = Ay + (p.nqtriples * p.w);

    // Triple i holds the constraints [i WQ, (i + 1) WQ) at the first WQ
    // entries of its rows (WQ = W but with LigeroMasking::kPolynomial).
    for (size_t i = 0; i < p.nqtriples; ++i) {
      for (size_t j = 0; j < p.wq && j + i * p.wq < p.nq; ++j) {
        // the constraint, and its index into the [_ , W] arrays
        size_t ic = j + i * p.wq;
        size_t iw = j + i * p.w;
        const auto *l = &lqc[ic];
        check(l->x < p.nw, "l->x < p.nw");
        check(l->y < p.nw, "l->y < p.nw");
        check(l->z < p.nw, "l->z < p.nw");
        F.add(Ax[iw], alphaq[ic][0]);
        F.sub(A[l->x], alphaq[ic][0]);

        F.add(Ay[iw], alphaq[ic][1]);
        F.sub(A[l->y], alphaq[ic][1]);

        F.add(Az[iw], alphaq[ic][2]);
        F.sub(A[l->z], alphaq[ic][2]);
      }
    }
  }

  // layout a witness block where the "witness" is public, and
  // thus the randomess is zero.
  template <class Hash>
  static void layout_Aext(Elt Aext[/*>=block*/],
                          const LigeroParam<Field, Hash> &p,
                          size_t i, const Elt A[/*nwqrow, nw*/],
                          const Field &F) {
    Blas<Field>::clear(p.r, &Aext[0], 1, F);
    Blas<Field>::copy(p.w, &Aext[p.r], 1, &A[i * p.w], 1);
  }

  // The split-mask evaluation points (LigeroMasking): Y_i at every position
  // i < BLOCK_ENC, the evaluation point of position i under the affine map
  // that sends the points of positions 0 and 1 to 0 and 1: with P_i the
  // encoder's point of position i (the factory's points),
  // Y_i = (P_i - P_0) / (P_1 - P_0), the value at P_i of the line through
  // (P_0, 0) and (P_1, 1).
  template <class Hash, class InterpolatorFactory>
  static std::vector<Elt> split_points(const LigeroParam<Field, Hash> &p,
                                       const InterpolatorFactory &interpolator,
                                       const Field &F) {
    return split_points(p.block_enc, interpolator, F);
  }
  // The same at the positions [0, M).
  template <class InterpolatorFactory>
  static std::vector<Elt> split_points(size_t m,
                                       const InterpolatorFactory &interpolator,
                                       const Field &F) {
    check(m >= 2, "split_points: fewer than two positions");
    std::vector<Elt> y(m);
    interpolator.points(y.data(), m);
    if (y[0] == F.zero() && y[1] == F.one()) return y;
    const Elt y0 = y[0], d = F.invertf(F.subf(y[1], y0));
    for (Elt &x : y) x = F.mulf(F.subf(x, y0), d);
    return y;
  }

  // split_points for the polynomial opening test, which multiplies by the
  // points as subfield elements (mul_point): every point lies there.
  template <class Hash, class InterpolatorFactory>
  static std::vector<Elt> subfield_points(
      const LigeroParam<Field, Hash> &p,
      const InterpolatorFactory &interpolator, const Field &F) {
    std::vector<Elt> y = split_points(p, interpolator, F);
    for (const Elt &x : y)
      check(F.in_subfield(x), "an evaluation point outside the subfield");
    return y;
  }

  static Elt power(Elt x, size_t e, const Field &F) {
    Elt r = F.one();
    while (e > 0) {
      if (e & 1) r = F.mulf(r, x);
      x = F.mulf(x, x);
      e >>= 1;
    }
    return r;
  }

  // X Y for Y in the field's subfield, where the evaluation points lie. An
  // extension of a prime field holds its elements as coordinate vectors
  // over it, a subfield element being its first coordinate alone, and
  // multiplies by one coordinate faster than by an element; the other
  // fields multiply as ever.
  static Elt mul_point(const Elt &x, const Elt &y, const Field &F) {
    if constexpr (requires { F.mulf(x, y.e[0]); }) {
      return F.mulf(x, y.e[0]);
    } else if constexpr (requires { F.mulf(x, y.re); }) {
      return F.mulf(x, y.re);
    } else {
      return F.mulf(x, y);
    }
  }

  // Y^E for Y in the subfield.
  static Elt point_power(const Elt &y, size_t e, const Field &F) {
    Elt r = F.one(), x = y;
    while (e > 0) {
      if (e & 1) r = mul_point(r, x, F);
      x = mul_point(x, x, F);
      e >>= 1;
    }
    return r;
  }

  // The value at the point Y (of the subfield) of the polynomial with the
  // N coefficients C, constant term first.
  static Elt horner(const Elt c[/*n*/], size_t n, const Elt &y,
                    const Field &F) {
    Elt r = F.zero();
    for (size_t i = n; i-- > 0;) {
      r = mul_point(r, y, F);
      F.add(r, c[i]);
    }
    return r;
  }

  // The evaluation test: eq(R, m) for m < 2^NK, where R[0] is the challenge
  // of the HIGH bit of m (bit NK - 1) and R[NK - 1] that of bit 0:
  // prod_j (bit NK - 1 - j of m ? R[j] : 1 - R[j]).
  static std::vector<Elt> eq_table(const Elt r[/*nk*/], size_t nk,
                                   const Field &F) {
    std::vector<Elt> b(static_cast<size_t>(1) << nk);
    b[0] = F.one();
    // After the challenges R[j], ..., R[nk - 1] the table holds the low
    // nk - j bits; each earlier challenge adds the next higher bit.
    for (size_t j = nk; j-- > 0;) {
      const size_t n = static_cast<size_t>(1) << (nk - 1 - j);
      for (size_t m = 0; m < n; ++m) {
        const Elt hi = F.mulf(b[m], r[j]);
        b[m + n] = hi;
        b[m] = F.subf(b[m], hi);
      }
    }
    return b;
  }

  // The polynomial opening test's public polynomials at the positions
  // [0, M), M >= BLOCK, with Y = split_points (at least M of them): LOW,
  // the polynomial of degree < BLOCK that agrees with Y^BLOCK at the
  // logical positions, from which V, the monic polynomial in Y of degree
  // BLOCK that vanishes there, is Y^BLOCK - LOW (vanishing); and z_R, the
  // polynomial of degree < BLOCK that is 0 at [0, R) and 1 at [R, BLOCK).
  template <class Hash, class InterpolatorFactory>
  static void public_polynomials(std::vector<Elt> &low, std::vector<Elt> &zr,
                                 size_t m, const std::vector<Elt> &y,
                                 const LigeroParam<Field, Hash> &p,
                                 const InterpolatorFactory &interpolator,
                                 const Field &F) {
    check(m >= p.block && y.size() >= m, "public_polynomials: positions");
    const auto interp = interpolator.make(p.block, m);
    low.assign(m, F.zero());
    for (size_t i = 0; i < p.block; ++i)
      low[i] = point_power(y[i], p.block, F);
    // Y^BLOCK and z_R are subfield values: an encoder that encodes a
    // subfield row by its first component alone (subfield_only) gives the
    // values a full encoding gives, the other components' rows being zero.
    interp->interpolate(low.data(), /*subfield_only=*/true);
    zr_polynomial(zr, m, p, *interp, F);
  }

  // z_R of public_polynomials alone, with INTERP the encoder from BLOCK to
  // M positions.
  template <class Hash, class Interp>
  static void zr_polynomial(std::vector<Elt> &zr, size_t m,
                            const LigeroParam<Field, Hash> &p,
                            const Interp &interp, const Field &F) {
    zr.assign(m, F.zero());
    for (size_t i = p.r; i < p.block; ++i) zr[i] = F.one();
    interp.interpolate(zr.data(), /*subfield_only=*/true);
  }

  // X[i] <- 1 / X[i] for i < N, each as F.invertf(X[i]) gives it, with
  // one field inversion: the running products of the nonzero entries
  // forward, the inverse of their product back. A zero entry gets
  // F.invertf(0), as an inversion of its own would.
  static void invert_all(Elt x[/*n*/], size_t n, const Field &F) {
    std::vector<Elt> run(n);
    Elt acc = F.one();
    for (size_t i = 0; i < n; ++i) {
      run[i] = acc;
      if (x[i] != F.zero()) F.mul(acc, x[i]);
    }
    Elt inv = F.invertf(acc);
    for (size_t i = n; i-- > 0;) {
      if (x[i] == F.zero()) {
        x[i] = F.invertf(x[i]);
        continue;
      }
      const Elt xi = x[i];
      x[i] = F.mulf(inv, run[i]);
      F.mul(inv, xi);
    }
  }

  // Whether the encoder's points are Y_i = i 1, the sum of i ones, for
  // i below a bound at most the characteristic that its points checks
  // (the factory's kConsecutivePoints: the generic Reed-Solomon encoder,
  // and the extension encoder made of it).
  template <class InterpolatorFactory>
  static constexpr bool consecutive_points() {
    if constexpr (requires { InterpolatorFactory::kConsecutivePoints; })
      return InterpolatorFactory::kConsecutivePoints;
    return false;
  }

  // V at the positions [0, N) for points Y_i = i 1 (consecutive_points):
  // V(i) = prod_{j < BLOCK} (i - j), 0 for i < BLOCK, BLOCK! at BLOCK, and
  // V(i + 1) = V(i) (i + 1) / (i + 1 - BLOCK) for i >= BLOCK, where
  // i + 1 - BLOCK lies in [1, N - BLOCK], nonzero below the bound the
  // encoder checked N against; for BLOCK = 0, the empty product 1. Every
  // factor is a subfield value (mul_point).
  static void consecutive_vanishing(std::vector<Elt> &v,
                                    const std::vector<Elt> &y, size_t k,
                                    size_t n, const Field &F) {
    v.assign(n, F.zero());
    if (k == 0) {
      for (Elt &x : v) x = F.one();
      return;
    }
    if (n <= k) return;
    // inv[j] = 1 / Y_j = 1 / j for 1 <= j <= n - k, by one inversion of
    // their product (none is zero).
    const size_t m = n - k;
    std::vector<Elt> inv(m + 1);
    Elt acc = F.one();
    for (size_t j = 1; j <= m; ++j) {
      inv[j] = acc;
      acc = mul_point(acc, y[j], F);
    }
    Elt a = F.invertf(acc);
    for (size_t j = m; j >= 1; --j) {
      inv[j] = mul_point(a, inv[j], F);
      a = mul_point(a, y[j], F);
    }
    Elt vk = F.one();
    for (size_t j = 1; j <= k; ++j) vk = mul_point(vk, y[j], F);
    v[k] = vk;
    for (size_t i = k; i + 1 < n; ++i)
      v[i + 1] = mul_point(mul_point(v[i], y[i + 1], F), inv[i + 1 - k], F);
  }

  // The polynomial opening test's public tables of P
  // (LigeroPolynomialTables): P's own, built on the first call and shared
  // with P's copies, or, for parameters without a cache, built here.
  template <class Hash, class InterpolatorFactory>
  static std::shared_ptr<const LigeroPolynomialTables<Field>> polynomial_tables(
      const LigeroParam<Field, Hash> &p,
      const InterpolatorFactory &interpolator, const Field &F) {
    auto fill = [&](LigeroPolynomialTables<Field> &t) {
      const size_t n = p.block_enc, k = p.block, s = p.mode.poly_s;
      // The points of the logical positions and of the leaves lie in the
      // subfield (subfield_points) and are pairwise distinct: the code is
      // Reed-Solomon, a subfield row's entries are subfield values at every
      // position, and V vanishes at no leaf. Distinct as the encoder's
      // points are (kDistinctPoints, which its points checks the length
      // for), under an affine map with nonzero slope.
      static_assert(InterpolatorFactory::kDistinctPoints,
                    "an encoder whose points need not be distinct");
      check(n >= k, "polynomial tables: fewer positions than the block");
      t.y = subfield_points(p, interpolator, F);
      if constexpr (consecutive_points<InterpolatorFactory>()) {
        consecutive_vanishing(t.v, t.y, k, n, F);
        zr_polynomial(t.zr, n, p, *interpolator.make(k, n), F);
      } else {
        std::vector<Elt> low;
        public_polynomials(low, t.zr, n, t.y, p, interpolator, F);
        t.v.assign(n, F.zero());
        parallel::for_each(
            n - k, parallel::grain_for(n - k, parallel::kChunks),
            [&](size_t j) {
              const size_t i = k + j;
              t.v[i] = F.subf(point_power(t.y[i], k, F), low[i]);
            });
      }
      for (size_t i = k; i < n; ++i)
        check(t.v[i] != F.zero(), "V vanishes at a leaf");
      // No input is zero: V vanishes at no leaf (checked above), and the
      // points are distinct (kDistinctPoints). invert_all gives a zero
      // what F.invertf gives it all the same.
      t.vinv.assign(t.v.begin() + long(k), t.v.begin() + long(k + s));
      invert_all(t.vinv.data(), s, F);
      std::vector<Elt> d;
      d.reserve(s * (s - (s > 0)) / 2);
      for (size_t i = 0; i < s; ++i)
        for (size_t j = 0; j < i; ++j)
          d.push_back(F.subf(t.y[k + i], t.y[k + j]));
      invert_all(d.data(), d.size(), F);
      t.dinv.assign(s * s, F.zero());
      for (size_t i = 0, e = 0; i < s; ++i)
        for (size_t j = 0; j < i; ++j) t.dinv[i * s + j] = d[e++];
    };
    if (p.table_cache == nullptr) {
      auto t = std::make_shared<LigeroPolynomialTables<Field>>();
      fill(*t);
      return t;
    }
    std::call_once(p.table_cache->once, [&] { fill(p.table_cache->tables); });
    return std::shared_ptr<const LigeroPolynomialTables<Field>>(
        p.table_cache, &p.table_cache->tables);
  }

  // Y^BLOCK at every position of TAB's points, for the prover (the
  // polynomial masks): P's own, built on the first call and shared with
  // P's copies, or, for parameters without a cache, built here.
  template <class Hash>
  static std::shared_ptr<const std::vector<Elt>> point_powers(
      const LigeroParam<Field, Hash> &p,
      const LigeroPolynomialTables<Field> &tab, const Field &F) {
    auto fill = [&](std::vector<Elt> &yk) {
      const size_t n = tab.y.size();
      yk.resize(n);
      parallel::for_each(n, parallel::grain_for(n, parallel::kChunks),
                         [&](size_t i) { yk[i] = point_power(tab.y[i], p.block, F); });
    };
    if (p.table_cache == nullptr) {
      auto yk = std::make_shared<std::vector<Elt>>();
      fill(*yk);
      return yk;
    }
    std::call_once(p.table_cache->powers_once,
                   [&] { fill(p.table_cache->powers); });
    return std::shared_ptr<const std::vector<Elt>>(p.table_cache,
                                                   &p.table_cache->powers);
  }

  // The values at the points Y (of the subfield, N of them) of the
  // polynomial with the S1 coefficients C, constant term first, into E:
  // Horner's rule with each step run across the points, so that the
  // multiplications of a step do not wait on one another.
  static void horner_points(Elt e[/*n*/], const Elt c[/*s1*/], size_t s1,
                            const Elt y[/*n*/], size_t n, const Field &F) {
    for (size_t j = 0; j < n; ++j) e[j] = c[s1 - 1];
    for (size_t i = s1 - 1; i-- > 0;) {
      for (size_t j = 0; j < n; ++j) {
        e[j] = mul_point(e[j], y[j], F);
        F.add(e[j], c[i]);
      }
    }
  }

  // V at position I (public_polynomials' LOW and Y): zero at a logical
  // position.
  template <class Hash>
  static Elt vanishing(const std::vector<Elt> &low, const std::vector<Elt> &y,
                       size_t i, const LigeroParam<Field, Hash> &p,
                       const Field &F) {
    if (i < p.block) return F.zero();
    return F.subf(point_power(y[i], p.block, F), low[i]);
  }

  // The shifts of the pieces C and B at the point Y: lo = Y^(BLOCK - NREQ)
  // and hi = Y^BLOCK.
  template <class Hash>
  static void split_shifts(Elt &lo, Elt &hi, const Elt &y,
                           const LigeroParam<Field, Hash> &p, const Field &F) {
    lo = power(y, p.block - p.nreq, F);
    hi = F.mulf(lo, power(y, p.nreq, F));
  }

  template <class Hash>
  static void column_hash(size_t n, const Elt x[/*n:incx*/], size_t incx,
                          Hash &sha, const Field &F) {
    // The same byte stream as one Update per element, in fewer calls.
    constexpr size_t kChunk = 32;
    uint8_t buf[kChunk * Field::kBytes];
    for (size_t i = 0; i < n; i += kChunk) {
      const size_t m = n - i < kChunk ? n - i : kChunk;
      for (size_t j = 0; j < m; ++j)
        F.to_bytes_field(&buf[j * Field::kBytes], x[(i + j) * incx]);
      sha.Update(buf, m * Field::kBytes);
    }
  }
};

// A struct representing the hash of llterms.  It is really the
// same as Digest, but in theory Ligero should exist independently
// of the Merkle tree.
template <class Hash = UpstreamHash>
struct BasicLigeroHash {
  static constexpr size_t kLength = Hash::kDigestSize;
  uint8_t bytes[kLength];
};
using LigeroHash = BasicLigeroHash<>;

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_PARAM_H_
