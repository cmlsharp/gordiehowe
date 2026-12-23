// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// GordieHowe folding: one issued wallet proof replayed under its prepared
// statement (BasicPrepared::verify with a VerifierTrace, system.h), with the
// selected domains traced. A block producer replays the complete proof and
// the ordinary Merkle checks run. A block verifier receives the proof with
// the selected domains' path digests removed (ProofLayout::strip_paths); it
// replays the proof with zero digests in their place (fill_paths), the
// selected openings deferred (MerkleCheck::kDefer), and authenticates each
// deferred opening itself from the leaves, positions and root the trace
// records.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_WALLET_REPLAY_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_WALLET_REPLAY_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <vector>

#include "gordiehowe/proof_layout.h"
#include "gordiehowe/threads.h"
#include "gordiehowe/verifier_trace.h"
#include "util/crypto.h"

namespace proofs::gordiehowe::folding {

// How a received wallet proof carries the selected domains' path digests.
enum class PathEncoding { kComplete, kOmitted };

// A replayed wallet: the selected domains' records, and where the parts of
// the proof as received lie (ProofLayout::locate; a selected domain's
// section ends at its digest count's end under kOmitted).
struct WalletReplay {
  VerifierTrace<SHA256> trace;
  ProofSectionsAt at;

  // Domain d's records; d must be selected.
  const DomainTrace<SHA256> &domain(size_t d) const {
    return *trace.domains.at(d);
  }
  // Domain d's Merkle opening; d must be selected.
  const MerkleOpening<SHA256> &opening(size_t d) const {
    return *domain(d).opening.merkle;
  }
};

// The evaluation test's values at one replayed wallet domain, as an
// aggregate carries and discloses them: the verifier's records
// (LigeroTrace's EvaluationRecord, ColumnRecord and BatchSeedRecord), the
// column values inside the evaluation's and the batch's seed inside the
// columns', so that an aggregate that withholds a part clears it in place.
struct EvaluationBatchSeed {
  std::vector<uint8_t> key, seed;
};
struct EvaluationColumnInputs {
  std::vector<size_t> positions;
  std::vector<uint8_t> row_coefficients, batch, r, fstar;
  std::optional<EvaluationBatchSeed> sampler;
};
struct EvaluationSumcheckInputs {
  std::vector<uint8_t> rho, coefficients, targets, point;
  std::optional<EvaluationColumnInputs> columns;
};

// TRACE's evaluation records as EvaluationSumcheckInputs; none without the
// evaluation record. The columns' record and the seed's are carried when
// recorded.
inline std::optional<EvaluationSumcheckInputs> evaluation_inputs(
    const LigeroTrace<SHA256> &trace) {
  if (!trace.evaluation.has_value()) return std::nullopt;
  const auto &e = *trace.evaluation;
  EvaluationSumcheckInputs out{e.rho, e.coefficients, e.targets, e.point, {}};
  if (trace.columns.has_value()) {
    const auto &c = *trace.columns;
    auto &columns = out.columns.emplace();
    columns.positions = c.positions;
    columns.row_coefficients = c.row_coefficients;
    columns.batch = c.batch;
    columns.r = c.r;
    columns.fstar = c.fstar;
    if (trace.batch_seed.has_value())
      columns.sampler = EvaluationBatchSeed{trace.batch_seed->key,
                                            trace.batch_seed->seed};
  }
  return out;
}

// A caller's segments for one selected domain under SegmentCheck::kDefer
// (DomainTrace::Options): its responses' and its GKR rounds'.
struct DeferredSegments {
  std::optional<std::array<SHA256Segment, 2>> responses;
  std::optional<IssuedRounds> rounds;
};

// PROOF replayed under PREPARED with the domains DOMAINS traced under
// OPTIONS. DEFERRED, when not empty, gives DOMAINS[i] the segments
// DEFERRED[i] (one per selected domain). Under kOmitted the selected domains' digests are absent and
// their Merkle checks deferred to the caller; under kComplete OPTIONS says
// who checks them (a caller that replaces opened values defers them too).
// The system must seal its proofs and code its columns canonically, so
// that the proof's every structural word is fixed by the replay. None when the proof does not follow the layout, the replay
// rejects it, or a selected domain's opening is not reached.
template <class Prepared>
std::optional<WalletReplay> replay_wallet(
    const Prepared &prepared, std::span<const uint8_t> proof,
    std::span<const size_t> domains, PathEncoding encoding,
    DomainTrace<SHA256>::Options options = {},
    std::span<const DeferredSegments> deferred = {},
    bool multithreaded = default_multithreaded()) {
  const ProofLayout layout = prepared.proof_layout();
  const size_t n = layout.domains.size();
  if (layout.seal == 0 || layout.coding != ColumnCoding::kCanonical ||
      domains.empty() || domains.size() > n ||
      (!deferred.empty() && deferred.size() != domains.size()))
    return std::nullopt;
  std::vector<bool> selected(n, false);
  for (size_t d : domains) {
    if (d >= n || selected[d]) return std::nullopt;
    selected[d] = true;
  }
  const bool omitted = encoding == PathEncoding::kOmitted;
  if (omitted) options.opening.merkle = MerkleCheck::kDefer;
  const std::vector<bool> without = omitted ? selected : std::vector<bool>{};
  WalletReplay out;
  auto at = layout.locate(proof, without);
  if (!at) return std::nullopt;
  out.at = std::move(*at);
  std::optional<std::vector<uint8_t>> filled;
  if (omitted) {
    filled = layout.fill_paths(proof, without);
    if (!filled) return std::nullopt;
  } else {
    filled.emplace(proof.begin(), proof.end());
  }
  out.trace = VerifierTrace<SHA256>(
      n, std::vector<size_t>(domains.begin(), domains.end()), options);
  for (size_t i = 0; i < deferred.size(); ++i) {
    auto &t = *out.trace.domains[domains[i]];
    t.opening.responses = deferred[i].responses;
    t.gkr_rounds = deferred[i].rounds;
  }
  if (!prepared.verify(*filled, out.trace, multithreaded)) return std::nullopt;
  for (size_t d : domains)
    if (!out.trace.domains[d]->opening.merkle.has_value()) return std::nullopt;
  return out;
}

}  // namespace proofs::gordiehowe::folding

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_WALLET_REPLAY_H_
