// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// GordieHowe: what a verification (BasicPrepared::verify, system.h) records
// for its caller, per domain, when the caller asks: the domain's Ligero
// opening (ligero/ligero_trace.h: its Merkle opening, which the caller may
// take over as an obligation, and the evaluation test's values) and the
// zero run of its GKR sumcheck's preamble (util/sha256_zero_run.h). A
// caller that re-checks verifications in a circuit of its own, such as an
// aggregation of many proofs, reads these instead of replaying the
// transcript.
//
// The records are the verifier's own values: challenges, public values,
// and values computed from the proof. Nothing here reads the prover's
// witness.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_VERIFIER_TRACE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_VERIFIER_TRACE_H_

#include <cstddef>
#include <optional>
#include <vector>

#include "ligero/ligero_trace.h"
#include "random/issued_rounds.h"
#include "util/sha256_zero_run.h"

namespace proofs::gordiehowe {

// One domain's records.
template <class Hash>
struct DomainTrace {
  struct Options {
    // As LigeroTrace::Options.
    typename LigeroTrace<Hash>::Options opening;
    // The zero run of the GKR sumcheck's preamble
    // (ZkCommon::initialize_sumcheck_fiat_shamir): recorded with a SHA-256
    // transcript only, and only for a domain that runs GKR.
    bool gkr_zero_run = false;
    // How the single-hand GKR rounds enter the transcript (SegmentCheck;
    // a SHA-256 transcript and a 16-byte field only, SingleHand::replay):
    // under kDefer the round messages, challenges and terminal claims are
    // the caller's to prove (IssuedRounds). The verdict then does not
    // depend on the round messages in the proof at all: a caller that
    // defers the rounds must check them itself.
    SegmentCheck gkr_rounds = SegmentCheck::kAbsorb;
  };

  DomainTrace() = default;
  explicit DomainTrace(Options o)
      : options(o), opening(o.opening) {}

  Options options;
  LigeroTrace<Hash> opening;
  std::optional<ZeroRunRecord> gkr_zero_run;
  // The rounds' segment: recorded under kCapture; under kDefer the
  // caller's, set before the verification.
  std::optional<IssuedRounds> gkr_rounds;
};

// A verification's records: DOMAINS[d] for domain d, none for a domain the
// caller does not trace.
template <class Hash>
struct VerifierTrace {
  std::vector<std::optional<DomainTrace<Hash>>> domains;

  VerifierTrace() = default;
  // Domain d of N traced under OPTIONS iff it is in SELECTED.
  VerifierTrace(size_t n, const std::vector<size_t> &selected,
                typename DomainTrace<Hash>::Options options)
      : domains(n) {
    for (size_t d : selected) domains.at(d).emplace(options);
  }

  // Whether the verdict a verification returned with this trace stands
  // alone: no traced domain deferred its Merkle opening, its responses'
  // segments or its GKR rounds. A deferred domain's verdict does not cover
  // what it deferred (for the GKR rounds, the round messages themselves),
  // which the caller must check.
  bool discharged() const {
    for (const auto &d : domains)
      if (d.has_value() &&
          (d->options.opening.merkle == MerkleCheck::kDefer ||
           d->options.opening.responses == SegmentCheck::kDefer ||
           d->options.gkr_rounds == SegmentCheck::kDefer))
        return false;
    return true;
  }
  // Whether every deferred Merkle opening holds (MerkleOpening::holds); a
  // deferred domain the verification did not reach the opening of fails.
  bool deferred_hold() const {
    for (const auto &d : domains) {
      if (!d.has_value() || d->options.opening.merkle != MerkleCheck::kDefer)
        continue;
      if (!d->opening.merkle.has_value() || !d->opening.merkle->holds())
        return false;
    }
    return true;
  }
};

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_VERIFIER_TRACE_H_
