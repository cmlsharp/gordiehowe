// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_TRACE_H_
#define PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_TRACE_H_

#include <cstddef>
#include <array>
#include <cstdint>
#include <optional>
#include <vector>

#include "merkle/merkle_commitment.h"
#include "util/sha256_segment.h"

namespace proofs {

// What a Ligero verification (ligero_verifier.h) records for its caller,
// such as a circuit that re-checks the verification of many proofs. The
// caller asks for each record in OPTIONS; the verifier fills the records it
// reaches. Field elements are their canonical bytes (Field::to_bytes_field,
// Field::kBytes each), so one record type serves every field.
template <class Hash = UpstreamHash>
struct LigeroTrace {
  struct Options {
    // Who authenticates the opened columns' Merkle opening. Under kDefer
    // the verdict holds only once MERKLE holds.
    MerkleCheck merkle = MerkleCheck::kDischarge;
    // The evaluation test's public values (EvaluationRecord).
    bool evaluation = false;
    // The evaluation test's values at the opened columns (ColumnRecord).
    bool columns = false;
    // The batching challenge's point (BatchSeedRecord).
    bool batch_seed = false;
    // How the polynomial opening test's responses H and E enter the
    // transcript (SegmentCheck; SHA-256 transcripts only). Under kDefer
    // the evaluation test's last equation, <b, E> against the last
    // round's value, is the caller's too.
    SegmentCheck responses = SegmentCheck::kAbsorb;
  };

  // The evaluation test's (LigeroMode::poly_evaluation) public values: the
  // scalar rho, the linear rows' coefficients alphal (nl), their targets b
  // (nl), and the sumcheck's point r (nk, the high bit's first).
  struct EvaluationRecord {
    std::vector<uint8_t> rho, coefficients, targets, point;
  };
  // The evaluation test at the opened columns: their positions (nreq), the
  // batched rows' coefficients in E but R's two (nwrow), the batching
  // challenge (nldt (poly_s + 1)), R at the opened columns (nreq) and fstar
  // there (nreq), as the verifier computed them.
  struct ColumnRecord {
    std::vector<size_t> positions;
    std::vector<uint8_t> row_coefficients, batch, r, fstar;
  };
  // The challenge point the polynomial opening test's batching challenge is
  // drawn from: its key (BasicTranscript::get) and the proof's seed. The
  // batch is the point's stream from byte 0, so a caller can draw it again.
  struct BatchSeedRecord {
    std::vector<uint8_t> key, seed;
  };

  LigeroTrace() = default;
  explicit LigeroTrace(Options o) : options(o) {}

  Options options;
  // The opened columns' Merkle opening, whenever the verification reaches
  // the Merkle check (under either MerkleCheck).
  std::optional<MerkleOpening<Hash>> merkle;
  std::optional<EvaluationRecord> evaluation;
  std::optional<ColumnRecord> columns;
  // Set only when the batch opens its challenge point (no point is open
  // before it).
  std::optional<BatchSeedRecord> batch_seed;
  // H's then E's segment: recorded under kCapture; under kDefer the
  // caller's (outgoing state and suffix), completed by the verification.
  std::optional<std::array<SHA256Segment, 2>> responses;
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_LIGERO_LIGERO_TRACE_H_
