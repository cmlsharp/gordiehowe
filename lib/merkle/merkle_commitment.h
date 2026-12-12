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
// Modified 2026 by Chad Sharp and Paul Grubbs: Hash-templated Merkle commitment with leaf tag and 2k-byte nonces, leaf hashing in parallel chunks, a commitment's salt length (at most the nonce's), the commitment of a table's columns on the device backend

#ifndef PRIVACY_PROOFS_ZK_LIB_MERKLE_MERKLE_COMMITMENT_H_
#define PRIVACY_PROOFS_ZK_LIB_MERKLE_MERKLE_COMMITMENT_H_

#include <stddef.h>
#include <stdint.h>

#include <cstring>
#include <functional>
#include <optional>
#include <type_traits>
#include <vector>

#include "gpu/gpu_backend.h"
#include "merkle/merkle_tree.h"
#include "random/random.h"
#include "util/crypto.h"
#include "util/panic.h"
#include "util/parallel.h"

namespace proofs {

// A leaf nonce (salt), drawn from the prover's RNG: by default 2k bytes,
// twice the digest length k = Hash::kDigestSize (64 bytes with SHA-256, 96
// with SHA-384), kLength. A commitment may take a shorter salt
// (BasicMerkleCommitment and BasicMerkleCommitmentVerifier, SALT_LEN at
// most kLength): the first SALT_LEN bytes are then the nonce, and the rest
// are zero and unread.
template <class Hash = UpstreamHash>
struct BasicMerkleNonce {
  static constexpr size_t kLength = 2 * Hash::kDigestSize;
  uint8_t bytes[kLength];
};

// Open the hash of a leaf: kMerkleLeafTag || the nonce's first SALT_LEN
// bytes, followed by the leaf's column bytes (updhash).
template <class Hash>
void merkle_leaf_begin(Hash &sha, const BasicMerkleNonce<Hash> &nonce,
                       size_t salt_len = BasicMerkleNonce<Hash>::kLength) {
  sha.Update(&kMerkleLeafTag, 1);
  sha.Update(nonce.bytes, salt_len);
}

// Canonical native field bytes of the evaluation sumcheck's verifier ports.
// These values can be captured during ordinary replay to compare the
// aggregation circuit to the same accepted wallet opening.
enum class EvaluationCapture { kNone, kSumcheck, kColumns, kSeededColumns };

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

// A prepared wallet can replay everything except selected authentications.
// The caller must discharge each obligation against its recorded root.
enum class MerklePathEncoding { kComplete, kOmitted };

template <class Hash>
struct PendingMerkleOpening {
  explicit PendingMerkleOpening(MerklePathEncoding format) : encoding(format) {}
  std::optional<EvaluationSumcheckInputs> evaluation;
  std::optional<SHA256ZeroRunCapture> gkr_zeros;
  MerklePathEncoding encoding;
  size_t path_offset = 0, sibling_count = 0, tree_size = 0;
  BasicDigest<Hash> root{};
  std::vector<size_t> positions;
  std::vector<BasicDigest<Hash>> leaves, siblings;
};

template <class Hash = UpstreamHash>
struct BasicMerkleProof {
  explicit BasicMerkleProof(size_t nreq) : nonce(nreq), path() {}

  std::vector<BasicMerkleNonce<Hash>> nonce;  // [nreq]
  // variable size, but < nreq * mt_pathlen
  std::vector<BasicDigest<Hash>> path;
  PendingMerkleOpening<Hash> *pending = nullptr;
};

inline size_t merkle_commitment_len(size_t n) { return merkle_tree_len(n); }

// prover-side
template <class Hash = UpstreamHash>
class BasicMerkleCommitment {
  using Digest = BasicDigest<Hash>;
  using MerkleNonce = BasicMerkleNonce<Hash>;

 public:
  explicit BasicMerkleCommitment(size_t n,
                                 size_t salt_len = MerkleNonce::kLength)
      : n_(n), salt_len_(salt_len), mt_(n), nonce_(n) {
    check(salt_len >= 1 && salt_len <= MerkleNonce::kLength,
          "Merkle commitment: the salt length");
  }

  Digest commit(const std::function<void(size_t, Hash &)> &updhash,
                RandomEngine &rng) {
    // The nonces in leaf order (the RNG's order), then the leaves in
    // parallel chunks (util/parallel.h).
    for (size_t i = 0; i < n_; ++i) {
      rng.bytes(nonce_[i].bytes, salt_len_);
      std::memset(nonce_[i].bytes + salt_len_, 0,
                  MerkleNonce::kLength - salt_len_);
    }
    parallel::for_each(n_, parallel::grain_for(n_, parallel::kChunks),
                       [&](size_t i) {
      Hash sha;
      merkle_leaf_begin(sha, nonce_[i], salt_len_);
      updhash(i, sha);

      Digest dig;
      sha.DigestData(dig.data);
      mt_.set_leaf(i, dig);
    });

    return mt_.build_tree();
  }

  // The device backend's hash of this policy (gpu/gpu_backend.h), if it has
  // one.
  static constexpr std::optional<gpu::HashAlg> device_hash() {
    if constexpr (std::is_same_v<Hash, SHA256>) {
      return gpu::HashAlg::kSha256;
    } else if constexpr (std::is_same_v<Hash, SHA384>) {
      return gpu::HashAlg::kSha384;
    } else {
      return std::nullopt;
    }
  }

  // The commitment of a table's columns, hashed on the device: the same
  // nonces in the same RNG order, leaves and tree as commit() with an
  // updhash that feeds column i's elements in row order. TABLE's elements
  // are their encodings in memory (gpu/field_encoding.h) and it has n
  // columns. Throws gpu::DeviceError on a device failure, with the nonces
  // drawn: the caller abandons the proof.
  Digest commit_table(const gpu::TableView &table, RandomEngine &rng) {
    check(table.ncol == n_, "Merkle commitment: the table's columns");
    const size_t plen = 1 + salt_len_;
    std::vector<uint8_t> prefix(n_ * plen);
    for (size_t i = 0; i < n_; ++i) {
      rng.bytes(nonce_[i].bytes, salt_len_);
      std::memset(nonce_[i].bytes + salt_len_, 0,
                  MerkleNonce::kLength - salt_len_);
      prefix[i * plen] = kMerkleLeafTag;
      std::memcpy(&prefix[i * plen + 1], nonce_[i].bytes, salt_len_);
    }
    static_assert(sizeof(Digest) == Digest::kLength);
    gpu::commit_columns(*device_hash(), table, prefix.data(), plen, plen,
                        mt_.layers_[0].data);
    return mt_.layers_[1];
  }

  // The commitment of columns the host serializes, hashed on the device:
  // FILL(i, dst) writes leaf i's COL_BYTES column bytes, the stream commit()'s
  // updhash would feed. The same nonces in the same RNG order, leaves and
  // tree. Throws gpu::DeviceError on a device failure.
  template <class Fill>
  Digest commit_serialized(size_t col_bytes, Fill fill, RandomEngine &rng) {
    const size_t plen = 1 + salt_len_, len = plen + col_bytes;
    const size_t stride = (len + 3) / 4 * 4;
    parallel::Buffer<uint8_t> msgs(n_ * stride);
    for (size_t i = 0; i < n_; ++i) {
      rng.bytes(nonce_[i].bytes, salt_len_);
      std::memset(nonce_[i].bytes + salt_len_, 0,
                  MerkleNonce::kLength - salt_len_);
    }
    parallel::for_each(n_, parallel::grain_for(n_, parallel::kChunks),
                       [&](size_t i) {
      uint8_t *m = msgs.data() + i * stride;
      m[0] = kMerkleLeafTag;
      std::memcpy(m + 1, nonce_[i].bytes, salt_len_);
      fill(i, m + plen);
      std::memset(m + len, 0, stride - len);
    });
    static_assert(sizeof(Digest) == Digest::kLength);
    gpu::commit_messages(*device_hash(), msgs.data(), len, stride, n_,
                         mt_.layers_[0].data);
    return mt_.layers_[1];
  }

  void open(BasicMerkleProof<Hash> &proof, const size_t pos[/*np*/],
            size_t np) {
    // fill in the nonces of the opening
    for (size_t i = 0; i < np; ++i) {
      proof.nonce[i] = nonce_[pos[i]];
    }

    (void)mt_.generate_compressed_proof(proof.path, pos, np);
  }

 private:
  size_t n_;
  size_t salt_len_;
  BasicMerkleTree<Hash> mt_;
  std::vector<MerkleNonce> nonce_;
};

// Declare a class for symmetry, but this class is never instantiated
template <class Hash = UpstreamHash>
class BasicMerkleCommitmentVerifier {
  using Digest = BasicDigest<Hash>;

 public:
  static bool verify(size_t n, const Digest &root,
                     const BasicMerkleProof<Hash> &proof,
                     const size_t pos[/*nreq*/], size_t nreq,
                     const std::function<void(size_t, Hash &)> &updhash,
                     size_t salt_len = BasicMerkleNonce<Hash>::kLength) {
    if (salt_len < 1 || salt_len > BasicMerkleNonce<Hash>::kLength)
      return false;
    // Assemble the expected leaf values
    std::vector<Digest> leaves(nreq);
    parallel::for_each(nreq, parallel::grain_for(nreq, parallel::kChunks),
                       [&](size_t r) {
      Hash sha;
      merkle_leaf_begin(sha, proof.nonce[r], salt_len);
      updhash(r, sha);
      sha.DigestData(leaves[r].data);
    });

    if (auto *pending = proof.pending) {
      if (pending->tree_size || !n || !nreq) return false;
      pending->tree_size = n;
      pending->root = root;
      pending->positions.assign(pos, pos + nreq);
      pending->leaves = leaves;
      if (pending->encoding == MerklePathEncoding::kOmitted) return true;
      pending->siblings = proof.path;
    }
    BasicMerkleTreeVerifier<Hash> mtv(n, root);
    return mtv.verify_compressed_proof(proof.path.data(), proof.path.size(),
                                       &leaves[0], pos, nreq);
  }
};

using MerkleNonce = BasicMerkleNonce<>;
using MerkleProof = BasicMerkleProof<>;
using MerkleCommitment = BasicMerkleCommitment<>;
using MerkleCommitmentVerifier = BasicMerkleCommitmentVerifier<>;

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_MERKLE_MERKLE_COMMITMENT_H_
