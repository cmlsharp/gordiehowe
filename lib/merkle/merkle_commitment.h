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
// Modified 2026 by Chad Sharp and Paul Grubbs: Hash-templated Merkle commitment with leaf tag and 2k-byte nonces, leaf hashing in parallel chunks, a commitment's salt length (at most the nonce's), the verifier's opening as data (MerkleOpening) whose authentication a caller may defer

#ifndef PRIVACY_PROOFS_ZK_LIB_MERKLE_MERKLE_COMMITMENT_H_
#define PRIVACY_PROOFS_ZK_LIB_MERKLE_MERKLE_COMMITMENT_H_

#include <stddef.h>
#include <stdint.h>

#include <cstring>
#include <functional>
#include <optional>
#include <vector>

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

template <class Hash = UpstreamHash>
struct BasicMerkleProof {
  explicit BasicMerkleProof(size_t nreq) : nonce(nreq), path() {}

  std::vector<BasicMerkleNonce<Hash>> nonce;  // [nreq]
  // variable size, but < nreq * mt_pathlen
  std::vector<BasicDigest<Hash>> path;
};

inline size_t merkle_commitment_len(size_t n) { return merkle_tree_len(n); }

// Who authenticates a Merkle opening: the verifier itself (kDischarge), or
// its caller (kDefer), who then holds the opening as an obligation
// (MerkleOpening) and must discharge it, natively (MerkleOpening::holds)
// or in a circuit of its own, before the verdict means anything.
enum class MerkleCheck { kDischarge, kDefer };

// A Merkle opening as data: the claim that the leaves LEAVES[i] sit at the
// positions POSITIONS[i] of a tree of TREE_SIZE leaves with root ROOT,
// with SIBLINGS the compressed path a proof sent for it
// (BasicMerkleTree::generate_compressed_proof's order).
template <class Hash = UpstreamHash>
struct MerkleOpening {
  using Digest = BasicDigest<Hash>;
  size_t tree_size = 0;
  Digest root{};
  std::vector<size_t> positions;
  std::vector<Digest> leaves;
  std::vector<Digest> siblings;

  // Whether the claim holds: the siblings authenticate the leaves at
  // their positions against the root, consuming every sibling.
  bool holds() const {
    if (tree_size == 0 || positions.empty() ||
        positions.size() != leaves.size())
      return false;
    for (size_t p : positions)
      if (p >= tree_size) return false;
    BasicMerkleTreeVerifier<Hash> mtv(tree_size, root);
    return mtv.verify_compressed_proof(siblings.data(), siblings.size(),
                                       leaves.data(), positions.data(),
                                       positions.size());
  }
};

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
  // The opening PROOF claims of the NREQ leaves at POS in a tree of N
  // leaves with root ROOT: each leaf hashed from its nonce and its column
  // (updhash), and PROOF's path as the siblings. Nothing is authenticated
  // (MerkleOpening::holds does it); none for a salt length out of range.
  static std::optional<MerkleOpening<Hash>> open(
      size_t n, const Digest &root, const BasicMerkleProof<Hash> &proof,
      const size_t pos[/*nreq*/], size_t nreq,
      const std::function<void(size_t, Hash &)> &updhash,
      size_t salt_len = BasicMerkleNonce<Hash>::kLength) {
    if (salt_len < 1 || salt_len > BasicMerkleNonce<Hash>::kLength)
      return std::nullopt;
    MerkleOpening<Hash> o;
    o.tree_size = n;
    o.root = root;
    o.positions.assign(pos, pos + nreq);
    // Assemble the expected leaf values
    o.leaves.resize(nreq);
    parallel::for_each(nreq, parallel::grain_for(nreq, parallel::kChunks),
                       [&](size_t r) {
      Hash sha;
      merkle_leaf_begin(sha, proof.nonce[r], salt_len);
      updhash(r, sha);
      sha.DigestData(o.leaves[r].data);
    });
    o.siblings = proof.path;
    return o;
  }

  static bool verify(size_t n, const Digest &root,
                     const BasicMerkleProof<Hash> &proof,
                     const size_t pos[/*nreq*/], size_t nreq,
                     const std::function<void(size_t, Hash &)> &updhash,
                     size_t salt_len = BasicMerkleNonce<Hash>::kLength) {
    const auto o = open(n, root, proof, pos, nreq, updhash, salt_len);
    return o.has_value() && o->holds();
  }
};

using MerkleNonce = BasicMerkleNonce<>;
using MerkleProof = BasicMerkleProof<>;
using MerkleCommitment = BasicMerkleCommitment<>;
using MerkleCommitmentVerifier = BasicMerkleCommitmentVerifier<>;

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_MERKLE_MERKLE_COMMITMENT_H_
