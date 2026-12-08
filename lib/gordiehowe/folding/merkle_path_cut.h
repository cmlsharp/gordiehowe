// SPDX-License-Identifier: Apache-2.0
// Split one isolated prefix of a wallet's canonical Merkle multiproof.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_MERKLE_PATH_CUT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_MERKLE_PATH_CUT_H_

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <span>
#include <utility>
#include <vector>

#include "merkle/merkle_commitment.h"

namespace proofs::gordiehowe::folding {

struct MerklePathCut {
  size_t leaf_slot = 0;  // Equals the query count if no isolated path exists.
  std::vector<size_t> path_nodes, hidden_slots;
  size_t top = 0;
};

template <class Hash>
std::optional<MerklePathCut> plan_merkle_cut(
    const PendingMerkleOpening<Hash> &claim, size_t depth) {
  const auto &pos = claim.positions;
  const size_t n = claim.tree_size;
  if (!depth || depth >= std::numeric_limits<size_t>::digits || pos.empty() ||
      pos.size() != claim.leaves.size() || !n || n > SIZE_MAX / 2)
    return std::nullopt;
  auto sorted = pos;
  std::sort(sorted.begin(), sorted.end());
  if (sorted.back() >= n ||
      std::adjacent_find(sorted.begin(), sorted.end()) != sorted.end())
    return std::nullopt;
  const auto tree = compressed_merkle_proof_tree(n, pos.data(), pos.size());
  MerklePathCut cut;
  cut.leaf_slot = pos.size();
  std::vector<size_t> slot(2 * n, SIZE_MAX);
  for (size_t i = n; i-- > 1;) {
    if (!tree[i]) continue;
    const size_t child = 2 * i + size_t(tree[2 * i]);
    if (!tree[child]) {
      slot[child] = cut.path_nodes.size();
      cut.path_nodes.push_back(child);
    }
  }
  if (cut.path_nodes.size() != claim.sibling_count) return std::nullopt;
  for (size_t j = 0; j < pos.size(); ++j) {
    size_t node = n + pos[j];
    std::vector<size_t> slots;
    while (slots.size() < depth && node > 1 && slot[node ^ 1] != SIZE_MAX) {
      slots.push_back(slot[node ^ 1]);
      node >>= 1;
    }
    if (slots.size() == depth) {
      cut.leaf_slot = j;
      cut.top = node;
      cut.hidden_slots = std::move(slots);
      break;
    }
  }
  return cut;
}

template <class Hash>
struct MerkleSubpath {
  using Digest = BasicDigest<Hash>;
  Digest leaf{}, top{};
  size_t start = 0;   // Low bits in order encode the child sides.
  std::vector<Digest> siblings, intermediates;  // Witness, bottom to top.
};

// Private advice for a selected path, plus the literal portion of its opening.
// When no path is long enough, the literal proof carries all its siblings.
// The same fixed circuit has a public all-zero input and zero siblings there.
template <class Hash>
MerkleSubpath<Hash> split_merkle_path(
    const PendingMerkleOpening<Hash> &claim, const MerklePathCut &cut,
    size_t depth, std::vector<BasicDigest<Hash>> &literal) {
  using Digest = BasicDigest<Hash>;
  MerkleSubpath<Hash> path;
  path.siblings.resize(depth);
  std::vector<bool> hidden(claim.siblings.size());
  if (cut.top) {
    path.leaf = claim.leaves[cut.leaf_slot];
    path.start = claim.tree_size + claim.positions[cut.leaf_slot];
    for (size_t i = 0; i < depth; ++i) {
      hidden[cut.hidden_slots[i]] = true;
      path.siblings[i] = claim.siblings[cut.hidden_slots[i]];
    }
  }
  for (size_t i = 0; i < hidden.size(); ++i)
    if (!hidden[i]) literal.push_back(claim.siblings[i]);
  path.top = path.leaf;
  for (size_t i = 0; i < depth; ++i) {
    const auto &s = path.siblings[i];
    path.top = ((path.start >> i) & 1) ? Digest::hash2(s, path.top)
                                       : Digest::hash2(path.top, s);
    if (i + 1 < depth) path.intermediates.push_back(path.top);
  }
  if (cut.top) literal.push_back(path.top);
  return path;
}

// Check all surviving edges against the wallet's own committed root. The
// missing edges are the publicly determined path from result.leaf to result.top.
template <class Hash>
std::optional<MerkleSubpath<Hash>> check_merkle_remainder(
    const PendingMerkleOpening<Hash> &claim, const MerklePathCut &cut,
    size_t depth, std::span<const BasicDigest<Hash>> literal) {
  using Digest = BasicDigest<Hash>;
  const size_t n = claim.tree_size;
  if (literal.size() != cut.path_nodes.size() - cut.hidden_slots.size() +
                            size_t(cut.top != 0)) return std::nullopt;
  MerkleSubpath<Hash> path;
  std::vector<Digest> nodes(2 * n);
  std::vector<bool> known(2 * n), hidden(cut.path_nodes.size());
  for (size_t slot : cut.hidden_slots) hidden[slot] = true;
  size_t cursor = 0;
  for (size_t i = 0; i < cut.path_nodes.size(); ++i) {
    if (hidden[i]) continue;
    const size_t node = cut.path_nodes[i];
    nodes[node] = literal[cursor++];
    known[node] = true;
  }
  for (size_t i = 0; i < claim.positions.size(); ++i) {
    const size_t node = n + claim.positions[i];
    nodes[node] = claim.leaves[i];
    known[node] = true;
  }
  if (cut.top) {
    path.start = n + claim.positions[cut.leaf_slot];
    path.leaf = nodes[path.start];
    nodes[cut.top] = path.top = literal[cursor];
    known[cut.top] = true;
  } else {
    for (size_t i = 0; i < depth; ++i)
      path.top = Digest::hash2(path.top, Digest{});
  }
  for (size_t i = n; i-- > 1;)
    if (known[2 * i] && known[2 * i + 1]) {
      nodes[i] = Digest::hash2(nodes[2 * i], nodes[2 * i + 1]);
      known[i] = true;
    }
  if (!known[1] || nodes[1] != claim.root) return std::nullopt;
  return path;
}

}  // namespace proofs::gordiehowe::folding
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_MERKLE_PATH_CUT_H_
