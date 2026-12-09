// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_MERKLE_FOREST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_MERKLE_FOREST_H_

#include <algorithm>
#include <limits>
#include <optional>
#include <span>
#include <vector>

#include "merkle/merkle_commitment.h"

namespace proofs::gordiehowe::folding {

// One parent per visited internal heap node. Public ports contain all
// roots, then queried leaf hashes in wallet order. Private ports contain
// the canonical sibling list and shared interior digests of each wallet.
struct MerkleForest {
  using Claim = PendingMerkleOpening<SHA256>;
  using Digest = BasicDigest<SHA256>;
  struct Edge {
    size_t left, right, parent;
    bool operator==(const Edge&) const = default;
  };
  struct Sibling {
    size_t lane, index, port;
    bool operator==(const Sibling&) const = default;
  };
  size_t roots = 0, public_ports = 0, ports = 0;
  std::vector<Sibling> siblings;
  std::vector<Edge> edges;
  bool operator==(const MerkleForest&) const = default;

  static std::optional<MerkleForest> make(std::span<const Claim> claims) {
    if (claims.empty()) return std::nullopt;
    MerkleForest out;
    out.roots = out.public_ports = claims.size();
    // Each digest is represented by 256 bit cells in the native circuit.
    constexpr size_t limit = SIZE_MAX / 1024;
    size_t max_ports = claims.size();
    if (max_ports > limit) return std::nullopt;
    for (const auto& c : claims) {
      if (c.tree_size < 2 || c.tree_size > (limit - max_ports) / 2 ||
          c.positions.empty() || c.positions.size() > c.tree_size ||
          c.leaves.size() != c.positions.size()) return std::nullopt;
      max_ports += 2 * c.tree_size;
      out.public_ports += c.positions.size();
    }
    size_t leaf = out.roots;
    out.ports = out.public_ports;
    for (size_t lane = 0; lane < claims.size(); ++lane) {
      const auto& c = claims[lane];
      const size_t n = c.tree_size;
      std::vector<size_t> ports(2*n, SIZE_MAX);
      for (size_t pos : c.positions) {
        if (pos >= n || ports[n+pos] != SIZE_MAX) return std::nullopt;
        ports[n+pos] = leaf++;
      }
      const auto visited = compressed_merkle_proof_tree(n, c.positions.data(), c.positions.size());
      size_t count = 0;
      for (size_t node = n; node-- > 1;) {
        if (!visited[node]) continue;
        const size_t child = 2*node + size_t(visited[2*node]);
        if (!visited[child]) {
          ports[child] = out.ports++;
          out.siblings.push_back({lane, count++, ports[child]});
        }
        ports[node] = node == 1 ? lane : out.ports++;
        out.edges.push_back({ports[2*node], ports[2*node+1], ports[node]});
      }
      if (count != c.sibling_count) return std::nullopt;
    }
    return out;
  }

  std::vector<Digest> public_values(std::span<const Claim> claims) const {
    std::vector<Digest> values;
    values.reserve(public_ports);
    for (const auto& c : claims) values.push_back(c.root);
    for (const auto& c : claims) values.insert(values.end(), c.leaves.begin(), c.leaves.end());
    return values;
  }

  // Called with the complete claims used to construct this forest. Check
  // the roots before constructing any expensive SHA proof.
  std::optional<std::vector<Digest>> witness(std::span<const Claim> claims) const {
    if (claims.size() != roots) return std::nullopt;
    for (const auto& c : claims) if (c.siblings.size() != c.sibling_count) return std::nullopt;
    auto values = public_values(claims);
    if (values.size() != public_ports) return std::nullopt;
    values.resize(ports);
    for (const auto& s : siblings) {
      if (s.index >= claims[s.lane].siblings.size()) return std::nullopt;
      values[s.port] = claims[s.lane].siblings[s.index];
    }
    for (const auto& e : edges) {
      const auto parent = Digest::hash2(values[e.left], values[e.right]);
      if (e.parent < roots && parent != values[e.parent]) return std::nullopt;
      values[e.parent] = parent;
    }
    return std::vector<Digest>(values.begin()+public_ports, values.end());
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
