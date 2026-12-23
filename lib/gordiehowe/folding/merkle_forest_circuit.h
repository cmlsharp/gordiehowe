// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_MERKLE_FOREST_CIRCUIT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_MERKLE_FOREST_CIRCUIT_H_

#include "gordiehowe/folding/independent_sha256.h"
#include "gordiehowe/folding/merkle_forest.h"
#include "gordiehowe/lib/sha256.h"

namespace proofs::gordiehowe::folding {

// Each native parent occurs once. Reindexing an interior digest supplies
// exactly the same wire to its defining hash and to its parent's input.
template <class F>
class MerkleForestCircuit {
  using Digest = MerkleForest::Digest;
  using E = typename F::Elt;

 public:
  MerkleForestCircuit(Domain<F>& h, const MerkleForest& plan)
      : context_(h.pub(Bit{}, "block-context", 256)),
        public_(h.pub(Bit{}, "bound-roots-and-leaves", Shape{plan.public_ports, 256})),
        private_(h.priv(Bit{}, "authentication-nodes",
                        Shape{std::max<size_t>(1, plan.ports - plan.public_ports), 256})) {
    const auto nodes = (public_ ^ context_).concat(private_, 0);
    std::vector<size_t> left, right, parent;
    left.reserve(plan.edges.size());
    right.reserve(plan.edges.size());
    parent.reserve(plan.edges.size());
    for (const auto& e : plan.edges) {
      left.push_back(e.left);
      right.push_back(e.right);
      parent.push_back(e.parent);
    }
    std::vector<uint64_t> tag(8);
    for (size_t i = 0; i < tag.size(); ++i) tag[i] = (kMerkleNodeTag >> i) & 1;
    const auto tags = h.constant(Bit{}, tag, Shape{1, 8}).reindex(std::vector<size_t>(left.size()), 0);
    const auto messages = tags.concat(nodes.reindex(left, 0), 1).concat(nodes.reindex(right, 0), 1);
    assert_equal(independent_sha256(h, "node", messages),
                 nodes.reindex(parent, 0), "merkle-multiproof");
  }

  template <class Assignment>
  void statement(Assignment& st, const Digest& context, std::span<const Digest> values) const {
    std::vector<E> bits, binding;
    append(binding, context, {});
    bits.reserve(256*values.size());
    for (const auto& d : values) append(bits, d, context);
    st.set(context_, std::move(binding)).set(public_, std::move(bits));
  }

  template <class Assignment>
  void witness(Assignment& w, std::span<const Digest> values) const {
    std::vector<E> bits;
    bits.reserve(256*std::max<size_t>(1, values.size()));
    for (const auto& d : values) append(bits, d, {});
    if (values.empty()) append(bits, {}, {});
    w.set(private_, std::move(bits));
  }

 private:
  void append(std::vector<E>& out, const Digest& d, const Digest& mask) const {
    for (size_t i = 0; i < Digest::kLength; ++i)
      for (size_t j = 0; j < 8; ++j)
        out.push_back(ct::bit_elt(*context_.f, (d.data[i] ^ mask.data[i]) >> j));
  }

  Ref<F, Bit, Public> context_, public_;
  Ref<F, Bit, Committed> private_;
};

}  // namespace proofs::gordiehowe::folding
#endif
