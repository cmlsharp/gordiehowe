// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_MERKLE_PATH_CIRCUIT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_MERKLE_PATH_CIRCUIT_H_

#include <limits>
#include <span>
#include <utility>
#include <vector>

#include "gordiehowe/folding/independent_sha256.h"
#include "gordiehowe/folding/merkle_path_cut.h"
#include "gordiehowe/lib/sha256.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::folding {

// A single GH proof checks all selected wallet paths. Each SHA call starts
// from the IV and hashes the native tag and the two ordered 32-byte digests.
template <class F>
struct MerklePathCircuit {
  using Elt = typename F::Elt;
  using Digest = BasicDigest<SHA256>;
  using Path = MerkleSubpath<SHA256>;
  size_t lanes, depth;
  Ref<F, Bit, Public> context, start, top, right;
  Ref<F, Bit, Committed> siblings, middle;

  static size_t checked_lanes(size_t b, size_t d) {
    check(b && d >= 2 && d < std::numeric_limits<size_t>::digits &&
              b <= SIZE_MAX / (d * 1024), "issued wallet paths: shape");
    return b;
  }

  MerklePathCircuit(Domain<F> &h, size_t b, size_t d)
      : lanes(checked_lanes(b, d)), depth(d),
        context(h.pub(Bit{}, "block-context", 256)),
        start(h.pub(Bit{}, "bound-leaves", Shape{b, 256})),
        top(h.pub(Bit{}, "subtree-roots", Shape{b, 256})),
        right(h.pub(Bit{}, "child-is-right", Shape{b * d, 1})),
        siblings(h.priv(Bit{}, "siblings", Shape{b * d, 256})),
        middle(h.priv(Bit{}, "interior", Shape{b * (d - 1), 256})) {
    // start stores leaf XOR context. Both inputs are bound by the GH statement.
    auto children = (start ^ context).concat(middle, 0);
    auto parents = Expr<F, Bit>(middle).concat(top, 0);
    auto swap = right & (children ^ siblings);
    std::vector<uint64_t> tag(8);
    for (size_t i = 0; i < 8; ++i) tag[i] = (kMerkleNodeTag >> i) & 1;
    auto tags = h.constant(Bit{}, tag, Shape{1, 8})
                     .reindex(std::vector<size_t>(b * d, 0), 0);
    auto msg = tags.concat(children ^ swap, 1).concat(siblings ^ swap, 1);
    auto hashed = independent_sha256(h, "node", msg);
    assert_equal(hashed, parents, "path-edges");
  }

  void append_bits(std::vector<Elt> &bits, const Digest &digest) const {
    for (uint8_t byte : digest.data)
      for (size_t j = 0; j < 8; ++j) bits.push_back(ct::bit_elt(*context.f, byte >> j));
  }

  template <class Assignment>
  void set_statement(Assignment &st, const Digest &block,
                     std::span<const Path> paths) const {
    std::vector<Elt> starts, tops, sides, ctx;
    append_bits(ctx, block);
    for (const auto &path : paths) {
      auto leaf = path.leaf;
      for (size_t j = 0; j < Digest::kLength; ++j) leaf.data[j] ^= block.data[j];
      append_bits(starts, leaf);
      append_bits(tops, path.top);
    }
    for (size_t j = 0; j < depth; ++j)
      for (const auto &path : paths) sides.push_back(ct::bit_elt(*context.f, path.start >> j));
    st.set(context, std::move(ctx)).set(start, std::move(starts))
        .set(top, std::move(tops)).set(right, std::move(sides));
  }

  template <class Assignment>
  void set_witness(Assignment &wit, std::span<const Path> paths) const {
    std::vector<Elt> sibs, inner;
    for (size_t j = 0; j < depth; ++j)
      for (const auto &path : paths) {
        append_bits(sibs, path.siblings[j]);
        if (j + 1 < depth) append_bits(inner, path.intermediates[j]);
      }
    wit.set(siblings, std::move(sibs)).set(middle, std::move(inner));
  }
};

}  // namespace proofs::gordiehowe::folding
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_MERKLE_PATH_CIRCUIT_H_
