// SPDX-License-Identifier: Apache-2.0
// Terminal interleaved RS row fold on public data. The parent root is a
// verifier input; the proof discloses the folded message before column draws.
// See GordieHowe.Folding.CodeSwitch for the algebraic and sampling statements.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_DISCLOSED_CHILD_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_DISCLOSED_CHILD_H_

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <span>
#include <vector>

#include "arrays/eqs.h"
#include "gf2k/lch14_reed_solomon.h"
#include "merkle/merkle_tree.h"
#include "random/transcript.h"
#include "util/readbuffer.h"
#include "util/serialization.h"

namespace proofs::gordiehowe::folding {

struct RowShape {
  size_t rows, message, encoded, queries;

  bool valid() const {
    return rows > 0 && message > 0 && message <= encoded && encoded <= 65536 &&
           queries > 0 && queries <= encoded &&
           rows <= std::numeric_limits<size_t>::max() / encoded;
  }
};

template <class F, class Hash>
struct DisclosedChild {
  using Elt = typename F::Elt;
  std::vector<Elt> child;
  std::vector<std::vector<Elt>> columns;  // Query order; rows within a column.
  std::vector<BasicDigest<Hash>> siblings;

  // The verifier pins the shape. The remaining complete digests are the
  // compressed path in GH order, with no per-lane or per-column headers.
  std::vector<uint8_t> bytes(const F &field) const {
    std::vector<uint8_t> out;
    auto append = [&](const Elt &value) {
      uint8_t encoded[F::kBytes];
      field.to_bytes_field(encoded, value);
      out.insert(out.end(), encoded, encoded + sizeof(encoded));
    };
    for (const auto &value : child) append(value);
    for (const auto &column : columns)
      for (const auto &value : column) append(value);
    for (const auto &sibling : siblings)
      out.insert(out.end(), sibling.data, sibling.data + Hash::kDigestSize);
    return out;
  }
};

namespace row_detail {

// Public fixed-width column encoding, with GH's distinct leaf and node tags.
template <class F, class Hash, class Cell>
BasicDigest<Hash> leaf(const F &field, size_t rows, Cell cell) {
  Hash hash;
  hash.Update(&kMerkleLeafTag, 1);
  uint8_t bytes[F::kBytes];
  for (size_t i = 0; i < rows; ++i) {
    field.to_bytes_field(bytes, cell(i));
    hash.Update(bytes, sizeof(bytes));
  }
  BasicDigest<Hash> digest;
  hash.DigestData(digest.data);
  return digest;
}

template <class F, class Hash>
class RowChallenges {
 public:
  using Elt = typename F::Elt;
  using Digest = BasicDigest<Hash>;

  RowChallenges(const RowShape &shape, const Digest &block, uint64_t stage,
                const Digest &root)
      : shape_(shape),
        transcript_(label_, sizeof(label_) - 1, BasicProofSeed<Hash>{}) {
    uint8_t header[48];
    u64_to_le(header, stage);
    u64_to_le(header + 8, F::kBits);
    u64_to_le(header + 16, shape.rows);
    u64_to_le(header + 24, shape.message);
    u64_to_le(header + 32, shape.encoded);
    u64_to_le(header + 40, shape.queries);
    transcript_.write(block.data, Hash::kDigestSize);
    transcript_.write(header, sizeof(header));
    transcript_.write(root.data, Hash::kDigestSize);
  }

  Eqs<F> weights(const F &field) {
    std::vector<Elt> point(std::bit_width(shape_.rows - 1));
    transcript_.elt(point.data(), point.size(), field);
    return Eqs<F>(point.size(), shape_.rows, point.data(), field);
  }

  bool positions(const F &field, std::span<const Elt> child,
                 std::vector<size_t> &queries) {
    transcript_.write(child.data(), 1, child.size(), field);
    queries.resize(shape_.queries);
    transcript_.extend_point_budget(8 * queries.size());
    transcript_.choose(queries.data(), shape_.encoded, queries.size());
    return !transcript_.exhausted();
  }

 private:
  inline static constexpr uint8_t label_[] =
      "GordieHowe/public-row-terminal/v1";
  RowShape shape_;
  BasicTranscript<Hash> transcript_;
};

}  // namespace row_detail

// A prover may open the same public parent in multiple block contexts.
template <class F, class Hash>
class PublicRowCommitment {
 public:
  using Elt = typename F::Elt;
  using Digest = BasicDigest<Hash>;
  using Proof = DisclosedChild<F, Hash>;
  static_assert(F::kCharacteristicTwo && F::kSubFieldBits == 16);

  static std::optional<PublicRowCommitment> commit(
      const F &field, RowShape shape,
      std::span<const std::vector<Elt>> messages) {
    if (!shape.valid() || messages.size() != shape.rows) return std::nullopt;
    for (const auto &row : messages)
      if (row.size() != shape.message) return std::nullopt;

    PublicRowCommitment result(shape);
    LCH14ReedSolomon<F> rs(shape.message, shape.encoded, field);
    for (const auto &row : messages) {
      auto &codeword = result.rows_.emplace_back(shape.encoded, field.zero());
      std::copy(row.begin(), row.end(), codeword.begin());
      rs.interpolate(codeword.data());
    }
    for (size_t j = 0; j < shape.encoded; ++j) {
      result.tree_.set_leaf(
          j, row_detail::leaf<F, Hash>(field, shape.rows, [&](size_t i) {
            return result.rows_[i][j];
          }));
    }
    result.root_ = result.tree_.build_tree();
    return result;
  }

  const Digest &root() const { return root_; }

  std::optional<Proof> open(const F &field, const Digest &block,
                            uint64_t stage) {
    row_detail::RowChallenges<F, Hash> challenges(shape_, block, stage, root_);
    const auto weights = challenges.weights(field);
    Proof proof;
    proof.child.assign(shape_.message, field.zero());
    for (size_t i = 0; i < rows_.size(); ++i)
      for (size_t j = 0; j < shape_.message; ++j)
        field.add(proof.child[j], field.mulf(weights.at(i), rows_[i][j]));

    std::vector<size_t> queries;
    if (!challenges.positions(field, proof.child, queries)) return std::nullopt;
    for (size_t pos : queries) {
      auto &column = proof.columns.emplace_back();
      column.reserve(shape_.rows);
      for (const auto &row : rows_) column.push_back(row[pos]);
    }
    tree_.generate_compressed_proof(proof.siblings, queries.data(),
                                    queries.size());
    return proof;
  }

 private:
  explicit PublicRowCommitment(RowShape shape)
      : shape_(shape), tree_(shape.encoded) {
    rows_.reserve(shape.rows);
  }
  RowShape shape_;
  BasicMerkleTree<Hash> tree_;
  std::vector<std::vector<Elt>> rows_;
  Digest root_{};
};

template <class F, class Hash>
bool verify_disclosed_child(const F &field, const RowShape &shape,
                            const BasicDigest<Hash> &block, uint64_t stage,
                            const BasicDigest<Hash> &root,
                            const DisclosedChild<F, Hash> &proof) {
  static_assert(F::kCharacteristicTwo && F::kSubFieldBits == 16);
  if (!shape.valid() || proof.child.size() != shape.message ||
      proof.columns.size() != shape.queries)
    return false;
  for (const auto &column : proof.columns)
    if (column.size() != shape.rows) return false;

  row_detail::RowChallenges<F, Hash> challenges(shape, block, stage, root);
  const auto weights = challenges.weights(field);
  std::vector<size_t> queries;
  if (!challenges.positions(field, proof.child, queries)) return false;
  auto encoded = proof.child;
  encoded.resize(shape.encoded, field.zero());
  LCH14ReedSolomon<F>(shape.message, shape.encoded, field)
      .interpolate(encoded.data());
  std::vector<BasicDigest<Hash>> leaves;
  leaves.reserve(queries.size());
  for (size_t a = 0; a < queries.size(); ++a) {
    const auto &column = proof.columns[a];
    auto value = field.zero();
    for (size_t i = 0; i < shape.rows; ++i)
      field.add(value, field.mulf(weights.at(i), column[i]));
    if (value != encoded[queries[a]]) return false;
    leaves.push_back(row_detail::leaf<F, Hash>(
        field, shape.rows, [&](size_t i) { return column[i]; }));
  }
  const BasicMerkleTreeVerifier<Hash> verifier(shape.encoded, root);
  return verifier.verify_compressed_proof(proof.siblings.data(),
                                          proof.siblings.size(), leaves.data(),
                                          queries.data(), queries.size());
}

template <class F, class Hash>
bool verify_disclosed_child_bytes(const F &field, const RowShape &shape,
                                  const BasicDigest<Hash> &block,
                                  uint64_t stage, const BasicDigest<Hash> &root,
                                  std::span<const uint8_t> bytes) {
  const size_t words = bytes.size() / F::kBytes;
  if (!shape.valid() || words < shape.message ||
      shape.queries > (words - shape.message) / shape.rows)
    return false;
  const size_t cells = shape.message + shape.queries * shape.rows;
  const size_t tail = bytes.size() - cells * F::kBytes;
  if (tail % Hash::kDigestSize != 0 ||
      tail / Hash::kDigestSize > shape.encoded - shape.queries)
    return false;
  ReadBuffer reader(bytes.data(), bytes.size());
  DisclosedChild<F, Hash> proof;
  auto read = [&](auto &values, size_t count) {
    values.reserve(count);
    for (size_t i = 0; i < count; ++i) {
      const auto value = field.of_bytes_field(reader.next(F::kBytes));
      if (!value) return false;
      values.push_back(*value);
    }
    return true;
  };
  if (!read(proof.child, shape.message)) return false;
  proof.columns.resize(shape.queries);
  for (auto &column : proof.columns)
    if (!read(column, shape.rows)) return false;
  proof.siblings.resize(tail / Hash::kDigestSize);
  for (auto &sibling : proof.siblings)
    reader.next(Hash::kDigestSize, sibling.data);
  return verify_disclosed_child(field, shape, block, stage, root, proof);
}

}  // namespace proofs::gordiehowe::folding

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_DISCLOSED_CHILD_H_
