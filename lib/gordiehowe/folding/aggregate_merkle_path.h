// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_MERKLE_PATH_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_MERKLE_PATH_H_

#include <array>
#include <bit>
#include <initializer_list>
#include <numeric>
#include <span>
#include <utility>
#include <vector>

#include "gordiehowe/ct.h"
#include "gordiehowe/folding/merkle_path_cut.h"
#include "gordiehowe/folding/quadratic_aggregate.h"
#include "gordiehowe/folding/quadratic_sha256.h"

namespace proofs::gordiehowe::folding {

// Use the rate and four-bit recursion of the wide-field ROM cost model.
inline SwitchSchedule merkle_switch_schedule(size_t cells, size_t terminal_cells = 16) {
  check(terminal_cells >= 16, "at least one 16-cell terminal column is required");
  SwitchSchedule stages;
  size_t k = (cells + 15) / 16;
  do {
    stages.push_back({k, std::max<size_t>(16, std::bit_ceil(8 * k))});
    k = (k + 15) / 16;
  } while (k > terminal_cells / 16);
  // The final child is transmitted as 16*k scalars; its tree is never opened.
  stages.push_back({k, std::max<size_t>(16, std::bit_ceil(8 * k))});
  return stages;
}

// A sparse quadratic equation may directly express a Boolean full adder,
// SHA choice, or majority in characteristic two. Every intermediate wire
// is a function of Boolean inputs. Only the sibling inputs need bit checks.
class AggregateMerklePath {
  using Bits = QuadraticSHA256::Bits;
  using Path = MerkleSubpath<SHA256>;

 public:
  AggregateMerklePath(const AggregateDigest& context, std::span<const Path> paths,
                      size_t depth, bool with_witness, size_t terminal_cells = 16)
      : block{2, context, {}, 32 * paths.size() * depth, {}, {}, {}} {
    check(!paths.empty() && depth && depth < std::numeric_limits<size_t>::digits &&
              paths.size() <= UINT32_MAX / 256 / depth, "aggregate Merkle path dimensions");
    AggregateProgram built{};
    built.stream_budget = 65536;
    built.binary.zero_pad = 0;
    QuadraticSHA256 sha(built.binary);
    for (const auto& path : paths) {
      check(!with_witness || path.siblings.size() == depth, "aggregate Merkle path witness");
      ByteVector statement;
      statement.insert(statement.end(), std::begin(path.leaf.data), std::end(path.leaf.data));
      statement.insert(statement.end(), std::begin(path.top.data), std::end(path.top.data));
      append_length(statement, path.start);
      append_length(statement, depth);
      block.statements.push_back(std::move(statement));
      Bits current = sha.digest_bits(path.leaf);
      for (size_t j = 0; j < depth; ++j) {
        Bits sibling;
        for (size_t t = 0; t < sibling.size(); ++t) {
          const bool bit = with_witness && ((path.siblings[j].data[t / 8] >> (t % 8)) & 1);
          sibling[t] = sha.add_wire(bit);
          built.binary.bit_cells.push_back(sibling[t] - 1);
        }
        const bool right = (path.start >> j) & 1;
        std::array<size_t,65*8> msg;
        for (size_t b = 0; b < 8; ++b) msg[b] = sha.literal((kMerkleNodeTag >> b) & 1);
        const auto& left = right ? sibling : current;
        const auto& other = right ? current : sibling;
        std::copy(left.begin(), left.end(), msg.begin()+8);
        std::copy(other.begin(), other.end(), msg.begin()+33*8);
        current = sha.hash_bytes(msg);
      }
      const Bits expected = sha.digest_bits(path.top);
      for (size_t t = 0; t < expected.size(); ++t) sha.equal(current[t], expected[t]);
    }
    const auto& values = sha.values();
    binary_cells_ = values.size()-1;
    built.binary.schedule = merkle_switch_schedule(binary_cells_, terminal_cells);
    const size_t bits = built.binary.bit_cells.size();
    built.odd.zero_pad = bits;
    built.odd.schedule = merkle_switch_schedule(bits + 1, terminal_cells);
    built.odd.bit_cells.resize(bits);
    std::iota(built.odd.bit_cells.begin(), built.odd.bit_cells.end(), 0);
    program = PinnedAggregateProgram(std::move(built));
    block.outer_pin = program.pin();
    if (with_witness) {
      // Every cell is written, a 0/1 element chosen without a branch.
      const auto& p = *program;
      const Fp64G4 a;
      assignment.odd.assign(p.odd.cells(), a.zero());
      for (size_t t = 0; t < bits; ++t)
        assignment.odd[t] = ct::bit_elt(a, values[p.binary.bit_cells[t] + 1]);
      const GF2_256<> h;
      assignment.binary.assign(p.binary.cells(), h.zero());
      for (size_t i = 1; i < values.size(); ++i)
        assignment.binary[i - 1] = ct::bit_elt(h, values[i]);
    }
  }

  PinnedAggregateProgram program;
  AggregationBlock block;
  AggregateAssignment assignment;
  size_t used_binary_cells() const { return binary_cells_; }

 private:
  size_t binary_cells_ = 0;
};

struct QuadraticMerklePathProof {
  static constexpr uint8_t kVersion = 2;
  size_t count, path_depth;
  size_t terminal_cells = 16;
  size_t lanes() const { return count; }
  size_t depth() const { return path_depth; }
  std::span<const uint8_t> digest() const {
    constexpr static std::string_view label = "GH-aggregate-quadratic-merkle-path/v1";
    return {reinterpret_cast<const uint8_t*>(label.data()), label.size()};
  }

  std::optional<ByteVector> prove(const AggregateDigest& context,
      std::span<const MerkleSubpath<SHA256>> paths, RandomEngine&) const {
    AggregateMerklePath circuit(context, paths, path_depth, true, terminal_cells);
    return prove_quadratic_aggregate(circuit.block, circuit.program, std::move(circuit.assignment));
  }

  bool verify(const AggregateDigest& context, std::span<const MerkleSubpath<SHA256>> paths,
              std::span<const uint8_t> proof) const {
    const AggregateMerklePath circuit(context, paths, path_depth, false, terminal_cells);
    return verify_quadratic_aggregate(circuit.block, circuit.program, proof);
  }
};

}  // namespace proofs::gordiehowe::folding
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATE_MERKLE_PATH_H_
