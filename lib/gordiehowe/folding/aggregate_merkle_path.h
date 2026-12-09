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

#include "gordiehowe/folding/merkle_path_cut.h"
#include "gordiehowe/folding/quadratic_aggregate.h"
#include "gordiehowe/lib/sha256.h"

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
  using H = GF2_256<>;
  using Wire = size_t;
  using Word = std::array<Wire, 32>;
  using Bits = std::array<Wire, 256>;
  using Term = std::pair<Wire, Wire>;
  using Path = MerkleSubpath<SHA256>;
  static constexpr Wire kOne = 0, kZero = 1;

 public:
  AggregateMerklePath(const AggregateDigest& context, std::span<const Path> paths,
                      size_t depth, bool with_witness, size_t terminal_cells = 16)
      : block{2, context, {}, 32 * paths.size() * depth, {}, {}, {}} {
    check(!paths.empty() && depth && depth < std::numeric_limits<size_t>::digits &&
              paths.size() <= UINT32_MAX / 256 / depth, "aggregate Merkle path dimensions");
    program.stream_budget = 65536;
    program.binary.zero_pad = 0;
    for (const auto& path : paths) {
      check(!with_witness || path.siblings.size() == depth, "aggregate Merkle path witness");
      ByteVector statement;
      statement.insert(statement.end(), std::begin(path.leaf.data), std::end(path.leaf.data));
      statement.insert(statement.end(), std::begin(path.top.data), std::end(path.top.data));
      append_length(statement, path.start);
      append_length(statement, depth);
      block.statements.push_back(std::move(statement));
      Bits current = digest_bits(path.leaf);
      for (size_t j = 0; j < depth; ++j) {
        Bits sibling;
        for (size_t t = 0; t < sibling.size(); ++t) {
          const bool bit = with_witness && ((path.siblings[j].data[t / 8] >> (t % 8)) & 1);
          sibling[t] = add_wire(bit);
          program.binary.bit_cells.push_back(sibling[t] - 1);
        }
        const bool right = (path.start >> j) & 1;
        current = right ? parent(sibling, current) : parent(current, sibling);
      }
      const Bits expected = digest_bits(path.top);
      for (size_t t = 0; t < expected.size(); ++t) assert_equal(current[t], expected[t]);
    }
    program.binary.schedule = merkle_switch_schedule(values_.size() - 1, terminal_cells);
    const size_t bits = program.binary.bit_cells.size();
    program.odd.zero_pad = bits;
    program.odd.schedule = merkle_switch_schedule(bits + 1, terminal_cells);
    program.odd.bit_cells.resize(bits);
    std::iota(program.odd.bit_cells.begin(), program.odd.bit_cells.end(), 0);
    block.outer_pin = program.pin();
    if (with_witness) {
      const Fp64G4 a;
      assignment.odd.assign(program.odd.cells(), a.zero());
      for (size_t t = 0; t < bits; ++t)
        if (values_[program.binary.bit_cells[t] + 1]) assignment.odd[t] = a.one();
      assignment.binary.assign(program.binary.cells(), h_.zero());
      for (size_t i = 1; i < values_.size(); ++i)
        if (values_[i]) assignment.binary[i - 1] = h_.one();
    }
  }

  AggregateProgram program{};
  AggregationBlock block;
  AggregateAssignment assignment;
  size_t used_binary_cells() const { return values_.size() - 1; }

 private:
  static Wire literal(bool b) { return b ? kOne : kZero; }

  static Bits digest_bits(const AggregateDigest& digest) {
    Bits out;
    for (size_t t = 0; t < out.size(); ++t)
      out[t] = literal((digest.data[t / 8] >> (t % 8)) & 1);
    return out;
  }

  Wire add_wire(bool b) {
    values_.push_back(b);
    return values_.size() - 1;
  }

  // Simplification depends only on public wire indices. As all wires are
  // Boolean, x*x=x and two copies of a term cancel in the binary field.
  Wire gate(std::initializer_list<Term> terms) {
    std::array<Term, 4> kept;
    size_t n = 0;
    for (auto [x, y] : terms) {
      if (x == kZero || y == kZero) continue;
      if (x < y) std::swap(x, y);
      if (x == y) y = kOne;
      const Term t{x, y};
      const auto end = kept.begin() + n;
      const auto it = std::find(kept.begin(), end, t);
      if (it == end) kept[n++] = t;
      else *it = kept[--n];
    }
    if (n == 0) return kZero;
    if (n == 1 && kept[0].second == kOne) return kept[0].first;
    bool value = false;
    auto& p = program.binary;
    for (size_t i = 0; i < n; ++i) {
      const auto [x, y] = kept[i];
      value ^= values_[x] & values_[y];
      p.corners.push_back({p.equations, x, y, h_.one()});
    }
    const Wire result = add_wire(value);
    p.corners.push_back({p.equations++, result, kOne, h_.one()});
    return result;
  }

  void assert_equal(Wire x, Wire y) {
    if (x == y) return;
    auto& p = program.binary;
    if (x != kZero) p.corners.push_back({p.equations, x, kOne, h_.one()});
    if (y != kZero) p.corners.push_back({p.equations, y, kOne, h_.one()});
    ++p.equations;
  }

  static Word constant(uint32_t v) {
    Word out;
    for (size_t i = 0; i < 32; ++i) out[i] = literal((v >> i) & 1);
    return out;
  }

  Word add(const Word& x, const Word& y) {
    Word s;
    Wire c = kZero;
    for (size_t i = 0; i < 32; ++i) {
      s[i] = gate({{x[i], kOne}, {y[i], kOne}, {c, kOne}});
      if (i + 1 < 32) c = gate({{x[i], y[i]}, {x[i], c}, {y[i], c}});
    }
    return s;
  }

  Word sigma(const Word& x, size_t a, size_t b, size_t c, bool shift = false) {
    Word y;
    for (size_t i = 0; i < 32; ++i) {
      const Wire last = shift && i + c >= 32 ? kZero : x[(i + c) % 32];
      y[i] = gate({{x[(i + a) % 32], kOne}, {x[(i + b) % 32], kOne}, {last, kOne}});
    }
    return y;
  }

  using State = std::array<Word, 8>;
  State compress(const State& iv, std::array<Word, 64>& w) {
    auto [a, b, c, d, e, f, g, h] = iv;
    for (size_t t = 0; t < 64; ++t) {
      if (t >= 16) {
        const Word s0 = sigma(w[t - 15], 7, 18, 3, true);
        const Word left = add(w[t - 16], s0);
        const Word s1 = sigma(w[t - 2], 17, 19, 10, true);
        const Word right = add(w[t - 7], s1);
        w[t] = add(left, right);
      }
      Word ch, maj;
      for (size_t i = 0; i < 32; ++i) {
        ch[i] = gate({{g[i], kOne}, {e[i], f[i]}, {e[i], g[i]}});
        maj[i] = gate({{a[i], b[i]}, {a[i], c[i]}, {b[i], c[i]}});
      }
      const Word s1 = sigma(e, 6, 11, 25);
      const Word h_s1 = add(h, s1);
      const Word k_w = add(constant(lib::sha256::sha256_internal::kK[t]), w[t]);
      const Word ch_k_w = add(ch, k_w);
      const Word t1 = add(h_s1, ch_k_w);
      const Word s0 = sigma(a, 2, 13, 22);
      const Word t2 = add(s0, maj);
      h = g;
      g = f;
      f = e;
      e = add(d, t1);
      d = c;
      c = b;
      b = a;
      a = add(t1, t2);
    }
    State out{a, b, c, d, e, f, g, h};
    for (size_t j = 0; j < 8; ++j) out[j] = add(out[j], iv[j]);
    return out;
  }

  Bits parent(const Bits& left, const Bits& right) {
    std::array<Wire, 128 * 8> msg;
    msg.fill(kZero);
    auto byte = [&](size_t i, uint8_t v) {
      for (size_t t = 0; t < 8; ++t) msg[i * 8 + t] = literal((v >> t) & 1);
    };
    byte(0, kMerkleNodeTag);
    std::copy(left.begin(), left.end(), msg.begin() + 8);
    std::copy(right.begin(), right.end(), msg.begin() + 8 * 33);
    byte(65, 0x80);
    byte(126, 2);
    byte(127, 8);  // Bit length 520 in big-endian u64.
    State state;
    for (size_t j = 0; j < 8; ++j) state[j] = constant(lib::sha256::sha256_internal::kIV[j]);
    for (size_t block = 0; block < 2; ++block) {
      std::array<Word, 64> w;
      for (size_t j = 0; j < 16; ++j)
        for (size_t i = 0; i < 32; ++i)
          w[j][i] = msg[512 * block + 32 * j + 8 * (3 - i / 8) + i % 8];
      state = compress(state, w);
    }
    Bits out;
    for (size_t i = 0; i < 256; ++i)
      out[i] = state[i / 32][8 * (3 - (i / 8) % 4) + i % 8];
    return out;
  }

  H h_;
  std::vector<uint8_t> values_{1, 0};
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
