// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#include "gordiehowe/folding/aggregate_merkle_path.h"
#include "gordiehowe/folding/signed_wallet_h_leaf.h"

#include <array>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "gtest/gtest.h"

namespace proofs::gordiehowe::folding {
namespace {

using Digest = BasicDigest<SHA256>;
using Path = MerkleSubpath<SHA256>;

std::string hex(const Digest& d) {
  std::ostringstream out;
  out << std::hex << std::setfill('0');
  for (uint8_t b : d.data) out << std::setw(2) << unsigned(b);
  return out.str();
}

// The trace is emitted only when this environment variable is set. Its rows
// are copied from the actual AggregateMerklePath program after construction;
// the test independently checks that every row vanishes on its native witness.
TEST(AggregateNativeTrace, OneTaggedParent) {
  Path path;
  Digest sibling{};
  for (size_t i = 0; i < 32; ++i) {
    path.leaf.data[i] = uint8_t(i);
    sibling.data[i] = uint8_t(255 - i);
  }
  path.top = Digest::hash2(path.leaf, sibling);
  path.start = 0;
  path.siblings.push_back(sibling);
  ASSERT_EQ(hex(path.top), "202cac138c7406ef708283c32db3b45608cda08163394bff3887f9effe7aae74");

  const AggregateDigest context{};
  const std::array<Path, 1> paths{path};
  const AggregateMerklePath native(context, paths, 1, true);
  const auto& program = native.program->binary;
  const auto& witness = native.assignment.binary;
  const GF2_256<> field;

  ASSERT_EQ(program.bit_cells.size(), 256);
  const size_t base = 2 + program.bit_cells.size();
  for (size_t i = 0; i < 256; ++i)
    ASSERT_EQ(program.bit_cells[i] + 1, 2 + i);

  std::vector<std::vector<std::pair<size_t, size_t>>> rows(program.equations);
  for (const auto& c : program.corners) {
    ASSERT_LT(c.equation, rows.size());
    ASSERT_EQ(program.coefficient(c), field.one());
    rows[c.equation].emplace_back(c.left, c.right);
  }

  // Each generated gate appends its result at the next wire. Assertions
  // comparing the final digest to the public top occur after all gates.
  size_t gates = 0;
  bool assertions = false;
  for (const auto& row : rows) {
    ASSERT_FALSE(row.empty());
    if (row.back() == std::pair<size_t, size_t>{base + gates, 0}) {
      ASSERT_FALSE(assertions);
      for (size_t j = 0; j + 1 < row.size(); ++j) {
        ASSERT_LT(row[j].first, base + gates);
        ASSERT_LT(row[j].second, base + gates);
      }
      ++gates;
    } else {
      assertions = true;
      for (const auto& [x, y] : row) {
        ASSERT_LT(x, base + gates);
        ASSERT_LT(y, base + gates);
      }
    }
  }
  ASSERT_TRUE(assertions);
  ASSERT_GE(witness.size() + 1, base + gates);

  auto value = [&](size_t slot) {
    if (slot == 0) return true;
    EXPECT_LT(slot - 1, witness.size());
    return witness[slot - 1] == field.one();
  };
  ASSERT_FALSE(value(1));
  for (const auto& row : rows) {
    bool parity = false;
    for (const auto& [x, y] : row) parity ^= value(x) && value(y);
    ASSERT_FALSE(parity);
  }

  const char* destination = std::getenv("GH_AGGREGATE_NATIVE_TRACE_OUT");
  if (destination == nullptr || destination[0] == '\0') return;
  std::ofstream out(destination);
  ASSERT_TRUE(out.good());
  out << "GH_NATIVE_SHA_V1\n";
  out << "base " << base << "\n";
  out << "gates " << gates << "\n";
  out << "rows " << rows.size() << "\n";
  out << "left " << hex(path.leaf) << "\n";
  out << "right " << hex(sibling) << "\n";
  out << "top " << hex(path.top) << "\n";
  out << "values ";
  for (size_t i = 0; i < base + gates; ++i) out << (value(i) ? '1' : '0');
  out << '\n';
  for (size_t e = 0; e < rows.size(); ++e) {
    out << "R " << e << ' ' << rows[e].size();
    for (const auto& [x, y] : rows[e]) out << ' ' << x << ' ' << y;
    out << '\n';
  }
  ASSERT_TRUE(out.good());
}

TEST(AggregateNativeTrace, CompleteBinaryWalletLeaf) {
  std::array<uint8_t,64+56*16> source;
  for (size_t i = 0; i < source.size(); ++i) source[i] = 37*i + 11;
  Digest digest;
  SHA256 hash;
  hash.Update(&kMerkleLeafTag, 1);
  hash.Update(source.data(), source.size());
  hash.DigestData(digest.data);
  AggregateFieldProgram<GF2_256<>> p{};
  QuadraticSHA256 sha(p);
  const auto top = emit_signed_wallet_h_leaf(sha, source);
  const auto& bits = sha.values();
  const size_t base = 2+8*source.size();
  ASSERT_EQ(bits.size(), base+p.equations);
  for (size_t b = 0; b < top.size(); ++b)
    ASSERT_EQ(bits[top[b]], (digest.data[b/8] >> (b%8)) & 1);

  // Stream contiguous native rows to disk only when a Lean fixture was
  // requested. Every ordinary test still checks the honest row assignment.
  const char* path = std::getenv("GH_AGGREGATE_LEAF_TRACE_OUT");
  std::ofstream out;
  if (path && *path) {
    out.open(path);
    ASSERT_TRUE(out.good());
    out << "GH_NATIVE_SHA_LEAF_V1\nbase " << base << "\ngates " << p.equations
        << "\nrows " << p.equations << "\nnonce ";
    out << std::hex << std::setfill('0');
    for (size_t i = 0; i < source.size(); ++i) {
      if (i == 64) out << "\ncolumn ";
      out << std::setw(2) << unsigned(source[i]);
    }
    out << std::dec << "\ntop " << hex(digest) << "\nvalues ";
    for (const auto bit : bits) out << char('0'+bit);
    out << "\nwires";
    for (const auto wire : top) out << ' ' << wire;
    out << '\n';
  }
  const GF2_256<> field;
  size_t cursor = 0;
  for (size_t row = 0; row < p.equations; ++row) {
    const size_t first = cursor;
    bool value = false;
    while (cursor < p.corners.size() && p.corners[cursor].equation == row) {
      const auto& c = p.corners[cursor++];
      ASSERT_EQ(p.coefficient(c), field.one());
      ASSERT_LE(c.left, base+row);
      ASSERT_LE(c.right, base+row);
      value ^= bits[c.left] & bits[c.right];
    }
    ASSERT_LT(first, cursor);
    ASSERT_EQ(p.corners[cursor-1].left, base+row);
    ASSERT_EQ(p.corners[cursor-1].right, 0);
    ASSERT_FALSE(value);
    if (out.is_open()) {
      out << "R " << row << ' ' << cursor-first;
      for (size_t i = first; i < cursor; ++i) out << ' ' << p.corners[i].left << ' ' << p.corners[i].right;
      out << '\n';
    }
  }
  ASSERT_EQ(cursor, p.corners.size());
  if (out.is_open()) ASSERT_TRUE(out.good());
}

}  // namespace
}  // namespace proofs::gordiehowe::folding
