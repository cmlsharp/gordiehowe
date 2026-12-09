// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#include "gordiehowe/folding/aggregate_merkle_path.h"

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
  const auto& program = native.program.binary;
  const auto& witness = native.assignment.binary;
  const GF2_256<> field;

  ASSERT_EQ(program.bit_cells.size(), 256);
  const size_t base = 2 + program.bit_cells.size();
  for (size_t i = 0; i < 256; ++i)
    ASSERT_EQ(program.bit_cells[i] + 1, 2 + i);

  std::vector<std::vector<std::pair<size_t, size_t>>> rows(program.equations);
  for (const auto& c : program.corners) {
    ASSERT_LT(c.equation, rows.size());
    ASSERT_EQ(c.coefficient, field.one());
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

}  // namespace
}  // namespace proofs::gordiehowe::folding
