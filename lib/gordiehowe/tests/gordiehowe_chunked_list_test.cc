// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// compiler/chunked_list.h: elements stay in place as the list grows, copies
// are separate, and an index past the end is refused.

#include "gordiehowe/compiler/chunked_list.h"

#include <cstddef>
#include <stdexcept>
#include <string>
#include <utility>

#include "gtest/gtest.h"

namespace proofs::gordiehowe::compiler {
namespace {

using List = ChunkedList<std::string>;
constexpr size_t kN = 3 * List::kChunk + 1;

List numbers(size_t n) {
  List l;
  for (size_t i = 0; i < n; ++i) l.push_back(std::to_string(i));
  return l;
}

TEST(GordieHoweChunkedList, ElementsStayInPlace) {
  List l = numbers(List::kChunk - 1);
  const std::string *first = &l[0], *last = &l[l.size() - 1];
  List copy = l;
  for (size_t i = l.size(); i < kN; ++i) l.push_back(std::to_string(i));
  EXPECT_EQ(first, &l[0]);
  EXPECT_EQ(last, &l[List::kChunk - 2]);
  // A copy grows in place too, and apart from its source.
  const std::string *c = &copy[0];
  copy.grow(kN);
  EXPECT_EQ(c, &copy[0]);
  EXPECT_EQ(copy[kN - 1], "");
  copy[0] = "changed";
  EXPECT_EQ(l[0], "0");
}

TEST(GordieHoweChunkedList, WalksInOrder) {
  for (size_t n : {size_t(0), size_t(1), List::kChunk, kN}) {
    const List l = numbers(n);
    ASSERT_EQ(l.size(), n);
    size_t i = 0;
    for (const std::string &x : l) EXPECT_EQ(x, std::to_string(i++));
    EXPECT_EQ(i, n);
    EXPECT_THROW((void)l.at(n), std::out_of_range);
  }
}

TEST(GordieHoweChunkedList, MovedFromIsEmpty) {
  List l = numbers(kN);
  const std::string *first = &l[0];
  const List m = std::move(l);
  EXPECT_EQ(first, &m[0]);
  EXPECT_TRUE(l.empty());
  l.push_back("again");
  EXPECT_EQ(l.size(), 1u);
}

}  // namespace
}  // namespace proofs::gordiehowe::compiler
