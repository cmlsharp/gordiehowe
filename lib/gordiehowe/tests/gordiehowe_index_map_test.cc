// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Index and source maps by run (compiler/index_map.h).

#include "gordiehowe/compiler/index_map.h"

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <map>
#include <random>
#include <type_traits>
#include <vector>

#include "gtest/gtest.h"

namespace proofs::gordiehowe::compiler {
namespace {

// Entries in blocks of one step, with gaps of none: WIDTH 1 gives entries
// of no structure.
std::vector<uint32_t> random_entries(std::mt19937_64 &rng, size_t width) {
  std::vector<uint32_t> v;
  const size_t blocks = rng() % 8;
  for (size_t b = 0; b < blocks; ++b) {
    const uint32_t start = 1000 + rng() % 1000;
    const int32_t step = int32_t(rng() % 9) - 4;
    const size_t n = 1 + rng() % width;
    const bool none = rng() % 5 == 0;
    for (size_t i = 0; i < n; ++i)
      v.push_back(none ? kNoIndex : start + uint32_t(int32_t(i) * step));
  }
  return v;
}

// M's entries as its walk over B <= i < E gives them.
template <class M>
std::vector<typename M::Entry> walked(const M &m, size_t b, size_t e) {
  std::vector<typename M::Entry> out;
  m.each(b, e, [&](size_t i, typename M::Entry x, size_t n, int32_t step) {
    EXPECT_EQ(i, b + out.size());
    EXPECT_GT(n, 0u);
    for (size_t k = 0; k < n; ++k) {
      out.push_back(x);
      if constexpr (std::is_same_v<M, SourceMap>)
        x.at += uint32_t(step);
      else
        x += uint32_t(step);
    }
  });
  return out;
}

template <class M>
void expect_map(const std::vector<typename M::Entry> &v, std::mt19937_64 &rng) {
  const M m = M::of(v);
  ASSERT_EQ(m.size(), v.size());
  for (size_t i = 0; i < v.size(); ++i) EXPECT_TRUE(m[i] == v[i]);
  EXPECT_TRUE(walked(m, 0, v.size()) == v);
  if (!v.empty()) {
    const size_t b = rng() % v.size(), e = b + rng() % (v.size() - b + 1);
    EXPECT_TRUE(walked(m, b, e) ==
                std::vector<typename M::Entry>(v.begin() + b, v.begin() + e));
  }
  // Appended in pieces of one step, cut anywhere, it is the same map.
  M pieces;
  for (size_t i = 0; i < v.size();) {
    const M rest = M::of({v.begin() + long(i), v.end()});
    size_t n = 1;
    int32_t step = 0;
    if (!rest.listed()) {
      step = rest.runs()[0].step;
      n = rest.runs().size() > 1 ? rest.runs()[1].at : rest.size();
      n = 1 + rng() % n;
    }
    pieces.append(v[i], n, step);
    i += n;
  }
  EXPECT_EQ(pieces.compact(), m);
  // Every STEP-th entry, forwards and backwards.
  for (const M *x : std::initializer_list<const M *>{&m, &pieces})
    for (int32_t step : {1, 2, 3, 0, -1, -2}) {
      if (v.empty()) continue;
      const size_t at = rng() % v.size();
      const size_t room = step > 0   ? (v.size() - 1 - at) / size_t(step)
                          : step < 0 ? at / size_t(-step)
                                     : 5;
      const size_t n = rng() % (room + 2);
      std::vector<typename M::Entry> got, want;
      for (size_t k = 0; k < n; ++k)
        want.push_back(v[size_t(ptrdiff_t(at) + ptrdiff_t(k) * step)]);
      M through;
      x->each_step(at, n, step, [&](typename M::Entry e, size_t k, int32_t t) {
        through.append(e, k, t);
      });
      EXPECT_TRUE(through.entries() == want);
      EXPECT_EQ(through.compact(), M::of(want));
    }
  // The stored form takes no more bytes than the entries.
  EXPECT_LE(m.bytes().size(), 12 + v.size() * sizeof(typename M::Entry));
  const auto again = M::of_bytes(m.bytes());
  ASSERT_TRUE(again);
  EXPECT_EQ(*again, m);
  // Cut short, or with a byte after it, it is refused.
  auto b = m.bytes();
  b.push_back(0);
  EXPECT_FALSE(M::of_bytes(b));
  b.resize(b.size() - 2);
  EXPECT_FALSE(M::of_bytes(b));
}

TEST(GordieHoweIndexMap, EntriesWalksAndBytes) {
  std::mt19937_64 rng(3);
  for (int round = 0; round < 400; ++round) {
    const auto v = random_entries(rng, round % 2 ? 40 : 1);
    expect_map<IndexMap>(v, rng);
    std::vector<Source> s;
    uint32_t value = 0;
    for (uint32_t x : v) {
      if (rng() % 16 == 0) value = rng() % 3;
      s.push_back(x == kNoIndex ? SourceMap::kNone : Source{value, x});
    }
    expect_map<SourceMap>(s, rng);
  }
}

// The runs of a repeated table do not depend on its length, and a table
// without runs is held as its entries.
TEST(GordieHoweIndexMap, FormFollowsStructure) {
  auto strided = [](size_t n) {
    std::vector<uint32_t> v;
    for (size_t i = 0; i < n; ++i) v.push_back(uint32_t(7 + 32 * i));
    for (size_t i = 0; i < n; ++i) v.push_back(kNoIndex);
    for (size_t i = 0; i < n; ++i) v.push_back(5);
    return IndexMap::of(v);
  };
  EXPECT_FALSE(strided(64).listed());
  EXPECT_EQ(strided(64).stored(), 3u);
  EXPECT_EQ(strided(64).bytes().size(), strided(1024).bytes().size());
  const IndexMap m = IndexMap::of({3, 1, 4, 1, 5, 9, 2, 6});
  EXPECT_TRUE(m.listed());
  EXPECT_EQ(m.stored(), 8u);
}

// all_runs sees each run's largest index, for steps of either sign.
TEST(GordieHoweIndexMap, LargestIndices) {
  auto below = [](const IndexMap &m, uint32_t limit) {
    return m.all_runs([&](uint32_t, uint32_t last) { return last < limit; });
  };
  IndexMap m;
  m.push(10, 5, 3);
  EXPECT_TRUE(below(m, 23));
  EXPECT_FALSE(below(m, 22));
  m.push(40, 5, -10);
  EXPECT_TRUE(below(m, 41));
  EXPECT_FALSE(below(m, 40));
  m.push(kNoIndex, 3, 0);
  EXPECT_TRUE(below(m, 41));
}

// Bytes that are no map are refused.
TEST(GordieHoweIndexMap, MalformedBytesRefused) {
  auto read = [](std::vector<uint32_t> w) {
    std::vector<uint8_t> b(4 * w.size());
    std::memcpy(b.data(), w.data(), b.size());
    return IndexMap::of_bytes(b).has_value();
  };
  const uint32_t minus = uint32_t(-1);
  // Length, form, stored count, then runs (at, start, step).
  EXPECT_TRUE(read({0, 0, 0}));
  EXPECT_TRUE(read({4, 0, 2, 0, 3, minus, 3, 9, 1}));
  EXPECT_TRUE(read({3, 1, 3, 7, kNoIndex, 5}));
  EXPECT_FALSE(read({4, 0}));                              // no header
  EXPECT_FALSE(read({4, 2, 1, 0, 3, 1}));                  // no such form
  EXPECT_FALSE(read({kNoIndex, 0, 1, 0, 3, 0}));           // too long
  EXPECT_FALSE(read({4, 0, 0}));                           // no run
  EXPECT_FALSE(read({0, 0, 1, 0, 3, 1}));                  // a run of nothing
  EXPECT_FALSE(read({4, 0, 2, 0, 3, 1}));                  // a run missing
  EXPECT_FALSE(read({4, 0, 1, 1, 3, 1}));                  // from entry 1
  EXPECT_FALSE(read({4, 0, 2, 0, 3, 1, 0, 9, 1}));         // an empty run
  EXPECT_FALSE(read({4, 0, 3, 0, 3, 1, 3, 9, 1, 2, 9, 1}));  // descending
  EXPECT_FALSE(read({4, 0, 2, 0, 3, 1, 4, 9, 1}));         // past the end
  EXPECT_FALSE(read({5, 0, 1, 0, 3, minus}));              // below zero
  EXPECT_FALSE(read({2, 0, 1, 0, kNoIndex - 1, 1}));       // reaches none
  EXPECT_FALSE(read({2, 0, 1, 0, kNoIndex, 1}));           // none with a step
  EXPECT_FALSE(read({3, 1, 2, 7, 8}));                     // a list cut short
  EXPECT_FALSE(read({0, 1, 0}));                           // an empty list
  // A zero of a source map has no coordinate.
  auto source = [](uint32_t start, uint32_t step) {
    const uint32_t w[] = {2, 0, 1, 0, kNoIndex, start, step};
    std::vector<uint8_t> b(sizeof(w));
    std::memcpy(b.data(), w, sizeof(w));
    return SourceMap::of_bytes(b).has_value();
  };
  EXPECT_TRUE(source(0, 0));
  EXPECT_FALSE(source(1, 0));
  EXPECT_FALSE(source(0, 1));
}

// Positions pushed by run (push_positions, Positions) against the list
// itself: entries, runs over a range, the entries in a position range, the
// predicates, and the cuts, whose ranges hold every entry once and differ
// from an even split by at most the entries at one position.
TEST(GordieHoweIndexMap, Positions) {
  auto positions_map = [](const std::vector<size_t> &at) {
    IndexMap m;
    for (size_t x : at) push_positions(m, x);
    return m;
  };
  std::mt19937_64 rng(5);
  for (int round = 0; round < 200; ++round) {
    // Blocks of consecutive positions, some overlapping or repeated.
    std::vector<size_t> at;
    const size_t blocks = 1 + rng() % 6, width = round % 2 ? 40 : 1;
    for (size_t b = 0; b < blocks; ++b) {
      const size_t p = rng() % 200, n = 1 + rng() % width;
      for (size_t i = 0; i < n; ++i) at.push_back(p + i);
    }
    const IndexMap l = positions_map(at);
    const Positions all(l);
    const size_t n = at.size();
    ASSERT_EQ(l.size(), n);
    for (size_t y = 0; y < n; ++y) EXPECT_EQ(l[y], at[y]);
    // The runs are maximal.
    for (size_t k = 1; k < l.runs().size(); ++k) {
      const size_t y = l.runs()[k].at;
      EXPECT_NE(at[y], at[y - 1] + 1);
    }
    // Pushed by run, the same list.
    IndexMap again;
    all.each([&](size_t, size_t p, size_t k) { push_positions(again, p, k); });
    EXPECT_EQ(again, l);
    EXPECT_EQ(all.nondecreasing(), std::is_sorted(at.begin(), at.end()));
    const size_t b = rng() % n, e = b + rng() % (n - b + 1);
    const Positions part(l, b, e);
    std::vector<size_t> got;
    part.each([&](size_t y, size_t p, size_t k) {
      EXPECT_EQ(y, got.size());
      for (size_t i = 0; i < k; ++i) got.push_back(p + i);
    });
    EXPECT_EQ(got, std::vector<size_t>(at.begin() + b, at.begin() + e));
    const size_t lo = rng() % 200, hi = lo + rng() % 60;
    size_t inside = 0;
    for (size_t x : got) inside += lo <= x && x < hi;
    size_t seen = 0;
    part.each_in(lo, hi, [&](size_t y, size_t p, size_t k) {
      for (size_t i = 0; i < k; ++i) {
        EXPECT_EQ(part[y + i], p + i);
        EXPECT_TRUE(lo <= p + i && p + i < hi);
      }
      seen += k;
    });
    EXPECT_EQ(seen, inside);
    EXPECT_EQ(part.meets(lo, hi), inside > 0);
    EXPECT_EQ(part.within(lo, hi), inside == got.size());
    std::map<size_t, size_t> times;
    size_t most = 0;
    for (size_t x : at) most = std::max(most, ++times[x]);
    for (size_t nq : {1, 2, 7, 64}) {
      const auto cut = all.cuts(nq);
      ASSERT_EQ(cut.size(), nq + 1);
      size_t total = 0;
      for (size_t q = 0; q < nq; ++q) {
        EXPECT_LE(cut[q], cut[q + 1]);
        size_t k = 0;
        for (size_t x : at) k += cut[q] <= x && x < cut[q + 1];
        EXPECT_LE(k, n / nq + 1 + most);
        total += k;
      }
      EXPECT_EQ(total, n);
    }
  }
  // Entries without a position are runs of their own.
  IndexMap l;
  push_positions(l, kNoIndex, 3);
  push_positions(l, 0, 2);
  push_positions(l, 2);
  push_positions(l, kNoIndex);
  push_positions(l, kNoIndex, 4);
  EXPECT_EQ(l.runs().size(), 3u);
  EXPECT_EQ(l.size(), 11u);
  EXPECT_EQ(l[1], kNoIndex);
  EXPECT_EQ(l[5], 2u);
  EXPECT_EQ(l[10], kNoIndex);
}

}  // namespace
}  // namespace proofs::gordiehowe::compiler
