// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>

#include "gtest/gtest.h"
#include "util/parallel.h"

namespace proofs::parallel {
namespace {

constexpr size_t kMiB = size_t(1) << 20;

bool inside(const void *p, const void *base, size_t n) {
  const char *c = static_cast<const char *>(p);
  const char *b = static_cast<const char *>(base);
  return c >= b && c < b + n;
}

// First fit: a range given back is the next range taken, merged with its
// free neighbours; a request without room returns null.
TEST(Workspace, FirstFitReusesAndMerges) {
  Workspace w(3 * kMiB);
  ASSERT_EQ(w.size(), 4 * kMiB);
  void *a = w.take(kMiB);
  void *b = w.take(kMiB);
  void *c = w.take(kMiB);
  ASSERT_NE(a, nullptr);
  ASSERT_NE(b, nullptr);
  ASSERT_NE(c, nullptr);
  EXPECT_EQ(static_cast<char *>(b) - static_cast<char *>(a), long(kMiB));
  EXPECT_EQ(w.take(2 * kMiB), nullptr);
  EXPECT_TRUE(Workspace::give(b, kMiB));
  EXPECT_EQ(w.take(kMiB), b);
  EXPECT_TRUE(Workspace::give(a, kMiB));
  EXPECT_TRUE(Workspace::give(b, kMiB));
  // A and B merged: two MiB from A on.
  EXPECT_EQ(w.take(2 * kMiB), a);
  EXPECT_TRUE(Workspace::give(a, 2 * kMiB));
  EXPECT_TRUE(Workspace::give(c, kMiB));
  EXPECT_EQ(w.take(4 * kMiB), a);
  EXPECT_TRUE(Workspace::give(a, 4 * kMiB));
  int x = 0;
  EXPECT_FALSE(Workspace::give(&x, sizeof(x)));
}

// Under a scope, a large Buffer takes the workspace, and a later one
// takes the pages an earlier one gave back; a small one, or one without
// room, takes storage of its own; outside the scope, none does. Only the
// large one without room counts as a spill (Workspace::spills).
TEST(Workspace, BuffersTakeTheScopesWorkspace) {
  Workspace w(4 * kMiB);
  const char *base = nullptr;
  void *t = nullptr;
  const size_t spills = Workspace::spills();
  {
    WorkspaceScope s(&w);
    Buffer<uint64_t> a;
    fill(a, kMiB / 8, uint64_t(1));
    base = reinterpret_cast<const char *>(a.data());
    // A lies at the workspace's start; the next range follows it.
    t = w.take(64);
    EXPECT_EQ(static_cast<const char *>(t), base + kMiB);
    Buffer<uint64_t> small;
    fill(small, 16, uint64_t(2));
    EXPECT_FALSE(inside(small.data(), base, w.size()));
    EXPECT_EQ(Workspace::spills(), spills);
    Buffer<uint64_t> big;
    fill(big, 8 * kMiB / 8, uint64_t(3));
    EXPECT_FALSE(inside(big.data(), base, w.size()));
    EXPECT_EQ(Workspace::spills(), spills + 1);
  }
  // A was given back; under a new scope the next Buffer lands on it.
  {
    WorkspaceScope s(&w);
    Buffer<uint64_t> b;
    fill(b, kMiB / 8, uint64_t(4));
    // The 64 bytes taken above lie after A's range, so B starts at A.
    EXPECT_EQ(reinterpret_cast<const char *>(b.data()), base);
    for (uint64_t v : b) ASSERT_EQ(v, 4u);
  }
  Buffer<uint64_t> outside;
  fill(outside, kMiB / 8, uint64_t(5));
  EXPECT_FALSE(inside(outside.data(), base, w.size()));
  EXPECT_EQ(Workspace::spills(), spills + 1);
  EXPECT_TRUE(Workspace::give(t, 64));
}

// A KeptBuffer, kept from one operation to the next, never takes the
// scope's workspace.
TEST(Workspace, KeptBufferTakesNone) {
  Workspace w(2 * kMiB);
  WorkspaceScope s(&w);
  KeptBuffer<uint64_t> k(kMiB / 8);
  EXPECT_EQ(w.live(), 0u);
  void *base = w.take(64);
  EXPECT_FALSE(inside(k.data(), base, w.size()));
  EXPECT_TRUE(Workspace::give(base, 64));
}

// A Buffer that outlives its lease, or its workspace, aborts the process
// at that end, in every build.
TEST(WorkspaceDeathTest, BufferOutlivesItsLease) {
  GTEST_FLAG_SET(death_test_style, "threadsafe");
  EXPECT_DEATH(
      {
        WorkspacePool pool;
        Buffer<uint64_t> kept;
        {
          auto l = pool.lease(kMiB);
          WorkspaceScope s(&*l);
          fill(kept, kMiB / 8, uint64_t(7));
        }
      },
      "still out at the end of a workspace lease");
}
TEST(WorkspaceDeathTest, BufferOutlivesItsWorkspace) {
  GTEST_FLAG_SET(death_test_style, "threadsafe");
  EXPECT_DEATH(
      {
        Buffer<uint64_t> kept;
        {
          Workspace w(2 * kMiB);
          WorkspaceScope s(&w);
          fill(kept, kMiB / 8, uint64_t(7));
        }
      },
      "still out at the end of the workspace");
}

// A Buffer in a static object made before main is freed at exit after the
// statics the workspaces made later, with a workspace still open: its
// deallocation still finds the registry.
struct ExitHeld {
  Buffer<uint64_t> buffer;
};
ExitHeld exit_held;
TEST(WorkspaceDeathTest, BufferFreedAtExitAfterTheRegistry) {
  GTEST_FLAG_SET(death_test_style, "threadsafe");
  EXPECT_EXIT(
      {
        static Workspace *open = new Workspace(2 * kMiB);
        (void)open;
        fill(exit_held.buffer, kMiB / 8, uint64_t(7));
        std::exit(0);
      },
      ::testing::ExitedWithCode(0), "");
}

// A vector that grows inside the workspace moves its values to the new
// range and gives the old one back.
TEST(Workspace, GrowthKeepsValues) {
  Workspace w(4 * kMiB);
  WorkspaceScope s(&w);
  Buffer<uint64_t> v;
  for (uint64_t i = 0; i < 200000; ++i) v.push_back(i);
  for (uint64_t i = 0; i < 200000; ++i) ASSERT_EQ(v[i], i);
}

// Buffers taken on some threads and freed on others while those take
// more (the pool's domains): every range comes back, and the storage is
// whole again. A thread without the workspace as its own (a prover's)
// takes none of it.
TEST(Workspace, ThreadsTakeAndGive) {
  constexpr size_t kThreads = 8, kRounds = 100;
  Workspace w(kThreads * kRounds * 2 * 40 * 1024);
  void *probe = w.take(64);
  const char *base = static_cast<const char *>(probe);
  ASSERT_TRUE(Workspace::give(probe, 64));
  std::vector<Buffer<uint64_t>> first(kThreads * kRounds),
      second(kThreads * kRounds);
  auto make = [&](std::vector<Buffer<uint64_t>> &into, size_t t, size_t r) {
    Buffer<uint64_t> b;
    fill(b, 4096 + 8 * (r % 7), uint64_t(t));
    into[t * kRounds + r] = std::move(b);
  };
  std::vector<std::thread> ts;
  for (size_t t = 0; t < kThreads; ++t)
    ts.emplace_back([&, t] {
      WorkspaceScope s(&w);
      for (size_t r = 0; r < kRounds; ++r) make(first, t, r);
    });
  for (auto &t : ts) t.join();
  ts.clear();
  for (const auto &b : first) ASSERT_TRUE(inside(b.data(), base, w.size()));
  // Each thread frees the next one's first buffers as it makes its second.
  for (size_t t = 0; t < kThreads; ++t)
    ts.emplace_back([&, t] {
      WorkspaceScope s(&w);
      for (size_t r = 0; r < kRounds; ++r) {
        make(second, t, r);
        Buffer<uint64_t>().swap(first[((t + 1) % kThreads) * kRounds + r]);
      }
    });
  bool outside = false;
  std::thread outsider([&] {
    Buffer<uint64_t> p;
    fill(p, 8192, uint64_t(1));
    outside = !inside(p.data(), base, w.size());
  });
  for (auto &t : ts) t.join();
  outsider.join();
  EXPECT_TRUE(outside);
  for (size_t i = 0; i < second.size(); ++i)
    ASSERT_EQ(second[i][0], uint64_t(i / kRounds));
  second.clear();
  EXPECT_EQ(w.take(w.size()), base);
  EXPECT_TRUE(Workspace::give(const_cast<char *>(base), w.size()));
}

// A pool's lease returns its workspace, which the next lease gets back.
TEST(Workspace, PoolKeepsItsWorkspace) {
  WorkspacePool pool;
  const Workspace *first = nullptr;
  {
    auto l = pool.lease(kMiB);
    first = &*l;
    EXPECT_EQ(l->size(), 2 * kMiB);
  }
  {
    auto l = pool.lease(kMiB);
    EXPECT_EQ(&*l, first);
    auto m = pool.lease(kMiB);
    EXPECT_NE(&*m, first);
  }
  auto l = pool.lease(5 * kMiB);
  EXPECT_GE(l->size(), 5 * kMiB);
}

}  // namespace
}  // namespace proofs::parallel
