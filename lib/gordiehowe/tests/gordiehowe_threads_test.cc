// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The task pool (threads.h): nested groups complete with every task run
// once, and a caller waiting for its group helps only with the tasks nested
// inside it, never with an unrelated group's long task.

#include "gordiehowe/threads.h"

#include <atomic>
#include <chrono>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <string>
#include <thread>
#include <vector>

#include <unistd.h>

#include "gtest/gtest.h"

namespace proofs::gordiehowe {
namespace {

using Clock = std::chrono::steady_clock;

void spin_until(const std::atomic<bool> &flag) {
  while (!flag.load(std::memory_order_acquire)) std::this_thread::yield();
}

// A fake sysfs cpu directory: per CPU its L3 id and shared list (an empty
// string writes no file), and the possible list (none when empty).
struct FakeCpus {
  std::filesystem::path root;
  explicit FakeCpus(const std::string &name) {
    root = std::filesystem::temp_directory_path() /
           ("gh_l3_" + name + "_" + std::to_string(::getpid()));
    std::filesystem::remove_all(root);
    std::filesystem::create_directories(root);
  }
  ~FakeCpus() { std::filesystem::remove_all(root); }
  static void write(const std::filesystem::path &p, const std::string &s) {
    std::filesystem::create_directories(p.parent_path());
    std::ofstream(p) << s;
  }
  void cpu(int c, const std::string &id, const std::string &shared) {
    const auto d = root / ("cpu" + std::to_string(c)) / "cache" / "index3";
    if (!id.empty()) write(d / "id", id + "\n");
    if (!shared.empty()) write(d / "shared_cpu_list", shared + "\n");
  }
  void possible(const std::string &s) { write(root / "possible", s + "\n"); }
  std::vector<int> ids() const { return internal::read_l3_ids(root.string()); }
};

// Two L3s of four CPUs each, every file present.
TEST(L3Ids, SharedListsGiveEachCpuItsL3) {
  FakeCpus f("shared");
  f.possible("0-7");
  for (int c = 0; c < 8; ++c)
    f.cpu(c, c < 4 ? "3" : "9", c < 4 ? "0-3" : "4-7");
  EXPECT_EQ(f.ids(), (std::vector<int>{3, 3, 3, 3, 9, 9, 9, 9}));
}

// No shared lists and no possible file: every CPU read on its own.
TEST(L3Ids, MissingListsReadEachCpu) {
  FakeCpus f("nolists");
  for (int c = 0; c < 6; ++c) f.cpu(c, std::to_string(c / 2), "");
  EXPECT_EQ(f.ids(), (std::vector<int>{0, 0, 1, 1, 2, 2}));
}

// A list that leaves out its own CPU, one that does not parse, a CPU with
// no L3 (offline) and an id that is not a number: the bad lists are
// ignored and the CPUs without an id are -1.
TEST(L3Ids, BadFilesFallBackToEachCpu) {
  FakeCpus f("bad");
  f.possible("0-7");
  f.cpu(0, "1", "1-3");    // leaves out CPU 0
  f.cpu(1, "1", "x");      // does not parse
  f.cpu(2, "1", "2-3");
  f.cpu(3, "1", "");
  // CPU 4 offline: no files.
  f.cpu(5, "abc", "5");    // id not a number
  f.cpu(6, "7", "6-7");
  f.cpu(7, "7", "");
  EXPECT_EQ(f.ids(), (std::vector<int>{1, 1, 1, 1, -1, -1, 7, 7}));
}

// No L3 anywhere (a VM without cache info): no ids.
TEST(L3Ids, NoCacheInfoGivesNoIds) {
  FakeCpus f("none");
  f.possible("0-3");
  EXPECT_TRUE(f.ids().empty());
}

// The possible list bounds the scan, and its CPUs may skip numbers.
TEST(L3Ids, PossibleListBoundsTheScan) {
  FakeCpus f("possible");
  f.possible("0-1,4");
  f.cpu(0, "2", "0-1");
  f.cpu(4, "5", "4");
  f.cpu(9, "6", "9");  // past the possible CPUs: not read
  EXPECT_EQ(f.ids(), (std::vector<int>{2, 2, -1, -1, 5}));
}

TEST(TaskPool, NestedGroupsRunEveryTaskOnce) {
  internal::TaskPool pool(3);
  std::vector<std::atomic<int>> hits(8 * 16);
  pool.run(8, [&](size_t i) {
    pool.run(16, [&](size_t j) { hits[i * 16 + j].fetch_add(1); }, 0);
  }, 0);
  for (const auto &h : hits) EXPECT_EQ(h.load(), 1);
}

// One worker W. The caller C runs group OUTER, whose task 1 holds W until C
// has opened its INNER group and an unrelated thread E has opened group
// OTHER, whose task 1 is long (300 ms). W then takes INNER's task 1 (50 ms)
// and C, done with INNER's task 0, waits for it: C must not take OTHER's
// long task meanwhile, so INNER's run returns well before 300 ms.
TEST(TaskPool, WaitingCallerTakesNoUnrelatedTask) {
  internal::TaskPool pool(1);
  std::atomic<bool> inner_open{false}, other_open{false}, release_w{false},
      w_in_inner{false}, release_e{false};
  double inner_ms = 0;
  std::thread e;
  pool.run(2, [&](size_t i) {
    if (i == 1) {
      spin_until(release_w);
      return;
    }
    // Task 0, on C: E opens OTHER after C's INNER is open, so the worker
    // finds INNER first.
    const auto t0 = Clock::now();
    pool.run(2, [&](size_t j) {
      if (j == 1) {
        w_in_inner.store(true, std::memory_order_release);
        std::this_thread::sleep_for(std::chrono::milliseconds(50));
        return;
      }
      inner_open.store(true, std::memory_order_release);
      e = std::thread([&] {
        spin_until(inner_open);
        pool.run(2, [&](size_t k) {
          if (k == 1) {
            std::this_thread::sleep_for(std::chrono::milliseconds(300));
            return;
          }
          other_open.store(true, std::memory_order_release);
          spin_until(release_e);
        }, 0);
      });
      spin_until(other_open);
      release_w.store(true, std::memory_order_release);
      spin_until(w_in_inner);
    }, 0);
    inner_ms = std::chrono::duration<double, std::milli>(Clock::now() - t0)
                   .count();
    release_e.store(true, std::memory_order_release);
  }, 0);
  e.join();
  EXPECT_LT(inner_ms, 200.0);
}

}  // namespace
}  // namespace proofs::gordiehowe
