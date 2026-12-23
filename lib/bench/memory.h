// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// A process's own memory as Linux reports it in /proc/self/status: VmHWM,
// the peak resident set so far, and VmRSS, the resident set now, both in
// kB. The split-process stages (bench_hook.h's compile, prove and verify
// commands) print them after each stage; the figure a run reports is the
// parent's (benchmarks/peak_mem.py: wait4's ru_maxrss), which these only
// break down. Nothing here resets the peak (/proc/self/clear_refs 5 would
// also lower the ru_maxrss the parent reads).
//
// Under glibc, the heap as malloc sees it (mallinfo2, summed over every
// arena): heap_used, the bytes of live allocations, and heap_held, the
// bytes malloc has from the system (its arenas and its mmapped chunks).
// heap_held - heap_used is what malloc keeps after frees; the resident set
// beyond heap_held is the program's code, libraries and stacks.

#ifndef PRIVACY_PROOFS_ZK_LIB_BENCH_MEMORY_H_
#define PRIVACY_PROOFS_ZK_LIB_BENCH_MEMORY_H_

#include <cstdint>
#include <cstdio>
#include <cstring>

#if defined(__GLIBC__)
#include <malloc.h>
#endif

namespace proofs::bench {

struct ProcMemory {
  // Peak and current resident set (kB); 0 where /proc is unavailable.
  uint64_t hwm_kb = 0, rss_kb = 0;
  // malloc's live and held bytes (kB); 0 outside glibc.
  uint64_t heap_used_kb = 0, heap_held_kb = 0;
};

inline ProcMemory proc_memory() {
  ProcMemory m;
  std::FILE *f = std::fopen("/proc/self/status", "r");
  if (f == nullptr) return m;
  char line[256];
  while (std::fgets(line, sizeof(line), f) != nullptr) {
    unsigned long long kb = 0;
    if (std::sscanf(line, "VmHWM: %llu kB", &kb) == 1) m.hwm_kb = kb;
    if (std::sscanf(line, "VmRSS: %llu kB", &kb) == 1) m.rss_kb = kb;
  }
  std::fclose(f);
#if defined(__GLIBC__) && (__GLIBC__ > 2 || __GLIBC_MINOR__ >= 33)
  const struct mallinfo2 mi = mallinfo2();
  m.heap_used_kb = (mi.uordblks + mi.hblkhd) / 1024;
  m.heap_held_kb = (mi.arena + mi.hblkhd) / 1024;
#endif
  return m;
}

}  // namespace proofs::bench

#endif  // PRIVACY_PROOFS_ZK_LIB_BENCH_MEMORY_H_
