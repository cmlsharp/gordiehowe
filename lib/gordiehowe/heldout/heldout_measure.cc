// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The held-out programs' setup measurement (heldout_programs.h):
//   heldout_measure [--only CONFIG,...] [--reps N] [--runtime DIR]
// builds and compiles each configuration N times (default 3) and prints,
// per compile,
//   GH_HELDOUT_SETUP config=<c> rep=<i> ms=<build and compile or load>
//                    runtime=compiled|loaded runtime_bytes=<n>
// With --runtime DIR the first repetition compiles each system and writes
// its runtime file in DIR, and the later ones load it: their ms is the
// load setup.

#include <cstdio>
#include <cstdlib>
#include <set>
#include <sstream>
#include <string>

#include "gordiehowe/heldout/heldout_programs.h"

int main(int argc, char **argv) {
  using namespace proofs::gordiehowe::heldout;  // NOLINT
  std::set<std::string> only;
  int reps = 3;
  std::string dir;
  for (int i = 1; i < argc; ++i) {
    const std::string a = argv[i];
    if (a == "--only" && i + 1 < argc) {
      std::stringstream ss(argv[++i]);
      for (std::string c; std::getline(ss, c, ',');) only.insert(c);
    } else if (a == "--reps" && i + 1 < argc) {
      reps = std::atoi(argv[++i]);
    } else if (a == "--runtime" && i + 1 < argc) {
      dir = argv[++i];
    } else {
      std::fprintf(stderr, "usage: %s [--only A,B] [--reps N] [--runtime DIR]\n",
                   argv[0]);
      return 2;
    }
  }
  for (const auto &e : exports()) {
    if (!only.empty() && !only.count(e.config)) continue;
    for (int r = 0; r < reps; ++r) {
      proofs::gordiehowe::runtime_directory() =
          proofs::gordiehowe::RuntimeDirectory{dir, !dir.empty() && r > 0};
      const HeldoutCompile c = e.compile();
      std::printf("GH_HELDOUT_SETUP config=%s rep=%d ms=%.3f runtime=%s "
                  "runtime_bytes=%zu\n",
                  e.config.c_str(), r, c.ms,
                  c.loaded ? "loaded" : "compiled", c.runtime_bytes);
      std::fflush(stdout);
    }
  }
  return 0;
}
