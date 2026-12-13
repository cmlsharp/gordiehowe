// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The master benchmark of the proofs of possession of the NIST
// additional-signature candidates (docs/signature-pop.md): every scheme at
// one relation and one parameter set, measured the same way (bench.h).
//
//   sigpop_bench bench --fixtures DIR [--schemes LIST] [--relation R]
//                      [--profile ID] [--reps N] [--check] [--report]
//                      [--any-memory] [--default-malloc]
//   sigpop_bench list
//
// --schemes names parameter sets (uov-Ip-pkc) or families (uov), comma
// separated; without it the bench runs each family's level-1 sets. A named
// set whose fixture is missing is an error; an unnamed one is skipped with
// a note. A set that needs more than half of the machine's memory
// (Scheme::memory_gb) is skipped with a note, named or not, unless
// --any-memory is given. The bench tells malloc to keep freed memory
// (bench.h's retain_freed_memory, a quarter off the large systems' proving
// time and half off their verification); --default-malloc leaves malloc
// as it is, and each record says which it was. Times and memory are
// cleanest with one scheme per process: a system measured after a larger
// one inherits its heap. --relation is public, hidden or both. Each configuration prints
// one GH_SIGPOP record, and the run ends with a table of them. GH_THREADS
// (single or multi) is the threading knob, as in the other benches.

#include <unistd.h>

#include <cstdio>
#include <fstream>
#include <string>
#include <vector>

#include "bench/cli.h"
#include "gordiehowe/examples/sigpop/schemes.h"
#include "gordiehowe/threads.h"
#include "util/log.h"

namespace proofs::gordiehowe::examples::sigpop {
namespace {

bool exists(const std::string &path) { return std::ifstream(path).good(); }

// The machine's physical memory in GB (0 when it cannot be read).
unsigned machine_memory_gb() {
  const long pages = sysconf(_SC_PHYS_PAGES), size = sysconf(_SC_PAGE_SIZE);
  if (pages <= 0 || size <= 0) return 0;
  return unsigned((static_cast<unsigned long long>(pages) *
                   static_cast<unsigned long long>(size)) >>
                  30);
}

int list(const bench::Flags &) {
  for (const Scheme &s : all_schemes())
    std::printf("%-22s family=%s level=%u fixture=%s%s%s\n", s.name.c_str(),
                s.family.c_str(), s.level, s.fixture.c_str(),
                s.in_table ? "" : " (on request)",
                s.memory_gb == 0
                    ? ""
                    : (" (about " + std::to_string(s.memory_gb) + " GB)")
                          .c_str());
  return 0;
}

int run(const bench::Flags &f) {
  const std::string profile = bench::apply_common_flags(f);
  const std::string dir = f.str("fixtures");
  if (dir.empty()) throw bench::UsageError("--fixtures names the directory");
  const std::vector<std::string> named = f.list("schemes");
  const std::string rel = f.str("relation");
  if (rel != "both" && rel != "public" && rel != "hidden")
    throw bench::UsageError("--relation is public, hidden or both");
  Options o;
  o.reps = f.num("reps");
  o.check = f.on("check");
  o.report = f.on("report");
  o.multithreaded = default_multithreaded();
  o.retained = !f.on("default-malloc") && retain_freed_memory();

  const bool any_memory = f.on("any-memory");
  const unsigned memory = machine_memory_gb();
  const std::vector<Scheme> all = all_schemes();
  for (const std::string &n : named) {
    bool found = false;
    for (const Scheme &s : all) found = found || s.name == n || s.family == n;
    if (!found) throw bench::UsageError("no scheme or family named " + n);
  }
  std::vector<Result> results;
  for (const Scheme &s : all) {
    bool chosen = named.empty() && s.in_table;
    for (const std::string &n : named)
      chosen = chosen || s.name == n || (s.family == n && s.in_table);
    if (!chosen) continue;
    if (!any_memory && s.memory_gb != 0 && 2 * s.memory_gb > memory) {
      std::printf("GH_SIGPOP_SKIP scheme=%s (needs about %u GB; the machine "
                  "has %u; --any-memory runs it)\n",
                  s.name.c_str(), s.memory_gb, memory);
      continue;
    }
    const std::string path = dir + "/" + s.fixture;
    if (!exists(path)) {
      if (!named.empty())
        throw std::runtime_error(s.name + ": no fixture " + path);
      std::printf("GH_SIGPOP_SKIP scheme=%s (no fixture %s)\n", s.name.c_str(),
                  path.c_str());
      continue;
    }
    const Fixture fx = Fixture::read(path);
    for (Message mode : {Message::kPublic, Message::kHidden}) {
      if (rel != "both" && rel != message_name(mode)) continue;
      results.push_back(s.run(profile, mode, fx, o));
      results.back().print();
    }
  }
  if (results.empty()) throw std::runtime_error("nothing ran");
  // The memory columns are each phase's own peak of resident memory in MB
  // (bench.h's Resident; 0 where it is not measured): compiling needs
  // several times what proving does.
  std::printf("\n%-22s %-8s %-4s %6s %6s %9s %10s %10s %9s %9s %9s %9s\n",
              "scheme", "relation", "set", "pk", "sig", "proof (B)",
              "prove (ms)", "verify (ms)", "key (ms)", "comp (MB)",
              "prove (MB)", "ver (MB)");
  for (const Result &r : results)
    std::printf(
        "%-22s %-8s %-4s %6zu %6zu %9zu %10.2f %10.2f %9.2f %9llu %9llu "
        "%9llu\n",
        r.scheme.c_str(), r.relation.c_str(), r.profile.c_str(), r.pk_bytes,
        r.sig_bytes, r.proof_bytes, r.prove_ms, r.verify_ms, r.key_ms,
        static_cast<unsigned long long>(r.compile_peak_kb >> 10),
        static_cast<unsigned long long>(r.prove_peak_kb >> 10),
        static_cast<unsigned long long>(r.verify_peak_kb >> 10));
  return 0;
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::sigpop

int main(int argc, char **argv) {
  using namespace proofs;
  namespace sp = gordiehowe::examples::sigpop;
  set_log_level(ERROR);
  return bench::run_commands(
      argc, argv,
      "Proofs of possession of the NIST additional-signature candidates.",
      {{"bench", "prove and verify possession of each scheme's fixture",
        [](bench::Flags &f) {
          bench::add_common_flags(f);
          f.flag("fixtures", "", "the directory of reference fixtures")
              .flag("schemes", "", "parameter sets or families, "
                                   "comma-separated (default: level 1)")
              .flag("relation", "both", "public, hidden or both")
              .flag("reps", "5", "the proofs to time, after one warm-up")
              .toggle("check", "run the negative cases")
              .toggle("report", "print each compile report")
              .toggle("any-memory", "run sets that need more than half of "
                                    "the machine's memory")
              .toggle("default-malloc", "leave malloc's settings alone "
                                        "(by default it keeps freed memory)");
        },
        sp::run},
       {"list", "the schemes and their fixtures", [](bench::Flags &) {},
        sp::list}});
}
