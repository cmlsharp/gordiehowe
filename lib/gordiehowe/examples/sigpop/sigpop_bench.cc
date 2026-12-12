// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The master benchmark of the proofs of possession of the NIST
// additional-signature candidates (docs/signature-pop.md): every scheme at
// one relation and one parameter set, measured the same way (bench.h).
//
//   sigpop_bench bench --fixtures DIR [--schemes LIST] [--relation R]
//                      [--profile ID] [--reps N] [--check] [--report]
//   sigpop_bench list
//
// --schemes names parameter sets (uov-Ip-pkc) or families (uov), comma
// separated; without it the bench runs each family's level-1 sets. A named
// set whose fixture is missing is an error; an unnamed one is skipped with
// a note. --relation is public, hidden or both. Each configuration prints
// one GH_SIGPOP record, and the run ends with a table of them. GH_THREADS
// (single or multi) is the threading knob, as in the other benches.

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

int list(const bench::Flags &) {
  for (const Scheme &s : all_schemes())
    std::printf("%-16s family=%s level=%u fixture=%s%s\n", s.name.c_str(),
                s.family.c_str(), s.level, s.fixture.c_str(),
                s.in_table ? "" : " (on request)");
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
  std::printf("\n%-16s %-8s %-4s %6s %6s %9s %10s %10s %9s\n", "scheme",
              "relation", "set", "pk", "sig", "proof (B)", "prove (ms)",
              "verify (ms)", "key (ms)");
  for (const Result &r : results)
    std::printf("%-16s %-8s %-4s %6zu %6zu %9zu %10.2f %10.2f %9.2f\n",
                r.scheme.c_str(), r.relation.c_str(), r.profile.c_str(),
                r.pk_bytes, r.sig_bytes, r.proof_bytes, r.prove_ms,
                r.verify_ms, r.key_ms);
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
              .toggle("report", "print each compile report");
        },
        sp::run},
       {"list", "the schemes and their fixtures", [](bench::Flags &) {},
        sp::list}});
}
