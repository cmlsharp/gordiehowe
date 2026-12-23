// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// GordieHowe: the options of one compile() that are not part of the system
// (system.h). The defaults leave every choice to the compiler; each other
// value is a cache, a measurement control or a test seam, named for what it
// forces.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_COMPILE_OPTIONS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_COMPILE_OPTIONS_H_

#include <cstddef>
#include <cstdlib>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/runtime_file.h"
#include "ligero/ligero_param.h"

namespace proofs::gordiehowe {

// Packing-tree chains by edge: (B, T) -> B = c0 < c1 < ... < cr = T.
using ForcedChains = std::map<std::pair<size_t, size_t>, std::vector<size_t>>;

// The forced inverse rates of GH_TABLEAU_RATE, read once per process:
// "R" (every domain) or "D=R;D=R" (the domains named), as (the rate of
// every domain, 0 when none; the rates by domain).
inline std::pair<size_t, std::map<std::string, size_t>> default_tableau_rate() {
  static const std::pair<size_t, std::map<std::string, size_t>> r = [] {
    std::pair<size_t, std::map<std::string, size_t>> out{0, {}};
    const char *e = std::getenv("GH_TABLEAU_RATE");
    if (e == nullptr) return out;
    const std::string spec(e);
    size_t at = 0;
    while (at < spec.size()) {
      size_t end = spec.find(';', at);
      if (end == std::string::npos) end = spec.size();
      const std::string item = spec.substr(at, end - at);
      const size_t eq = item.find('=');
      if (eq == std::string::npos) {
        if (!item.empty()) out.first = std::strtoull(item.c_str(), nullptr, 10);
      } else {
        out.second[item.substr(0, eq)] =
            std::strtoull(item.c_str() + eq + 1, nullptr, 10);
      }
      at = end + 1;
    }
    return out;
  }();
  return r;
}

// The forced choice of the environment variable GH_EVALUATION_TEST between
// the evaluation test (LigeroMode::poly_evaluation) and the polynomial
// opening test it replaces, for every domain under the polynomial opening
// test, read once per process: 0 when it is unset or empty (each domain's
// profile decides), 1 for "0" (the test without it), 2 otherwise (the
// evaluation test).
inline size_t default_evaluation_test() {
  static const size_t r = [] {
    const char *e = std::getenv("GH_EVALUATION_TEST");
    if (e == nullptr || *e == 0) return size_t{0};
    return std::string(e) == "0" ? size_t{1} : size_t{2};
  }();
  return r;
}

// The runtime-file directory of a process that compiles in one stage and
// proves or verifies in another (the bench hook's split stages): with DIR
// set, compile(S, P, OPTIONS) writes each system it compiles to
// runtime_path(DIR, its name) (LOAD false), or loads each from there (LOAD
// true; a missing or mismatched file is a RuntimeFileError). Set by the
// program from its command line; no environment variable sets it.
struct RuntimeDirectory {
  std::string dir;
  bool load = false;
};
inline RuntimeDirectory &runtime_directory() {
  static RuntimeDirectory d;
  return d;
}
// The runtime file of system NAME in DIR: DIR/NAME.runtime.ghc, the name's
// characters outside [A-Za-z0-9._-] replaced by '_'.
inline std::string runtime_path(const std::string &dir, const std::string &name) {
  std::string nm;
  for (char ch : name) {
    const bool keep = (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') ||
                      (ch >= '0' && ch <= '9') || ch == '.' || ch == '-' ||
                      ch == '_';
    nm.push_back(keep ? ch : '_');
  }
  return dir + "/" + nm + ".runtime.ghc";
}

struct CompileOptions {
  // A runtime file (compiler/runtime_file.h) to load the system from in
  // place of compiling it (system.h's load): the domains are built from its
  // stored state and the system takes its digest. Null: compile.
  std::shared_ptr<const compiler::RuntimeFile> runtime;

  // Measurement: pins what the placement rule would choose, so that a
  // benchmark can force each admissible target of a placement
  // (compiled_domain.h's forced). "D/NAME=TARGET;...": D a domain's name and
  // NAME a predicate's, '*' matching any characters, or NAME "boolean" for
  // the domain's Boolean checks; TARGET affine, quadratic, circuit or batch.
  std::string placement_force;

  // The Ligero choice's size search (compiled_domain.h's choose_tableau).
  // LIGERO_MASKING set: every domain takes this masking only, where it
  // would otherwise take the masking of the smaller predicted proof; the
  // mask-test ablation (gh-*-untested) is kUntested.
  std::optional<LigeroMasking> ligero_masking;
  // Nonzero: every domain's search considers this many low-degree
  // repetitions only.
  size_t ldt_reps = 0;
  // The repetitions of the domain named by each key, in place of LDT_REPS.
  std::map<std::string, size_t> domain_ldt_reps;
  // Measurement: the polynomial opening test's tableau search considers
  // this inverse rate only, with no work guard, for every domain
  // (TABLEAU_RATE, nonzero) or the domain named by a key
  // (DOMAIN_TABLEAU_RATE, in place of TABLEAU_RATE). By default the rates
  // the environment variable GH_TABLEAU_RATE names, none when it is unset
  // (the bytes and time frontier of the rate search sets it).
  size_t tableau_rate = default_tableau_rate().first;
  std::map<std::string, size_t> domain_tableau_rate =
      default_tableau_rate().second;

  // Measurement: the opening test of every domain under the polynomial
  // opening test, whatever its profile's DomainProfile::evaluation_test:
  // 1 the polynomial test with the response Z, 2 the evaluation test
  // (ligero/ligero_param.h's LigeroMode::poly_evaluation; the tableau
  // search's cutoff and size model of compiled_domain.h's
  // choose_tableau_polynomial); 0 leaves each domain its profile's. A
  // domain with product constraints fails to compile under the evaluation
  // test. By default the
  // choice of the environment variable GH_EVALUATION_TEST, 0 when it is
  // unset.
  size_t evaluation_test = default_evaluation_test();

  // The packing tree's chains (compiler/tree.h): the edge B < T takes the
  // chain B = c0 < c1 < ... < cr = T for every domain whose tree has the
  // edge (the tree-cost experiment).
  ForcedChains forced_chains;

  // Test seams of the provisional pass (compiled_domain.h):
  // FULL_PROVISIONAL builds its scheduled circuit, as the second pass does,
  // in place of the circuit's shape; EAGER_PROVISIONAL runs the full pass
  // before the second pass and takes the bit node's groups from it, in
  // place of the inputs-only pass and a full pass on the first read;
  // PROVISIONAL_RECORD, when set, receives each provisional tableau by
  // domain name, as {w, block_enc, nq, nrow, bit_groups}, running the full
  // pass if no cost read it.
  bool full_provisional = false;
  bool eager_provisional = false;
  std::map<std::string, std::vector<size_t>> *provisional_record = nullptr;
};

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_COMPILE_OPTIONS_H_
