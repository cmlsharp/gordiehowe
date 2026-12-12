// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the proofs of possession that sigpop_bench runs. Each scheme
// directory defines its entries in one translation unit
// (<scheme>/<scheme>_schemes.cc), so a scheme's relation compiles once.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_SCHEMES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_SCHEMES_H_

#include <functional>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/bench.h"

namespace proofs::gordiehowe::examples::sigpop {

// One parameter set of one signature scheme.
struct Scheme {
  // The set's name (uov-Ip-pkc) and its family (uov).
  std::string name, family;
  // The fixture's file name under the fixtures directory.
  std::string fixture;
  // NIST's security category of the set.
  unsigned level = 1;
  // Whether sigpop_bench runs the set when no scheme is named.
  bool in_table = true;
  // The run's peak resident memory in GB at the larger parameter sets, for
  // a set that needs tens of them (0 otherwise). sigpop_bench does not run
  // a set that needs more than half of the machine's memory.
  unsigned memory_gb = 0;
  // Checks the fixture with the host verifier, then measures the proof of
  // possession at the parameter set PROFILE (param_sets.h's kId).
  std::function<Result(const std::string &profile, Message mode,
                       const Fixture &fx, const Options &o)>
      run;
};

// Each family's sets.
std::vector<Scheme> uov_schemes();
std::vector<Scheme> mayo_schemes();
std::vector<Scheme> snova_schemes();
std::vector<Scheme> qruov_schemes();
std::vector<Scheme> hqc_schemes();
std::vector<Scheme> mqom_schemes();
std::vector<Scheme> faest_schemes();
std::vector<Scheme> sdith_schemes();
std::vector<Scheme> sqisign_schemes();

inline std::vector<Scheme> all_schemes() {
  std::vector<Scheme> out;
  for (const auto &family :
       {uov_schemes(), mayo_schemes(), snova_schemes(), qruov_schemes(),
        faest_schemes(), mqom_schemes(), sdith_schemes(), sqisign_schemes(),
        hqc_schemes()})
    out.insert(out.end(), family.begin(), family.end());
  return out;
}

}  // namespace proofs::gordiehowe::examples::sigpop

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_SCHEMES_H_
