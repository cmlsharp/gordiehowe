// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The UOV proofs of possession as sigpop_bench runs them (uov.h).

#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/schemes.h"
#include "gordiehowe/examples/uov/uov.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples::sigpop {

namespace {

Scheme uov_scheme(const uov::Params &set, const std::string &fixture,
                  unsigned level, bool in_table) {
  Scheme s;
  s.name = set.name;
  s.family = "uov";
  s.fixture = fixture;
  s.level = level;
  s.in_table = in_table;
  s.run = [set](const std::string &profile, Message mode, const Fixture &fx,
                const Options &o) {
    if (!uov::host::verify(set, fx.pk, fx.msg, fx.sig))
      throw std::runtime_error(std::string(set.name) +
                               ": the host verifier rejects the fixture");
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      using F = typename P::HashField;
      if (o.check) Embedding<F>(F(), set.field).check(F());
      return measure<P>(set.name, mode, fx, o, [&] {
        return std::make_unique<uov::Pop<P>>(set, mode, fx.msg.size());
      });
    });
  };
  return s;
}

}  // namespace

std::vector<Scheme> uov_schemes() {
  return {uov_scheme(uov::kIpPkc, "uov_Ip_pkc.bin", 1, true),
          uov_scheme(uov::kIsPkc, "uov_Is_pkc.bin", 1, true),
          uov_scheme(uov::kIp, "uov_Ip.bin", 1, false),
          uov_scheme(uov::kIIIPkc, "uov_III_pkc.bin", 3, false),
          uov_scheme(uov::kVPkc, "uov_V_pkc.bin", 5, false)};
}

}  // namespace proofs::gordiehowe::examples::sigpop
