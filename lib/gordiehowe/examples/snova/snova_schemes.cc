// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The SNOVA proofs of possession as sigpop_bench runs them (snova.h).

#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/snova/snova.h"
#include "gordiehowe/examples/sigpop/schemes.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples::sigpop {

namespace {

Scheme snova_scheme(const snova::Params &set, const std::string &fixture,
                   unsigned level, bool in_table) {
  Scheme s;
  s.name = set.name;
  s.family = "snova";
  s.fixture = fixture;
  s.level = level;
  s.in_table = in_table;
  s.run = [set](const std::string &profile, Message mode, const Fixture &fx,
                const Options &o) {
    if (!snova::host::verify(set, fx.pk, fx.msg, fx.sig))
      throw std::runtime_error(std::string(set.name) +
                               ": the host verifier rejects the fixture");
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      using F = typename P::HashField;
      if (o.check) Embedding<F>(F(), kGF16).check(F());
      return measure<P>(set.name, mode, fx, o, [&] {
        return std::make_unique<snova::Pop<P>>(set, mode, fx.msg.size());
      });
    });
  };
  return s;
}

}  // namespace

std::vector<Scheme> snova_schemes() {
  return {snova_scheme(snova::kIB, "snova_I_B.bin", 1, true),
          snova_scheme(snova::kIK, "snova_I_K.bin", 1, true),
          snova_scheme(snova::kIS, "snova_I_S.bin", 1, true),
          snova_scheme(snova::kIBAes, "snova_I_B_AES.bin", 1, false),
          snova_scheme(snova::kIIIB, "snova_III_B.bin", 3, false),
          snova_scheme(snova::kVB, "snova_V_B.bin", 5, false)};
}

}  // namespace proofs::gordiehowe::examples::sigpop
