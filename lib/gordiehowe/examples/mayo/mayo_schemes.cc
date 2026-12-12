// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The MAYO proofs of possession as sigpop_bench runs them (mayo.h).

#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/mayo/mayo.h"
#include "gordiehowe/examples/sigpop/schemes.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples::sigpop {

namespace {

Scheme mayo_scheme(const mayo::Params &set, const std::string &fixture,
                   unsigned level, bool in_table) {
  Scheme s;
  s.name = set.name;
  s.family = "mayo";
  s.fixture = fixture;
  s.level = level;
  s.in_table = in_table;
  s.run = [set](const std::string &profile, Message mode, const Fixture &fx,
                const Options &o) {
    if (!sbox_circuit_matches_aes())
      throw std::runtime_error("the S-box circuit is not the AES S-box");
    if (!mayo::host::verify(set, fx.pk, fx.msg, fx.sig))
      throw std::runtime_error(std::string(set.name) +
                               ": the host verifier rejects the fixture");
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      using F = typename P::HashField;
      if (o.check) {
        Embedding<F>(F(), kGF16).check(F());
        Embedding<F>(F(), kGF256).check(F());
      }
      return measure<P>(set.name, mode, fx, o, [&] {
        return std::make_unique<mayo::Pop<P>>(set, mode, fx.msg.size());
      });
    });
  };
  return s;
}

}  // namespace

std::vector<Scheme> mayo_schemes() {
  return {mayo_scheme(mayo::kMayo1, "mayo_1.bin", 1, true),
          mayo_scheme(mayo::kMayo2, "mayo_2.bin", 1, true),
          mayo_scheme(mayo::kMayo3, "mayo_3.bin", 3, false),
          mayo_scheme(mayo::kMayo5, "mayo_5.bin", 5, false)};
}

}  // namespace proofs::gordiehowe::examples::sigpop
