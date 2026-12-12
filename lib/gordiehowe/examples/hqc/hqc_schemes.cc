// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The HQC-KEM proofs of plaintext knowledge as sigpop_bench runs them
// (hqc.h). They are not signatures: the fixture's "public key" is the
// encapsulation key and the ciphertext, its "message" the shared key and
// its "signature" the plaintext, and the "public" and "hidden" relations
// state the shared key or keep it private. sigpop_bench runs them only when
// they are named.

#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/hqc/hqc.h"
#include "gordiehowe/examples/sigpop/schemes.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples::sigpop {

namespace {

Scheme hqc_scheme(const hqc::Params &set, const std::string &fixture,
                  unsigned level) {
  Scheme s;
  s.name = set.name;
  s.family = "hqc";
  s.fixture = fixture;
  s.level = level;
  s.in_table = false;
  s.run = [set](const std::string &profile, Message mode, const Fixture &fx,
                const Options &o) {
    if (!hqc::host::verify(set, fx.pk, &fx.msg, fx.sig))
      throw std::runtime_error(std::string(set.name) +
                               ": the host rejects the fixture");
    // The ciphertext with a bit of u, of v, and the key with a bit of s
    // changed: none is the encapsulation of the plaintext.
    Options opts = o;
    if (o.check) {
      const size_t ek = set.ek_bytes();
      for (size_t at : {8 * hqc::kSeedBytes + 5, 8 * ek + 11,
                        8 * (ek + set.n_bytes()) + 3}) {
        const ByteVec other = flipped(fx.pk, at);
        if (hqc::host::verify(set, other, &fx.msg, fx.sig))
          throw std::runtime_error(std::string(set.name) +
                                   ": the host accepts a changed statement");
        opts.changed_keys.push_back(other);
      }
    }
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      return measure<P>(set.name, mode, fx, opts, [&] {
        return std::make_unique<hqc::Pop<P>>(set, mode, fx.msg.size());
      });
    });
  };
  return s;
}

}  // namespace

std::vector<Scheme> hqc_schemes() {
  return {hqc_scheme(hqc::kHqc1, "hqc_1.bin", 1),
          hqc_scheme(hqc::kHqc3, "hqc_3.bin", 3),
          hqc_scheme(hqc::kHqc5, "hqc_5.bin", 5)};
}

}  // namespace proofs::gordiehowe::examples::sigpop
