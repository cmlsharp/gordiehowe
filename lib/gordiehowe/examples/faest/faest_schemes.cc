// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The FAEST proofs of possession as sigpop_bench runs them (faest.h).

#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/faest/faest.h"
#include "gordiehowe/examples/sigpop/schemes.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples::sigpop {

namespace {

// The system with its witness bound to one key: FAEST hashes the key into
// the signature's first challenge, so the witness reads it, and bench.h's
// measure passes the message and the signature alone.
template <class P>
struct Keyed : faest::Pop<P> {
  using Assignment = typename faest::Pop<P>::Assignment;
  ByteVec key;
  Keyed(const faest::Params &set, Message mode, size_t bytes, ByteVec k)
      : faest::Pop<P>(set, mode, bytes), key(std::move(k)) {}
  Assignment witness(const ByteVec &msg, const ByteVec &sig) const {
    return faest::Pop<P>::witness(key, msg, sig);
  }
};

Scheme faest_scheme(const faest::Params &set, const std::string &fixture) {
  Scheme s;
  s.name = set.name;
  s.family = "faest";
  s.fixture = fixture;
  s.level = 1;
  // The cheaper set stands for the family in the table. Measured peak
  // resident memory at v2q: 70 GB for FAEST-EM-128f, 113 GB for FAEST-128f
  // (54 and 88 GB at v2).
  s.in_table = set.em;
  s.memory_gb = set.em ? 70 : 113;
  s.run = [set](const std::string &profile, Message mode, const Fixture &fx,
                const Options &options) {
    const faest::host::Trace t = faest::host::trace(set, fx.pk, fx.msg, fx.sig);
    if (!t.ok())
      throw std::runtime_error(std::string(set.name) +
                               ": the host verifier rejects the fixture");
    Options o = options;
    if (o.check) {
      // A changed bit in each part of the signature that bench.h's four
      // positions miss: u~, d, a~, an opened node, a hidden index, iv_pre;
      // and the two forms the witness refuses, a grinding bit and an
      // unused node slot.
      std::vector<size_t> at = {8 * set.off_utilde() + 5, 8 * set.off_d() + 9,
                                8 * set.off_a() + 130, 8 * set.off_nodes() + 3,
                                8 * set.off_chall3() + 1,
                                8 * set.off_ivpre() + 77,
                                8 * set.off_chall3() + 127};
      if (t.opened < set.t_open)
        at.push_back(8 * (set.off_nodes() + 16 * t.opened) + 6);
      for (size_t bit : at) o.invalid_signatures.push_back(flipped(fx.sig, bit));
    }
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      using F = typename P::HashField;
      if (o.check) {
        Embedding<F>(F(), kGF256).check(F());
        faest::Lift<F>(F()).check(F());
      }
      return measure<P>(set.name, mode, fx, o, [&] {
        return std::make_unique<Keyed<P>>(set, mode, fx.msg.size(), fx.pk);
      });
    });
  };
  return s;
}

}  // namespace

std::vector<Scheme> faest_schemes() {
  return {faest_scheme(faest::kEm128f, "faest_em_128f.bin"),
          faest_scheme(faest::k128f, "faest_128f.bin")};
}

}  // namespace proofs::gordiehowe::examples::sigpop
