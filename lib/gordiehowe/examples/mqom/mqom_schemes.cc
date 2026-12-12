// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The MQOM proofs of possession as sigpop_bench runs them (mqom.h).

#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/mqom/mqom.h"
#include "gordiehowe/examples/sigpop/schemes.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples::sigpop {

namespace {

// The signature SIG with one bit changed in each of its fields that the
// common negative cases (bench.h) may miss: the nonce, the salt, and in
// chunk E the path's first and last seeds, the hidden leaf's commitment,
// Delta and alpha1.
std::vector<ByteVec> field_flips(const mqom::Params& set, const ByteVec& sig,
                                 size_t e) {
  const size_t head = mqom::kDigestBytes + mqom::kSeedBytes + mqom::kNonceBytes;
  const size_t chunk = head + e * set.chunk_bytes();
  std::vector<ByteVec> out;
  for (size_t byte :
       {mqom::kDigestBytes + mqom::kSeedBytes + 1, mqom::kDigestBytes + 3,
        chunk + 5, chunk + set.path_bytes() - 2, chunk + set.path_bytes() + 7,
        chunk + set.path_bytes() + mqom::kDigestBytes + 1,
        chunk + set.chunk_bytes() - 3})
    out.push_back(flipped(sig, 8 * byte + 2));
  return out;
}

// The grinding predicate, which no changed signature isolates (a signature
// that fails it alone needs the signing key): the fixture's own signature
// under the set with more grinding bits than its ciphertexts have zeros
// must find no proof. The partial system of one repetition holds the
// predicate, so it is the one compiled here.
template <class P>
void check_grinding(mqom::Params set, const Fixture& fx, const Options& o) {
  mqom::host::Transcript t;
  if (!mqom::host::open(set, fx.sig, &t))
    throw std::runtime_error("mqom: the fixture's signature");
  while (mqom::host::grinding_passes(set, t)) ++set.w;
  using Pop = mqom::Pop<P>;
  Pop pop(set, Message::kPublic, fx.msg.size(), 1);
  const auto compiled =
      compile(pop.sys, mac_profile<P>("gh-sigpop-mqom-grinding-check"));
  typename Pop::Sys::ProveOptions opts;
  opts.multithreaded = o.multithreaded;
  opts.require_satisfied = false;
  SecureRandomEngine rng;
  bool accepted = false;
  try {
    auto prep = compiled->prepare(pop.statement(fx.pk, fx.msg));
    const auto proof = prep.prove(pop.witness(fx.msg, fx.sig), rng, opts);
    accepted = prep.verify(proof, nullptr, o.multithreaded);
  } catch (const std::runtime_error&) {
  }
  if (accepted)
    throw std::runtime_error("mqom: a signature that fails grinding accepted");
}

// The set SET on the fixture FIXTURE. REPS below tau names a partial
// system (mqom.h), a measurement of the compiler's scaling that proves
// only some of the verifier's steps: it runs on request alone, under a
// name that says so, and its negative cases are not meaningful.
Scheme mqom_scheme(const mqom::Params& set, const std::string& fixture,
                   const std::string& suffix, unsigned level, size_t reps,
                   bool in_table) {
  const bool partial = reps != set.tau;
  Scheme s;
  s.name = std::string(set.name) + suffix +
           (partial ? "-partial" + std::to_string(reps) : std::string());
  s.family = partial ? "mqom-partial" : "mqom";
  s.fixture = fixture;
  s.level = level;
  s.in_table = in_table && !partial;
  // Measured at v2q on the full system: 20 GB (15 GB at v2), of which
  // about 1 / tau per repetition above a floor of 2 GB.
  s.memory_gb = unsigned(2 + (18 * reps + set.tau - 1) / set.tau);
  if (s.memory_gb < 8) s.memory_gb = 0;
  const std::string name = s.name;
  s.run = [set, reps, name, partial](const std::string& profile, Message mode,
                                     const Fixture& fx, const Options& o) {
    if (!sbox_circuit_matches_aes())
      throw std::runtime_error("the S-box circuit is not the AES S-box");
    if (!mqom::host::verify(set, fx.pk, fx.msg, fx.sig))
      throw std::runtime_error(std::string(set.name) +
                               ": the host verifier rejects the fixture");
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      using F = typename P::HashField;
      Options options = o;
      if (o.check) {
        Embedding<F>(F(), kGF256).check(F());
        if (!partial) {
          check_grinding<P>(set, fx, o);
          options.invalid_signatures = field_flips(set, fx.sig, set.tau / 2);
        }
      }
      return measure<P>(name, mode, fx, options, [&] {
        return std::make_unique<mqom::Pop<P>>(set, mode, fx.msg.size(), reps);
      });
    });
  };
  return s;
}

}  // namespace

std::vector<Scheme> mqom_schemes() {
  const mqom::Params& fast = mqom::kL1Gf16FastCt;
  const std::string fixture = "mqom_cat1_gf16_fast_ct.bin";
  return {mqom_scheme(fast, fixture, "", 1, fast.tau, true),
          // A 200-byte message: two blocks of the hidden message's sponge.
          mqom_scheme(fast, "mqom_cat1_gf16_fast_ct_long.bin", "-long", 1,
                      fast.tau, false),
          mqom_scheme(fast, fixture, "", 1, 1, false),
          mqom_scheme(fast, fixture, "", 1, 2, false),
          mqom_scheme(fast, fixture, "", 1, 4, false)};
}

}  // namespace proofs::gordiehowe::examples::sigpop
