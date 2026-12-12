// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The SDitH proofs of possession as sigpop_bench runs them (sdith.h), and
// the tests and scaling runs of their gadgets (aes_lanes_testing.h).

#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sdith/aes_lanes_testing.h"
#include "gordiehowe/examples/sdith/sdith.h"
#include "gordiehowe/examples/sigpop/schemes.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::examples::sigpop {

namespace {

// A parameter set's proof of possession. LITE below tau (testing only)
// runs AES in the first LITE groups alone: not a proof of possession.
Scheme sdith_scheme(const sdith::Params &set, const std::string &fixture,
                    bool in_table, size_t lite = SIZE_MAX) {
  Scheme s;
  s.name = set.name;
  if (lite < set.tau) s.name += "-lite" + std::to_string(lite);
  s.family = lite < set.tau ? "sdith-gadget" : "sdith";
  s.fixture = fixture;
  s.level = 1;
  s.in_table = in_table && lite >= set.tau;
  // Measured peak resident memory of the full system: 13 GB at v2, 18 GB
  // at v2q.
  if (lite >= set.tau) s.memory_gb = 18;
  const std::string name = s.name;
  s.run = [set, name, lite](const std::string &profile, Message mode,
                            const Fixture &fx, const Options &o) {
    if (!sdith::sbox_circuit_matches_aes())
      throw std::runtime_error("the S-box circuit is not the AES S-box");
    if (!sdith::host::verify(set, fx.pk, fx.msg, fx.sig))
      throw std::runtime_error(name +
                               ": the host verifier rejects the fixture");
    // A signature the bit flips of bench.h may not reach: a nonzero byte in
    // the sibling path's padding, when the opening leaves any.
    Options with = o;
    sdith::host::Trace t;
    if (o.check && sdith::host::open_tree(set, fx.sig, &t) &&
        t.open.siblings.size() < set.topen) {
      ByteVec bad = fx.sig;
      bad[set.cmt_at() - 1] ^= 0x80;
      if (sdith::host::verify(set, fx.pk, fx.msg, bad))
        throw std::runtime_error(name + ": the host verifier accepts a "
                                        "nonzero padding");
      with.invalid_signatures.push_back(std::move(bad));
    }
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      return measure<P>(name, mode, fx, with, [&] {
        return std::make_unique<sdith::Pop<P>>(set, mode, fx.msg.size(), lite);
      });
    });
  };
  return s;
}

Scheme keccak_toy(size_t bytes, size_t calls) {
  Scheme s;
  s.name = "sdith-keccak-" + std::to_string(bytes) + "x" + std::to_string(calls);
  s.family = "sdith-gadget";
  s.fixture = "sdith_cat1_fast.bin";
  s.level = 1;
  s.in_table = false;
  const std::string name = s.name;
  s.run = [name, bytes, calls](const std::string &profile, Message mode,
                               const Fixture &fx, const Options &o) {
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      return measure<P>(name, mode, fx, o, [&] {
        return std::make_unique<sdith::KeccakToy<P>>(bytes, calls);
      });
    });
  };
  return s;
}

Scheme lanes_toy(size_t K, size_t n, size_t group) {
  Scheme s;
  s.name = "sdith-lanes-" + std::to_string(K) + "x" + std::to_string(n) + "g" +
           std::to_string(group);
  s.family = "sdith-gadget";
  s.fixture = "sdith_cat1_fast.bin";
  s.level = 1;
  s.in_table = false;
  const std::string name = s.name;
  s.run = [name, K, n, group](const std::string &profile, Message mode,
                              const Fixture &fx, const Options &o) {
    if (!sdith::sbox_circuit_matches_aes())
      throw std::runtime_error("the S-box circuit is not the AES S-box");
    return param_sets::with_profile(profile, [&](auto p) {
      using P = decltype(p);
      return measure<P>(name, mode, fx, o, [&] {
        return std::make_unique<sdith::AesLanesToy<P>>(K, n, group);
      });
    });
  };
  return s;
}

}  // namespace

std::vector<Scheme> sdith_schemes() {
  std::vector<Scheme> out;
  // The cheaper set stands for the family in the table.
  out.push_back(sdith_scheme(sdith::kCat1FastCipher,
                             "sdith_cat1_fast_cipherpow.bin", true));
  out.push_back(sdith_scheme(sdith::kCat1Fast, "sdith_cat1_fast.bin", false));
  out.push_back(sdith_scheme(sdith::kCat1FastCipher,
                             "sdith_cat1_fast_cipherpow.bin", false, 0));
  out.push_back(sdith_scheme(sdith::kCat1Fast, "sdith_cat1_fast.bin", false, 0));
  out.push_back(sdith_scheme(sdith::kCat1Fast, "sdith_cat1_fast.bin", false, 1));
  out.push_back(lanes_toy(64, 2, 64));
  out.push_back(lanes_toy(256, 11, 64));
  out.push_back(lanes_toy(256, 11, 256));
  out.push_back(lanes_toy(1024, 11, 256));
  out.push_back(lanes_toy(1024, 11, 1024));
  out.push_back(keccak_toy(4097, 4));
  out.push_back(keccak_toy(4097, 16));
  return out;
}

}  // namespace proofs::gordiehowe::examples::sigpop
