// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe SHA-2 tests (gordiehowe_sha2*_test.cc, one binary): the
// messages, the reference digest, the padding and the proof environment
// they share. Each test file
// has its own copy (anonymous namespace).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_GORDIEHOWE_SHA256_TEST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_GORDIEHOWE_SHA256_TEST_H_

#include <cstddef>
#include <cstdint>
#include <random>
#include <string>
#include <vector>

#include "gf2k/lch14_reed_solomon.h"
#include "gordiehowe/lib/sha256.h"
#include "gordiehowe/system.h"
#include "params/param_sets.h"
#include "util/crypto.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe {
namespace {

namespace si = lib::sha256::sha256_internal;

std::vector<uint8_t> message(size_t n, uint32_t seed) {
  std::mt19937 g(seed);
  std::vector<uint8_t> m(n);
  for (auto &b : m) b = uint8_t(g());
  return m;
}

std::vector<uint8_t> openssl_sha256(const std::vector<uint8_t> &m) {
  SHA256 h;
  h.Update(m.data(), m.size());
  std::vector<uint8_t> d(kSHA256DigestSize);
  h.DigestData(d.data());
  return d;
}

std::vector<uint8_t> padded(const std::vector<uint8_t> &m) {
  const auto pad = si::padding(m.size());
  std::vector<uint8_t> out(pad.size());
  for (size_t i = 0; i < pad.size(); ++i)
    out[i] = pad[i].msg >= 0 ? m[size_t(pad[i].msg)] : pad[i].constant;
  return out;
}

// The family F's words of the host trace T (sha256_internal::host_trace).
inline std::vector<uint32_t> &family(si::HostTrace &T, si::Family f) {
  return T.fam[size_t(f)];
}
inline const std::vector<uint32_t> &family(const si::HostTrace &T,
                                           si::Family f) {
  return T.fam[size_t(f)];
}
// The digest of a host trace's last chaining value.
inline std::vector<uint8_t> trace_digest(const si::HostTrace &T) {
  const auto &h = family(T, si::Family::kH);
  std::vector<uint8_t> out(32);
  for (size_t k = 0; k < 8; ++k)
    for (size_t b = 0; b < 4; ++b)
      out[4 * k + b] = uint8_t(h[h.size() - 8 + k] >> (24 - 8 * b));
  return out;
}

// The node of the graph REF lies in named NAME.
template <class R>
size_t node_named(const R &ref, const std::string &name) {
  const auto &N = ref.g->nodes;
  for (size_t id = 0; id < N.size(); ++id)
    if (N[id].name == name) return id;
  ADD_FAILURE() << "no node " << name;
  return 0;
}

template <class P>
struct ShaEnv {
  using HF = typename P::HashField;
  using PH = typename P::ProtocolHash;
  using RS = LCH14ReedSolomonFactory<HF>;
  using Sys = ConstraintSystem<PH, HF>;
  using Elt = typename HF::Elt;
  HF f;
  RS rs{f};
  DomainProfile<HF, RS, PH> profile() const {
    DomainProfile<HF, RS, PH> p;
    p.f = &f;
    p.rsf = &rs;
    p.field_name = "GF(2^" + std::to_string(HF::kBits) + ")";
    p.rate = 4;
    p.nreq = 64;
    p.has_subfield = true;
    p.prime = Space::kPrime;
    p.rates = param_sets::placement_rates<HF>();
    return p;
  }
  std::vector<Elt> bits(const std::vector<uint8_t> &b) const {
    std::vector<Elt> v;
    for (uint8_t x : b)
      for (size_t i = 0; i < 8; ++i)
        v.push_back((x >> i) & 1 ? f.one() : f.zero());
    return v;
  }
};

// Checks D against the public digest WANT, pinned to the circuit (so the
// domain has a GKR kernel).
template <class R, class W>
void check_digest(const std::string &name, const R &d, const W &want) {
  assert_equal(d, want, name).pin(Placement::kCircuit);
}

}  // namespace
}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_GORDIEHOWE_SHA256_TEST_H_
