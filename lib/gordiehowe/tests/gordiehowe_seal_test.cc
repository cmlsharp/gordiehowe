// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the seal (CompileProfile::seal, transcript_fork.h), on
// systems of one, two and three domains at the V2 parameters (sealed,
// V2Params with SHA-256 and V2QParams with SHA-384) beside the same systems
// compiled without it (the compile profile's flag off).
//   - A sealed proof is accepted, single-threaded and on the pool; its
//     last component is the seal, one digest, and the components sum to
//     the proof.
//   - The seal follows every draw: with the digest left out of the
//     statement, one seed gives the sealed system the unsealed one's proof
//     followed by the seal.
//   - One seed gives one proof, seal included, whether the domains prove
//     on this thread or on the pool (the commitments in domain order).
//   - Rejected: the proof with any one byte of the seal changed, with the
//     seal cut short or removed, with a byte appended; with a byte changed
//     in each late message, and in each domain's responses (the last one
//     included), opened columns, salts and Merkle path; with two domains'
//     sections exchanged.
//   - The flag is the compile profile's, set from the parameter set, and
//     enters the system digest; a proof without a seal is rejected by the
//     sealed system and a sealed proof by the system without one, also
//     when a seal's length of bytes is appended or removed.
// gordiehowe_transcript_fork_test.cc checks the seal's hash input byte by
// byte.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/tests/gordiehowe_proof_format_test.h"
#include "gordiehowe/threads_testing.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe {
namespace {

using format_testing::OneDomain;
using format_testing::Part;
using format_testing::rejects;
using format_testing::ThreeDomains;
using format_testing::TwoDomains;
using param_sets::QROMParams;
using param_sets::ROMParams;
using param_sets::V2Params;
using param_sets::V2QParams;

static_assert(!ROMParams::kFormat.seal && !QROMParams::kFormat.seal);
static_assert(V2Params::kFormat.seal && V2QParams::kFormat.seal);

// The bits in the system's cells: a multiple of both MAC widths.
constexpr size_t kBits = 512;

// SEALED and PLAIN are one system at a V2 parameter set, compiled with the
// seal and without it.
template <class Sealed, class Plain>
void check_sealed_is_plain_plus_seal(const Sealed &sealed, const Plain &plain) {
  using Hash = typename Sealed::Hash;
  const size_t k = Hash::kDigestSize;
  const auto prep_s = sealed.c->prepare({});
  const auto prep_p = plain.c->prepare({});
  EXPECT_NE(sealed.c->digest(), plain.c->digest());
  typename Sealed::Sys::ProveOptions so;
  typename Plain::Sys::ProveOptions po;
  so.multithreaded = po.multithreaded = false;
  so.zero_digest = po.zero_digest = true;
  ProofBytes pbs, pbp;
  so.proof_bytes = &pbs;
  po.proof_bytes = &pbp;
  threads_testing::SeededEngine r1(11), r2(11);
  const std::vector<uint8_t> a = prep_s.prove(sealed.witness(), r1, so);
  const std::vector<uint8_t> b = prep_p.prove(plain.witness(), r2, po);
  ASSERT_EQ(a.size(), b.size() + k);
  EXPECT_TRUE(std::vector<uint8_t>(a.begin(), a.end() - k) == b)
      << "the sealed proof without its seal";
  EXPECT_EQ(pbs.seal, k);
  EXPECT_EQ(pbp.seal, 0u);
  EXPECT_EQ(pbs.total(), a.size());
  EXPECT_EQ(pbp.total(), b.size());
  // The breakdowns differ in the seal alone.
  ProofBytes without = pbs;
  without.seal = 0;
  without.bytes -= k;
  EXPECT_EQ(without.line(), pbp.line());
  EXPECT_NE(pbs.line().find(" seal=" + std::to_string(k) + " other=0"),
            std::string::npos)
      << pbs.line();
  EXPECT_NE(pbp.line().find(" seal=0 other=0"), std::string::npos)
      << pbp.line();
  // The seal is not the zero string or a copy of the seed.
  const std::vector<uint8_t> z(a.end() - k, a.end());
  EXPECT_NE(z, std::vector<uint8_t>(k, 0));
  EXPECT_NE(z, std::vector<uint8_t>(a.begin(), a.begin() + k));
  // Another seed, another seal.
  threads_testing::SeededEngine r3(12);
  const std::vector<uint8_t> a2 = prep_s.prove(sealed.witness(), r3, so);
  EXPECT_NE(z, std::vector<uint8_t>(a2.end() - k, a2.end()));
}

// One seed, one proof: single-threaded, and on the pool with the
// commitments in domain order. Every proof verifies in both modes.
template <class M>
void check_threading(const M &m) {
  const auto prep = m.c->prepare({});
  std::vector<std::vector<uint8_t>> proofs;
  for (const bool multi : {false, true}) {
    typename M::Sys::ProveOptions opt;
    opt.multithreaded = multi;
    opt.serial_commitments = true;
    threads_testing::SeededEngine rng(7);
    proofs.push_back(prep.prove(m.witness(), rng, opt));
  }
  EXPECT_TRUE(proofs[0] == proofs[1]);
  // The pool's own commitments (each thread's engine): another proof, and
  // a valid one.
  {
    typename M::Sys::ProveOptions opt;
    opt.multithreaded = true;
    opt.serial_commitments = false;
    threads_testing::SeededEngine rng(7);
    proofs.push_back(prep.prove(m.witness(), rng, opt));
  }
  for (const auto &p : proofs) {
    EXPECT_TRUE(prep.verify(p, nullptr, false));
    EXPECT_TRUE(prep.verify(p, nullptr, true));
  }
}

// The sealed system M rejects every changed proof.
template <class M>
void check_rejections(const M &m) {
  using Hash = typename M::Hash;
  const size_t k = Hash::kDigestSize;
  const auto &c = *m.c;
  const auto prep = c.prepare({});
  SecureRandomEngine rng;
  typename M::Sys::ProveOptions opt;
  ProofBytes pb;
  opt.proof_bytes = &pb;
  const std::vector<uint8_t> proof = prep.prove(m.witness(), rng, opt);
  ASSERT_TRUE(prep.verify(proof, nullptr, false));
  ASSERT_TRUE(prep.verify(proof, nullptr, true));
  const std::vector<Part> parts = format_testing::parts_of(pb);
  ASSERT_FALSE(parts.empty());
  const Part &seal = parts.back();
  ASSERT_EQ(seal.name, "seal");
  ASSERT_EQ(seal.length, k);
  ASSERT_EQ(seal.offset + seal.length, proof.size());

  // The proof with the byte at AT changed.
  auto flipped = [&](size_t at, uint8_t mask) {
    auto bad = proof;
    bad[at] ^= mask;
    return bad;
  };
  // Every byte of the seal, in both verification modes for the first.
  for (size_t i = 0; i < k; ++i) {
    const uint8_t mask = uint8_t(1u << (i % 8));
    EXPECT_TRUE(rejects(prep, flipped(seal.offset + i, mask))) << "seal " << i;
  }
  EXPECT_TRUE(rejects(prep, flipped(seal.offset, 0x80), true));
  EXPECT_TRUE(rejects(prep, flipped(proof.size() - 1, 0x01), true));
  // The seal cut short, removed, and followed by a byte; the seal zeroed.
  {
    auto bad = proof;
    bad.pop_back();
    EXPECT_TRUE(rejects(prep, bad));
    bad.resize(proof.size() - k);
    EXPECT_TRUE(rejects(prep, bad));
    bad = proof;
    bad.push_back(0);
    EXPECT_TRUE(rejects(prep, bad));
    bad = proof;
    std::fill(bad.end() - k, bad.end(), 0);
    EXPECT_TRUE(rejects(prep, bad));
  }

  // Each late message: its first and last bytes.
  {
    size_t at = pb.seed + pb.grind_total();
    for (size_t x : c.messages()) {
      const size_t n = c.message_bytes(x);
      ASSERT_GT(n, 0u);
      EXPECT_TRUE(rejects(prep, flipped(at, 0x01))) << "late message " << x;
      EXPECT_TRUE(rejects(prep, flipped(at + n - 1, 0x01)))
          << "late message " << x;
      at += n;
    }
    EXPECT_EQ(at, pb.seed + pb.grind_total() + pb.late_total());
  }
  // Each domain: its responses (under the polynomial opening test the
  // linear part, Z, is the section's last response and the two quad parts
  // are empty), its opened columns (the last element; the region opens
  // with a run
  // length), its salts and its Merkle path, first and last bytes.
  for (const DomainProofBytes &d : pb.domains) {
    for (const char *comp : {"ldt", "linear", "quad0", "quad2", "salts",
                             "columns", "path", "root", "batch"}) {
      const Part &q = format_testing::part_named(parts, d.name + "." + comp);
      if (q.length == 0) continue;
      SCOPED_TRACE(q.name);
      EXPECT_TRUE(rejects(prep, flipped(q.offset + q.length - 1, 0x01)));
      EXPECT_TRUE(rejects(prep, flipped(q.offset + q.length / 2, 0x10)));
      if (std::string(comp) != "columns")
        EXPECT_TRUE(rejects(prep, flipped(q.offset, 0x01)));
    }
    // The responses are not empty.
    EXPECT_GT(d.zk.y_ldt, 0u);
    EXPECT_GT(d.zk.y_dot, 0u);
    EXPECT_GT(d.zk.nonces, 0u);
    EXPECT_GT(d.zk.path, 0u);
    EXPECT_GT(d.zk.columns, 0u);
  }
  // Two domains' sections exchanged, the rest in place.
  std::vector<std::pair<size_t, size_t>> sections;
  for (size_t d = 0; d < pb.domains.size(); ++d) {
    const Part &first =
        format_testing::part_named(parts, pb.domains[d].name + ".batch");
    sections.push_back({first.offset, pb.domains[d].total()});
  }
  for (size_t i = 0; i < sections.size(); ++i)
    for (size_t j = i + 1; j < sections.size(); ++j) {
      std::vector<uint8_t> bad(proof.begin(), proof.begin() + sections[0].first);
      for (size_t d = 0; d < sections.size(); ++d) {
        const auto &s = sections[d == i ? j : d == j ? i : d];
        bad.insert(bad.end(), proof.begin() + s.first,
                   proof.begin() + s.first + s.second);
      }
      bad.insert(bad.end(), proof.end() - k, proof.end());
      ASSERT_EQ(bad.size(), proof.size());
      ASSERT_TRUE(bad != proof);
      EXPECT_TRUE(rejects(prep, bad)) << "sections " << i << " and " << j;
    }
}

// The V2 parameter set's compile profile without the seal.
template <class V2>
CompileProfile unsealed() {
  CompileProfile cp = examples::mac_profile<V2>("gh-proof-format-test");
  cp.seal = false;
  return cp;
}

template <class V2>
void one_domain() {
  const OneDomain<V2> sealed(kBits);
  const OneDomain<V2> plain(kBits, unsealed<V2>());
  check_sealed_is_plain_plus_seal(sealed, plain);
  check_threading(sealed);
  check_rejections(sealed);
}
template <class V2>
void two_domains() {
  const TwoDomains<V2> sealed(kBits);
  const TwoDomains<V2> plain(kBits, unsealed<V2>());
  check_sealed_is_plain_plus_seal(sealed, plain);
  check_threading(sealed);
  check_rejections(sealed);
}
template <class V2>
void three_domains() {
  const ThreeDomains<V2> sealed(kBits);
  const ThreeDomains<V2> plain(kBits, unsealed<V2>());
  EXPECT_EQ(sealed.c->num_domains(), 3u);
  check_sealed_is_plain_plus_seal(sealed, plain);
  check_threading(sealed);
  check_rejections(sealed);
}

TEST(Seal, OneDomainV2) { one_domain<V2Params>(); }
TEST(Seal, OneDomainV2Q) { one_domain<V2QParams>(); }
TEST(Seal, TwoDomainsV2) { two_domains<V2Params>(); }
TEST(Seal, TwoDomainsV2Q) { two_domains<V2QParams>(); }
TEST(Seal, ThreeDomainsV2) { three_domains<V2Params>(); }
TEST(Seal, ThreeDomainsV2Q) { three_domains<V2QParams>(); }

// The flag alone: one compile profile with the seal and without it.
template <class P>
void check_flag() {
  using Hash = typename P::ProtocolHash;
  const size_t k = Hash::kDigestSize;
  CompileProfile off = examples::mac_profile<P>("gh-seal-flag");
  off.seal = false;
  CompileProfile on = off;
  on.seal = true;
  const TwoDomains<P> plain(kBits, off), sealed(kBits, on);
  EXPECT_NE(plain.c->digest(), sealed.c->digest());
  const auto pp = plain.c->prepare({});
  const auto ps = sealed.c->prepare({});
  SecureRandomEngine rng;
  const auto a = pp.prove(plain.witness(), rng);
  const auto b = ps.prove(sealed.witness(), rng);
  EXPECT_TRUE(pp.verify(a));
  EXPECT_TRUE(ps.verify(b));
  // Each system rejects the other's proof, as it is and at its own
  // proofs' length.
  EXPECT_TRUE(rejects(ps, a));
  EXPECT_TRUE(rejects(pp, b));
  auto longer = a;
  longer.insert(longer.end(), k, 0);
  EXPECT_TRUE(rejects(ps, longer));
  longer = a;
  longer.insert(longer.end(), b.end() - k, b.end());
  EXPECT_TRUE(rejects(ps, longer));
  EXPECT_TRUE(rejects(pp, std::vector<uint8_t>(b.begin(), b.end() - k)));
  // A lowered system is not compiled again under the other format.
  TwoDomains<P> again(kBits, off);
  EXPECT_THROW(compile(again.cs, on), CompileError);
}

TEST(Seal, FlagInProfileAndDigest) {
  EXPECT_FALSE(CompileProfile{}.seal);
  EXPECT_FALSE(examples::mac_profile<ROMParams>("x").seal);
  EXPECT_FALSE(examples::mac_profile<QROMParams>("x").seal);
  EXPECT_TRUE(examples::mac_profile<V2Params>("x").seal);
  EXPECT_TRUE(examples::mac_profile<V2QParams>("x").seal);
  check_flag<ROMParams>();
  check_flag<V2QParams>();
}

}  // namespace
}  // namespace proofs::gordiehowe
