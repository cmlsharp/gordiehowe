// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The transcript forks and joins of the GordieHowe prover and verifier: a
// series-parallel Fiat-Shamir
// schedule. Every byte they add is in this file and in
// BasicTranscript::fork (random/transcript.h).
//
// A write is a typed byte string: TAG_BSTR (the byte 0x00), u64le(length),
// payload. A challenge point's write-back is TAG_CHALLENGE (0x03), u64le(k),
// the first k bytes of its stream, k the hash's digest size; it is absorbed
// when the point closes (the next write, or a fork).
//
// Fork of a parent transcript P into branches b = 0, 1, ...:
//   1. P closes its open challenge point, if any: P absorbs its write-back.
//      No point is then open (checked).
//   2. Branch b starts as a copy of P's state: the running hash, the proof
//      seed sigma, the stream budget, the exhaustion flag and the version,
//      with no point open.
//   3. Its first item is one write of
//        "gordiehowe.branch" || u64le(domain) || u64le(b) || field name
//      (17 + 8 + 8 + |name| bytes; the name is DomainProfile::field_name).
//   4. It then absorbs its own items.
//
// Domain fork: P is the main transcript after the last phase; domain d's
// branch has domain = d (its index in compiled order) and b = 0. In a
// system without a seal nothing follows the domains, so there is no join.
//
// Nested fork: P is domain d's transcript before its reductions; the
// branches are the batches in compiled order (b = 0 .. nb - 1), then GKR
// (b = nb), each with domain = d.
//
// Join of a nested fork, before the packing stages and Ligero: P's state is
// still the fork point's (P is not written between the fork and the join).
// For each branch b in order:
//   1. the branch closes its open point, if any (its write-back absorbed);
//   2. its digest D_b = get(): k bytes, the digest of its running hash;
//   3. P absorbs one write of
//        "gordiehowe.join" || u64le(domain) || u64le(b) || D_b
//      (15 + 8 + 8 + k bytes);
//   4. P ORs in the branch's exhaustion.
// P then continues as before: its next challenge point's key is the digest
// of its running hash.
//
// Seal (CompileProfile::seal), after every domain's branch has finished: P
// is the main transcript, whose state is still the domain fork point's (no
// point open, nothing written since the fork). With k the digest size and
// D the number of domains:
//   1. the join of the domain fork, as a nested fork's: for d = 0 .. D - 1
//      in compiled order, branch (d, 0) closes its open point (the opened
//      columns' index draw; its write-back
//      0x03 || u64le(k) || the first k bytes of the index stream
//      absorbed), its digest E_d = get(), and P absorbs one write of
//        "gordiehowe.join" || u64le(d) || u64le(0) || E_d
//      that is the bytes 0x00 || u64le(31 + k) || the payload, and ORs in
//      the branch's exhaustion;
//   2. P absorbs one write of the label "gordiehowe.seal":
//      0x00 || u64le(15) || the label's 15 bytes;
//   3. the seal is z = get(): k bytes, the digest of P's running hash.
// The proof's last k bytes are z; the verifier computes it the same way
// and compares. No challenge point opens on P after the label, so z is no
// point's key, and every challenge of the proof is drawn before it: a
// sealed proof without its seal is the proof the same schedule gives
// without one.
//
// Linked schedule (a system with a link in the exponent, link.h;
// system.h's kLinkScheduleVersion). The domains' reductions and openings
// are two forks of the main transcript P with a join between them, so that
// every opening follows every domain's reductions:
//   1. the domain fork as above: domain d's branch (d, 0) runs its
//      reductions alone, the nested fork into its batches and its GKR and
//      their join. On the branch (A, nb_A) of the link's odd domain A, its
//      GKR branch, the items after A's sumcheck are, in order: one write of
//      the label "gordiehowe.link.eta"; the point of eta; one write of mu;
//      in the rescaled case the point of the two rescalings; one write of
//      the masked quotient bits; one write of the label
//      "gordiehowe.link.tree"; and the sumcheck of the link's circuit in
//      the binary domain H's field (the pro-forma output and term writes of
//      a GKR instance, then per layer its points and messages). H's own
//      branches hold nothing of the link;
//   2. the reduction join: for d = 0 .. D - 1 in compiled order, branch
//      (d, 0) closes its open point, if any, and P absorbs one write of
//        "gordiehowe.join" || u64le(d) || u64le(0) || E_d
//      with E_d the branch's digest, and ORs in its exhaustion;
//   3. the opening fork: P, with no point open, forks into the branches
//      (d, 1), d = 0 .. D - 1, each starting with one write of
//        "gordiehowe.branch" || u64le(d) || u64le(1) || field name;
//      domain d's packing stages and opening test run on (d, 1), over its
//      rows, which on H include the link circuit's;
//   4. the seal, when the system has one, is the seal above over the
//      opening fork: the join items are
//        "gordiehowe.join" || u64le(d) || u64le(1) || E'_d
//      with E'_d the digest of (d, 1), then the label and z.
// A system without a link keeps the schedule above: one fork, reductions
// and opening on (d, 0).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TRANSCRIPT_FORK_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TRANSCRIPT_FORK_H_

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "random/transcript.h"
#include "util/serialization.h"

namespace proofs::gordiehowe::fork {

constexpr char kBranchLabel[] = "gordiehowe.branch";
constexpr char kJoinLabel[] = "gordiehowe.join";
constexpr char kSealLabel[] = "gordiehowe.seal";
// The version of the seal's layout (the steps above), which a sealed
// system's digest names.
constexpr uint64_t kSealVersion = 1;

// TAG || u64le(domain) || u64le(branch) || TAIL.
inline std::vector<uint8_t> payload(const char *tag, uint64_t domain,
                                    uint64_t branch, const uint8_t *tail,
                                    size_t n) {
  std::vector<uint8_t> out(tag, tag + std::strlen(tag));
  uint8_t u[8];
  u64_to_le(u, domain);
  out.insert(out.end(), u, u + 8);
  u64_to_le(u, branch);
  out.insert(out.end(), u, u + 8);
  out.insert(out.end(), tail, tail + n);
  return out;
}

// The payload of a branch's label write.
inline std::vector<uint8_t> label(uint64_t domain, uint64_t branch,
                                  const std::string &field_name) {
  return payload(kBranchLabel, domain, branch,
                 reinterpret_cast<const uint8_t *>(field_name.data()),
                 field_name.size());
}

// The payload of a branch's join write, DIGEST its K-byte digest.
inline std::vector<uint8_t> join_item(uint64_t domain, uint64_t branch,
                                      const uint8_t *digest, size_t k) {
  return payload(kJoinLabel, domain, branch, digest, k);
}

// Branch (DOMAIN, B) of P: fork steps 1-3.
template <class Hash>
std::unique_ptr<BasicTranscript<Hash>> branch(BasicTranscript<Hash> &p,
                                              uint64_t domain, uint64_t b,
                                              const std::string &field_name) {
  p.close_open_point();
  if (p.point_open())
    throw std::logic_error("transcript fork: a challenge point is open");
  const auto l = label(domain, b, field_name);
  return p.fork(l.data(), l.size());
}

// The domain fork of the main transcript T: domain d's branch is (d, B), B
// = 0 but for the opening fork of the linked schedule (B = 1).
template <class Hash>
std::vector<std::unique_ptr<BasicTranscript<Hash>>> domains(
    BasicTranscript<Hash> &t, const std::vector<std::string> &field_names,
    uint64_t b = 0) {
  std::vector<std::unique_ptr<BasicTranscript<Hash>>> out;
  for (size_t d = 0; d < field_names.size(); ++d)
    out.push_back(branch(t, d, b, field_names[d]));
  return out;
}

// The nested fork of domain DOMAIN's transcript D into N branches.
template <class Hash>
std::vector<std::unique_ptr<BasicTranscript<Hash>>> split(
    BasicTranscript<Hash> &d, uint64_t domain, const std::string &field_name,
    size_t n) {
  std::vector<std::unique_ptr<BasicTranscript<Hash>>> out;
  for (size_t b = 0; b < n; ++b) out.push_back(branch(d, domain, b, field_name));
  return out;
}

// The join of BRANCHES of domain DOMAIN into its transcript D.
template <class Hash>
void join(BasicTranscript<Hash> &d,
          const std::vector<std::unique_ptr<BasicTranscript<Hash>>> &branches,
          uint64_t domain) {
  if (d.point_open())
    throw std::logic_error("transcript join: a challenge point is open");
  for (size_t b = 0; b < branches.size(); ++b) {
    branches[b]->close_open_point();
    uint8_t digest[Hash::kDigestSize];
    branches[b]->get(digest);
    const auto item = join_item(domain, b, digest, sizeof(digest));
    d.write(item.data(), item.size());
    d.absorb_exhausted(branches[b]->exhausted());
  }
}

// The join of the domain fork's BRANCHES into the main transcript T (seal
// step 1; the linked schedule's reduction join): domain d's branch is
// (d, B).
template <class Hash>
void join_domains(
    BasicTranscript<Hash> &t,
    const std::vector<std::unique_ptr<BasicTranscript<Hash>>> &branches,
    uint64_t b = 0) {
  if (t.point_open())
    throw std::logic_error("transcript join: a challenge point is open");
  for (size_t d = 0; d < branches.size(); ++d) {
    branches[d]->close_open_point();
    uint8_t digest[Hash::kDigestSize];
    branches[d]->get(digest);
    const auto item = join_item(d, b, digest, sizeof(digest));
    t.write(item.data(), item.size());
    t.absorb_exhausted(branches[d]->exhausted());
  }
}

// The seal of the main transcript T over the domain fork's BRANCHES (seal
// steps 1-3), into OUT; the branches are (d, B).
template <class Hash>
void seal(BasicTranscript<Hash> &t,
          const std::vector<std::unique_ptr<BasicTranscript<Hash>>> &branches,
          uint8_t out[/*Hash::kDigestSize*/], uint64_t b = 0) {
  join_domains(t, branches, b);
  t.write(reinterpret_cast<const uint8_t *>(kSealLabel),
          std::strlen(kSealLabel));
  t.get(out);
}

}  // namespace proofs::gordiehowe::fork

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TRANSCRIPT_FORK_H_
