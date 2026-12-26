// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: a compiled system's proof layout (proof_layout.h) and a
// verification's trace (verifier_trace.h), on the proof-format systems of
// one, two and three domains (gordiehowe_proof_format_test.h) at the V2
// parameters (SHA-256 and SHA-384) and at the ROM set.
//   Layout   the layout admits the proof's measured breakdown
//            (ProofBytes); located in the proof, every domain's section,
//            first run, path count and path lie where the breakdown puts
//            them, the runs hold the opened columns' elements, and the
//            layout's column count, salt and element sizes are the plan's;
//            refused by locate: the proof cut short or extended, a run
//            length or a path count changed, a path count below the
//            opened columns.
//   Trace    verify with a trace that asks for every record and leaves the
//            Merkle check to the verifier gives verify's verdict on the
//            honest proof and on proofs with a byte changed in each part;
//            on the honest proof every traced domain records its Merkle
//            opening (which holds), its evaluation-test values, its opened
//            columns' values at the opening's positions (at V2, every
//            domain runs the evaluation test and records the batch's
//            point; at ROM none), and with SHA-256
//            the GKR preamble's zero run, whose digest replays from the
//            run alone; with SHA-384 no run.
//   Defer    under MerkleCheck::kDefer a proof with a changed path digest
//            passes the replay, and exactly the changed domain's opening
//            fails to hold; the honest proof's openings hold.
//   Paths    for each set of domains, the proof without their path digests
//            (strip_paths) is the proof less exactly those bytes, which it
//            returns in order; locate takes it with the same marks, its
//            sections ending at the digest counts; filled again
//            (fill_paths), it is the proof with zero digests there, which
//            the deferred replay accepts with the honest openings' roots,
//            positions and leaves, whose original digests hold; marks that
//            do not match the proof are refused.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <type_traits>
#include <vector>

#include "gordiehowe/proof_layout.h"
#include "gordiehowe/single_hand_testing.h"
#include "gordiehowe/tests/gordiehowe_proof_format_test.h"
#include "gordiehowe/verifier_trace.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe {
namespace {

using format_testing::OneDomain;
using format_testing::Part;
using format_testing::part_named;
using format_testing::parts_of;
using format_testing::ThreeDomains;
using format_testing::TwoDomains;
using param_sets::ROMParams;
using param_sets::V2Params;
using param_sets::V2QParams;

// The bits in the system's cells: a multiple of both MAC widths.
constexpr size_t kBits = 512;

// A proof and its breakdown.
struct Proved {
  std::vector<uint8_t> proof;
  ProofBytes pb;
};
template <class M>
Proved prove(const M &m) {
  const auto prep = m.c->prepare({});
  SecureRandomEngine rng;
  typename M::Sys::ProveOptions opt;
  Proved out;
  opt.proof_bytes = &out.pb;
  out.proof = prep.prove(m.witness(), rng, opt);
  return out;
}

template <class M>
void check_layout(const M &m) {
  const auto &c = *m.c;
  const ProofLayout layout = c.proof_layout();
  const Proved p = prove(m);
  ASSERT_TRUE(c.prepare({}).verify(p.proof, nullptr, false));
  EXPECT_TRUE(layout.admits(p.pb)) << p.pb.line();
  ASSERT_EQ(layout.domains.size(), c.num_domains());
  EXPECT_EQ(layout.coding, c.canonical_columns() ? ColumnCoding::kCanonical
                                                 : ColumnCoding::kPublished);

  const std::vector<Part> parts = parts_of(p.pb);
  const auto at = layout.locate(p.proof);
  ASSERT_TRUE(at.has_value());
  EXPECT_EQ(at->late, p.pb.seed + p.pb.grind_total());
  EXPECT_EQ(at->seal, p.proof.size() - p.pb.seal);
  ASSERT_EQ(at->domains.size(), p.pb.domains.size());
  for (size_t d = 0; d < at->domains.size(); ++d) {
    const DomainSectionAt &s = at->domains[d];
    const DomainProofBytes &b = p.pb.domains[d];
    const DomainProofLayout &l = layout.domains[d];
    SCOPED_TRACE(b.name);
    EXPECT_EQ(l.name, b.name);
    EXPECT_EQ(s.start, part_named(parts, b.name + ".batch").offset);
    EXPECT_EQ(s.end - s.start, b.total());
    EXPECT_EQ(s.columns, part_named(parts, b.name + ".columns").offset);
    EXPECT_EQ(s.columns - s.start, l.prefix());
    EXPECT_EQ(s.path_count, part_named(parts, b.name + ".path_count").offset);
    EXPECT_EQ(s.path, part_named(parts, b.name + ".path").offset);
    EXPECT_EQ(s.digests * l.zk.digest_bytes, b.zk.path);
    // The runs: in order, alternating full-field and subfield from a
    // full-field run, holding the columns' elements.
    size_t elements = 0, runs = 0, bytes = 0, next = s.columns;
    for (size_t i = 0; i < s.runs.size(); ++i) {
      const ColumnRunAt &r = s.runs[i];
      EXPECT_EQ(r.word, next);
      EXPECT_EQ(r.offset, r.word + 4);
      EXPECT_EQ(r.subfield, i % 2 == 1);
      elements += r.count;
      runs += 4;
      bytes += r.count * r.element_bytes;
      next = r.offset + r.count * r.element_bytes;
    }
    EXPECT_EQ(next, s.path_count);
    EXPECT_EQ(elements, l.zk.elements());
    EXPECT_EQ(runs, b.zk.column_runs);
    EXPECT_EQ(bytes, b.zk.columns);
    // The layout's shape is the plan's.
    const DomainPlan plan = c.compiled_domain(d).plan();
    EXPECT_EQ(l.zk.opened, plan.t);
    EXPECT_EQ(l.zk.salt_bytes, plan.leaf_salt_bytes);
    EXPECT_EQ(l.zk.full_bytes, plan.field_bytes);
    EXPECT_GE(l.zk.max_digests, l.zk.min_digests);
    EXPECT_EQ(l.zk.min_digests, l.zk.opened);
    EXPECT_GT(l.zk.path_height, 0u);
    EXPECT_LE(size_t{1} << (l.zk.path_height - 1), l.zk.leaves);
  }

  // Refused: cut short, extended, a run length or path count changed.
  auto refused = [&](const std::vector<uint8_t> &bad) {
    return !layout.locate(bad).has_value();
  };
  {
    auto bad = p.proof;
    bad.pop_back();
    EXPECT_TRUE(refused(bad));
    bad = p.proof;
    bad.push_back(0);
    EXPECT_TRUE(refused(bad));
  }
  for (const DomainSectionAt &s : at->domains) {
    auto bad = p.proof;
    bad[s.runs.front().word] ^= 0x01;
    EXPECT_TRUE(refused(bad));
    bad = p.proof;
    bad[s.path_count] ^= 0x01;
    EXPECT_TRUE(refused(bad));
    bad = p.proof;
    for (size_t i = 0; i < 4; ++i) bad[s.path_count + i] = 0;
    EXPECT_TRUE(refused(bad));
  }
}

TEST(ProofLayout, OneDomainV2) { check_layout(OneDomain<V2Params>(kBits)); }
TEST(ProofLayout, TwoDomainsROM) { check_layout(TwoDomains<ROMParams>(kBits)); }
TEST(ProofLayout, TwoDomainsV2) { check_layout(TwoDomains<V2Params>(kBits)); }
TEST(ProofLayout, TwoDomainsV2Q) {
  check_layout(TwoDomains<V2QParams>(kBits));
}
TEST(ProofLayout, ThreeDomainsV2) {
  check_layout(ThreeDomains<V2Params>(kBits));
}

// A trace of every domain of C under MERKLE, asking for every record.
template <class C>
VerifierTrace<typename C::Hash> full_trace(const C &c, MerkleCheck merkle) {
  typename DomainTrace<typename C::Hash>::Options o;
  o.opening.merkle = merkle;
  o.opening.evaluation = o.opening.columns = o.opening.batch_seed = true;
  o.gkr_zero_run = true;
  std::vector<size_t> all;
  for (size_t d = 0; d < c.num_domains(); ++d) all.push_back(d);
  return VerifierTrace<typename C::Hash>(c.num_domains(), all, o);
}

// The verdict of PREP on PROOF, with TRACE when set (a parse failure may
// throw, a rejection).
template <class Prep, class Trace>
bool accepts(const Prep &prep, const std::vector<uint8_t> &proof,
             Trace *trace) {
  try {
    return trace == nullptr ? prep.verify(proof, nullptr, false)
                            : prep.verify(proof, *trace, false);
  } catch (const std::runtime_error &) {
    return false;
  }
}

// EVALUATION: whether M's domains run the evaluation test, whose records
// (and the batch's point) every domain then has.
template <class M>
void check_trace(const M &m, bool evaluation) {
  using Hash = typename M::Hash;
  const auto &c = *m.c;
  const auto prep = c.prepare({});
  const Proved p = prove(m);
  const std::vector<Part> parts = parts_of(p.pb);

  auto trace = full_trace(c, MerkleCheck::kDischarge);
  ASSERT_TRUE(accepts(prep, p.proof, &trace));
  EXPECT_TRUE(trace.discharged());
  for (size_t d = 0; d < c.num_domains(); ++d) {
    SCOPED_TRACE(p.pb.domains[d].name);
    const DomainTrace<Hash> &t = *trace.domains[d];
    const LigeroTrace<Hash> &o = t.opening;
    const DomainPlan plan = c.compiled_domain(d).plan();
    ASSERT_TRUE(o.merkle.has_value());
    EXPECT_TRUE(o.merkle->holds());
    EXPECT_EQ(o.merkle->positions.size(), plan.t);
    EXPECT_EQ(o.merkle->leaves.size(), plan.t);
    EXPECT_EQ(o.merkle->siblings.size() * Hash::kDigestSize,
              p.pb.domains[d].zk.path);
    EXPECT_EQ(plan.evaluation, evaluation);
    EXPECT_EQ(o.batch_seed.has_value(), evaluation);
    EXPECT_EQ(o.evaluation.has_value(), plan.evaluation);
    EXPECT_EQ(o.columns.has_value(), plan.evaluation);
    if (o.evaluation.has_value()) {
      EXPECT_EQ(o.evaluation->rho.size(), plan.field_bytes);
      EXPECT_EQ(o.evaluation->coefficients.size(),
                o.evaluation->targets.size());
      EXPECT_EQ(o.evaluation->point.size(), plan.eval_rounds * plan.field_bytes);
    }
    if (o.columns.has_value()) {
      EXPECT_EQ(o.columns->positions, o.merkle->positions);
      EXPECT_EQ(o.columns->r.size(), plan.t * plan.field_bytes);
      EXPECT_EQ(o.columns->fstar.size(), plan.t * plan.field_bytes);
    }
    if (o.batch_seed.has_value()) {
      EXPECT_EQ(o.batch_seed->key.size(), Hash::kDigestSize);
      EXPECT_EQ(o.batch_seed->seed,
                std::vector<uint8_t>(p.proof.begin(),
                                     p.proof.begin() + Hash::kDigestSize));
    }
    EXPECT_EQ(t.gkr_zero_run.has_value(), plan.gkr);
    if (t.gkr_zero_run.has_value()) {
      if constexpr (Hash::kDigestSize == 32) {
        ASSERT_TRUE(t.gkr_zero_run->run.has_value());
        EXPECT_EQ(t.gkr_zero_run->run->challenge_digest(),
                  t.gkr_zero_run->digest);
      } else {
        EXPECT_FALSE(t.gkr_zero_run->run.has_value());
      }
    }
  }

  // The same verdict with and without the trace, on proofs with a byte
  // changed in each part.
  for (const Part &q : parts) {
    if (q.length == 0) continue;
    for (const size_t at : {q.offset, q.offset + q.length - 1}) {
      auto bad = p.proof;
      bad[at] ^= 0x01;
      auto t = full_trace(c, MerkleCheck::kDischarge);
      EXPECT_EQ(accepts(prep, bad, &t),
                accepts(prep, bad, static_cast<VerifierTrace<Hash> *>(nullptr)))
          << q.name << " at " << at;
    }
  }

  // Deferred: the honest openings hold; a changed path digest of one
  // domain passes the replay and its opening alone fails.
  {
    auto t = full_trace(c, MerkleCheck::kDefer);
    ASSERT_TRUE(accepts(prep, p.proof, &t));
    EXPECT_FALSE(t.discharged());
    EXPECT_TRUE(t.deferred_hold());
  }
  for (size_t d = 0; d < c.num_domains(); ++d) {
    const Part &path = part_named(parts, p.pb.domains[d].name + ".path");
    ASSERT_GT(path.length, 0u);
    auto bad = p.proof;
    bad[path.offset + path.length / 2] ^= 0x10;
    EXPECT_FALSE(
        accepts(prep, bad, static_cast<VerifierTrace<Hash> *>(nullptr)));
    auto t = full_trace(c, MerkleCheck::kDefer);
    EXPECT_TRUE(accepts(prep, bad, &t)) << "domain " << d;
    EXPECT_FALSE(t.deferred_hold());
    for (size_t e = 0; e < c.num_domains(); ++e) {
      ASSERT_TRUE(t.domains[e]->opening.merkle.has_value());
      EXPECT_EQ(t.domains[e]->opening.merkle->holds(), e != d)
          << "domain " << d << ", opening " << e;
    }
  }
}

// Every set of M's domains: strip, locate, fill and replay (Paths above).
template <class M>
void check_paths(const M &m) {
  using Hash = typename M::Hash;
  const auto &c = *m.c;
  const auto prep = c.prepare({});
  const Proved p = prove(m);
  const ProofLayout layout = c.proof_layout();
  const auto at = layout.locate(p.proof);
  ASSERT_TRUE(at.has_value());
  auto honest = full_trace(c, MerkleCheck::kDischarge);
  ASSERT_TRUE(accepts(prep, p.proof, &honest));
  const size_t n = c.num_domains();
  for (size_t mask = 1; mask < (size_t{1} << n); ++mask) {
    SCOPED_TRACE(mask);
    std::vector<bool> without(n);
    std::vector<uint8_t> expected, removed_expected;
    size_t first = 0;
    for (size_t d = 0; d < n; ++d) {
      without[d] = (mask >> d) & 1;
      if (!without[d]) continue;
      const DomainSectionAt &s = at->domains[d];
      expected.insert(expected.end(), p.proof.begin() + first,
                      p.proof.begin() + s.path);
      removed_expected.insert(removed_expected.end(), p.proof.begin() + s.path,
                              p.proof.begin() + s.end);
      first = s.end;
    }
    expected.insert(expected.end(), p.proof.begin() + first, p.proof.end());
    std::vector<uint8_t> removed;
    const auto stripped = layout.strip_paths(p.proof, without, &removed);
    ASSERT_TRUE(stripped.has_value());
    EXPECT_EQ(*stripped, expected);
    EXPECT_EQ(removed, removed_expected);
    const auto sat = layout.locate(*stripped, without);
    ASSERT_TRUE(sat.has_value());
    for (size_t d = 0; d < n; ++d) {
      const DomainSectionAt &s = sat->domains[d];
      EXPECT_EQ(s.digests, at->domains[d].digests);
      EXPECT_EQ(s.end - s.path, without[d] ? 0 : at->domains[d].end - at->domains[d].path);
    }
    // The stripped proof does not parse unmarked, nor the proof marked.
    EXPECT_FALSE(layout.locate(*stripped).has_value());
    EXPECT_FALSE(layout.locate(p.proof, without).has_value());
    EXPECT_FALSE(layout.fill_paths(p.proof, without).has_value());
    EXPECT_FALSE(layout.fill_paths(*stripped, {}).has_value());
    const auto filled = layout.fill_paths(*stripped, without);
    ASSERT_TRUE(filled.has_value());
    auto zeroed = p.proof;
    for (size_t d = 0; d < n; ++d)
      if (without[d])
        std::fill(zeroed.begin() + at->domains[d].path,
                  zeroed.begin() + at->domains[d].end, 0);
    EXPECT_EQ(*filled, zeroed);
    auto t = full_trace(c, MerkleCheck::kDefer);
    ASSERT_TRUE(accepts(prep, *filled, &t));
    for (size_t d = 0; d < n; ++d) {
      const MerkleOpening<Hash> &got = *t.domains[d]->opening.merkle;
      const MerkleOpening<Hash> &want = *honest.domains[d]->opening.merkle;
      EXPECT_EQ(got.root, want.root);
      EXPECT_EQ(got.positions, want.positions);
      EXPECT_EQ(got.leaves, want.leaves);
      EXPECT_EQ(got.holds(), !without[d]);
      MerkleOpening<Hash> restored = got;
      restored.siblings = want.siblings;
      EXPECT_TRUE(restored.holds());
    }
  }
}

// Whether a domain of PLAN runs the GKR rounds a segment can carry
// (SingleHand::replay's cut: single-hand GKR over a 16-byte field).
bool rounds_segment(const DomainPlan &plan) {
  return plan.gkr && plan.single_hand && plan.field_bytes == 16;
}

// A trace of every domain of C asking CHECK of its responses (a domain
// with the evaluation test) and of its GKR rounds (rounds_segment).
template <class C>
VerifierTrace<typename C::Hash> segment_trace(const C &c, SegmentCheck check) {
  using Hash = typename C::Hash;
  VerifierTrace<Hash> t;
  t.domains.resize(c.num_domains());
  for (size_t d = 0; d < c.num_domains(); ++d) {
    const DomainPlan plan = c.compiled_domain(d).plan();
    typename DomainTrace<Hash>::Options o;
    if (plan.evaluation) o.opening.responses = check;
    if (rounds_segment(plan)) o.gkr_rounds = check;
    t.domains[d].emplace(o);
  }
  return t;
}

// The proof a caller deferring the GKR rounds R of the domain whose sum-
// check messages are PART replays (SingleHand::replay_issued): each round
// pair zero, each layer's d its replacement, each layer's masked pair with
// its first value zero but the last layer's.
std::vector<uint8_t> deferred_rounds_proof(std::vector<uint8_t> proof,
                                           const Part &part,
                                           const IssuedRounds &r) {
  using Point = IssuedRounds::Point;
  size_t at = part.offset;
  for (size_t j = 0; j < r.points.size(); ++j) {
    const Point &p = r.points[j];
    uint8_t *m = proof.data() + at;
    if (p.kind == Point::kPair) std::fill_n(m, 32, 0);
    if (p.kind == Point::kD)
      std::copy(p.replacement.begin(), p.replacement.end(), m);
    if (p.kind == Point::kMasked && j + 1 < r.points.size())
      std::fill_n(m, 16, 0);
    at += p.width();
  }
  check(at == part.offset + part.length,
        "a domain's GKR messages are its rounds' points");
  return proof;
}

// The responses H and E and the single-hand GKR rounds as SHA-256
// segments. Captured: the verdict is the untraced one, also on changed
// proofs, and every asked-for record exists. Deferred with the captured
// segments: accepted (the GKR messages as the caller replays them,
// deferred_rounds_proof), and not discharged. Deferred without them, or
// with a changed outgoing state or round head: rejected.
template <class M>
void check_segments(const M &m) {
  using Hash = typename M::Hash;
  static_assert(std::is_same_v<Hash, SHA256>);
  const auto &c = *m.c;
  const auto prep = c.prepare({});
  const Proved p = prove(m);

  auto captured = segment_trace(c, SegmentCheck::kCapture);
  ASSERT_TRUE(accepts(prep, p.proof, &captured));
  EXPECT_TRUE(captured.discharged());
  size_t responses = 0, rounds = 0;
  for (size_t d = 0; d < c.num_domains(); ++d) {
    SCOPED_TRACE(p.pb.domains[d].name);
    const DomainPlan plan = c.compiled_domain(d).plan();
    const DomainTrace<Hash> &t = *captured.domains[d];
    EXPECT_EQ(t.opening.responses.has_value(), plan.evaluation);
    if (t.opening.responses.has_value()) {
      ++responses;
      const auto &[h, e] = *t.opening.responses;
      // H has BLOCK + POLY_S elements, E has BLOCK.
      EXPECT_GE(h.bytes, e.bytes);
      EXPECT_GT(e.bytes, 0u);
      EXPECT_EQ(e.bytes % plan.field_bytes, 0u);
      EXPECT_FALSE(h.replay || e.replay);
    }
    EXPECT_EQ(t.gkr_rounds.has_value(), rounds_segment(plan));
    if (t.gkr_rounds.has_value()) {
      ++rounds;
      EXPECT_FALSE(t.gkr_rounds->points.empty());
      EXPECT_EQ(t.gkr_rounds->segment.bytes, t.gkr_rounds->payload.size());
    }
  }
  EXPECT_GT(responses, 0u);
  EXPECT_GT(rounds, 0u);

  for (const Part &q : parts_of(p.pb)) {
    if (q.length == 0) continue;
    auto bad = p.proof;
    bad[q.offset + q.length / 2] ^= 0x01;
    auto t = segment_trace(c, SegmentCheck::kCapture);
    EXPECT_EQ(accepts(prep, bad, &t),
              accepts(prep, bad, static_cast<VerifierTrace<Hash> *>(nullptr)))
        << q.name;
  }

  // The deferred proof and trace, with the captured segments as the
  // caller's.
  auto proof = p.proof;
  for (size_t d = 0; d < c.num_domains(); ++d)
    if (captured.domains[d]->gkr_rounds.has_value())
      proof = deferred_rounds_proof(
          proof, part_named(parts_of(p.pb), p.pb.domains[d].name + ".gkr"),
          *captured.domains[d]->gkr_rounds);
  const auto deferred = [&] {
    auto t = segment_trace(c, SegmentCheck::kDefer);
    for (size_t d = 0; d < c.num_domains(); ++d) {
      t.domains[d]->opening.responses = captured.domains[d]->opening.responses;
      t.domains[d]->gkr_rounds = captured.domains[d]->gkr_rounds;
    }
    return t;
  };
  {
    auto t = deferred();
    ASSERT_TRUE(accepts(prep, proof, &t));
    EXPECT_FALSE(t.discharged());
  }
  {
    auto t = segment_trace(c, SegmentCheck::kDefer);
    EXPECT_FALSE(accepts(prep, proof, &t));
  }
  for (size_t d = 0; d < c.num_domains(); ++d) {
    SCOPED_TRACE(p.pb.domains[d].name);
    if (captured.domains[d]->opening.responses.has_value()) {
      for (size_t i : {0, 1}) {
        auto t = deferred();
        (*t.domains[d]->opening.responses)[i].end[0] ^= 1;
        EXPECT_FALSE(accepts(prep, proof, &t)) << "response " << i;
      }
    }
    if (captured.domains[d]->gkr_rounds.has_value()) {
      auto t = deferred();
      t.domains[d]->gkr_rounds->segment.end[0] ^= 1;
      EXPECT_FALSE(accepts(prep, proof, &t));
      t = deferred();
      t.domains[d]->gkr_rounds->points.front().head[0] ^= 1;
      EXPECT_FALSE(accepts(prep, proof, &t));
    }
  }
}

TEST(ProofPaths, OneDomainV2) { check_paths(OneDomain<V2Params>(kBits)); }
TEST(ProofPaths, TwoDomainsV2) { check_paths(TwoDomains<V2Params>(kBits)); }
TEST(ProofPaths, ThreeDomainsROM) {
  check_paths(ThreeDomains<ROMParams>(kBits));
}
// Whether domain D of M's system has built the single-hand passes into the
// bound hand (single_hand_testing.h): D is over the field and encoder of
// M's domain H or, with two domains, of its domain A.
template <class M>
bool passes_built(const M &m, size_t d) {
  const auto &base = m.c->compiled_domain(d);
  std::optional<bool> built = single_hand_testing::prover_passes_built<
      typename M::HF, std::decay_t<decltype(m.env.rsh)>>(base);
  if constexpr (requires { typename M::AF; }) {
    if (!built.has_value())
      built = single_hand_testing::prover_passes_built<
          typename M::AF, std::decay_t<decltype(m.env.rsa.factory())>>(base);
  }
  EXPECT_TRUE(built.has_value()) << "domain " << d << " of neither H nor A";
  return built.value_or(false);
}

// A verifier builds no prover pass (SingleHand::Index::by_l) on the GKR
// rounds' segment path (SingleHand::replay_issued): with the rounds captured,
// and deferred with the captured segments, a system no prover ran on (MV)
// accepts the proof of its twin (MP) and no domain of it has built the pass,
// which the twin's proof did.
template <class M>
void check_segments_verifier_only(const M &mp, const M &mv) {
  using Hash = typename M::Hash;
  static_assert(std::is_same_v<Hash, SHA256>);
  const auto &c = *mv.c;
  const auto prep = c.prepare({});
  const Proved p = prove(mp);
  bool prover_built = false;
  for (size_t d = 0; d < mp.c->num_domains(); ++d)
    prover_built = passes_built(mp, d) || prover_built;
  EXPECT_TRUE(prover_built);

  auto captured = segment_trace(c, SegmentCheck::kCapture);
  ASSERT_TRUE(accepts(prep, p.proof, &captured));
  auto proof = p.proof;
  size_t rounds = 0;
  for (size_t d = 0; d < c.num_domains(); ++d) {
    if (!captured.domains[d]->gkr_rounds.has_value()) continue;
    ++rounds;
    proof = deferred_rounds_proof(
        proof, part_named(parts_of(p.pb), p.pb.domains[d].name + ".gkr"),
        *captured.domains[d]->gkr_rounds);
  }
  EXPECT_GT(rounds, 0u);
  auto t = segment_trace(c, SegmentCheck::kDefer);
  for (size_t d = 0; d < c.num_domains(); ++d) {
    t.domains[d]->opening.responses = captured.domains[d]->opening.responses;
    t.domains[d]->gkr_rounds = captured.domains[d]->gkr_rounds;
  }
  ASSERT_TRUE(accepts(prep, proof, &t));
  for (size_t d = 0; d < c.num_domains(); ++d)
    EXPECT_FALSE(passes_built(mv, d)) << "domain " << d;
}

TEST(VerifierTrace, SegmentsOneDomainV2) {
  check_segments(OneDomain<V2Params>(kBits));
}
TEST(VerifierTrace, SegmentsTwoDomainsV2) {
  check_segments(TwoDomains<V2Params>(kBits));
}

TEST(VerifierTrace, SegmentsVerifierOnlyOneDomainV2) {
  check_segments_verifier_only(OneDomain<V2Params>(kBits),
                               OneDomain<V2Params>(kBits));
}
TEST(VerifierTrace, SegmentsVerifierOnlyTwoDomainsV2) {
  check_segments_verifier_only(TwoDomains<V2Params>(kBits),
                               TwoDomains<V2Params>(kBits));
}
TEST(VerifierTrace, OneDomainV2) {
  check_trace(OneDomain<V2Params>(kBits), true);
}
TEST(VerifierTrace, TwoDomainsV2) {
  check_trace(TwoDomains<V2Params>(kBits), true);
}
TEST(VerifierTrace, TwoDomainsV2Q) {
  check_trace(TwoDomains<V2QParams>(kBits), true);
}
TEST(VerifierTrace, ThreeDomainsROM) {
  check_trace(ThreeDomains<ROMParams>(kBits), false);
}

}  // namespace
}  // namespace proofs::gordiehowe
