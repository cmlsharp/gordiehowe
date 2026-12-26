// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// GordieHowe: the layout of a compiled system's serialized proof, from the
// compiled system alone (BasicCompiledSystem::proof_layout, system.h): the
// public structure a caller needs to take proofs apart without replaying
// them, such as a circuit that aggregates many proofs of one system. It is
// proof_bytes.h's breakdown before any proof: the components whose length
// the system fixes, exactly, and the shape of the two that vary with the
// proof, the opened columns' run coding and the Merkle path's digests.
//
// A proof is, in order (BasicPrepared::prove): the seed; the ground
// phases' nonces, phase by phase; the late values' messages, phase by
// phase; each domain's section (its batches' messages,
// its link's messages and its link circuit's sumcheck messages where it
// has them, then its ZkProof: zk/zk_proof.h's ZkProofLayout); and the seal
// of a system that has one.
//
// locate() walks a proof's structural words, the run lengths and the path
// counts, under the reader's rules, and returns where every part lies. It
// decodes no field element and checks nothing else: whether the proof is
// accepted is the verifier's question.
//
// A proof may travel with some domains' path digests removed, their digest
// counts kept (strip_paths): a caller that authenticates those openings
// itself, from the leaves and positions the verifier's trace records
// (verifier_trace.h, MerkleCheck::kDefer), needs no digest in the proof.
// fill_paths gives the reader such a proof back with zero digests in
// place of the removed ones. The digests enter no transcript, so the
// verifier replays the filled proof exactly as the original up to the
// deferred Merkle checks.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_PROOF_LAYOUT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_PROOF_LAYOUT_H_

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <vector>

#include "gordiehowe/proof_bytes.h"
#include "util/serialization.h"
#include "zk/zk_proof.h"

namespace proofs::gordiehowe {

// One domain's section.
struct DomainProofLayout {
  // The domain's name.
  std::string name;
  // The bytes of its batches' messages, its link's messages and its link
  // circuit's sumcheck messages (DomainProofBytes).
  size_t batch = 0, link = 0, link_gkr = 0;
  // Its ZkProof.
  ZkProofLayout zk;

  // The bytes of the section before its first column run.
  size_t prefix() const { return batch + link + link_gkr + zk.prefix(); }
};

// One run of a domain's opened columns in a proof (zk/zk_proof.h's
// ColumnRuns): its 4-byte length word at WORD, its COUNT elements from
// OFFSET, ELEMENT_BYTES each, and whether they are subfield elements.
struct ColumnRunAt {
  size_t word = 0, offset = 0, count = 0, element_bytes = 0;
  bool subfield = false;
};

// Where a domain's section lies in a proof: from START, its first column
// run's length word at COLUMNS, the runs, the path's digest count at
// PATH_COUNT (DIGESTS), its first digest at PATH, and the section's end
// (exclusive) at END (PATH itself in a proof without the domain's digests,
// strip_paths).
struct DomainSectionAt {
  size_t start = 0, columns = 0, path_count = 0, path = 0, end = 0;
  size_t digests = 0;
  std::vector<ColumnRunAt> runs;
};

// Where a proof's parts lie: the late values' messages from LATE, the
// domains' sections, and the seal at SEAL (the proof's length when the
// system has none).
struct ProofSectionsAt {
  size_t late = 0, seal = 0;
  std::vector<DomainSectionAt> domains;
};

struct ProofLayout {
  // The seed's bytes.
  size_t seed = 0;
  // The nonce of phase k's grind at index k, as ProofBytes::grind.
  std::vector<size_t> grind;
  // The late values' messages of phase k at index k (index 0 stays 0), as
  // ProofBytes::late.
  std::vector<size_t> late;
  // The domains' sections, in domain order.
  std::vector<DomainProofLayout> domains;
  // The seal's bytes (0 in a system without one).
  size_t seal = 0;
  // How the verifier takes the opened columns' runs.
  ColumnCoding coding = ColumnCoding::kPublished;

  size_t grind_total() const {
    size_t n = 0;
    for (size_t x : grind) n += x;
    return n;
  }
  size_t late_total() const {
    size_t n = 0;
    for (size_t x : late) n += x;
    return n;
  }

  // Whether the breakdown PB of a proof (ProveOptions::proof_bytes) is one
  // this layout admits: every fixed component as the layout has it, the
  // opened columns' elements and run words consistent with their count and
  // widths, and the path's digests within the bounds.
  bool admits(const ProofBytes &pb) const {
    if (pb.seed != seed || pb.grind != grind || pb.late != late ||
        pb.seal != seal ||
        pb.domains.size() != domains.size() || pb.bytes != pb.total())
      return false;
    for (size_t d = 0; d < domains.size(); ++d) {
      const DomainProofLayout &l = domains[d];
      const DomainProofBytes &b = pb.domains[d];
      const ZkProofBytes &f = l.zk.fixed, &z = b.zk;
      if (b.name != l.name || b.batch != l.batch || b.link != l.link ||
          b.link_gkr != l.link_gkr || z.root != f.root ||
          z.sumcheck != f.sumcheck || z.packed_m != f.packed_m ||
          z.extension_m != f.extension_m || z.y_ldt != f.y_ldt ||
          z.y_dot != f.y_dot || z.y_quad_0 != f.y_quad_0 ||
          z.y_quad_2 != f.y_quad_2 || z.grind != f.grind ||
          z.nonces != f.nonces ||
          z.path_count != f.path_count)
        return false;
      if (!columns_fit(l.zk, z.columns) || z.column_runs % 4 != 0 ||
          (l.zk.elements() > 0) != (z.column_runs > 0))
        return false;
      if (l.zk.digest_bytes == 0 || z.path % l.zk.digest_bytes != 0)
        return false;
      const size_t digests = z.path / l.zk.digest_bytes;
      if (digests < l.zk.min_digests || digests > l.zk.max_digests)
        return false;
    }
    return true;
  }

  // Where PROOF's parts lie (ProofSectionsAt), when its structural words
  // follow the reader's rules: each domain's runs as ColumnRuns::read takes
  // them under CODING (lengths at most the cap and within the columns'
  // elements, and under kCanonical no empty run but the first or one after
  // a run of the cap), its digest count within the bounds, every part
  // within PROOF, and nothing after the seal. None otherwise.
  // WITHOUT_PATHS, when given (one entry per domain), marks the domains
  // whose path digests PROOF leaves out (strip_paths): their digest count
  // is read and bounded as the others', and no digest follows it.
  std::optional<ProofSectionsAt> locate(
      std::span<const uint8_t> proof,
      const std::vector<bool> &without_paths = {}) const {
    if (!without_paths.empty() && without_paths.size() != domains.size())
      return std::nullopt;
    ProofSectionsAt at;
    size_t cursor = 0;
    auto skip = [&](size_t n) {
      if (n > proof.size() - cursor) return false;
      cursor += n;
      return true;
    };
    auto word = [&](size_t &w) {
      if (!skip(4)) return false;
      w = u32_of_le(proof.data() + cursor - 4);
      return true;
    };
    if (!skip(seed) || !skip(grind_total())) return std::nullopt;
    at.late = cursor;
    if (!skip(late_total())) return std::nullopt;
    for (size_t d = 0; d < domains.size(); ++d) {
      const DomainProofLayout &l = domains[d];
      const ZkProofLayout &z = l.zk;
      const bool stripped = !without_paths.empty() && without_paths[d];
      DomainSectionAt s;
      s.start = cursor;
      if (!skip(l.prefix())) return std::nullopt;
      s.columns = cursor;
      const size_t n = z.elements();
      size_t ci = 0, prev = 0;
      bool subfield = false, first = true;
      while (ci < n) {
        ColumnRunAt r;
        r.word = cursor;
        size_t len = 0;
        if (!word(len)) return std::nullopt;
        if (len > z.max_run || len > n - ci) return std::nullopt;
        if (coding == ColumnCoding::kCanonical && len == 0 && !first &&
            prev != z.max_run)
          return std::nullopt;
        r.offset = cursor;
        r.count = len;
        r.subfield = subfield;
        r.element_bytes = subfield ? z.subfield_bytes : z.full_bytes;
        if (len > (proof.size() - cursor) / r.element_bytes ||
            !skip(len * r.element_bytes))
          return std::nullopt;
        s.runs.push_back(r);
        ci += len;
        subfield = !subfield;
        first = false;
        prev = len;
      }
      s.path_count = cursor;
      if (!word(s.digests) || s.digests < z.min_digests ||
          s.digests > z.max_digests)
        return std::nullopt;
      s.path = cursor;
      if (!stripped &&
          (s.digests > (proof.size() - cursor) / z.digest_bytes ||
           !skip(s.digests * z.digest_bytes)))
        return std::nullopt;
      s.end = cursor;
      at.domains.push_back(std::move(s));
    }
    at.seal = cursor;
    if (!skip(seal) || cursor != proof.size()) return std::nullopt;
    return at;
  }

  // PROOF without the path digests of the domains WITHOUT_PATHS marks (one
  // entry per domain), each digest count kept, and the removed digests in
  // proof order in REMOVED when given. None when PROOF does not follow the
  // layout (locate).
  std::optional<std::vector<uint8_t>> strip_paths(
      std::span<const uint8_t> proof, const std::vector<bool> &without_paths,
      std::vector<uint8_t> *removed = nullptr) const {
    const auto at = locate(proof);
    if (!at || without_paths.size() != domains.size()) return std::nullopt;
    std::vector<uint8_t> out;
    out.reserve(proof.size());
    size_t first = 0;
    for (size_t d = 0; d < domains.size(); ++d) {
      if (!without_paths[d]) continue;
      const DomainSectionAt &s = at->domains[d];
      out.insert(out.end(), proof.begin() + first, proof.begin() + s.path);
      if (removed != nullptr)
        removed->insert(removed->end(), proof.begin() + s.path,
                        proof.begin() + s.end);
      first = s.end;
    }
    out.insert(out.end(), proof.begin() + first, proof.end());
    return out;
  }

  // STRIPPED (strip_paths, with WITHOUT_PATHS) with each removed digest
  // back as zero bytes: a proof the reader takes, whose deferred openings
  // (MerkleCheck::kDefer) the caller authenticates. None when STRIPPED
  // does not follow the layout.
  std::optional<std::vector<uint8_t>> fill_paths(
      std::span<const uint8_t> stripped,
      const std::vector<bool> &without_paths) const {
    if (without_paths.size() != domains.size()) return std::nullopt;
    const auto at = locate(stripped, without_paths);
    if (!at) return std::nullopt;
    std::vector<uint8_t> out;
    size_t first = 0;
    for (size_t d = 0; d < domains.size(); ++d) {
      if (!without_paths[d]) continue;
      const DomainSectionAt &s = at->domains[d];
      out.insert(out.end(), stripped.begin() + first,
                 stripped.begin() + s.path);
      out.insert(out.end(), s.digests * domains[d].zk.digest_bytes, 0);
      first = s.end;
    }
    out.insert(out.end(), stripped.begin() + first, stripped.end());
    return out;
  }

 private:
  // Whether BYTES is the elements' bytes of some split of the opened
  // columns' elements between the full field and the subfield.
  static bool columns_fit(const ZkProofLayout &z, size_t bytes) {
    const size_t n = z.elements();
    const size_t lo = std::min(z.full_bytes, z.subfield_bytes);
    const size_t hi = std::max(z.full_bytes, z.subfield_bytes);
    if (bytes < n * lo || bytes > n * hi) return false;
    if (hi == lo) return bytes == n * lo;
    return (bytes - n * lo) % (hi - lo) == 0;
  }
};

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_PROOF_LAYOUT_H_
