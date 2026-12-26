// Copyright 2026 Google LLC.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
// Modified 2026 by Chad Sharp and Paul Grubbs: hash-policy template parameter, packed and extension measurements in the proof, Ligero LDT repetitions, Merkle nonces, layout report, the serialized proof's bytes by component (ZkProofBytes), the opened columns' run coding as its own codec (ColumnRuns) with a canonical reader (ColumnCoding, its subfield test by parity checks over GF(2^k)) and a writer whose longest run the reader takes, the serialized layout of a proof's shape (ZkProofLayout)

#ifndef PRIVACY_PROOFS_ZK_LIB_ZK_ZK_PROOF_H_
#define PRIVACY_PROOFS_ZK_LIB_ZK_ZK_PROOF_H_

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <optional>
#include <vector>

#include "gf2k/subfield_parity.h"
#include "ligero/ligero_param.h"
#include "merkle/merkle_commitment.h"
#include "merkle/merkle_tree.h"
#include "sumcheck/circuit.h"
#include "sumcheck/circuit_id.h"
#include "sumcheck/single_hand.h"
#include "util/diagnostics.h"
#include "util/log.h"
#include "util/readbuffer.h"
#include "util/serialization.h"
#include "zk/zk_common.h"
#include "zk/zk_packed.h"

namespace proofs {

// The bytes of one serialized ZkProof by component, counted by
// ZkProof::write as it writes each one, so the components sum to the bytes
// written (total()).
struct ZkProofBytes {
  // The commitment's Merkle root.
  size_t root = 0;
  // The sumcheck's round polynomials and claims, every layer.
  size_t sumcheck = 0;
  // The stage measurements below the root (packed_m) and the root's
  // (extension_m).
  size_t packed_m = 0;
  size_t extension_m = 0;
  // The opening test's responses: the low-degree test's (every
  // repetition), the linear test's, and the quadratic test's two parts.
  size_t y_ldt = 0;
  size_t y_dot = 0;
  size_t y_quad_0 = 0;
  size_t y_quad_2 = 0;
  // The evaluation test's column-round nonce (LigeroMode::grind_bits).
  size_t grind = 0;
  // The opened leaves' salts (Merkle nonces).
  size_t nonces = 0;
  // The opened columns' elements, and the 4-byte lengths of their
  // full-field and subfield runs.
  size_t columns = 0;
  size_t column_runs = 0;
  // The compressed Merkle path's digests, and its 4-byte digest count.
  size_t path = 0;
  size_t path_count = 0;

  size_t total() const {
    return root + sumcheck + packed_m + extension_m + y_ldt + y_dot +
           y_quad_0 + y_quad_2 + grind + nonces + columns + column_runs + path +
           path_count;
  }
};

// The serialized layout of a ZkProof of one shape (ZkProof::layout), from
// the shape alone: FIXED holds the bytes of every component whose length
// the shape fixes (ZkProofBytes: all but the columns, their run lengths
// and the path's digests, which are 0 there), in the order ZkProof::write
// writes them; the rest varies with the proof within the bounds below.
struct ZkProofLayout {
  ZkProofBytes fixed;
  // The opened columns (ColumnRuns): OPENED columns of SENT_ROWS elements
  // each, OPENED * SENT_ROWS elements in runs of at most MAX_RUN, a
  // full-field element FULL_BYTES and a subfield element SUBFIELD_BYTES.
  // The runs are the bytes after the nonces (SALT_BYTES per opened column).
  size_t opened = 0, sent_rows = 0, full_bytes = 0, subfield_bytes = 0;
  size_t max_run = 0, salt_bytes = 0;
  // The Merkle path: a tree of LEAVES leaves (the code positions), whose
  // deepest leaf is PATH_HEIGHT levels below the root, and a 4-byte digest
  // count the reader takes in [MIN_DIGESTS, MAX_DIGESTS], DIGEST_BYTES
  // each.
  size_t leaves = 0, path_height = 0, digest_bytes = 0;
  size_t min_digests = 0, max_digests = 0;

  // The opened columns' elements.
  size_t elements() const { return opened * sent_rows; }
  // The bytes before the first column run: every fixed component but the
  // path count, which follows the runs.
  size_t prefix() const { return fixed.total() - fixed.path_count; }
};

// How a reader takes the run coding of the opened columns (ColumnRuns).
//   kPublished  any run lengths within the cap that sum to the columns'
//               elements: a run may be empty anywhere, and a full-field
//               run may hold subfield values, so one opening has many
//               accepted encodings. The reader of the ROM and QROM
//               parameter sets.
//   kCanonical  the writer's encoding of the decoded values and no other
//               (ColumnRuns::read).
enum class ColumnCoding { kPublished, kCanonical };

// The run-length coding of the opened columns' elements X[0, n): runs that
// alternate between full-field elements (Field::kBytes each) and subfield
// elements (Field::kSubFieldBytes each), the first run full-field, each a
// 4-byte little-endian length and then its elements. MAX_RUN is the
// largest length of a run.
//
// The writer's encoding, the canonical one: an element is in a subfield
// run iff F.in_subfield holds of it, and each run is the longest that its
// elements' kinds and MAX_RUN allow. So the first run is empty iff the
// first element is in the subfield, and a later run is empty only after a
// run of MAX_RUN elements whose kind the next element shares. No run
// follows the last element. Given the elements the encoding is unique:
// each element's kind fixes its run's kind, a run shorter than MAX_RUN ends
// where the kind changes, and a run of MAX_RUN elements is followed by the
// other kind's run, empty or not as the next element decides.
template <class Field> struct ColumnRuns {
  using Elt = typename Field::Elt;

  // Appends the encoding of X[0, n) to BUF. RUN_BYTES and ELT_BYTES, when
  // set, receive the bytes of the run lengths and of the elements.
  static void write(const Elt x[/*n*/], size_t n, const Field &F,
                    std::vector<uint8_t> &buf, size_t max_run,
                    size_t *run_bytes = nullptr, size_t *elt_bytes = nullptr) {
    size_t runs = 0, elts = 0;
    size_t ci = 0;
    bool subfield_run = false;
    while (ci < n) {
      size_t runlen = 0;
      while (ci + runlen < n && runlen < max_run &&
             F.in_subfield(x[ci + runlen]) == subfield_run) {
        ++runlen;
      }
      size_t g = runlen;
      for (size_t i = 0; i < 4; ++i) {
        buf.push_back(static_cast<uint8_t>(g & 0xff));
        g >>= 8;
      }
      runs += 4;
      for (size_t i = ci; i < ci + runlen; ++i) {
        if (subfield_run) {
          uint8_t tmp[Field::kSubFieldBytes];
          F.to_bytes_subfield(tmp, x[i]);
          buf.insert(buf.end(), tmp, tmp + Field::kSubFieldBytes);
          elts += Field::kSubFieldBytes;
        } else {
          uint8_t tmp[Field::kBytes];
          F.to_bytes_field(tmp, x[i]);
          buf.insert(buf.end(), tmp, tmp + Field::kBytes);
          elts += Field::kBytes;
        }
      }
      ci += runlen;
      subfield_run = !subfield_run;
    }
    if (run_bytes != nullptr) *run_bytes = runs;
    if (elt_bytes != nullptr) *elt_bytes = elts;
  }

  // Reads X[0, n) from BUF; false on underflow, on an element that does
  // not decode, on a run longer than MAX_RUN or past the last element,
  // and, under kCanonical, on any encoding but the writer's: an empty run
  // that is neither the first run nor the one after a run of MAX_RUN
  // elements, or a full-field run holding a subfield value. The canonical
  // reader tests every full-field element, nearly all of them outside the
  // subfield: over GF(2^k) by parity checks (gf2k/subfield_parity.h).
  static bool read(Elt x[/*n*/], size_t n, const Field &F, ReadBuffer &buf,
                   size_t max_run, ColumnCoding coding) {
    const bool canonical = coding == ColumnCoding::kCanonical;
    std::optional<SubfieldTest<Field>> in_subfield;
    if (canonical) in_subfield.emplace(F);
    size_t ci = 0;
    bool subfield_run = false;
    // The previous run's length; none before the first run.
    bool first = true;
    size_t prev = 0;
    while (ci < n) {
      if (!buf.have(4))
        return false;
      /* untrusted size input */
      size_t runlen = u32_of_le(buf.next(4));
      if (runlen > max_run || ci + runlen > n)
        return false;
      if (canonical && runlen == 0 && !first && prev != max_run)
        return false;
      if (subfield_run) {
        if (!buf.have(runlen * Field::kSubFieldBytes))
          return false;
        for (size_t i = ci; i < ci + runlen; ++i) {
          auto v = F.of_bytes_subfield(buf.next(Field::kSubFieldBytes));
          if (v) {
            x[i] = v.value();
          } else {
            return false;
          }
        }
      } else {
        if (!buf.have(runlen * Field::kBytes))
          return false;
        for (size_t i = ci; i < ci + runlen; ++i) {
          auto v = F.of_bytes_field(buf.next(Field::kBytes));
          if (v) {
            // A subfield value belongs in a subfield run.
            if (canonical && (*in_subfield)(v.value()))
              return false;
            x[i] = v.value();
          } else {
            return false;
          }
        }
      }
      ci += runlen;
      subfield_run = !subfield_run;
      first = false;
      prev = runlen;
    }
    return true;
  }
};

// ZkProof class handles proof serialization.
//
// We expect circuits to be created and stored locally by the prover and
// verifier respectively, and thus the circuit representations are trusted and
// are assumed to contain parameters that do not induce arithmetic overflows.
// For example, we assume that values like c.logw and c.logc are smaller than
// 2^24 and therefore do not cause any overflows (even on 32b machines) in the
// range/length calculations that are performed during serialization.
//
// An earlier experiment implemented the IO methods using protobuf parsing.
// Despite applying techniques like arena allocation, those methods required
// an order of magnitude more time.
// Hash is the protocol hash policy (util/crypto.h): it sizes the commitment
// root, the Merkle nonces and the path digests.
template <class Field, class Hash = UpstreamHash> struct ZkProof {
public:
  using Digest = BasicDigest<Hash>;
  using MerkleNonce = BasicMerkleNonce<Hash>;

  const Circuit<Field> &c;
  Proof<Field> proof;
  LigeroParam<Field, Hash> param;
  LigeroCommitment<Field, Hash> com;
  LigeroProof<Field, Hash> com_proof;

  // Masked Frobenius forms M_k of a circuit with packed bits
  // (zk/zk_packed.h); empty otherwise.
  std::vector<typename Field::Elt> packed_m;
  std::vector<typename Field::Elt> extension_m;

  // The messages of the single-hand sumcheck (sumcheck/single_hand.h), when
  // the proof runs it (use_single_hand): they are the proof's sumcheck
  // part, and PROOF is unused.
  bool single = false;
  std::vector<typename Field::Elt> single_hand;
  void use_single_hand() {
    single = true;
    single_hand.assign(SingleHand<Field>::message_size(c),
                       typename Field::Elt{});
  }

  // Run lengths stay below 2^25, in order to prevent overflow issues on 32b
  // machines when performing length calculations during serialization: the
  // reader rejects a run of kMaxRunLen elements or more, and the writer's
  // longest run is kMaxRun = kMaxRunLen - 1 elements.
  constexpr static size_t kMaxRunLen = (1 << 25);
  constexpr static size_t kMaxRun = kMaxRunLen - 1;

  constexpr static size_t kMaxNumDigests = (1 << 25);

  typedef typename Field::Elt Elt;

  explicit ZkProof(const Circuit<Field> &c, size_t rate, size_t req)
      : ZkProof(c, rate, req, /*block_enc=*/0) {}

  // BLOCK_ENC = 0 searches powers of two.  MODE: the Ligero options
  // (LigeroMode).
  explicit ZkProof(const Circuit<Field> &c, size_t rate, size_t req,
                   size_t block_enc, LigeroMode mode = {})
      : c(c), proof(c.nl),
        param(ZkCommon<Field>::template make_param<Hash>(c, rate, req,
                                                         block_enc, mode)),
        com_proof(&param), packed_m(num_packed_m(c)),
        extension_m(ZkCommon<Field>::extension_packed(c)
                        ? ExtensionTraits<Field>::degree
                        : 0) {
    report_layout();
  }

  // A proof whose layout the caller fixes (gordiehowe/tree_zk.h): its
  // Ligero parameters and the numbers of stage measurements, serialized as
  // packed_m then extension_m.
  explicit ZkProof(const Circuit<Field> &c,
                   const LigeroParam<Field, Hash> &p, size_t n_packed_m,
                   size_t n_extension_m)
      : c(c), proof(c.nl), param(p), com_proof(&param),
        packed_m(n_packed_m), extension_m(n_extension_m) {
    report_layout();
  }

  // The serialized layout (ZkProofLayout) of a proof of circuit C under
  // the Ligero parameters P with N_PACKED_M and N_EXTENSION_M stage
  // measurements, and with the single-hand sumcheck iff SINGLE
  // (use_single_hand): what write writes and read takes, from the shape
  // alone.
  static ZkProofLayout layout(const Circuit<Field> &c,
                              const LigeroParam<Field, Hash> &p,
                              size_t n_packed_m, size_t n_extension_m,
                              bool single) {
    ZkProofLayout l;
    ZkProofBytes &b = l.fixed;
    b.root = Digest::kLength;
    // As read_sc_proof: per layer and round the round polynomial's values
    // but p(1), for both hands, then the layer's two claims.
    size_t sc = 0;
    if (single) {
      sc = SingleHand<Field>::message_size(c);
    } else {
      for (size_t i = 0; i < c.nl; ++i) sc += c.l[i].logw * (3 - 1) * 2 + 2;
    }
    b.sumcheck = sc * Field::kBytes;
    b.packed_m = n_packed_m * Field::kBytes;
    b.extension_m = n_extension_m * Field::kBytes;
    b.y_ldt = p.mode.ldt_reps * p.ny_ldt * Field::kBytes;
    b.y_dot = p.ny_dot * Field::kBytes;
    b.y_quad_0 = p.ny_quad_0 * Field::kBytes;
    b.y_quad_2 = p.ny_quad_2 * Field::kBytes;
    b.grind = p.grind_nonce_bytes();
    b.nonces = p.nreq * p.salt_bytes();
    b.path_count = 4;
    l.opened = p.nreq;
    l.sent_rows = p.sent_rows();
    l.full_bytes = Field::kBytes;
    l.subfield_bytes = Field::kSubFieldBytes;
    l.max_run = kMaxRun;
    l.salt_bytes = p.salt_bytes();
    l.leaves = p.block_enc - p.dblock;
    // merkle_tree_len counts the root too.
    l.path_height = p.mc_pathlen - 1;
    l.digest_bytes = Digest::kLength;
    // As read_com_proof's bounds on the digest count.
    l.min_digests = p.nreq;
    l.max_digests = std::min(p.nreq * p.mc_pathlen, kMaxNumDigests - 1);
    return l;
  }
  static size_t num_packed_m(const Circuit<Field> &c) {
    if constexpr (Field::kCharacteristicTwo) {
      if (ZkCommon<Field>::packed(c))
        return PackedLayout<Field>::kPack;
    }
    return 0;
  }

  // The ligero_layout switch (util/diagnostics.h) prints the commitment
  // layout as a PQ_LIGERO line, so that the report benchmark can evaluate the
  // round-by-round knowledge error of Longfellow's security analysis (eq. 2),
  // which is stated in terms of block_enc, the rate, the number of opened
  // columns and the field size.
  void report_layout() const {
    if (!diagnostics::options().ligero_layout)
      return;
    std::printf(
        "PQ_LIGERO nw=%zu nq=%zu block=%zu block_enc=%zu nrow=%zu rate=%zu "
        "nreq=%zu ser_bits=%zu",
        param.nw, param.nq, param.block, param.block_enc, param.nrow,
        param.rateinv, param.nreq, Field::kBits);
    if constexpr (circuit_id_detail::HasFieldId<Field>::value)
      std::printf(" field_q=%llu field_degree=%llu",
                  static_cast<unsigned long long>(Field::kProtocolFieldId[0]),
                  static_cast<unsigned long long>(Field::kProtocolFieldId[1]));
    std::printf(" query_domain=%zu bit_packing=%d extension_packing=%d\n",
                param.block_ext, !packed_m.empty(), !extension_m.empty());
    std::fflush(stdout);
  }

  // Maximum size of the proof in bytes. The actual size will be smaller
  // because the Merkle proof is batched.
  size_t size() const {
    return Digest::kLength +

           proof.size() * Field::kBytes +
           (packed_m.size() + extension_m.size()) * Field::kBytes +

           com_proof.block * (com_proof.ldt_reps + 1) * Field::kBytes +
           com_proof.nreq * param.sent_rows() * Field::kBytes +
           com_proof.nreq * param.salt_bytes() +
           com_proof.nreq * com_proof.mc_pathlen * Digest::kLength;
  }

  // PARTS, when set, receives the bytes written by component.
  void write(std::vector<uint8_t> &buf, const Field &F,
             ZkProofBytes *parts = nullptr) const {
    ZkProofBytes b;
    size_t s0 = buf.size();
    write_com(com, buf, F);
    size_t s1 = buf.size();
    b.root = s1 - s0;
    write_sc_proof(proof, buf, F);
    b.sumcheck = buf.size() - s1;
    for (const auto &m : packed_m) {
      write_elt(m, buf, F);
    }
    b.packed_m = packed_m.size() * Field::kBytes;
    for (const auto &m : extension_m)
      write_elt(m, buf, F);
    b.extension_m = extension_m.size() * Field::kBytes;
    size_t s2 = buf.size();
    write_com_proof(com_proof, buf, F, &b);
    size_t s3 = buf.size();
    check(b.total() == s3 - s0, "ZkProof::write: the components' bytes");
    if (parts != nullptr)
      *parts = b;
    log(INFO,
        "com:%zu, sc:%zu, com_proof:%zu [%zu el, %zu el, %zu d in %zu "
        "rows]: %zub",
        s1 - s0, s2 - s1, s3 - s2, (com_proof.ldt_reps + 1) * com_proof.block,
        com_proof.nreq * com_proof.nrow, com_proof.merkle.path.size(),
        com_proof.nrow, s3 - s0);
  }

  // The read function returns false on error or underflow. CODING: how
  // the opened columns' runs are taken (ColumnCoding).
  bool read(ReadBuffer &buf, const Field &F,
            ColumnCoding coding = ColumnCoding::kPublished) {
    if (!read_com(com, buf, F))
      return false;
    if (!read_sc_proof(proof, buf, F))
      return false;
    if (!buf.have(packed_m.size() * Field::kBytes))
      return false;
    for (auto &m : packed_m) {
      auto v = read_elt(buf, F);
      if (!v)
        return false;
      m = v.value();
    }
    if (!buf.have(extension_m.size() * Field::kBytes))
      return false;
    for (auto &m : extension_m) {
      auto v = read_elt(buf, F);
      if (!v)
        return false;
      m = v.value();
    }
    if (!read_com_proof(com_proof, buf, F, coding))
      return false;
    return true;
  }

  void write_sc_proof(const Proof<Field> &pr, std::vector<uint8_t> &buf,
                      const Field &F) const {
    check(c.logc == 0, "cannot write sc proof with logc != 0");
    if (single) {
      check(single_hand.size() == SingleHand<Field>::message_size(c),
            "single-hand sumcheck messages");
      for (const auto &m : single_hand) write_elt(m, buf, F);
      return;
    }
    for (size_t i = 0; i < pr.l.size(); ++i) {
      for (size_t wi = 0; wi < c.l[i].logw; ++wi) {
        for (size_t k = 0; k < 3; ++k) {
          // Optimization: do not send p(1) as it is implied by constraints.
          if (k != 1) {
            write_elt(pr.l[i].hp[0][wi].t_[k], buf, F);
            write_elt(pr.l[i].hp[1][wi].t_[k], buf, F);
          }
        }
      }
      write_elt(pr.l[i].wc[0], buf, F);
      write_elt(pr.l[i].wc[1], buf, F);
    }
  }

  void write_com(const LigeroCommitment<Field, Hash> &com0,
                 std::vector<uint8_t> &buf, const Field &F) const {
    buf.insert(buf.end(), com0.root.data, com0.root.data + Digest::kLength);
  }

  // PARTS, when set, receives the bytes of each component written here
  // (its other components are left as they are).
  void write_com_proof(const LigeroProof<Field, Hash> &pr,
                       std::vector<uint8_t> &buf, const Field &F,
                       ZkProofBytes *parts = nullptr) const {
    ZkProofBytes b;
    size_t mark = buf.size();
    // The bytes written since the last call.
    auto since = [&]() {
      const size_t n = buf.size() - mark;
      mark = buf.size();
      return n;
    };
    // the low-degree responses, repetition-major
    for (size_t i = 0; i < pr.y_ldt.size(); ++i) {
      write_elt(pr.y_ldt[i], buf, F);
    }
    b.y_ldt = since();
    // The other responses, of the parameters' lengths (LigeroProof): the
    // linear test's and the quadratic test's two parts, or the polynomial
    // opening test's Z and nothing.
    for (size_t i = 0; i < pr.y_dot.size(); ++i) {
      write_elt(pr.y_dot[i], buf, F);
    }
    b.y_dot = since();
    for (size_t i = 0; i < pr.y_quad_0.size(); ++i) {
      write_elt(pr.y_quad_0[i], buf, F);
    }
    b.y_quad_0 = since();
    for (size_t i = 0; i < pr.y_quad_2.size(); ++i) {
      write_elt(pr.y_quad_2[i], buf, F);
    }
    b.y_quad_2 = since();

    // The column round's nonce (none without a grind).
    check(pr.grind_nonce.size() == param.grind_nonce_bytes(),
          "ZkProof::write_com_proof: the column round's nonce");
    buf.insert(buf.end(), pr.grind_nonce.begin(), pr.grind_nonce.end());
    b.grind = since();

    // write all the Merkle nonces
    for (size_t i = 0; i < pr.nreq; ++i) {
      write_nonce(pr.merkle.nonce[i], buf);
    }
    b.nonces = since();

    // The format of the opened rows consists of a run of full-field elements,
    // then a run of base-field elements, and finally a run of full-field
    // elements.  To compress, we employ a run-length encoding approach
    // (ColumnRuns).
    // The rows whose entries the verifier computes (LigeroParam::
    // solved_rows, the first rows of the tableau) are left out.
    ColumnRuns<Field>::write(&pr.req[param.solved_rows() * pr.nreq],
                             pr.nreq * param.sent_rows(), F, buf, kMaxRun,
                             &b.column_runs, &b.columns);
    check(b.column_runs + b.columns == since(),
          "ZkProof::write_com_proof: the opened columns' bytes");

    write_size(pr.merkle.path.size(), buf);
    b.path_count = since();
    for (size_t i = 0; i < pr.merkle.path.size(); ++i) {
      write_digest(pr.merkle.path[i], buf);
    }
    b.path = since();
    if (parts != nullptr) {
      parts->y_ldt = b.y_ldt;
      parts->y_dot = b.y_dot;
      parts->y_quad_0 = b.y_quad_0;
      parts->y_quad_2 = b.y_quad_2;
      parts->grind = b.grind;
      parts->nonces = b.nonces;
      parts->columns = b.columns;
      parts->column_runs = b.column_runs;
      parts->path = b.path;
      parts->path_count = b.path_count;
    }
  }

private:
  void write_elt(const Elt &x, std::vector<uint8_t> &buf,
                 const Field &F) const {
    uint8_t tmp[Field::kBytes];
    F.to_bytes_field(tmp, x);
    buf.insert(buf.end(), tmp, tmp + Field::kBytes);
  }

  void write_digest(const Digest &x, std::vector<uint8_t> &buf) const {
    buf.insert(buf.end(), x.data, x.data + Digest::kLength);
  }

  // A nonce is written at the commitment's salt length
  // (LigeroParam::salt_bytes).
  void write_nonce(const MerkleNonce &x, std::vector<uint8_t> &buf) const {
    buf.insert(buf.end(), x.bytes, x.bytes + param.salt_bytes());
  }

  // Assumption is that all of the sizes of arrays that are part of proofs
  // fit into 4 bytes, and can thus work on 32-b machines.
  void write_size(size_t g, std::vector<uint8_t> &buf) const {
    for (size_t i = 0; i < 4; ++i) {
      buf.push_back(static_cast<uint8_t>(g & 0xff));
      g >>= 8;
    }
  }

  bool read_sc_proof(Proof<Field> &pr, ReadBuffer &buf, const Field &F) {
    if (c.logc != 0)
      return false;
    if (single) {
      if (!buf.have(single_hand.size() * Field::kBytes))
        return false;
      for (auto &m : single_hand) {
        auto v = read_elt(buf, F);
        if (!v)
          return false;
        m = v.value();
      }
      return true;
    }
    for (size_t i = 0; i < pr.l.size(); ++i) {
      size_t needed = (c.l[i].logw * (3 - 1) * 2 + 2) * Field::kBytes;
      if (!buf.have(needed))
        return false;
      for (size_t wi = 0; wi < c.l[i].logw; ++wi) {
        for (size_t k = 0; k < 3; ++k) {
          // Optimization: the p(1) value was not sent.
          if (k != 1) {
            for (size_t hi = 0; hi < 2; ++hi) {
              auto v = read_elt(buf, F);
              if (v) {
                pr.l[i].hp[hi][wi].t_[k] = v.value();
              } else {
                return false;
              }
            }
          } else {
            pr.l[i].hp[0][wi].t_[k] = F.zero();
            pr.l[i].hp[1][wi].t_[k] = F.zero();
          }
        }
      }
      for (size_t wi = 0; wi < 2; ++wi) {
        auto v = read_elt(buf, F);
        if (v) {
          pr.l[i].wc[wi] = v.value();
        } else {
          return false;
        }
      }
    }
    return true;
  }

public:
  // PCS-only parsing for experimental reductions with their own transcript.
  bool read_com(LigeroCommitment<Field, Hash> &com0, ReadBuffer &buf,
                const Field &F) {
    if (!buf.have(Digest::kLength))
      return false;
    read_digest(buf, com0.root);
    return true;
  }

  bool read_com_proof(LigeroProof<Field, Hash> &pr, ReadBuffer &buf,
                      const Field &F,
                      ColumnCoding coding = ColumnCoding::kPublished) {
    if (!buf.have(pr.y_ldt.size() * Field::kBytes))
      return false;
    for (size_t i = 0; i < pr.y_ldt.size(); ++i) {
      auto v = read_elt(buf, F);
      if (v) {
        pr.y_ldt[i] = v.value();
      } else {
        return false;
      }
    }

    if (!buf.have(pr.y_dot.size() * Field::kBytes))
      return false;
    for (size_t i = 0; i < pr.y_dot.size(); ++i) {
      auto v = read_elt(buf, F);
      if (v) {
        pr.y_dot[i] = v.value();
      } else {
        return false;
      }
    }

    if (!buf.have(pr.y_quad_0.size() * Field::kBytes))
      return false;
    for (size_t i = 0; i < pr.y_quad_0.size(); ++i) {
      auto v = read_elt(buf, F);
      if (v) {
        pr.y_quad_0[i] = v.value();
      } else {
        return false;
      }
    }

    if (!buf.have(pr.y_quad_2.size() * Field::kBytes))
      return false;
    for (size_t i = 0; i < pr.y_quad_2.size(); ++i) {
      auto v = read_elt(buf, F);
      if (v) {
        pr.y_quad_2[i] = v.value();
      } else {
        return false;
      }
    }

    // The column round's nonce: its bytes, any value.
    pr.grind_nonce.resize(param.grind_nonce_bytes());
    if (!buf.have(pr.grind_nonce.size()))
      return false;
    if (!pr.grind_nonce.empty())
      buf.next(pr.grind_nonce.size(), pr.grind_nonce.data());

    if (!buf.have(pr.nreq * param.salt_bytes()))
      return false;
    for (size_t i = 0; i < pr.nreq; ++i) {
      read_nonce(buf, pr.merkle.nonce[i]);
    }

    // Decode runs of real and full Field elements.
    // The sent rows; the entries of the others stay zero and unread.
    for (size_t i = 0; i < param.solved_rows() * pr.nreq; ++i)
      pr.req[i] = F.zero();
    if (!ColumnRuns<Field>::read(&pr.req[param.solved_rows() * pr.nreq],
                                 pr.nreq * param.sent_rows(), F, buf, kMaxRun,
                                 coding))
      return false;

    if (!buf.have(4))
      return false;
    size_t sz = read_size(buf); /* untrusted size input */

    // Merkle proofs of length < NREQ are not valid in the zk proof setting.
    if (sz < pr.nreq || sz >= kMaxNumDigests)
      return false; // avoid overflow
    if (!buf.have(sz * Digest::kLength))
      return false;

    // Sanity check, the proof should never be larger than this.
    // That value should always fit into memory, so this check aims to avoid
    // an exception by resize() if there is not enough memory to resize.
    if (sz > pr.nreq * pr.mc_pathlen)
      return false;

    pr.merkle.path.resize(sz);
    for (size_t i = 0; i < sz; ++i) {
      read_digest(buf, pr.merkle.path[i]);
    }
    return true;
  }

  std::optional<Elt> read_elt(ReadBuffer &buf, const Field &F) const {
    return F.of_bytes_field(buf.next(Field::kBytes));
  }

  void read_digest(ReadBuffer &buf, Digest &x) const {
    buf.next(Digest::kLength, x.data);
  }

  void read_nonce(ReadBuffer &buf, MerkleNonce &x) const {
    std::memset(x.bytes, 0, MerkleNonce::kLength);
    buf.next(param.salt_bytes(), x.bytes);
  }

  size_t read_size(ReadBuffer &buf) { return u32_of_le(buf.next(4)); }
};

} // namespace proofs

#endif // PRIVACY_PROOFS_ZK_LIB_ZK_ZK_PROOF_H_
