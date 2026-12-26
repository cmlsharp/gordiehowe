// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// GordieHowe: a serialized proof's bytes by component. BasicPrepared::prove
// (system.h) counts each component as it writes it: the proof's seed, the
// ground phases' nonces, the late values' messages by phase, per domain its batches' messages and
// its ZkProof's components (ZkProofBytes, zk/zk_proof.h), and the seal of
// a system that has one (CompileProfile::seal). Nothing here is
// an estimate, and the components sum to the proof's length (prove checks
// it).
//
// A proof's breakdown reaches a caller through ProveOptions::proof_bytes,
// and the proof_bytes diagnostic switch (util/diagnostics.h) prints it
// after every proof as one line (line()):
//   GH_PROOF_BYTES bytes=N seed=N grind=N grind_p<k>=N ... late=N
//                  late_p<k>=N ... seal=N other=0
//                  <D>_bytes=N <D>_root=N <D>_batch=N <D>_gkr=N
//                  <D>_stage=N <D>_root_m=N <D>_ldt=N <D>_linear=N
//                  <D>_quad0=N <D>_quad2=N <D>_grind=N <D>_salts=N <D>_columns=N
//                  <D>_column_runs=N <D>_path=N <D>_path_count=N ...
// with the <D>_ terms once per domain D, in domain order:
//   bytes        the proof's length
//   seed         the proof's seed
//   grind        the ground phases' nonces, and grind_p<k> phase k's (one
//                term per ground phase k: CompilePlan::phase_grind)
//   late         the late values' messages, and late_p<k> those of phase k
//                (one term per phase k >= 1 of the system)
//   seal         the seal, the proof's last bytes (0 without one)
//   other        the proof's bytes outside every component, always 0
//   <D>_bytes    domain D's section, the sum of its terms below
//   <D>_root     its commitment's Merkle root
//   <D>_batch    its batches' zero-check messages
//   <D>_link     its link's messages (the odd domain of a link in the
//                exponent, link.h); the term is printed only for a domain
//                that has one
//   <D>_link_gkr the sumcheck messages of the link's circuit (the binary
//                domain of a link); printed only for a domain that has one
//   <D>_gkr      its GKR sumcheck's round polynomials and claims
//   <D>_stage    its packing stages' measurements below the root
//   <D>_root_m   the measurements of the root's stages
//   <D>_ldt, <D>_linear, <D>_quad0, <D>_quad2
//                the opening test's responses: the low-degree test's (every
//                repetition), the linear test's, and the quadratic test's
//                blinding part and upper part; under the polynomial opening
//                test (ligero/ligero_param.h), <D>_ldt is the response H
//                (every repetition), <D>_linear the response Z (under the
//                evaluation test sigma, the rounds' coefficients and E),
//                and the other two are 0
//   <D>_grind    the evaluation test's column-round nonce
//                (ligero/ligero_param.h's LigeroMode::grind_bits; 0
//                without a grind)
//   <D>_salts    the opened leaves' salts (Merkle nonces)
//   <D>_columns  the opened columns' elements, and <D>_column_runs the
//                4-byte lengths of their full-field and subfield runs
//   <D>_path     the compressed Merkle path's digests, and <D>_path_count
//                its 4-byte digest count

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_PROOF_BYTES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_PROOF_BYTES_H_

#include <cstddef>
#include <string>
#include <vector>

#include "zk/zk_proof.h"

namespace proofs::gordiehowe {

// One domain's section of a serialized proof.
struct DomainProofBytes {
  // The domain's name.
  std::string name;
  // Its batches' zero-check messages.
  size_t batch = 0;
  // Its link's messages (the odd domain of a link in the exponent,
  // link.h: the masked claim and the masked quotient bits).
  size_t link = 0;
  // The sumcheck messages of its link's circuit (the binary domain of a
  // link in the exponent).
  size_t link_gkr = 0;
  // Its ZkProof.
  ZkProofBytes zk;

  size_t total() const { return batch + link + link_gkr + zk.total(); }
};

// A serialized proof.
struct ProofBytes {
  // The proof's length.
  size_t bytes = 0;
  // The proof's seed.
  size_t seed = 0;
  // The nonce of phase k's grind at index k (0 for a phase without one;
  // index 0 stays 0), after the seed.
  std::vector<size_t> grind;
  // The late values' messages of phase k at index k (index 0 stays 0: no
  // late value is of phase 0).
  std::vector<size_t> late;
  // The domains' sections, in domain order.
  std::vector<DomainProofBytes> domains;
  // The seal, after the last section (0 in a system without one).
  size_t seal = 0;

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
  // The components' sum.
  size_t total() const {
    size_t n = seed + grind_total() + late_total() + seal;
    for (const DomainProofBytes &d : domains) n += d.total();
    return n;
  }
  // The GH_PROOF_BYTES line (see the header), without a newline.
  std::string line() const {
    auto term = [](const std::string &k, size_t v) {
      return " " + k + "=" + std::to_string(v);
    };
    std::string out = "GH_PROOF_BYTES";
    out += term("bytes", bytes) + term("seed", seed) +
           term("grind", grind_total());
    for (size_t k = 1; k < grind.size(); ++k)
      if (grind[k] != 0) out += term("grind_p" + std::to_string(k), grind[k]);
    out += term("late", late_total());
    for (size_t k = 1; k < late.size(); ++k)
      out += term("late_p" + std::to_string(k), late[k]);
    out += term("seal", seal) + term("other", bytes - total());
    for (const DomainProofBytes &d : domains) {
      const ZkProofBytes &z = d.zk;
      out += term(d.name + "_bytes", d.total()) +
             term(d.name + "_root", z.root) +
             term(d.name + "_batch", d.batch) +
             (d.link != 0 ? term(d.name + "_link", d.link) : std::string()) +
             (d.link_gkr != 0 ? term(d.name + "_link_gkr", d.link_gkr)
                              : std::string()) +
             term(d.name + "_gkr", z.sumcheck) +
             term(d.name + "_stage", z.packed_m) +
             term(d.name + "_root_m", z.extension_m) +
             term(d.name + "_ldt", z.y_ldt) +
             term(d.name + "_linear", z.y_dot) +
             term(d.name + "_quad0", z.y_quad_0) +
             term(d.name + "_quad2", z.y_quad_2) +
             term(d.name + "_grind", z.grind) +
             term(d.name + "_salts", z.nonces) +
             term(d.name + "_columns", z.columns) +
             term(d.name + "_column_runs", z.column_runs) +
             term(d.name + "_path", z.path) +
             term(d.name + "_path_count", z.path_count);
    }
    return out;
  }
};

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_PROOF_BYTES_H_
