// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: test support for a compiled system's proof layout
// (proof_layout.h), shared by the shipped V2 programs' tests:
//   expect_proof_layout  an honest proof of the system is accepted, its
//                        breakdown is one the layout admits, and located in
//                        the proof every domain's section, first run, path
//                        count and path lie where the breakdown puts them

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_PROOF_LAYOUT_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_PROOF_LAYOUT_TESTING_H_

#include <cstddef>
#include <cstdint>
#include <vector>

#include "gordiehowe/proof_bytes.h"
#include "gordiehowe/proof_layout.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples {

// C, the compiled system PREP was prepared from, proves WITNESS (under
// OPT, whose proof_bytes this sets); the proof is accepted and its layout
// is as the system's proof_layout() has it.
template <class C, class Prep, class Witness, class Options>
void expect_proof_layout(const C &c, const Prep &prep, const Witness &witness,
                         Options opt) {
  ProofBytes pb;
  opt.proof_bytes = &pb;
  SecureRandomEngine rng;
  const std::vector<uint8_t> proof = prep.prove(witness, rng, opt);
  EXPECT_TRUE(prep.verify(proof));
  const ProofLayout layout = c.proof_layout();
  EXPECT_TRUE(layout.admits(pb)) << pb.line();
  const auto at = layout.locate(proof);
  ASSERT_TRUE(at.has_value()) << pb.line();
  ASSERT_EQ(at->domains.size(), pb.domains.size());
  EXPECT_EQ(at->late, pb.seed + pb.grind_total());
  EXPECT_EQ(at->seal + pb.seal, proof.size());
  size_t start = pb.seed + pb.grind_total() + pb.late_total();
  for (size_t d = 0; d < pb.domains.size(); ++d) {
    const DomainProofBytes &b = pb.domains[d];
    const DomainSectionAt &s = at->domains[d];
    const DomainProofLayout &l = layout.domains[d];
    SCOPED_TRACE(b.name);
    EXPECT_EQ(s.start, start);
    EXPECT_EQ(s.columns, start + l.prefix());
    EXPECT_EQ(s.path_count, s.columns + b.zk.columns + b.zk.column_runs);
    EXPECT_EQ(s.path, s.path_count + b.zk.path_count);
    EXPECT_EQ(s.end, s.path + b.zk.path);
    EXPECT_EQ(s.end - s.start, b.total());
    start = s.end;
  }
  EXPECT_EQ(start, at->seal);
}

}  // namespace proofs::gordiehowe::examples

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_PROOF_LAYOUT_TESTING_H_
