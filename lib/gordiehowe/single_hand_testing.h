// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: whether a compiled domain has built the single-hand
// GKR passes into the bound hand (SingleHand::Index::by_l), which only a
// prover reads: prepare_prover builds them at a prover's load, a first
// proof otherwise, and a verifier never does.
//   prover_passes_built<F, RSF>(BASE)  BASE (a system's compiled_domain(d))
//                       as the compiled domain over the field F with the
//                       encoder RSF: whether its GKR's index or its link
//                       circuit's holds the passes; nullopt when BASE is a
//                       domain of another field or encoder.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_SINGLE_HAND_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_SINGLE_HAND_TESTING_H_

#include <optional>

#include "gordiehowe/compiler/compiled_domain.h"
#include "gordiehowe/domain.h"

namespace proofs::gordiehowe::single_hand_testing {

template <class F, class RSF, class S>
std::optional<bool> prover_passes_built(const CompiledDomainBase<S> &base) {
  const auto *cd =
      dynamic_cast<const compiler::CompiledDomain<F, RSF, S> *>(&base);
  if (cd == nullptr) return std::nullopt;
  const auto &single = cd->tree_plan().single;
  const auto *link = cd->link_circuit();
  return (single != nullptr && !single->by_l.empty()) ||
         (link != nullptr && link->ix != nullptr && !link->ix->by_l.empty());
}

}  // namespace proofs::gordiehowe::single_hand_testing

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_SINGLE_HAND_TESTING_H_
