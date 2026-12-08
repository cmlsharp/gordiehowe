// SPDX-License-Identifier: Apache-2.0
// Finite witness folding through the native GH compiler.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_LANE_BATCH_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_LANE_BATCH_H_

#include <cstddef>
#include <string>
#include <type_traits>
#include <vector>

#include "gordiehowe/system_core.h"

namespace proofs::gordiehowe::folding {

// Declare the same relation in each ordered scope. Its callback returns the
// handles for that lane and must constrain its own public statement. The
// compiler merges compatible affine-operand predicates into one masked batch.
// This dense enumeration needs no dummy witnesses for a non-power-of-two count.
template <class Declare>
auto fold_instances(const Scope &parent, const std::string &name, size_t lanes,
                    Declare declare) {
  using Handles = std::invoke_result_t<Declare &, const Scope &>;
  if (lanes == 0) fail("a witness fold requires at least one instance");
  const auto batch =
      parent.scope(name, computes("GordieHowe/finite-fold/v1", {lanes}));
  std::vector<Handles> handles;
  handles.reserve(lanes);
  for (size_t i = 0; i < lanes; ++i)
    handles.push_back(declare(batch.scope("lane" + std::to_string(i))));
  return handles;
}

}  // namespace proofs::gordiehowe::folding

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_LANE_BATCH_H_
