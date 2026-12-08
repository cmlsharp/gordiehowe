// SPDX-License-Identifier: Apache-2.0
// One GH verifier-trace gate for a fixed public linear map across lanes.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHARED_MAP_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHARED_MAP_H_

#include <bit>
#include <cstddef>
#include <limits>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/domain.h"
#include "gordiehowe/predicates.h"

namespace proofs::gordiehowe::folding {

// X and Y are the very same phase-bound cells read by the surrounding verifier
// trace. Rows of the fixed public matrix are output coordinates, columns are
// input coordinates. The coefficients and shape become part of the circuit.
template <class F>
void assert_shared_map(const Scope &parent, Domain<F> &domain,
                       const std::string &name, size_t lanes,
                       Ref<F, Field, Committed> x, Ref<F, Field, Committed> y,
                       const std::vector<typename F::Elt> &matrix) {
  if (!lanes || !x.n || !y.n || x.n % lanes || y.n % lanes)
    fail("shared map: expected nonempty lane-major endpoint arrays");
  const size_t k = x.n / lanes, m = y.n / lanes;
  if (k > std::numeric_limits<size_t>::max() / m || matrix.size() != k * m)
    fail("shared map: matrix shape does not match its endpoints");
  const auto scope =
      parent.scope(name, computes("GordieHowe/shared-map/v1", {lanes, k, m}));
  std::vector<Expr<F>> point;
  for (size_t bit = 0; bit < std::bit_width(lanes - 1); ++bit) {
    auto u = scope[domain].challenge("lane_bit_" + std::to_string(bit),
                                     depends_on(x, y));
    scope.note("charge", "shared_map", ChallengeCharge{u, Bound(1)});
    point.push_back(u);
  }
  auto project = [&](const Ref<F, Field, Committed> &endpoints, size_t width) {
    std::vector<Expr<F>> rows;
    const auto flat = endpoints.flat();
    for (size_t i = 0; i < lanes; ++i)
      rows.push_back(flat.slice(i * width, (i + 1) * width));
    for (const auto &u : point) {
      std::vector<Expr<F>> next;
      next.reserve((rows.size() + 1) / 2);
      for (size_t i = 0; i < rows.size(); i += 2) {
        const auto &lo = rows[i];
        // An unpaired last row has a zero sibling in the padded Boolean cube.
        next.push_back(i + 1 < rows.size() ? lo + u * (rows[i + 1] - lo)
                                           : lo - u * lo);
      }
      rows = std::move(next);
    }
    return rows.front();
  };
  const auto a = constant(domain.field(), matrix, Shape{m, k});
  const auto lhs = (a * project(x, k).reshape(Shape{1, k})).sum(1);
  assert_equal(lhs, project(y, m), scope.name("check"));
}

}  // namespace proofs::gordiehowe::folding

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHARED_MAP_H_
