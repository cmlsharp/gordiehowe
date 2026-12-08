// SPDX-License-Identifier: Apache-2.0
// Shared RS map check for disclosed endpoints of one typed verifier call site.
// Algebraic specification: GordieHowe.Folding.Projection.false_accept_count.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PUBLIC_INTERPOLATION_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PUBLIC_INTERPOLATION_H_

#include <bit>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

#include "arrays/eqs.h"
#include "gf2k/lch14_reed_solomon.h"
#include "merkle/merkle_tree.h"
#include "random/transcript.h"
#include "util/serialization.h"

namespace proofs::gordiehowe::folding {

template <class F>
struct InterpolationEndpoints {
  std::span<const typename F::Elt> input;
  std::span<const typename F::Elt> output;
};

// BLOCK is the digest of the pinned program, profile and ordered statements.
// SITE selects a single interpolation with the same grid and basis in every
// lane. This public-data reference binds both endpoints directly. A compact
// prover must instead authenticate the same endpoints to its verifier trace.
template <class F, class Hash>
bool verify_public_interpolation(
    const F &field, const BasicDigest<Hash> &block, uint64_t site, size_t k,
    size_t n, std::span<const InterpolationEndpoints<F>> lanes) {
  using Elt = typename F::Elt;
  static_assert(F::kCharacteristicTwo && F::kSubFieldBits == 16);
  if (lanes.empty() || k == 0 || k > n || n > (size_t{1} << F::kSubFieldBits))
    return false;
  constexpr uint8_t label[] = "GordieHowe/public-interpolation/v1";
  const BasicProofSeed<Hash> seed{};  // Deterministic public check.
  BasicTranscript<Hash> transcript(label, sizeof(label) - 1, seed);
  transcript.write(block.data, Hash::kDigestSize);
  uint8_t shape[40];
  u64_to_le(shape, site);
  u64_to_le(shape + 8, F::kBits);
  u64_to_le(shape + 16, k);
  u64_to_le(shape + 24, n);
  u64_to_le(shape + 32, lanes.size());
  transcript.write(shape, sizeof(shape));
  for (const auto &lane : lanes) {
    if (lane.input.size() != k || lane.output.size() != n) return false;
    transcript.write(lane.input.data(), 1, k, field);
    transcript.write(lane.output.data(), 1, n, field);
  }

  const size_t bits = std::bit_width(lanes.size() - 1);
  std::vector<Elt> u(bits);
  transcript.elt(u.data(), bits, field);
  if (transcript.exhausted()) return false;
  const Eqs<F> weights(bits, lanes.size(), u.data(), field);
  std::vector<Elt> input(n, field.zero()), output(n, field.zero());
  for (size_t i = 0; i < lanes.size(); ++i) {
    const Elt w = weights.at(i);
    for (size_t j = 0; j < k; ++j)
      field.add(input[j], field.mulf(w, lanes[i].input[j]));
    for (size_t j = 0; j < n; ++j)
      field.add(output[j], field.mulf(w, lanes[i].output[j]));
  }
  LCH14ReedSolomon<F>(k, n, field).interpolate(input.data());
  return input == output;
}

}  // namespace proofs::gordiehowe::folding

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PUBLIC_INTERPOLATION_H_
