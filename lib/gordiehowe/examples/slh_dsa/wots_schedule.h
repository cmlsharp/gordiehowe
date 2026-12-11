// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_WOTS_SCHEDULE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_WOTS_SCHEDULE_H_

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <vector>

#include "gordiehowe/examples/slh_dsa/parameters.h"

namespace proofs::gordiehowe::examples::slh_dsa {

enum class WotsSchedule { Full, Bounded };

// Public capacities for d <= j among 2n message digits and three checksum
// digits. The fixed margin is a sizing choice. Eligibility is enforced on
// the actual digits, including carries in the FIPS checksum.
inline size_t wots_capacity(Parameters p, size_t j) {
  const size_t margin = p.n == 16 ? 8 : p.n == 24 ? 10 : 12;
  return std::min(p.chains(), (2 * p.n * (j + 1) + 15) / 16 + 3 + margin);
}

// Sort by the four-bit private starting digit (the backend's sort_rows,
// lib/sort.h's network in the circuit). The rows carry the original chain
// address and signature block, and the endpoints return through the
// backend's unroute. All comparisons, muxes and loop bounds in the
// verifier are independent of the witness.
template <class Backend>
class BoundedWots {
  using Bits = typename Backend::Bits;
  Backend &op_;
  Parameters p_;

  // a > b for four-bit digits, least significant bit first: the borrow
  // in b - a. Each step is the majority of a_i, ~b_i and the comparison
  // of the bits below.
  static Bits greater(const Bits &a, const Bits &b) {
    Bits gt = a.at(0) & ~b.at(0);
    for (size_t j = 1; j < 4; ++j) gt = gt + ((a.at(j) + gt) & (~b.at(j) + gt));
    return gt;
  }

 public:
  BoundedWots(Backend &op, Parameters p) : op_(op), p_(p) {}

  template <class HashStep>
  std::vector<Bits> run(const std::vector<Bits> &digits,
                        const std::vector<Bits> &signature, HashStep hash_step) {
    const size_t count = p_.chains();
    std::vector<Bits> rows;
    rows.reserve(count);
    for (size_t i = 0; i < count; ++i)
      rows.push_back(digits.at(i).concat(op_.bytes({uint8_t(i)})).concat(signature.at(i)));
    const auto digit = [&](size_t x) { return op_.bytes({uint8_t(x)}).slice(0, 4); };
    // Padding rows have digit 15 (all ones) and zeros elsewhere.
    auto [sorted, route] = op_.sort_rows(rows, 4);
    std::vector<Bits> starts, values, labels;
    for (const Bits &r : sorted) {
      starts.push_back(r.slice(0, 4));
      labels.push_back(r.slice(4, 12));
      values.push_back(r.slice(12, r.size()));
    }
    const auto blocks = values;
    // Committed where the hash needs it (Verification::hashed).
    const bool commit = p_.sha2 || op_.commit_hash_inputs();
    for (size_t j = 0; j < 15; ++j) {
      const size_t cap = wots_capacity(p_, j);
      if (cap < count) op_.require(greater(starts[cap], digit(j)));
      std::vector<Bits> ins;
      ins.reserve(cap);
      for (size_t i = 0; i < cap; ++i) {
        // Before d the value is arbitrary. At exactly d, inject the true
        // private signature. Inactive rows retain their signature block.
        const Bits &d = starts[i];
        Bits equal = (j & 1) ? d.at(0) : ~d.at(0);
        for (size_t bit = 1; bit < 4; ++bit)
          equal = equal & (((j >> bit) & 1) ? d.at(bit) : ~d.at(bit));
        const Bits in = equal.mux(blocks[i], values[i]);
        ins.push_back(j == 0 ? blocks[i] : commit ? op_.wire(in) : in);
      }
      const auto out = hash_step(j, labels, ins);
      std::copy(out.begin(), out.end(), values.begin());
    }
    for (size_t i = 0; i < count; ++i) {
      const auto &d = starts[i];
      const Bits all = (d.at(0) & d.at(1)) & (d.at(2) & d.at(3));
      values[i] = all.mux(blocks[i], values[i]);
    }
    // The chain ends, back in their original order, are hashed into the
    // WOTS public key: committed as the inputs above.
    std::vector<Bits> ends = op_.unroute(route, values);
    if (commit)
      for (Bits &end : ends) end = op_.wire(end);
    return ends;
  }
};

}  // namespace proofs::gordiehowe::examples::slh_dsa
#endif
