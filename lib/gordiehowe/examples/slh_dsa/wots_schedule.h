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

// Sort by the four-bit private starting digit. The switches carry the
// original chain address and signature block, and are later replayed in
// reverse on the outputs. All comparisons, muxes and loop bounds in the
// verifier are independent of the witness.
template <class Backend>
class BoundedWots {
  using Bits = typename Backend::Bits;
  struct Switch {
    size_t left, right;
    Bits swap;
  };
  Backend &op_;
  Parameters p_;

  Bits greater(const Bits &a, const Bits &b) {
    // Borrow in b-a. For each successive bit the new comparison is the
    // majority of a_i, ~b_i and the less significant comparison.
    Bits gt = a.at(0) & ~b.at(0);
    for (size_t j = 1; j < 4; ++j) {
      gt = op_.wots_wire(gt);
      gt = gt + ((a.at(j) + gt) & (~b.at(j) + gt));
    }
    return op_.wots_wire(gt);
  }

  void conditional_swap(Bits &a, Bits &b, const Bits &swap) {
    const auto delta = op_.wots_wire(swap & (a + b));
    a = a + delta;
    b = b + delta;
  }

 public:
  BoundedWots(Backend &op, Parameters p) : op_(op), p_(p) {}

  template <class HashStep>
  std::vector<Bits> run(const std::vector<Bits> &digits,
                        const std::vector<Bits> &signature, HashStep hash_step) {
    const size_t count = p_.chains(), lanes = std::bit_ceil(count);
    std::vector<Bits> rows;
    rows.reserve(lanes);
    for (size_t i = 0; i < count; ++i)
      rows.push_back(digits.at(i).concat(op_.bytes({uint8_t(i)})).concat(signature.at(i)));
    const auto digit = [&](size_t x) { return op_.bytes({uint8_t(x)}).slice(0, 4); };
    const Bits dummy = digit(15).concat(op_.bytes(std::vector<uint8_t>(1 + p_.n)));
    rows.resize(lanes, dummy);
    std::vector<Switch> switches;
    for (size_t width = 2; width <= lanes; width *= 2) {
      for (size_t stride = width / 2; stride; stride /= 2) {
        for (size_t i = 0; i < lanes; ++i) {
          const size_t j = i ^ stride;
          if (j <= i) continue;
          const Bits swap = (i & width) ? greater(rows[j], rows[i]) : greater(rows[i], rows[j]);
          conditional_swap(rows[i], rows[j], swap);
          switches.push_back({i, j, swap});
        }
      }
    }
    std::vector<Bits> starts, values, labels;
    for (const Bits &r : rows) {
      starts.push_back(op_.wots_wire(r.slice(0, 4)));
      labels.push_back(op_.wots_wire(r.slice(4, 12)));
      values.push_back(op_.wots_wire(r.slice(12, r.size())));
    }
    const auto blocks = values;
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
        ins.push_back(j == 0 ? blocks[i] : op_.wots_wire(equal.mux(blocks[i], values[i])));
      }
      const auto out = hash_step(j, labels, ins);
      std::copy(out.begin(), out.end(), values.begin());
    }
    for (size_t i = 0; i < count; ++i) {
      const auto &d = starts[i];
      const Bits all = (d.at(0) & d.at(1)) & (d.at(2) & d.at(3));
      values[i] = op_.wots_wire(all.mux(blocks[i], values[i]));
    }
    for (auto it = switches.rbegin(); it != switches.rend(); ++it)
      conditional_swap(values[it->left], values[it->right], it->swap);
    values.erase(values.begin() + count, values.end());
    return values;
  }
};

}  // namespace proofs::gordiehowe::examples::slh_dsa
#endif
