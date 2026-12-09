// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATION_GKR_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATION_GKR_H_

#include <array>
#include <bit>
#include <cstddef>
#include <limits>
#include <optional>
#include <span>
#include <utility>
#include <vector>

#include "gordiehowe/folding/recursive_switch.h"
#include "gordiehowe/folding/wallet_interpolation.h"

namespace proofs::gordiehowe::folding {

// Slot zero is the public one. Slots 1 through 16*k are the committed
// cells in (message position, row) order, followed by zero padding.
template <class F>
struct AggregateCorner {
  size_t equation, left, right;
  typename F::Elt coefficient;
};

template <class F>
struct AggregateAffine {
  typename F::Elt constant;
  std::vector<std::pair<size_t, typename F::Elt>> terms;
};

// rows[j] contains the nonzero (input, coefficient) pairs of output j.
// A form in inputs[i] or outputs[j] is indexed by the public wallet lane.
template <class F>
struct AggregateLinearSite {
  std::vector<std::vector<std::pair<size_t, typename F::Elt>>> rows;
  std::vector<std::vector<AggregateAffine<F>>> inputs, outputs;
  bool wallet_rs = false;  // The native wallet grid specifies all coefficients.
};

// Each systematic wallet codeword occupies n consecutive committed cells.
// Its first k cells serve as both the input and the systematic output.
struct AggregateWalletCodewords {
  size_t k, n;
  std::vector<size_t> lane_offsets;
};

template <class F>
struct AggregateFieldProgram {
  SwitchSchedule schedule;
  size_t equations;
  std::vector<AggregateCorner<F>> corners;
  std::vector<size_t> bit_cells;  // 256 consecutive bits per packet word.
  size_t zero_pad;
  // One public map residual per output, with one affine form per lane.
  std::vector<std::vector<AggregateAffine<F>>> maps;
  std::vector<AggregateLinearSite<F>> sites;
  std::vector<AggregateWalletCodewords> codewords;

  std::optional<size_t> initial_claim_count() const {
    size_t total = 5 + (F::kCharacteristicTwo ? 1 : 256);
    auto add = [&](size_t count) {
      if (count > std::numeric_limits<size_t>::max() - total) return false;
      total += count;
      return true;
    };
    if (!add(maps.size())) return std::nullopt;
    for (const auto& site : sites) if (!add(site.outputs.size())) return std::nullopt;
    for (const auto& site : codewords) if (!add(site.n)) return std::nullopt;
    return total;
  }

  size_t cells() const { return 16 * schedule.front().k; }
  bool valid(size_t words, size_t lanes, const F& f) const {
    if (!valid_schedule<F>(schedule) || zero_pad >= cells() ||
        bit_cells.size() != 256 * words ||
        equations > (std::numeric_limits<size_t>::max() / 2) - bit_cells.size() - 1)
      return false;
    // The correlated-fold bound in SwitchBudget uses this radius at
    // each queried stage. The final child is transmitted in full.
    for (size_t i = 0; i + 1 < schedule.size(); ++i) {
      const auto [k, n] = schedule[i];
      const size_t radius = 2 * n / 5;
      if (2 * (radius + 1) + k > n) return false;
    }
    for (auto z : bit_cells) if (z >= cells()) return false;
    for (const auto& t : corners)
      if (t.equation >= equations || t.left > cells() || t.right > cells() ||
          t.coefficient == f.zero()) return false;
    auto valid_forms = [&](const auto& coordinates) {
      for (const auto& coordinate : coordinates) {
        if (coordinate.size() != lanes) return false;
        for (const auto& form : coordinate)
          for (const auto& [cell, weight] : form.terms)
            if (cell >= cells()) return false;
      }
      return true;
    };
    if (!valid_forms(maps) || !initial_claim_count()) return false;
    for (const auto& site : sites) {
      if (!valid_forms(site.inputs) || !valid_forms(site.outputs)) return false;
      if (site.wallet_rs) {
        if (!site.rows.empty() ||
            !valid_wallet_interpolation<F>(site.inputs.size(), site.outputs.size())) return false;
        continue;
      }
      if (site.rows.size() != site.outputs.size()) return false;
      for (const auto& row : site.rows)
        for (const auto& [index, weight] : row)
          if (index >= site.inputs.size() || weight == f.zero()) return false;
    }
    for (const auto& site : codewords) {
      if (!valid_wallet_interpolation<F>(site.k, site.n) || site.n > cells() ||
          site.lane_offsets.size() != lanes) return false;
      for (size_t off : site.lane_offsets) if (off > cells() - site.n) return false;
    }
    return true;
  }
};

template <class F>
std::vector<typename F::Elt> aggregate_eq(const F& f,
                                         std::span<const typename F::Elt> point) {
  std::vector<typename F::Elt> result{f.one()};
  for (const auto& r : point) {
    size_t width = result.size();
    result.resize(2 * width);
    for (size_t i = 0; i < width; ++i) {
      result[i+width] = f.mulf(r, result[i]);
      f.sub(result[i], result[i+width]);
    }
  }
  return result;
}

template <class F>
std::vector<typename F::Elt> aggregate_vector(const F& f, AggregatePoint& point,
                                              size_t length) {
  std::vector<typename F::Elt> out(length);
  point.elt(out.data(), out.size(), f);
  return out;
}

// Five source rows in the order of UnmaskedGKR.initial. All GKR pads map to
// one dedicated zero cell, itself an output equation. The verifier retains
// its contributions to the terminal rows and checks the factor disclosures.
template <class F>
std::optional<std::array<SwitchClaim<F>, 5>> aggregate_gkr(
    const F& f, AggregateIO& io, const AggregateFieldProgram<F>& program,
    std::span<const typename F::Elt> message) {
  using E = typename F::Elt;
  const size_t cells = program.cells(), slot_count = std::bit_ceil(cells + 1);
  const size_t equations = program.equations + 1 + program.bit_cells.size();
  if (io.proving() && (message.size() != cells || message[program.zero_pad] != f.zero()))
    return std::nullopt;
  auto g = io.transcript.draw([&](AggregatePoint& point) {
    return aggregate_vector(f, point, std::bit_width(equations - 1));
  });
  auto ab = io.transcript.draw([&](AggregatePoint& point) {
    return aggregate_vector(f, point, 2);
  });
  if (!io.valid()) return std::nullopt;
  auto gate = aggregate_eq(f, g);
  // The two incoming output points coincide. All source corners have
  // nonzero coefficients, so the beta challenge has no assertion corners.
  for (auto& weight : gate) f.mul(weight, f.addf(f.one(), ab[0]));
  auto corners = program.corners;
  corners.push_back({program.equations, 1+program.zero_pad, 0, f.one()});
  for (size_t z = 0; z < program.bit_cells.size(); ++z) {
    const size_t slot = 1 + program.bit_cells[z];
    corners.push_back({program.equations + 1 + z, slot, slot, f.one()});
    corners.push_back({program.equations + 1 + z, slot, 0, f.negf(f.one())});
  }
  std::vector<E> amplitude;
  std::array<std::vector<E>, 2> values, points;
  if (io.proving()) {
    amplitude.reserve(corners.size());
    for (const auto& t : corners)
      amplitude.push_back(f.mulf(t.coefficient, gate[t.equation]));
    values[0].resize(slot_count, f.zero());
    values[0][0] = f.one();
    std::copy(message.begin(), message.end(), values[0].begin()+1);
    values[1] = values[0];
  }
  // Interleaved GKR binds the low bit of the left then right hand at
  // every depth. In contrast, the separate 16-row switch begins at bit 3.
  const E eta = f.of_scalar_field(2);
  const E inv_eta = f.invertf(eta), inv_one_minus_eta = f.invertf(f.subf(f.one(), eta));
  const E inv_eta_eta1 = f.negf(f.mulf(inv_eta, inv_one_minus_eta));
  E claim = f.zero(), pad_weight = f.zero();
  for (size_t j = 0; j < std::bit_width(slot_count-1); ++j) {
    for (size_t hand : {size_t{0}, size_t{1}}) {
      std::array<E, 2> hp{f.zero(), f.zero()};
      if (io.proving()) {
        for (size_t t = 0; t < corners.size(); ++t) {
          const auto& c = corners[t];
          const size_t index = (hand ? c.right : c.left) >> j;
          const size_t other = (hand ? c.left : c.right) >> (j + hand);
          const E base = f.mulf(amplitude[t], values[1-hand][other]);
          const E low = values[hand][index & ~size_t{1}], high = values[hand][index | 1];
          if (!(index & 1)) f.add(hp[0], f.mulf(base, low));
          const E at_eta = switch_line(f, low, high, eta);
          const E selector = (index & 1) ? eta : f.subf(f.one(), eta);
          f.add(hp[1], f.mulf(base, f.mulf(selector, at_eta)));
        }
      }
      if (!io.field(f, hp[0]) || !io.field(f, hp[1])) return std::nullopt;
      const E r = io.transcript.draw([&](AggregatePoint& p) { return p.elt(f); });
      if (!io.valid()) return std::nullopt;
      points[hand].push_back(r);
      const E rm1 = f.subf(r, f.one()), rmeta = f.subf(r, eta);
      const E l0 = f.mulf(f.mulf(rm1, rmeta), inv_eta);
      const E l1 = f.mulf(f.mulf(r, rmeta), inv_one_minus_eta);
      const E l2 = f.mulf(f.mulf(r, rm1), inv_eta_eta1);
      const E delta = f.subf(l0, l1);
      claim = f.addf(f.mulf(l1, claim), f.addf(f.mulf(delta, hp[0]), f.mulf(l2, hp[1])));
      pad_weight = f.addf(f.mulf(l1, pad_weight), f.addf(delta, l2));
      if (io.proving()) {
        const E complement = f.subf(f.one(), r);
        for (size_t t = 0; t < corners.size(); ++t) {
          const size_t index = hand ? corners[t].right : corners[t].left;
          f.mul(amplitude[t], ((index >> j) & 1) ? r : complement);
        }
        auto& v = values[hand];
        for (size_t i = 0; i < v.size()/2; ++i)
          v[i] = switch_line(f, v[2*i], v[2*i+1], r);
        v.resize(v.size()/2);
      }
    }
  }
  std::array<E, 2> wc{f.zero(), f.zero()};
  if (io.proving()) wc = {values[0][0], values[1][0]};
  if (!io.field(f, wc[0]) || !io.field(f, wc[1])) return std::nullopt;
  const E alpha = io.transcript.draw([&](AggregatePoint& point) { return point.elt(f); });
  if (!io.valid()) return std::nullopt;
  std::array<E, 2> factors{f.zero(), f.zero()};
  if (!io.array(f, factors)) return std::nullopt;

  auto l = aggregate_eq(f, points[0]), r = aggregate_eq(f, points[1]);
  auto coefficient = [&](size_t slot) { return f.addf(l[slot], f.mulf(alpha, r[slot])); };
  E wiring = f.zero();
  if (io.proving()) {
    for (const E& a : amplitude) f.add(wiring, a);
  } else {
    // The verifier knows both terminal points and evaluates the sparse
    // wiring polynomial once, regardless of the number of GKR rounds.
    for (const auto& c : corners) {
      const E weight = f.mulf(gate[c.equation], f.mulf(l[c.left], r[c.right]));
      f.add(wiring, f.mulf(c.coefficient, weight));
    }
  }
  std::array<SwitchClaim<F>, 5> rows;
  for (auto& row : rows) row.weights.assign(cells, f.zero());
  rows[0].target = f.subf(f.addf(wc[0], f.mulf(alpha, wc[1])), coefficient(0));
  for (size_t i = 0; i < cells; ++i) rows[0].weights[i] = coefficient(i+1);
  f.sub(rows[0].weights[program.zero_pad], f.addf(f.one(), alpha));
  rows[1].target = f.subf(f.mulf(wiring, f.mulf(wc[0], wc[1])), claim);
  rows[1].weights[program.zero_pad] = f.subf(pad_weight,
      f.mulf(wiring, f.addf(f.one(), f.addf(wc[0], wc[1]))));
  for (size_t i = 2; i < rows.size(); ++i) rows[i].weights[program.zero_pad] = f.one();
  rows[2].target = factors[0];
  rows[3].target = factors[1];
  rows[4].target = f.mulf(factors[0], factors[1]);
  return rows;
}

}  // namespace proofs::gordiehowe::folding
#endif
