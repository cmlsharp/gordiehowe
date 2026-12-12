// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATION_GKR_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATION_GKR_H_

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <limits>
#include <optional>
#include <span>
#include <utility>
#include <vector>

#include "gordiehowe/folding/aggregate_wiring.h"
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
  bool valid(size_t words, size_t lanes, const F& f, bool radius_queries = false) const {
    if (!valid_schedule<F>(schedule) || zero_pad >= cells() ||
        bit_cells.size() != 256 * words ||
        equations > (std::numeric_limits<size_t>::max() / 2) - bit_cells.size() - 1)
      return false;
    // The correlated-fold bound in SwitchBudget uses this radius at
    // each queried stage. The final child is transmitted in full.
    for (size_t i = 0; i + 1 < schedule.size(); ++i) {
      const auto [k, n] = schedule[i];
      if (radius_queries && (k > n/2 || n-k < 2)) return false;
      const size_t radius = radius_queries ? (n-k)/2-1 : 2*n/5;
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
    parallel::for_chunks(width, aggregate_grain(width), [&](size_t b, size_t e) {
      for (size_t i = b; i < e; ++i) {
        result[i+width] = f.mulf(r, result[i]);
        f.sub(result[i], result[i+width]);
      }
    });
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

// Four of the five terminal rows have a single common nonzero coordinate.
template <class F>
struct AggregateGkrClaims {
  SwitchClaim<F> input;
  std::array<typename F::Elt, 4> targets, pad_weights;

  SwitchClaim<F> batch(const F& f, std::span<const typename F::Elt> u, size_t pad) && {
    f.mul(input.target, u[0]);
    for (auto& weight : input.weights) f.mul(weight, u[0]);
    for (size_t j = 0; j < targets.size(); ++j) {
      f.add(input.target, f.mulf(targets[j], u[1+j]));
      f.add(input.weights[pad], f.mulf(pad_weights[j], u[1+j]));
    }
    return std::move(input);
  }
};

// Five source rows in the order of UnmaskedGKR.initial. All GKR pads map to
// one dedicated zero cell, itself an output equation. The verifier retains
// its contributions to the terminal rows and checks the factor disclosures.
template <class F>
std::optional<AggregateGkrClaims<F>> aggregate_gkr(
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
  {
    const E scale = f.addf(f.one(), ab[0]);
    parallel::for_chunks(gate.size(), aggregate_grain(gate.size()), [&](size_t b, size_t e) {
      for (size_t i = b; i < e; ++i) f.mul(gate[i], scale);
    });
  }
  auto visit_corners = [&](auto visit) {
    for (const auto& c : program.corners) visit(c.equation, c.left, c.right, c.coefficient);
    visit(program.equations, 1+program.zero_pad, 0, f.one());
    for (size_t z = 0; z < program.bit_cells.size(); ++z) {
      const size_t slot = 1 + program.bit_cells[z];
      visit(program.equations + 1 + z, slot, slot, f.one());
      visit(program.equations + 1 + z, slot, 0, f.negf(f.one()));
    }
  };
  parallel::Buffer<AggregateWiringTerm<E>> terms, merged;
  // Each hand's table, and the buffer its next fold writes (the folds run
  // in chunks, so they cannot write the table they read).
  std::array<parallel::Buffer<E>, 2> values, folded;
  std::array<std::vector<E>, 2> points;
  if (io.proving()) {
    profiling::Scope scope(F::kCharacteristicTwo ? "outer.bin.gkr.setup" : "outer.odd.gkr.setup");
    // The terms of visit_corners, in its order, each written by its index.
    const size_t nc = program.corners.size(), nb = program.bit_cells.size();
    terms.resize(nc + 1 + 2*nb);
    parallel::for_chunks(nc, aggregate_grain(nc), [&](size_t b, size_t e) {
      for (size_t i = b; i < e; ++i) {
        const auto& c = program.corners[i];
        terms[i] = {c.left, c.right, f.mulf(c.coefficient, gate[c.equation])};
      }
    });
    terms[nc] = {1+program.zero_pad, 0, f.mulf(f.one(), gate[program.equations])};
    const E minus_one = f.negf(f.one());
    parallel::for_chunks(nb, aggregate_grain(nb), [&](size_t b, size_t e) {
      for (size_t z = b; z < e; ++z) {
        const size_t slot = 1 + program.bit_cells[z];
        const E& g = gate[program.equations + 1 + z];
        terms[nc + 1 + 2*z] = {slot, slot, f.mulf(f.one(), g)};
        terms[nc + 2 + 2*z] = {slot, 0, f.mulf(minus_one, g)};
      }
    });
    profiling::measure(F::kCharacteristicTwo ? "outer.bin.gkr.setup.sort" : "outer.odd.gkr.setup.sort", [&] {
      aggregate_sort_wiring(terms, std::bit_width(slot_count - 1));
    });
    for (auto& v : values) v.resize(slot_count);
    parallel::for_chunks(slot_count, aggregate_grain(slot_count), [&](size_t b, size_t e) {
      for (size_t i = b; i < e; ++i) {
        const E x = i == 0 ? f.one() : (i <= cells ? message[i-1] : f.zero());
        values[0][i] = x;
        values[1][i] = x;
      }
    });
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
        profiling::Scope scope(F::kCharacteristicTwo ? "outer.bin.gkr.sum" : "outer.odd.gkr.sum");
        hp = chunked_sum<F, 2>(f, terms.size(), [&](size_t b, size_t e, std::array<E, 2>& sums) {
          for (size_t i = b; i < e; ++i) {
            const auto& t = terms[i];
            const size_t index = hand ? t.right : t.left;
            const size_t other = hand ? t.left : t.right;
            const E base = f.mulf(t.weight, values[1-hand][other]);
            const E low = values[hand][index & ~size_t{1}], high = values[hand][index | 1];
            if (!(index & 1)) f.add(sums[0], f.mulf(base, low));
            const E at_eta = switch_line(f, low, high, eta);
            const E selector = (index & 1) ? eta : f.subf(f.one(), eta);
            f.add(sums[1], f.mulf(base, f.mulf(selector, at_eta)));
          }
        });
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
        {
          profiling::Scope scope(F::kCharacteristicTwo ? "outer.bin.gkr.terms" : "outer.odd.gkr.terms");
          aggregate_fold_wiring(f, terms, hand, r, merged);
        }
        profiling::Scope scope(F::kCharacteristicTwo ? "outer.bin.gkr.fold" : "outer.odd.gkr.fold");
        auto& v = values[hand];
        auto& next = folded[hand];
        const size_t half = v.size()/2;
        next.resize(half);
        parallel::for_chunks(half, aggregate_grain(half), [&](size_t b, size_t e) {
          for (size_t i = b; i < e; ++i)
            next[i] = switch_line(f, v[2*i], v[2*i+1], r);
        });
        v.swap(next);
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
    for (const auto& t : terms) f.add(wiring, t.weight);
  } else {
    // The verifier knows both terminal points and evaluates the sparse
    // wiring polynomial once, regardless of the number of GKR rounds.
    visit_corners([&](size_t eq, size_t left, size_t right, const E& coefficient) {
      const E weight = f.mulf(gate[eq], f.mulf(l[left], r[right]));
      f.add(wiring, f.mulf(coefficient, weight));
    });
  }
  AggregateGkrClaims<F> rows;
  rows.input.target = f.subf(f.addf(wc[0], f.mulf(alpha, wc[1])), coefficient(0));
  rows.input.weights.resize(cells);
  parallel::for_chunks(cells, aggregate_grain(cells), [&](size_t b, size_t e) {
    for (size_t i = b; i < e; ++i) rows.input.weights[i] = coefficient(i+1);
  });
  f.sub(rows.input.weights[program.zero_pad], f.addf(f.one(), alpha));
  rows.targets = {f.subf(f.mulf(wiring, f.mulf(wc[0], wc[1])), claim),
                  factors[0], factors[1], f.mulf(factors[0], factors[1])};
  rows.pad_weights = {f.subf(pad_weight, f.mulf(wiring, f.addf(f.one(), f.addf(wc[0], wc[1])))),
                      f.one(), f.one(), f.one()};
  return rows;
}

}  // namespace proofs::gordiehowe::folding
#endif
