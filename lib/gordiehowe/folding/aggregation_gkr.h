// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATION_GKR_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATION_GKR_H_

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

#include "gordiehowe/folding/aggregate_threads.h"
#include "gordiehowe/folding/aggregate_wiring.h"
#include "gordiehowe/folding/recursive_switch.h"
#include "gordiehowe/folding/wallet_interpolation.h"

namespace proofs::gordiehowe::folding {

// Slot zero is the public one. Slots 1 through cells() are the committed
// tape in program order, followed by zero padding.
// One product coefficient * slot[left] * slot[right] of an equation. The
// coefficient is an index into its program's table of distinct coefficients
// (AggregateFieldProgram::coefficients): a program holds hundreds of
// millions of corners and a few hundred distinct coefficients.
struct AggregateCorner {
  uint32_t equation, left, right, coefficient;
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
  std::vector<AggregateCorner> corners;
  // The distinct corner coefficients in order of first use.
  std::vector<typename F::Elt> coefficients;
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

  size_t cells() const { return schedule.front().cells(); }

  const typename F::Elt& coefficient(const AggregateCorner& c) const {
    return coefficients[c.coefficient];
  }
  // The index of X in the coefficient table, appended on first use.
  uint32_t coefficient_index(const typename F::Elt& x) {
    if (last_ < coefficients.size() && coefficients[last_] == x) return last_;
    std::string key(sizeof(x), '\0');
    std::memcpy(key.data(), &x, sizeof(x));
    const auto [at, added] = index_.try_emplace(std::move(key), uint32_t(coefficients.size()));
    if (added) coefficients.push_back(x);
    return last_ = at->second;
  }
  // Append the corner coefficient * slot[left] * slot[right] to EQUATION.
  // An index past 32 bits marks the program invalid.
  void corner(size_t equation, size_t left, size_t right, const typename F::Elt& coefficient) {
    indexed_corner(equation, left, right, coefficient_index(coefficient));
  }
  void indexed_corner(size_t equation, size_t left, size_t right, uint32_t coefficient) {
    constexpr size_t kMax = std::numeric_limits<uint32_t>::max();
    if (equation > kMax || left > kMax || right > kMax) {
      oversized_ = true;
      return;
    }
    corners.push_back({uint32_t(equation), uint32_t(left), uint32_t(right), coefficient});
  }
  // Append the equations and corners of PARTS in order, the same program as
  // adding each part's corners here one at a time: a part's equations follow
  // the earlier ones, its coefficients join the table in its order of first
  // use, and SLOT(J, S) renames slot S of part J. Parts copy in parallel.
  template <class Slot>
  void append(std::span<const AggregateFieldProgram> parts, Slot slot) {
    constexpr size_t kMax = std::numeric_limits<uint32_t>::max();
    std::vector<size_t> rows(parts.size()), first(parts.size() + 1, corners.size());
    std::vector<std::vector<uint32_t>> index(parts.size());
    for (size_t j = 0; j < parts.size(); ++j) {
      const auto& part = parts[j];
      if (part.oversized_ || equations > std::numeric_limits<size_t>::max() - part.equations) {
        oversized_ = true;
        return;
      }
      rows[j] = equations;
      equations += part.equations;
      first[j + 1] = first[j] + part.corners.size();
      for (const auto& x : part.coefficients) index[j].push_back(coefficient_index(x));
    }
    auto merged = parallel::presized<AggregateCorner>(first.back());
    std::copy(corners.begin(), corners.end(), merged.begin());
    std::vector<uint8_t> wide(parts.size(), 0);
    aggregate_tasks(parts.size(), [&](size_t j) {
      const auto& part = parts[j];
      for (size_t i = 0; i < part.corners.size(); ++i) {
        const auto& c = part.corners[i];
        const size_t row = rows[j] + c.equation, left = slot(j, c.left), right = slot(j, c.right);
        wide[j] |= row > kMax || left > kMax || right > kMax;
        merged[first[j] + i] = {uint32_t(row), uint32_t(left), uint32_t(right),
                                index[j][c.coefficient]};
      }
    });
    corners = std::move(merged);
    for (const auto w : wide) oversized_ |= bool(w);
  }
  bool valid(size_t words, size_t lanes, const F& f, bool radius_queries = false) const {
    if (oversized_ || !valid_schedule<F>(schedule) || zero_pad >= cells() ||
        (schedule.front().packed && (!radius_queries || schedule.size() > 17)) ||
        bit_cells.size() != 256 * words ||
        equations > (std::numeric_limits<size_t>::max() / 2) - bit_cells.size() - 1)
      return false;
    // The correlated-fold bound in SwitchBudget uses this radius at
    // each queried stage. The final child is transmitted in full.
    for (size_t i = 0; i + 1 < schedule.size(); ++i) {
      const size_t k = schedule[i].k, n = schedule[i].n;
      if (radius_queries && (k > n/2 || n-k < 2)) return false;
      const size_t radius = radius_queries ? (n-k)/2-1 : 2*n/5;
      if (2 * (radius + 1) + k > n) return false;
    }
    for (auto z : bit_cells) if (z >= cells()) return false;
    for (const auto& x : coefficients) if (x == f.zero()) return false;
    for (const auto& t : corners)
      if (t.equation >= equations || t.left > cells() || t.right > cells() ||
          t.coefficient >= coefficients.size()) return false;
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

 private:
  // The coefficient table's index by element bytes, and its last hit.
  std::unordered_map<std::string, uint32_t> index_;
  size_t last_ = 0;
  bool oversized_ = false;
};

template <class F>
std::vector<typename F::Elt> aggregate_eq(const F& f,
                                         std::span<const typename F::Elt> point,
                                         typename F::Elt scale) {
  std::vector<typename F::Elt> result{scale};
  result.reserve(size_t{1} << point.size());
  for (const auto& r : point) {
    size_t width = result.size();
    result.resize(2 * width);
    parallel::for_chunks(width, aggregate_grain(width), [&](size_t begin, size_t end) {
      for (size_t i = begin; i < end; ++i) {
        result[i+width] = f.mulf(r, result[i]);
        f.sub(result[i], result[i+width]);
      }
    });
  }
  return result;
}

template <class F>
std::vector<typename F::Elt> aggregate_eq(const F& f,
                                         std::span<const typename F::Elt> point) {
  return aggregate_eq(f, point, f.one());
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
  // The two incoming output points coincide. All source corners have
  // nonzero coefficients, so the beta challenge has no assertion corners.
  auto gate = aggregate_eq(f, g, f.addf(f.one(), ab[0]));
  // A corner's weight; a unit coefficient (public) needs no product.
  auto corner_weight = [&](size_t eq, const E& coefficient) {
    return coefficient == f.one() ? gate[eq] : f.mulf(coefficient, gate[eq]);
  };
  // The equations past the program's corners: the pad cell, then for each
  // bit cell its two terms. TAIL(T) is the T-th of these terms.
  struct TailTerm { size_t equation, left, right; E coefficient; };
  const size_t tail_terms = 1 + 2*program.bit_cells.size();
  auto tail = [&](size_t t) -> TailTerm {
    if (!t) return {program.equations, 1+program.zero_pad, 0, f.one()};
    const size_t z = (t-1) / 2, slot = 1 + program.bit_cells[z];
    if ((t-1) % 2) return {program.equations + 1 + z, slot, 0, f.negf(f.one())};
    return {program.equations + 1 + z, slot, slot, f.one()};
  };
  std::vector<AggregateWiringTerm<E>> terms;
  std::array<std::vector<E>, 2> values, points;
  const auto& corners = program.corners;
  if (io.proving()) {
    // The program's corners, then the tail terms.
    auto address = [&](size_t i) -> std::pair<size_t, size_t> {
      if (i < corners.size()) return {corners[i].left, corners[i].right};
      const auto t = tail(i - corners.size());
      return {t.left, t.right};
    };
    auto weight = [&](size_t i) {
      if (i < corners.size())
        return corner_weight(corners[i].equation, program.coefficient(corners[i]));
      const auto t = tail(i - corners.size());
      return corner_weight(t.equation, t.coefficient);
    };
    terms = aggregate_wiring<E>(corners.size() + tail_terms, slot_count, address, weight);
    // The table's suffix past the cells is zero: only the boundary's
    // missing sibling is stored, keeping an even length in every round.
    values[0] = parallel::presized<E>(cells + 2);
    parallel::for_chunks(cells + 2, aggregate_grain(cells + 2), [&](size_t begin, size_t end) {
      for (size_t i = begin; i < end; ++i)
        values[0][i] = i == 0 ? f.one() : i <= cells ? message[i-1] : f.zero();
    });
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
        // The low, high and mixed products of the two linear factors, each
        // chunk's accumulated before one reduction: at eta the round
        // polynomial is (1-eta)^2 low + eta(1-eta) mixed + eta^2 high.
        const auto sums = aggregate_sums<3>(f, terms.size(), aggregate_grain(terms.size()),
                                            [&](size_t begin, size_t end, std::array<E, 3>& out) {
          std::array<typename F::Accum, 3> acc{};
          for (size_t i = begin; i < end; ++i) {
            const auto& t = terms[i];
            const size_t index = hand ? t.right : t.left;
            const size_t other = hand ? t.left : t.right;
            const E base = f.mulf(t.weight, values[1-hand][other]);
            f.mac(acc[index & 1], base, values[hand][index]);
            f.mac(acc[2], base, values[hand][index ^ 1]);
          }
          for (size_t k = 0; k < 3; ++k) out[k] = f.reduce(acc[k]);
        });
        const E c = f.subf(f.one(), eta);
        E at_eta = f.mulf(f.mulf(c, c), sums[0]);
        f.add(at_eta, f.mulf(f.mulf(c, eta), sums[2]));
        f.add(at_eta, f.mulf(f.mulf(eta, eta), sums[1]));
        hp = {sums[0], at_eta};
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
        aggregate_fold_wiring(f, terms, hand, r);
        auto& v = values[hand];
        const size_t half = v.size()/2;
        auto next = parallel::presized<E>(half + (half > 1 && half % 2));
        parallel::for_chunks(half, aggregate_grain(half), [&](size_t begin, size_t end) {
          for (size_t i = begin; i < end; ++i) next[i] = switch_line(f, v[2*i], v[2*i+1], r);
        });
        if (next.size() > half) next[half] = f.zero();
        v = std::move(next);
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
    auto add = [&](E& sum, size_t eq, size_t left, size_t right, const E& coefficient) {
      f.add(sum, f.mulf(corner_weight(eq, coefficient), f.mulf(l[left], r[right])));
    };
    wiring = aggregate_sums<1>(f, corners.size(), aggregate_grain(corners.size()),
                               [&](size_t begin, size_t end, std::array<E, 1>& out) {
      for (size_t i = begin; i < end; ++i) {
        const auto& c = corners[i];
        add(out[0], c.equation, c.left, c.right, program.coefficient(c));
      }
    })[0];
    for (size_t i = 0; i < tail_terms; ++i) {
      const auto t = tail(i);
      add(wiring, t.equation, t.left, t.right, t.coefficient);
    }
  }
  AggregateGkrClaims<F> rows;
  rows.input.target = f.subf(f.addf(wc[0], f.mulf(alpha, wc[1])), coefficient(0));
  rows.input.weights = parallel::presized<E>(cells);
  parallel::for_chunks(cells, aggregate_grain(cells), [&](size_t begin, size_t end) {
    for (size_t i = begin; i < end; ++i) rows.input.weights[i] = coefficient(i+1);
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
