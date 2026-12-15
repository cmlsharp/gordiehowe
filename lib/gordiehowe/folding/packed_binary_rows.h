// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_BINARY_ROWS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_BINARY_ROWS_H_

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <span>
#include <vector>

#include "gordiehowe/folding/packed_bit_opening.h"

namespace proofs::gordiehowe::folding {

// Reduce the two wire indices of a repeated Boolean circuit, then open
// its two claims at one random point on their common line.
template <size_t kBits>
class PackedBinaryRows {
 protected:
  using Digest = AggregateDigest;
  using F = GF2_256<>;
  using E = F::Elt;
  using Vec = std::vector<E>;
  static constexpr size_t kSize = size_t{1} << kBits;
  static constexpr size_t kWords = kSize / 32;
  F f_;

  // Rebuild a single folded column from packed words. Memory per
  // worker stays independent of the number of leaves.
  void fold(Vec& v, std::span<const uint32_t> tape, size_t offset, const Vec& weights) const {
    v.assign(kSize, f_.zero());
    for (size_t i = 0; i < weights.size(); ++i) {
      const uint32_t* words = tape.data() + (offset + i) * kWords;
      for (size_t j = 0; j < kWords; ++j) {
        auto x = words[j];
        while (x) {
          f_.add(v[32 * j + std::countr_zero(x)], weights[i]);
          x &= x - 1;
        }
      }
    }
  }

  E draw(AggregateIO& io) const {
    return io.transcript.draw([&](AggregatePoint& p) { return p.elt(f_); });
  }

  // Interpolate from the two endpoints and the quadratic coefficient.
  E line(E x, E y, E leading, E r) const {
    return f_.addf(x, f_.mulf(r, f_.addf(f_.addf(x, y), f_.mulf(f_.addf(r, f_.one()), leading))));
  }

  // Prove sum V_i M_ij V_j by reducing i first, then j. M is
  // generated three times from the one shared SHA template.
  bool reduce(AggregateIO& io, const Vec& v, Vec& weights, Vec& z, E& claim) const {
    Vec data = v;
    for (size_t size = 2 * kSize; size > 1; size /= 2) {
      std::array<E, 2> pair{};
      if (io.proving()) {
        F::Accum lo{}, leading{};
        for (size_t i = 0; i < size; i += 2) {
          f_.mac(lo, data[i], weights[i]);
          f_.mac(leading, f_.addf(data[i], data[i + 1]), f_.addf(weights[i], weights[i + 1]));
        }
        pair = {f_.reduce(lo), f_.reduce(leading)};
      }
      if (!io.array(f_, pair)) return false;
      const E r = draw(io);
      if (!io.valid()) return false;
      z.push_back(r);
      claim = line(pair[0], f_.addf(pair[0], claim), pair[1], r);
      if (io.proving()) {
        for (size_t i = 0; i < size / 2; ++i) {
          data[i] = switch_line(f_, data[2 * i], data[2 * i + 1], r);
          weights[i] = switch_line(f_, weights[2 * i], weights[2 * i + 1], r);
        }
      }
    }
    return true;
  }

  E bit_value(const Vec& v, std::span<const E> at) const {
    Vec work(v.begin(), v.begin() + kSize);
    for (auto r : at) {
      for (size_t i = 0; i < work.size() / 2; ++i)
        work[i] = switch_line(f_, work[2 * i], work[2 * i + 1], r);
      work.resize(work.size() / 2);
    }
    return work[0];
  }

  E extended(E bit, const Vec& point) const {
    auto one = f_.one();
    for (size_t i = 0; i < kBits; ++i) f_.mul(one, f_.addf(f_.one(), point[i]));
    return switch_line(f_, bit, one, point.back());
  }

  static Vec between(const F& f, const Vec& x, const Vec& y, E t) {
    Vec p(kBits);
    for (size_t i = 0; i < kBits; ++i) p[i] = switch_line(f, x[i], y[i], t);
    return p;
  }

  template <class Matrix>
  bool finish(AggregateIO& io, std::span<const uint32_t> tape, const Digest& root, const Vec& lane,
              E claim, Matrix matrix) const {
    Vec v, weights, x, y;
    if (io.proving()) {
      fold(v, tape, 0, aggregate_eq(f_, lane));
      v.resize(2 * kSize, f_.zero());
      v[kSize] = f_.one();
      weights.assign(2 * kSize, f_.zero());
      matrix([&](size_t i, size_t j, E a) { f_.add(weights[i], f_.mulf(a, v[j])); });
    }
    if (!reduce(io, v, weights, x, claim)) return false;
    std::array<E, kBits + 1> samples{};
    if (io.proving()) samples[0] = bit_value(v, std::span(x).first(kBits));
    if (!io.field(f_, samples[0])) return false;
    const E left = extended(samples[0], x);
    const Vec eqx = aggregate_eq(f_, x, left);
    if (io.proving()) {
      weights.assign(2 * kSize, f_.zero());
      matrix([&](size_t i, size_t j, E a) { f_.add(weights[j], f_.mulf(a, eqx[i])); });
    }
    if (!reduce(io, v, weights, y, claim)) return false;
    if (io.proving()) samples[1] = bit_value(v, std::span(y).first(kBits));
    if (!io.field(f_, samples[1])) return false;
    const Vec eqy = aggregate_eq(f_, y, extended(samples[1], y));
    F::Accum value{};
    matrix([&](size_t i, size_t j, E a) { f_.mac(value, f_.mulf(a, eqx[i]), eqy[j]); });
    if (claim != f_.reduce(value)) return false;

    // The two low-half MLE claims are endpoints of a degree <= kBits
    // univariate restriction. Send the remaining evaluations before
    // choosing a fresh interpolation point and opening the original bits.
    if (io.proving()) {
      parallel::for_each(kBits - 1, 1, [&](size_t i) {
        samples[2 + i] = bit_value(v, between(f_, x, y, f_.of_scalar_field(2 + i)));
      });
    }
    if (!io.array(f_, std::span(samples).subspan(2))) return false;
    const E t = draw(io);
    if (!io.valid()) return false;
    auto target = f_.zero();
    for (size_t i = 0; i <= kBits; ++i) {
      auto numer = samples[i], denom = f_.one();
      for (size_t j = 0; j <= kBits; ++j) {
        if (i == j) continue;
        f_.mul(numer, f_.subf(t, f_.of_scalar_field(j)));
        f_.mul(denom, f_.of_scalar_field(i ^ j));
      }
      f_.add(target, f_.mulf(numer, f_.invertf(denom)));
    }
    auto point = between(f_, x, y, t);
    point.insert(point.end(), lane.begin(), lane.end());
    return PackedBitOpening::run({root, std::move(point), target}, io, tape);
  }
};
}  // namespace proofs::gordiehowe::folding
#endif
