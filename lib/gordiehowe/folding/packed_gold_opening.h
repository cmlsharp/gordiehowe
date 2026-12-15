// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_GOLD_OPENING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_GOLD_OPENING_H_

#include "gordiehowe/folding/aggregation_gkr.h"

namespace proofs::gordiehowe::folding {

// A product sumcheck reducing <v,w> to v(z) w(z). Both vectors are
// folded in place. Coordinates are consumed from low to high.
template <class F>
bool packed_product(const F& f, AggregateIO& io, size_t n, std::vector<typename F::Elt>& v,
                    std::vector<typename F::Elt>& w, typename F::Elt& claim,
                    std::vector<typename F::Elt>& point) {
  using E = typename F::Elt;
  if (!std::has_single_bit(n) || (io.proving() && (v.size() != n || w.size() != n))) return false;
  for (; n > 1; n /= 2) {
    std::array<E, 2> pair{};
    if (io.proving()) {
      const auto grain = parallel::grain_for(n / 2, parallel::kChunks);
      std::vector<std::array<E, 2>> sums(parallel::chunks(n / 2, grain));
      parallel::for_chunks(n / 2, grain, [&](size_t begin, size_t end) {
        typename F::Accum lo{}, high{};
        for (size_t j = 2 * begin; j < 2 * end; j += 2) {
          f.mac(lo, v[j], w[j]);
          f.mac(high, f.subf(v[j + 1], v[j]), f.subf(w[j + 1], w[j]));
        }
        sums[begin / grain] = {f.reduce(lo), f.reduce(high)};
      });
      for (const auto& s : sums)
        for (size_t i = 0; i < 2; ++i) f.add(pair[i], s[i]);
    }
    if (!io.array(f, pair)) return false;
    const E r = io.transcript.draw([&](AggregatePoint& p) { return p.elt(f); });
    if (!io.valid()) return false;
    const E slope = f.subf(f.subf(claim, f.addf(pair[0], pair[0])), pair[1]);
    claim = f.addf(pair[0], f.mulf(r, f.addf(slope, f.mulf(pair[1], r))));
    point.push_back(r);
    if (io.proving()) {
      for (size_t j = 0; j < n / 2; ++j) {
        v[j] = switch_line(f, v[2 * j], v[2 * j + 1], r);
        w[j] = switch_line(f, w[2 * j], w[2 * j + 1], r);
      }
    }
  }
  return true;
}

// The odd source uses one canonical Goldilocks limb per position, with
// ordinary quartic-field switch messages after the first fold.
class PackedGoldOpening {
 public:
  using F = Fp64G4;
  using E = F::Elt;
  using B = Fp64G::Elt;
  using Vec = std::vector<E>;
  static constexpr size_t kRows = 32, kRate = 4;
  static constexpr size_t kMaxWords = size_t{1} << 28;
  static bool valid(size_t n) {
    return n >= kRows * 16 && n <= kMaxWords && std::has_single_bit(n);
  }

  explicit PackedGoldOpening(std::span<const B> words)
      : k_(width(words.size())), n_(kRate * k_), tree_(n_) {
    table_ = SwitchDomain<F>(f_, {k_, n_, kRows, true}).encode_base(words);
    parallel::for_each(n_, std::max<size_t>(256, n_ / parallel::kChunks),
                       [&](size_t j) { tree_.set_leaf(j, leaf(bytes(j))); });
    root_ = tree_.build_tree();
  }

  const AggregateDigest& root() const { return root_; }

  // Check V(r)^p = V(r^p) independently of the application equation,
  // then batch the three linear forms with fresh scalars.
  static bool run(AggregateIO& io, const AggregateDigest& root, std::span<const B> words,
                  const PackedGoldOpening* source, SwitchClaim<F> claim) {
    const F f;
    const size_t size = claim.weights.size(), k = size / kRows, n = k * kRate;
    if (!valid(size) || io.proving() != bool(source) ||
        (source && (source->root() != root || words.size() != size || source->k_ != k)))
      return false;
    const auto r = io.transcript.draw(
        [&](AggregatePoint& p) { return aggregate_vector(f, p, std::countr_zero(size)); });
    if (!io.valid()) return false;
    auto z = aggregate_eq(f, r);
    std::array<E, 2> values{};
    if (io.proving()) {
      for (size_t j = 0; j < size; ++j) f.add(values[0], f.mulf(z[j], words[j]));
      values[1] = frobenius(f, values[0]);
    }
    if (!io.array(f, values) || values[1] != frobenius(f, values[0])) return false;
    const auto u = io.transcript.draw([&](AggregatePoint& p) { return aggregate_vector(f, p, 2); });
    if (!io.valid()) return false;
    // Frobenius is diagonal in the X^4-7 basis.
    auto x = f.zero();
    x.e[1] = f.base_field().one();
    const auto scale = frobenius(f, x).e[1];
    auto terms = u[1];
    std::array<E, 4> coeff;
    for (size_t j = 0; j < 4; ++j) {
      auto basis = f.zero();
      basis.e[j] = f.base_field().one();
      coeff[j] = f.mulf(f.addf(u[0], terms), basis);
      terms = f.mulf(terms, scale);
    }
    parallel::for_each(size, parallel::grain_for(size, parallel::kChunks), [&](size_t i) {
      for (size_t j = 0; j < 4; ++j) f.add(claim.weights[i], f.mulf(coeff[j], z[i].e[j]));
    });
    for (size_t j = 0; j < 2; ++j) f.add(claim.target, f.mulf(u[j], values[j]));
    Vec().swap(z);

    Vec v, point;
    if (io.proving()) {
      v.resize(size);
      for (size_t j = 0; j < size; ++j) v[j] = f.of_scalar(words[j]);
    }
    auto& w = claim.weights;
    for (size_t half = size / 2; half >= k; half /= 2) {
      std::array<E, 2> pair{};
      if (io.proving()) {
        F::Accum lo{}, high{};
        for (size_t j = 0; j < half; ++j) {
          f.mac(lo, w[j], v[j]);
          f.mac(high, f.subf(w[j + half], w[j]), f.subf(v[j + half], v[j]));
        }
        pair = {f.reduce(lo), f.reduce(high)};
      }
      if (!io.array(f, pair)) return false;
      const E a = io.transcript.draw([&](AggregatePoint& p) { return p.elt(f); });
      if (!io.valid()) return false;
      point.push_back(a);
      const auto slope = f.subf(f.subf(claim.target, f.addf(pair[0], pair[0])), pair[1]);
      claim.target = f.addf(pair[0], f.mulf(a, f.addf(slope, f.mulf(pair[1], a))));
      parallel::for_each(half, parallel::grain_for(half, parallel::kChunks), [&](size_t j) {
        w[j] = switch_line(f, w[j], w[j + half], a);
        if (io.proving()) v[j] = switch_line(f, v[j], v[j + half], a);
      });
    }
    SwitchSchedule grid;
    size_t len = k;
    do {
      len = (len + 15) / 16;
      grid.push_back({len, std::max<size_t>(16, (grid.empty() ? 4 : 8) * len)});
    } while (len > 4096);
    len = (len + 15) / 16;
    grid.push_back({len, std::max<size_t>(16, 8 * std::bit_ceil(len))});
    AggregateDigest child{};
    std::unique_ptr<SwitchCommitment<F>> tree;
    if (source) {
      Vec(v.begin(), v.begin() + k).swap(v);
      tree = std::make_unique<SwitchCommitment<F>>(f, grid[0], v, SwitchDomain<F>(f, grid[0]));
      child = tree->root();
    }
    if (!io.root(child)) return false;
    const auto q = switch_radius_queries(k, n);
    if (!q) return false;
    const auto pos = io.transcript.draw([&](AggregatePoint& p) { return p.subset(n, *q); });
    if (!io.valid()) return false;
    std::vector<std::pair<size_t, AggregateDigest>> layer;
    Vec targets;
    for (size_t j : pos) {
      Column col{};
      if (source) col = source->bytes(j);
      if (!io.raw(col)) return false;
      layer.emplace_back(n + j, leaf(col));
      std::array<E, kRows> el;
      for (size_t i = 0; i < kRows; ++i) {
        auto b = f.of_bytes_subfield(col.data() + 8 * i);
        if (!b) return false;
        el[i] = *b;
      }
      targets.push_back(switch_mle(f, el, point));
    }
    if (!switch_paths(io, root, std::move(layer),
                      [&](size_t j) { return source->tree_.layers_[j]; }))
      return false;
    auto initial = [&](const Vec& scales) {
      SwitchClaim<F> out{Vec(k), f.mulf(claim.target, scales[0])};
      for (size_t i = 0; i < k; ++i) out.weights[i] = f.mulf(w[i], scales[0]);
      Vec().swap(w);
      for (size_t i = 0; i < pos.size(); ++i) f.add(out.target, f.mulf(scales[i + 1], targets[i]));
      SwitchDomain<F>(f, {k, n, kRows, true})
          .add_query_weights(pos, std::span(scales).subspan(1), out.weights);
      return out;
    };
    return recursive_switch_with(f, io, grid, child, 1 + pos.size(), initial, std::move(v),
                                 std::move(tree), true);
  }

 private:
  using Column = std::array<uint8_t, kRows * 8>;
  const F f_{};
  size_t k_, n_;
  BasicMerkleTree<SHA256> tree_;
  std::vector<B> table_;
  AggregateDigest root_{};

  static size_t width(size_t n) {
    check(valid(n), "invalid gold source width");
    return n / kRows;
  }
  static E frobenius(const F& f, E x) {
    auto y = f.one();
    for (auto p = Fp64G::kP; p; p >>= 1) {
      if (p & 1) f.mul(y, x);
      x = f.mulf(x, x);
    }
    return y;
  }
  static AggregateDigest leaf(const Column& column) {
    SHA256 h;
    h.Update(&kMerkleLeafTag, 1);
    h.Update(column.data(), column.size());
    AggregateDigest out;
    h.DigestData(out.data);
    return out;
  }
  Column bytes(size_t j) const {
    Column result;
    for (size_t i = 0; i < kRows; ++i)
      f_.base_field().to_bytes_field(result.data() + 8 * i, table_[kRows * j + i]);
    return result;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
