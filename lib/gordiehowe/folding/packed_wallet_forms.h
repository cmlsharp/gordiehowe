// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_WALLET_FORMS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_WALLET_FORMS_H_

#include "gordiehowe/folding/packed_gold_opening.h"
#include "gordiehowe/folding/packed_wallet_plan.h"
#include "ligero/ligero_param.h"

namespace proofs::gordiehowe::folding {

// Consecutive powers number equations in the public wiring. A new
// independent challenge is used for every family after both roots.
template <class F>
struct PackedWeights {
  using E = typename F::Elt;
  const F& f;
  E value, step;
  E next() {
    auto x = value;
    f.mul(value, step);
    return x;
  }
  static PackedWeights draw(const F& f, AggregateIO& io) {
    auto a = io.transcript.draw([&](AggregatePoint& p) { return aggregate_vector(f, p, 2); });
    return {f, a[0], a[1]};
  }
};

// At fixed native transcript challenges every remaining field equation
// is affine in the canonical word bits. Apply each interpolation adjoint
// once per lane, independent of the number of sampled columns.
template <class F>
class PackedWalletForms {
  using Plan = PackedWalletPlan;
  static constexpr bool binary = F::kCharacteristicTwo;
  using I = std::conditional_t<binary, GF2_128<>, Fp64G2>;
  using E = typename F::Elt;
  using X = typename I::Elt;
  using Vec = std::vector<E>;
  using Grid = SignedWalletOpenedColumns<F>;
  static constexpr size_t k = binary ? 653 : 512, n = binary ? 9795 : 3584, mask = binary ? 34 : 49,
                          rounds = binary ? 10 : 9, count = binary ? 11 : 3,
                          degree = binary ? 29 : 17, width = binary ? 56 : 32;
  const F& f;
  const I inner{};
  const Vec basis;
  Vec subfield;

 public:
  explicit PackedWalletForms(const F& field)
      : f(field), basis(wallet_word_basis(f)), subfield(128) {
    if constexpr (binary) {
      for (size_t i = 0; i < 128; ++i) subfield[i] = f.subf(frobenius(basis[i], 16, f), basis[i]);
    } else {
      for (size_t i = 0; i < 64; ++i) subfield[64 + i] = basis[i];
    }
  }
  // order is H, E, then completed columns in native query order
  template <class Add>
  bool emit(const Plan& plan, PackedWeights<F> weights, E& target, Add add) const {
    size_t bit = 0;
    auto word = [&](size_t msg, E a, E b) {
      for (size_t i = 0; i < 128; ++i, ++bit) {
        auto weight = f.mulf(a, basis[i]);
        if (b != f.zero()) f.add(weight, f.mulf(b, subfield[i]));
        add(bit, 8 * Plan::port(msg + i / 8) + i % 8, weight);
      }
    };
    auto load = [&](const ByteVector& data, size_t j) {
      return *inner.of_bytes_field(data.data() + 16 * j);
    };
    for (const auto& pair : plan.lanes) {
      const auto& d = pair[binary];
      const auto& e = d.eval;
      const auto& c = *e.columns;
      if (c.row_coefficients.size() != 16 * (width - 3) ||
          c.batch.size() != 16 * (width - 1) * (degree + 1) || e.point.size() != rounds * 16 ||
          e.targets.size() != 16 * count || e.coefficients.size() != 16 * count ||
          e.rho.size() != 16 || d.rounds.size() != 16 * (2 * rounds + 1))
        return false;
      auto claim = inner.zero();
      for (size_t j = 0; j < count; ++j)
        inner.add(claim, inner.mulf(load(e.coefficients, j), load(e.targets, j)));
      inner.mul(claim, load(e.rho, 0));
      inner.add(claim, load(d.rounds, 0));
      std::array<X, rounds> r;
      auto lambda = inner.zero();
      for (size_t j = 0; j < rounds; ++j) {
        r[j] = load(e.point, j);
        inner.add(lambda, r[j]);
        const auto lo = load(d.rounds, 2 * j + 1), high = load(d.rounds, 2 * j + 2);
        const auto slope = inner.subf(inner.subf(claim, inner.addf(lo, lo)), high);
        claim = inner.addf(lo, inner.mulf(r[j], inner.addf(slope, inner.mulf(r[j], high))));
      }
      const auto u = weights.next();
      f.add(target, f.mulf(u, wallet_lift(f, claim)));
      const auto eq = LigeroCommon<I>::eq_table(r.data(), rounds, inner);
      Vec h(n), ev(n), upper(degree), columns(width * mask);
      for (size_t j = 0; j < mask; ++j) {
        const size_t pos = c.positions[j];
        if (pos >= n - k) return false;
        const E a = weights.next(), b = weights.next();
        // R + Lambda R' + sum_i A_i C_i - E(y) = 0.
        f.sub(ev[k + pos], a);
        f.add(columns[j * width + 1], a);
        f.add(columns[j * width + 2], f.mulf(a, wallet_lift(f, lambda)));
        for (size_t i = 3; i < width; ++i)
          f.add(columns[j * width + i], f.mulf(a, wallet_lift(f, load(c.row_coefficients, i - 3))));
        // F* + sum_i beta_i(y) C_i - H(y) = 0. Correct the
        // low-degree part with the upper degree values of H.
        f.sub(h[k + pos], b);
        f.add(columns[j * width], b);
        const auto point = Grid::query_point(pos);
        for (size_t i = 0; i < width - 1; ++i) {
          X value = inner.zero();
          for (size_t l = degree + 1; l-- > 0;)
            value = inner.addf(inner.mulf(value, point), load(c.batch, i * (degree + 1) + l));
          f.add(columns[j * width + 1 + i], f.mulf(b, wallet_lift(f, value)));
        }
        const auto w = Grid::query_correction(pos);
        for (size_t t = 0; t < degree; ++t) {
          const auto x = f.mulf(b, wallet_lift(f, w[t]));
          f.add(h[k + t], x);
          f.sub(upper[t], x);
        }
      }
      const auto hw = wallet_interpolation_transpose(f, k, h);
      auto ew = wallet_interpolation_transpose(f, k, ev);
      for (size_t i = mask; i < k; ++i) f.add(ew[i], f.mulf(u, wallet_lift(f, eq[i - mask])));
      for (size_t i = 0; i < k + degree; ++i)
        word(d.h + 16 * i, i < k ? hw[i] : upper[i - k], f.zero());
      for (size_t i = 0; i < k; ++i) word(d.e + 16 * i, ew[i], f.zero());
      for (size_t j = 0; j < mask; ++j)
        for (size_t i = 0; i < width; ++i)
          word(d.columns[j] + 16 * i, columns[j * width + i], i == 3 ? weights.next() : f.zero());
      // Work backwards through each single-hand layer. With z fixed,
      // the private messages contribute (1-z²)c0+z*c1, multiplied by
      // every later square. An intermediate m_A contributes -m_B here
      // and the product of all squares at the next layer. Combine the
      // two coefficients before emitting its bits in transcript order.
      size_t start = 0;
      E carry = f.zero();
      const auto& points = d.gkr.points;
      for (size_t i = 0; i < points.size(); ++i) {
        const auto& end = points[i];
        if (end.kind != IssuedRounds::Point::kD) continue;
        const auto r = inner.of_bytes_field(end.head.data());
        const auto t = inner.of_bytes_field(end.replacement.data());
        if (!r || !t || *r == inner.zero()) return false;
        const E layer = weights.next();
        E scale = layer;
        const E terminal = f.mulf(scale, wallet_lift(f, *r));
        f.add(target, f.mulf(terminal, wallet_lift(f, *t)));
        std::vector<std::array<E, 2>> coefficients(i - start);
        for (size_t j = i; j-- > start;) {
          const auto z = inner.of_bytes_field(points[j].head.data());
          if (!z || points[j].kind != IssuedRounds::Point::kPair) return false;
          auto& pair = coefficients[j - start];
          pair[1] = f.mulf(scale, wallet_lift(f, *z));
          const auto next = f.mulf(pair[1], wallet_lift(f, *z));
          pair[0] = f.subf(scale, next);
          scale = next;
        }
        if (start) word(d.gkr_start + points[start - 1].start(), f.addf(carry, scale), f.zero());
        if (i + 2 < points.size()) {
          const auto mb = inner.of_bytes_field(d.gkr.payload.data() + points[i + 1].start() + 16);
          if (!mb) return false;
          carry = f.negf(f.mulf(layer, wallet_lift(f, *mb)));
        }
        for (size_t j = start; j < i; ++j)
          for (size_t k = 0; k < 2; ++k)
            word(d.gkr_start + points[j].start() + 16 * k, coefficients[j - start][k], f.zero());
        word(d.gkr_start + end.start(), terminal, f.zero());
        start = i + 2;
      }
    }
    return true;
  }
};

class PackedWalletEquations {
  using Plan = PackedWalletPlan;
  using Gold = PackedGoldOpening;
  using A = Fp64G4;
  using H = GF2_256<>;
  using B = Fp64G::Elt;
  using E = A::Elt;
  using Vec = std::vector<E>;
  const Plan& plan_;
  const A a_{};
  const H h_{};
  const size_t bits_, size_;

  template <class Fn>
  void odd_bytes(Fn visit) const {
    size_t at = 0;
    auto span = [&](size_t base, size_t bytes) {
      for (size_t i = 0; i < bytes; ++i) visit(at++, base + i);
    };
    for (const auto& lane : plan_.lanes) {
      const auto& d = lane[0];
      span(d.h, Plan::kH[0]);
      span(d.e, Plan::kE[0]);
      for (auto col : d.columns) span(col, 32 * 16);
      for (const auto& p : d.gkr.points) {
        if (p.kind != IssuedRounds::Point::kMasked)
          span(d.gkr_start + p.start(), p.width());
        else if (&p != &d.gkr.points.back())
          span(d.gkr_start + p.start(), 16);
      }
    }
    check(8 * at == bits_, "odd bridge length");
  }

 public:
  static size_t bits(size_t wallets, bool early) { return 128 * Plan::odd_words(early) * wallets; }
  static size_t words(size_t wallets, bool early = false) {
    return std::bit_ceil(bits(wallets, early) / 64 * 65);
  }
  explicit PackedWalletEquations(const Plan& p)
      : plan_(p), bits_(bits(p.lanes.size(), p.early)), size_(words(p.lanes.size(), p.early)) {}

  std::vector<B> assignment() const {
    std::vector<B> data(size_, B{0});
    std::array<uint8_t, 8> limb;
    odd_bytes([&](size_t j, size_t msg) {
      const auto x = plan_.byte(msg);
      limb[j % 8] = x;
      for (size_t i = 0; i < 8; ++i) data[8 * j + i].n = (x >> i) & 1;
      if (j % 8 == 7) data[bits_ + j / 8] = wallet_limb_quotient(a_, limb.data()).e[0];
    });
    return data;
  }

  bool counts(AggregateIO& io, std::span<const B> values, H::Elt r, AggregateCounts& out) const {
    if (io.proving()) {
      aggregate_bit_weights(h_, r, (bits_ + 255) / 256, [&](size_t i, auto weight) {
        if (i >= bits_ || !values[i].n) return;
        const auto limbs = weight.unpack().u64();
        for (size_t j = 0; j < 4; ++j)
          for (auto v = limbs[j]; v; v &= v - 1) ++out[64 * j + std::countr_zero(v)];
      });
    }
    std::array<uint8_t, 1024> raw{};
    for (size_t i = 0; i < 256; ++i) u32_to_le(raw.data() + 4 * i, out[i]);
    if (!io.string(raw)) return false;
    for (size_t i = 0; i < 256; ++i) {
      out[i] = u32_of_le(raw.data() + 4 * i);
      if (out[i] > bits_) return false;
    }
    return true;
  }

  bool binary(AggregateIO& io, H::Elt r, const AggregateCounts& counts, const AggregateDigest& root,
              std::span<const uint32_t> tape) const {
    const auto links = PackedWeights<H>::draw(h_, io);
    const auto parity = io.transcript.draw([&](AggregatePoint& p) { return p.elt(h_); });
    const auto forms = PackedWeights<H>::draw(h_, io);
    if (!io.valid()) return false;
    auto generate = [&](auto& out) {
      using X = H::Elt;
      auto weight = links;
      // Compare each run in pieces of up to 256 bits. Its binary polynomial
      // basis representation is injective on this many Boolean coordinates.
      std::array<X, 256> mono;
      mono[0] = h_.one();
      for (size_t j = 1; j < 256; ++j) mono[j] = h_.mulf(mono[j - 1], h_.of_scalar_field(2));
      for (const auto& link : plan_.links) {
        for (size_t off = 0; off < link.length; off += 32) {
          const auto scale = weight.next();
          const auto n = std::min<size_t>(32, link.length - off);
          if (link.fixed) {
            std::array<uint8_t, 32> bytes{};
            std::copy_n(plan_.constants.data() + link.src + off, n, bytes.data());
            h_.add(out.target, h_.mulf(scale, *h_.of_bytes_field(bytes.data())));
          }
          auto w = scale;
          for (size_t i = 0; i < 8 * n; ++i) {
            out.add(h_, 8 * (link.dest + off) + i, w);
            if (!link.fixed) out.add(h_, 8 * (link.src + off) + i, w);
            w = h_.mulf(w, mono[1]);
          }
        }
      }
      const auto scale = parity;
      std::array<uint8_t, 32> bytes{};
      for (size_t i = 0; i < 256; ++i) bytes[i / 8] |= (counts[i] & 1) << (i % 8);
      h_.add(out.target, h_.mulf(scale, *h_.of_bytes_field(bytes.data())));
      auto power = scale;
      odd_bytes([&](size_t j, size_t msg) {
        const auto dst = 8 * Plan::port(msg);
        for (size_t i = 0; i < 8; ++i) out.add(h_, dst + i, h_.mulf(power, mono[(j % 32) * 8 + i]));
        if (j % 32 == 31) h_.mul(power, r);
      });
      return PackedWalletForms<H>(h_).emit(
          plan_, forms, out.target, [&](size_t, size_t dst, auto x) { out.add(h_, dst, x); });
    };
    if (plan_.early)
      return PackedTranscriptRows().run(io, root, tape,
                                        PackedTranscriptRows::count(plan_.blocks.size()), generate);
    return PackedShaRows().run(io, root, tape, plan_.blocks.size(), generate);
  }

  bool odd(AggregateIO& io, const AggregateDigest& root, const Gold* source,
           std::span<const B> words, H::Elt r, const AggregateCounts& counts) const {
    if (!Gold::valid(size_) || (io.proving() && words.size() != size_)) return false;
    E claim{};
    Vec linear(size_);
    if (!PackedWalletForms<A>(a_).emit(plan_, PackedWeights<A>::draw(a_, io), claim,
                                       [&](size_t i, size_t, auto x) { a_.add(linear[i], x); }))
      return false;
    const auto u =
        io.transcript.draw([&](AggregatePoint& p) { return aggregate_vector(a_, p, 256); });
    if (!io.valid()) return false;
    std::array<std::array<E, 256>, 32> lookup{};
    for (size_t j = 0; j < 32; ++j)
      for (unsigned b = 1; b < 256; ++b)
        lookup[j][b] = a_.addf(lookup[j][b & (b - 1)], u[8 * j + std::countr_zero(b)]);
    for (size_t j = 0; j < 256; ++j) a_.add(claim, a_.mulf(u[j], a_.of_scalar(counts[j])));
    aggregate_bit_weights(h_, r, (bits_ + 255) / 256, [&](size_t i, auto weight) {
      if (i >= bits_) return;
      std::array<uint8_t, 32> bytes;
      h_.to_bytes_field(bytes.data(), weight);
      for (size_t j = 0; j < 32; ++j) a_.add(linear[i], lookup[j][bytes[j]]);
    });

    // Form V^T (L + M V). For each limb, M contains the Boolean
    // diagonal and the high-bit times quotient terms. Enforce
    // (32 - sum(high)) t = low, which rejects exactly x >= p.
    auto boolean = PackedWeights<A>::draw(a_, io);
    auto canonical = PackedWeights<A>::draw(a_, io);
    if (!io.valid()) return false;
    auto matrix = [&](auto diag, auto cross) {
      auto b = boolean, c = canonical;
      for (size_t j = 0; j < bits_ / 64; ++j) {
        const E coef = c.next();
        for (size_t i = 0; i < 64; ++i) {
          const size_t slot = 64 * j + i;
          diag(slot, b.next());
          if (i >= 32) cross(slot, bits_ + j, coef);
        }
      }
    };
    auto c = canonical;
    for (size_t j = 0; j < bits_ / 64; ++j) {
      const E coef = c.next();
      a_.add(linear[bits_ + j], a_.mulf(coef, B{32}));
      for (size_t i = 0; i < 32; ++i)
        a_.sub(linear[64 * j + i], a_.mulf(coef, B{uint64_t{1} << i}));
    }
    Vec v, w, z;
    if (io.proving()) {
      v.resize(size_);
      for (size_t i = 0; i < size_; ++i) v[i] = a_.of_scalar(words[i]);
    }
    matrix([&](size_t i, E d) { a_.sub(linear[i], d); }, [](size_t, size_t, E) {});
    if (io.proving()) {
      w = linear;
      matrix([&](size_t i, E d) { a_.add(w[i], a_.mulf(d, words[i])); },
             [&](size_t i, size_t j, E d) { a_.sub(w[i], a_.mulf(d, words[j])); });
    }
    if (!packed_product(a_, io, size_, v, w, claim, z)) return false;
    std::array<E, 2> pair{};
    if (io.proving()) pair = {v.front(), w.front()};
    Vec().swap(v);
    Vec().swap(w);
    if (!io.array(a_, pair) || a_.mulf(pair[0], pair[1]) != claim) return false;
    auto eq = aggregate_eq(a_, z);
    E dot{};
    for (size_t i = 0; i < size_; ++i) a_.add(dot, a_.mulf(linear[i], eq[i]));
    const auto scale = io.transcript.draw([&](AggregatePoint& p) { return p.elt(a_); });
    if (!io.valid()) return false;
    for (size_t i = 0; i < size_; ++i) linear[i] = a_.mulf(scale, eq[i]);
    matrix([&](size_t i, E d) { a_.add(linear[i], a_.mulf(d, eq[i])); },
           [&](size_t i, size_t j, E d) { a_.sub(linear[j], a_.mulf(d, eq[i])); });
    Vec().swap(eq);
    const auto target = a_.addf(a_.subf(pair[1], dot), a_.mulf(scale, pair[0]));
    return Gold::run(io, root, words, source, {std::move(linear), target});
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
