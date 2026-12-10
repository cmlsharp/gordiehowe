// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHAKE_PATH_FOLD_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHAKE_PATH_FOLD_H_

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/examples/slh_dsa/slh_dsa.h"

namespace proofs::gordiehowe::examples::slh_dsa::path_fold {

using Poly = std::vector<uint8_t>;
using Lanes = std::array<uint64_t, 25>;
constexpr size_t kStateBits = 1600;
constexpr size_t kRounds = 24;

// GF(2), GF(4), or GF(16), represented in the polynomial basis of p.
struct SmallField {
  unsigned degree, p;

  explicit SmallField(size_t calls) {
    if (calls == 0 || calls > 16) throw std::invalid_argument("fold width must be 1..16");
    degree = calls <= 2 ? 1 : calls <= 4 ? 2 : 4;
    p = degree == 1 ? 3 : degree == 2 ? 7 : 0x13;
  }

  uint8_t mul(unsigned a, unsigned b) const {
    unsigned product = 0;
    while (b) {
      if (b & 1) product ^= a;
      b >>= 1;
      a <<= 1;
      if (a >> degree) a ^= p;
    }
    return uint8_t(product);
  }

  uint8_t inv(unsigned a) const {
    for (unsigned b = 1; b < (1u << degree); ++b)
      if (mul(a, b) == 1) return uint8_t(b);
    throw std::logic_error("noninvertible interpolation denominator");
  }

  Poly product(const Poly &a, const Poly &b) const {
    Poly out(a.size() + b.size() - 1);
    for (size_t i = 0; i < a.size(); ++i)
      for (size_t j = 0; j < b.size(); ++j) out[i + j] ^= mul(a[i], b[j]);
    return out;
  }

  Poly zeros(size_t count, size_t skip) const {
    Poly z{1};
    for (size_t i = 0; i < count; ++i)
      if (i != skip) z = product(z, {uint8_t(i), 1});
    return z;
  }
};

// For each pair i,j precompute the coefficients of
// (L_i L_j - [i=j] L_i) / Z. They are small-field elements, each stored
// in degree bits. Z vanishes at the distinct call indices, L_i is Lagrange.
template <class F>
struct Layout {
  using E = typename F::Elt;
  size_t width, planes;
  SmallField small;
  std::vector<E> weights, correction_weights;
  std::vector<std::vector<uint64_t>> pair_masks;

  Layout(const F &f, size_t count) : width(count), planes(0), small(count) {
    static_assert(F::kBits == 128);
    planes = (count - 1) * small.degree;
    const E theta = f.of_scalar_field(2);
    // Every proper subfield of GF(2^128) lies in GF(2^64). A full-degree
    // evaluation point rules out cancellation of a nonzero residual.
    E conjugate = theta;
    for (size_t i = 0; i < 64; ++i) conjugate = f.mulf(conjugate, conjugate);
    if (conjugate == theta || 2 * count - 2 >= 128 / small.degree)
      throw std::logic_error("insufficient degree for exact path folding");
    E omega = f.one();
    if (small.degree > 1) {
      bool found = false;
      for (unsigned n = 2; n < 65536 && !found; ++n) {
        omega = f.of_scalar(n);
        E value = f.one();
        for (unsigned bit = small.degree; bit-- > 0;) {
          value = f.mulf(value, omega);
          if (small.p >> bit & 1) f.add(value, f.one());
        }
        found = value == f.zero();
      }
      if (!found) throw std::logic_error("missing small-field embedding");
    }
    std::vector<E> basis(small.degree, f.one());
    for (size_t b = 1; b < basis.size(); ++b) basis[b] = f.mulf(basis[b - 1], omega);
    auto lift = [&](uint8_t a) {
      E x = f.zero();
      for (size_t b = 0; b < basis.size(); ++b)
        if ((a >> b) & 1) f.add(x, basis[b]);
      return x;
    };
    auto evaluate = [&](const Poly &a) {
      E x = f.zero();
      for (size_t j = a.size(); j-- > 0;) x = f.addf(f.mulf(x, theta), lift(a[j]));
      return x;
    };

    const auto z = small.zeros(count, count);
    std::vector<Poly> lagrange;
    for (size_t i = 0; i < count; ++i) {
      Poly l = small.zeros(count, i);
      uint8_t denom = 1;
      for (size_t j = 0; j < count; ++j)
        if (j != i) denom = small.mul(denom, i ^ j);
      const uint8_t inv = small.inv(denom);
      for (auto &c : l) c = small.mul(c, inv);
      weights.push_back(evaluate(l));
      lagrange.push_back(std::move(l));
    }

    E scale = evaluate(z);
    for (size_t j = 0; j + 1 < count; ++j) {
      for (auto b : basis) correction_weights.push_back(f.mulf(scale, b));
      scale = f.mulf(scale, theta);
    }
    pair_masks.assign(count, std::vector<uint64_t>(count));
    for (size_t i = 0; i < count; ++i) {
      for (size_t j = i; j < count; ++j) {
        Poly p = small.product(lagrange[i], lagrange[j]);
        if (i == j)
          for (size_t v = 0; v < count; ++v) p[v] ^= lagrange[i][v];
        for (size_t v = p.size(); v-- > count;) {
          const uint8_t digit = p[v];
          pair_masks[i][j] |= uint64_t(digit) << ((v - count) * small.degree);
          for (size_t h = 0; h <= count; ++h) p[v - count + h] ^= small.mul(digit, z[h]);
        }
        if (std::any_of(p.begin(), p.end(), [](auto a) { return a != 0; }))
          throw std::logic_error("nonzero fold quotient remainder");
      }
    }
  }
};

inline Lanes linear(const Lanes &in) {
  Lanes out{};
  std::array<uint64_t, 5> c{};
  for (size_t z = 0; z < in.size(); ++z) c[z % 5] ^= in[z];
  for (size_t y = 0; y < 5; ++y)
    for (size_t x = 0; x < 5; ++x)
      out[y + 5 * ((2 * x + 3 * y) % 5)] =
          std::rotl(in[x + 5 * y] ^ c[(x + 4) % 5] ^ std::rotl(c[(x + 1) % 5], 1),
                    int(lib::keccak::kRho[x][y]));
  return out;
}

struct Call {
  Lanes input{};
  std::array<Lanes, kRounds> after;

  explicit Call(const std::vector<uint8_t> &message) {
    if (message.size() >= 136) throw std::invalid_argument("expected one short SHAKE block");
    for (size_t i = 0; i < message.size(); ++i)
      input[i / 8] |= uint64_t(message[i]) << (8 * (i % 8));
    input[message.size() / 8] ^= uint64_t(0x1f) << (8 * (message.size() % 8));
    input[16] ^= uint64_t(0x80) << 56;
    Lanes state = input;
    for (size_t r = 0; r < kRounds; ++r) {
      lib::keccak::keccak_round_lanes(state.data(), r);
      after[r] = state;
    }
  }

  const Lanes &before(size_t r) const { return r ? after[r - 1] : input; }

  std::vector<uint8_t> digest() const {
    std::vector<uint8_t> out(16);
    for (size_t i = 0; i < out.size(); ++i) out[i] = uint8_t(after.back()[i / 8] >> (8 * (i % 8)));
    return out;
  }
};

template <class F>
std::vector<Lanes> correction(const Layout<F> &layout, const std::vector<Call> &calls, size_t first,
                              size_t round) {
  std::vector<Lanes> b(layout.width);
  for (size_t i = 0; i < b.size(); ++i) b[i] = linear(calls.at(first + i).before(round));
  std::vector<Lanes> result(layout.planes, Lanes{});
  for (size_t i = 0; i < b.size(); ++i) {
    for (size_t j = i; j < b.size(); ++j) {
      auto mask = layout.pair_masks[i][j];
      if (!mask) continue;
      Lanes terms;
      for (size_t y = 0; y < 5; ++y) {
        for (size_t x = 0; x < 5; ++x) {
          const size_t u = 5 * y + (x + 1) % 5, v = 5 * y + (x + 2) % 5;
          terms[5 * y + x] = ~b[i][u] & b[j][v];
          if (i != j) terms[5 * y + x] ^= ~b[j][u] & b[i][v];
        }
      }
      while (mask) {
        auto &dest = result[std::countr_zero(mask)];
        for (size_t z = 0; z < dest.size(); ++z) dest[z] ^= terms[z];
        mask &= mask - 1;
      }
    }
  }
  return result;
}

// The graph consumes its SHAKE outputs in the original order. Only the
// permutation equations are folded; pad bytes, addresses, chain injection,
// left/right routing, and the public endpoint remain literal constraints.
template <class F>
struct Fold {
  using Bits = Expr<F, Bit>;
  using Fields = Expr<F, Field>;
  using Handle = Ref<F, Bit, Committed>;
  Domain<F> &h;
  size_t count, width;
  lib::keccak::SpongeBatch<F> stock;
  std::vector<Bits> ins;
  std::vector<Layout<F>> groups;
  std::optional<Handle> states, corrections;
  size_t total_planes = 0;

  Fold(Domain<F> &domain, size_t n, size_t w)
      : h(domain), count(n), width(w), stock(lib::keccak::keccak_batch(h, "path.stock")) {
    if (w == 0 || w > 16 || n == 0)
      throw std::invalid_argument("invalid path fold width or length");
    if (w == 1) return;
    states = h.priv(Bit{}, "path.states", count * kRounds * kStateBits);
    for (size_t start = 0; start < count; start += w) {
      groups.emplace_back(h.field(), std::min(w, count - start));
      total_planes += groups.back().planes;
    }
    if (total_planes)
      corrections = h.priv(Bit{}, "path.quotients", total_planes * kRounds * kStateBits);
  }

  Bits post(size_t call, size_t r) const {
    const size_t offset = (call * kRounds + r) * kStateBits;
    return Bits(*states).slice(offset, offset + kStateBits).reshape(Shape{5, 5, 64});
  }

  Bits hash(const Bits &msg) {
    const auto idx = ins.size();
    if (idx >= count || msg.size() % 8 || msg.size() / 8 >= 136)
      throw std::invalid_argument("invalid SHAKE path input");
    if (width == 1) {
      ins.push_back(msg);
      return Bits(lib::keccak::shake256(stock, std::to_string(idx), msg, 16).out).flat();
    }
    std::vector<uint8_t> tail(200 - msg.size() / 8);
    tail[0] = 0x1f;
    tail[135 - msg.size() / 8] ^= 0x80;
    ins.push_back(
        msg.flat().concat(lib::keccak::constant_input(h, {tail})).reshape(Shape{5, 5, 64}));
    return post(idx, kRounds - 1).flat().slice(0, 128);
  }

  void finish() {
    if (ins.size() != count) throw std::logic_error("wrong number of path calls");
    size_t first = 0, base = 0;
    for (const auto &g : groups) {
      for (size_t r = 0; r < kRounds; ++r) {
        const auto name = "path.fold." + std::to_string(first) + "." + std::to_string(r);
        auto in = [&](size_t i) { return r ? post(first + i, r - 1) : ins[first + i]; };
        if (g.width == 1) {
          assert_equal(post(first, r), lib::keccak::keccak_round(in(0), r), name);
          continue;
        }
        Fields a = g.weights[0] * in(0), out = g.weights[0] * post(first, r);
        for (size_t i = 1; i < g.width; ++i) {
          a = a + g.weights[i] * in(i);
          out = out + g.weights[i] * post(first + i, r);
        }
        const auto c = a.sum(0);
        a = a + c.rotate(1, 0) + c.rotate(-1, 0).rotate(1, 1);
        a = a[lib::keccak::rho_pi()];
        auto expected = out + a + lib::keccak::round_constant(r);
        for (size_t j = 0; j < g.planes; ++j) {
          const size_t off = (base + r * g.planes + j) * kStateBits;
          const auto bit = Bits(*corrections).slice(off, off + kStateBits).reshape(Shape{5, 5, 64});
          expected = expected + g.correction_weights[j] * bit;
        }
        assert_equal((a.rotate(-1, 1) + 1) * a.rotate(-2, 1), expected, name);
      }
      first += g.width;
      base += kRounds * g.planes;
    }
  }

  template <class Assignment>
  void assign(Assignment &w, const std::vector<Call> &calls,
              bool corrupt_correction = false) const {
    if (!states) return;
    if (calls.size() != count) throw std::logic_error("wrong number of trace calls");
    using E = typename F::Elt;
    std::vector<E> raw, qs;
    auto append = [&](std::vector<E> &v, const Lanes &lanes) {
      for (auto word : lanes)
        for (unsigned i = 0; i < 64; ++i) v.push_back(ct::bit_elt(h.field(), (word >> i) & 1));
    };
    raw.reserve(count * kRounds * kStateBits);
    for (const auto &call : calls)
      for (const auto &state : call.after) append(raw, state);
    w.set(*states, std::move(raw));
    qs.reserve(total_planes * kRounds * kStateBits);
    size_t first = 0;
    for (const auto &g : groups) {
      for (size_t r = 0; r < kRounds; ++r)
        for (const auto &plane : correction(g, calls, first, r)) append(qs, plane);
      first += g.width;
    }
    if (corrections) {
      if (corrupt_correction) h.field().add(qs.at(qs.size() / 2), h.field().one());
      w.set(*corrections, std::move(qs));
    }
  }
};

}  // namespace proofs::gordiehowe::examples::slh_dsa::path_fold
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHAKE_PATH_FOLD_H_
