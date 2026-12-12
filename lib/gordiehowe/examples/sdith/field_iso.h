// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: SDitH's field K = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)
// inside a binary domain's field F.
//
// xi is a root in F of K's modulus p, so the GF(2)-linear map that sends
// the polynomial sum_i a_i X^i to sum_i a_i xi^i is a field embedding of K
// in F, and 1, xi, .., xi^127 are independent over GF(2): an element of the
// image has exactly one bit vector (bits). In GF(2^128) with the same
// modulus (GF2_128) xi is the field's generator and the embedding is the
// identity on bit strings. In a larger field (GF(2^256)) xi is found by
// equal-degree splitting: p is irreducible over GF(2) and splits in F, and
// for delta in F the polynomial T(Y) = sum_{i < [F : GF(2)]} (delta Y)^(2^i)
// mod p takes the value Tr(delta rho) in {0, 1} at each root rho, so gcd(T,
// g) and gcd(T + 1, g) split a product g of linear factors of p; the
// factor of lower degree is kept until it is linear. The result is checked
// (p(xi) = 0), so a failure of the search cannot yield a wrong embedding.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_FIELD_ISO_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_FIELD_ISO_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

#include "gordiehowe/examples/sdith/sdith_host.h"

namespace proofs::gordiehowe::examples::sdith {

template <class F>
struct FieldIso {
  using E = typename F::Elt;
  using G = host::G;
  using Poly = std::vector<E>;  // coefficients, lowest first, no zero top

  E xi;
  std::array<E, 128> pow;  // xi^i
  // The echelon form of the powers over GF(2): row r has its lowest set
  // coordinate at pivot[r], and is the sum of the powers in mask[r].
  std::vector<E> rows;
  std::vector<size_t> pivot;
  std::vector<G> mask;

  static E eval_modulus(const F &f, const E &x) {
    E y = f.one(), p = x;  // 1 + x
    f.add(y, p);
    p = f.mulf(p, x);  // x^2
    f.add(y, p);
    E q = p;
    for (unsigned i = 2; i < 7; ++i) q = f.mulf(q, x);  // x^7
    f.add(y, q);
    for (unsigned i = 7; i < 128; ++i) q = f.mulf(q, x);  // x^128
    f.add(y, q);
    return y;
  }

  static void trim(const F &f, Poly &a) {
    while (!a.empty() && a.back() == f.zero()) a.pop_back();
  }
  // A mod B, B nonzero.
  static Poly rem(const F &f, Poly a, const Poly &b) {
    const E inv = f.invertf(b.back());
    trim(f, a);
    while (a.size() >= b.size()) {
      const E c = f.mulf(a.back(), inv);
      const size_t at = a.size() - b.size();
      for (size_t i = 0; i < b.size(); ++i) f.add(a[at + i], f.mulf(c, b[i]));
      trim(f, a);
    }
    return a;
  }
  static Poly gcd(const F &f, Poly a, Poly b) {
    trim(f, a);
    trim(f, b);
    while (!b.empty()) {
      Poly r = rem(f, a, b);
      a = std::move(b);
      b = std::move(r);
    }
    return a;
  }
  // The square of A modulo p (Frobenius on the coefficients, exponents
  // doubled, then X^128 = X^7 + X^2 + X + 1).
  static Poly square_mod(const F &f, const Poly &a) {
    Poly s(256, f.zero());
    for (size_t i = 0; i < a.size(); ++i) s[2 * i] = f.mulf(a[i], a[i]);
    for (size_t d = 255; d >= 128; --d) {
      const E c = s[d];
      s[d] = f.zero();
      for (unsigned t : {7u, 2u, 1u, 0u}) f.add(s[d - 128 + t], c);
    }
    s.resize(128);
    return s;
  }

  static E find_root(const F &f) {
    const E x = f.of_scalar_field(2);
    if (eval_modulus(f, x) == f.zero()) return x;
    Poly g(129, f.zero());
    g[0] = g[1] = g[2] = g[7] = g[128] = f.one();
    E delta = x;
    for (unsigned tries = 0; g.size() > 2 && tries < 256; ++tries) {
      // T = sum_i (delta Y)^(2^i) mod p.
      Poly u(128, f.zero());
      u[1] = delta;
      Poly t = u;
      for (size_t i = 1; i < F::kBits; ++i) {
        u = square_mod(f, u);
        for (size_t j = 0; j < 128; ++j) f.add(t[j], u[j]);
      }
      Poly g0 = gcd(f, g, t);
      f.add(t[0], f.one());
      Poly g1 = gcd(f, g, t);
      if (g0.size() > 1 && g1.size() > 1)
        g = g0.size() <= g1.size() ? std::move(g0) : std::move(g1);
      delta = f.mulf(delta, x);
    }
    if (g.size() != 2)
      throw std::runtime_error("sdith: no root of K's modulus in the field");
    // g = c_1 Y + c_0.
    return f.mulf(g[0], f.invertf(g[1]));
  }

  explicit FieldIso(const F &f) : xi(find_root(f)) {
    if (eval_modulus(f, xi) != f.zero())
      throw std::runtime_error("sdith: xi is not a root of K's modulus");
    E p = f.one();
    for (unsigned i = 0; i < 128; ++i) {
      pow[i] = p;
      p = f.mulf(p, xi);
    }
    for (unsigned i = 0; i < 128; ++i) {
      E v = pow[i];
      G m = host::monomial(i);
      for (size_t r = 0; r < rows.size(); ++r)
        if (v[pivot[r]]) {
          f.add(v, rows[r]);
          m ^= mask[r];
        }
      size_t at = 0;
      while (at < F::kBits && !v[at]) ++at;
      if (at == F::kBits)
        throw std::runtime_error("sdith: dependent powers of xi");
      rows.push_back(v);
      pivot.push_back(at);
      mask.push_back(m);
    }
  }

  // The image of A.
  E embed(const F &f, const G &a) const {
    E v = f.zero();
    for (unsigned i = 0; i < 128; ++i)
      if (a.bit(i)) f.add(v, pow[i]);
    return v;
  }
  // The element of K whose image is V; throws when V is outside the image.
  G bits(const F &f, E v) const {
    G m;
    for (size_t r = 0; r < rows.size(); ++r)
      if (v[pivot[r]]) {
        f.add(v, rows[r]);
        m ^= mask[r];
      }
    if (v != f.zero())
      throw std::runtime_error("sdith: a value outside K's image");
    return m;
  }
};

}  // namespace proofs::gordiehowe::examples::sdith

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_FIELD_ISO_H_
