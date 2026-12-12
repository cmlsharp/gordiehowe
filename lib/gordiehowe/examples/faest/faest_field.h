// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: FAEST's field GF(2^128) = GF(2)[X] / (X^128 + X^7 + X^2 + X +
// 1) inside a binary domain's field F of 128 or 256 bits.
//
// rho is a root in F of the modulus P, so the GF(2)-linear map that sends
// sum_i a_i X^i to sum_i a_i rho^i is a field embedding (Lift): the proof
// of possession computes FAEST's field arithmetic (the VOLE and ZK hashes,
// the QuickSilver constraints) natively in F on embedded values. P is
// irreducible of degree 128, so 1, rho, ..., rho^127 are independent over
// GF(2): 128 committed bits b determine sum_i b_i rho^i and are determined
// by it, which is how a value of FAEST's field meets the bits a hash reads.
//
// For F = GF(2^128) with the same modulus, rho is F's generator. For F =
// GF(2^256), which contains GF(2^128), rho is found by equal-degree
// factorization of P over F: P splits into linear factors, and gcd(P,
// Tr(beta X)) for the absolute trace Tr splits its roots by the bit
// Tr(beta r) (Cantor and Zassenhaus's method in characteristic 2). The
// root found is checked by evaluating P.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_FAEST_FIELD_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_FAEST_FIELD_H_

#include <array>
#include <cstddef>
#include <stdexcept>
#include <vector>

#include "gordiehowe/examples/faest/faest_host.h"

namespace proofs::gordiehowe::examples::faest {

namespace field_internal {

// Polynomials over F, coefficient of X^i at index i, without leading zeros.
template <class F>
using Poly = std::vector<typename F::Elt>;

template <class F>
void trim(const F &f, Poly<F> &a) {
  while (!a.empty() && a.back() == f.zero()) a.pop_back();
}
// A mod G for a monic G.
template <class F>
void reduce(const F &f, Poly<F> &a, const Poly<F> &g) {
  const size_t n = g.size() - 1;
  for (size_t d = a.size(); d-- > n;) {
    const auto c = a[d];
    if (c == f.zero()) continue;
    for (size_t k = 0; k < n; ++k)
      if (g[k] != f.zero()) f.add(a[d - n + k], f.mulf(c, g[k]));
    a[d] = f.zero();
  }
  if (a.size() > n) a.resize(n);
  trim(f, a);
}
template <class F>
void make_monic(const F &f, Poly<F> &a) {
  const auto inv = f.invertf(a.back());
  for (auto &c : a) c = f.mulf(c, inv);
}
// The monic greatest common divisor of A and B.
template <class F>
Poly<F> gcd(const F &f, Poly<F> a, Poly<F> b) {
  trim(f, a);
  trim(f, b);
  while (!b.empty()) {
    make_monic(f, b);
    reduce(f, a, b);
    a.swap(b);
  }
  if (!a.empty()) make_monic(f, a);
  return a;
}
// A / B for monic A and B with B dividing A.
template <class F>
Poly<F> quotient(const F &f, Poly<F> a, const Poly<F> &b) {
  const size_t n = b.size() - 1;
  Poly<F> q(a.size() - n, f.zero());
  for (size_t d = a.size(); d-- > n;) {
    const auto c = a[d];
    q[d - n] = c;
    for (size_t k = 0; k <= n; ++k) f.add(a[d - n + k], f.mulf(c, b[k]));
  }
  return q;
}

}  // namespace field_internal

// P at X, for P = X^128 + X^7 + X^2 + X + 1.
template <class F>
typename F::Elt p128_at(const F &f, const typename F::Elt &x) {
  auto pw = f.one(), y = f.one();
  for (unsigned i = 1; i <= 128; ++i) {
    pw = f.mulf(pw, x);
    if (i == 1 || i == 2 || i == 7 || i == 128) f.add(y, pw);
  }
  return y;
}

// A root of P in F (above).
template <class F>
typename F::Elt p128_root(const F &f) {
  using E = typename F::Elt;
  using namespace field_internal;  // NOLINT
  const E x = f.of_scalar_field(2);
  if (F::kBits == 128) {
    if (p128_at(f, x) != f.zero())
      throw std::runtime_error("faest: the field's modulus is not FAEST's");
    return x;
  }
  Poly<F> g(129, f.zero());
  for (unsigned i : {0u, 1u, 2u, 7u, 128u}) g[i] = f.one();
  E beta = f.one();
  for (unsigned trial = 0; g.size() > 2; ++trial) {
    if (trial > 4 * F::kBits)
      throw std::runtime_error("faest: no root of the field's modulus");
    beta = f.mulf(beta, x);
    const size_t n = g.size() - 1;
    // Tr(beta X) mod g: the sum of the kBits conjugates of beta X.
    Poly<F> cur{f.zero(), beta};
    reduce(f, cur, g);
    Poly<F> tr = cur;
    for (size_t i = 1; i < F::kBits; ++i) {
      Poly<F> sq(2 * cur.size(), f.zero());
      for (size_t j = 0; j < cur.size(); ++j) sq[2 * j] = f.mulf(cur[j], cur[j]);
      reduce(f, sq, g);
      cur.swap(sq);
      if (tr.size() < cur.size()) tr.resize(cur.size(), f.zero());
      for (size_t j = 0; j < cur.size(); ++j) f.add(tr[j], cur[j]);
    }
    const Poly<F> part = gcd<F>(f, g, tr);
    if (part.size() < 2 || part.size() == g.size()) continue;
    g = part.size() - 1 <= n / 2 ? part : quotient<F>(f, g, part);
  }
  const E root = g[0];  // g = X + root
  if (p128_at(f, root) != f.zero())
    throw std::runtime_error("faest: the root of the field's modulus");
  return root;
}

// The embedding of FAEST's GF(2^128) in F.
template <class F>
struct Lift {
  using E = typename F::Elt;
  E root;
  std::array<E, 128> power;  // rho^0 .. rho^127

  explicit Lift(const F &f) : root(p128_root(f)) {
    power[0] = f.one();
    for (unsigned i = 1; i < 128; ++i) power[i] = f.mulf(power[i - 1], root);
  }
  E operator()(const F &f, const host::Gf &a) const {
    E r = f.zero();
    for (unsigned i = 0; i < 128; ++i)
      if (a.bit(i)) f.add(r, power[i]);
    return r;
  }
  // Test: the embedding is multiplicative on a few pairs.
  void check(const F &f) const {
    host::Gf a{0x0123456789abcdefull, 0xfedcba9876543210ull};
    host::Gf b{0x9e3779b97f4a7c15ull, 0xc2b2ae3d27d4eb4full};
    for (unsigned i = 0; i < 16; ++i) {
      if (f.mulf((*this)(f, a), (*this)(f, b)) != (*this)(f, a * b))
        throw std::runtime_error("faest: the field embedding is not a "
                                 "homomorphism");
      a = a * b + host::kAlpha;
      b = b * b + a;
    }
  }
};

}  // namespace proofs::gordiehowe::examples::faest

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_FAEST_FIELD_H_
