// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The SQIsign tape over its own field. Every equation is checked in F_p.
// Only wires read as integers need digits. For a small integer equation
// |D| < p, so D = 0 in F_p is enough. For the comparisons of canonical
// curve coefficients even one wire can exceed p. Check the equation also
// modulo B = 2^24, by a bounded carry on the low digits. Then p B divides
// D (p odd), and the builder checks |D| < p B. Ties to hash bits are
// digit by digit, so a different representative cannot change the hash.
//
// No challenge-dependent quotients or carries. The shape, the two
// absolute bounds, and which checks are needed depend only on the tape.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_NATIVE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_NATIVE_H_

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "algebra/fp326.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sqisign/r1cs.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::sqisign {

class Native {
  using F = Fp326;
  using E = F::Elt;
  using V = Expr<F>;
  using Lc = r1cs::Lc;
  using Kind = r1cs::Kind;
  using Index = std::vector<size_t>;

 public:
  static constexpr unsigned kWidth = 12;
  // A scalar starts below 2^198 and never increases in the Euclidean
  // chain. Even the 4 m comparison slack fits 200 bits.
  static constexpr size_t kScalarDigits = 17;
  static constexpr uint64_t kBase = 1u << kWidth;
  static constexpr uint64_t kB = kBase * kBase;
  static constexpr uint64_t kOffset = kBase / 2;

  Ref<F, Field, Committed> wires;
  Ref<F, Bit, Committed> bits;
  Ref<F, Subfield<>, Committed> digits, carries;

  Native(Domain<F> &a, std::shared_ptr<const r1cs::Tape> tape,
         const Ref<F, Subfield<>, Public> &pub)
      : tape_(std::move(tape)) {
    const auto &t = *tape_;
    const auto &f = a.field();
    if (t.radix != r1cs::Radix::of(kWidth) || !t.wires || !t.bits || !t.pubs)
      throw std::logic_error("sqisign: expected a full native tape");
    const size_t L = t.radix.L;
    const Bound p = field_characteristic(f);
    if (p != (Bound(3) << 324) - 1)
      throw std::logic_error("sqisign: wrong prime");
    Index lengths(t.wires);
    for (auto i : t.scalar_wires) lengths.at(i) = kScalarDigits;
    for (const auto &tie : t.ties) lengths.at(tie.wire) = L;
    Index all;
    for (size_t i = 0; i < t.cons.size(); ++i) {
      const auto &c = t.cons[i];
      all.push_back(i);
      if (!c.integer) continue;
      // Each bound sums absolute monomials. An unrepresentable bound
      // fails closed in bound_add or bound_mul.
      auto bound = [&](bool low) {
        auto mass = [&](const Lc &x) {
          Bound m = 0;
          for (const auto &u : x.terms()) {
            size_t n = 0;
            if (u.v.kind() == Kind::kWire) {
              auto &len = lengths.at(u.v.index());
              if (!len) len = L;
              n = len;
            } else if (u.v.kind() == Kind::kPub) {
              n = L;
            }
            if (u.shift > L) throw std::logic_error("sqisign: excessive shift");
            if (low && u.shift >= 2) continue;
            const Bound top = n == 0 ? 1
                              : low  ? kB - 1
                                     : Bound::pow2(kWidth * n) - 1;
            const int64_t v = u.coeff;
            m = bound_add(
                m, bound_mul(top, Bound(v < 0 ? -v : v) << (kWidth * u.shift)));
          }
          return m;
        };
        Bound m = mass(c.out);
        for (const auto &pr : c.prods)
          m = bound_add(m, bound_mul(mass(pr.a), mass(pr.b)));
        return m;
      };
      const Bound m = bound(false);
      if (m < p) continue;
      if (m >= bound_mul(p, kB) || bound(true) >= kOffset * kB)
        throw std::logic_error("sqisign: unsafe integer constraint");
      wide_.push_back(i);
    }

    wires = a.priv(Field{}, "r1cs.wires", t.wires);
    bits = a.priv(Bit{}, "r1cs.bits", t.bits);
    // Public wires are computed by both parties from the statement.
    std::vector<E> pw(L, f.one());
    for (size_t j = 1; j < L; ++j)
      pw[j] = f.mulf(pw[j - 1], f.of_scalar(kBase));
    const V powers = a.constant(pw, Shape{L});
    const V pubs = (V(pub) * powers).sum(1);
    const V end = V(bits).concat(a.constant(std::vector<E>{f.one()}, Shape{1}));
    equations(a, all, V(wires).concat(pubs).concat(end), {});

    // All the scalar rows first, then all full-width rows. A wire's
    // residue is tied to the integer of its range-checked digits.
    Index row(t.wires, SIZE_MAX), off(t.wires, SIZE_MAX), low;
    size_t size = 0;
    for (size_t len : {kScalarDigits, L}) {
      for (size_t i = 0; i < t.wires; ++i) {
        if (lengths[i] != len) continue;
        row[i] = integer_.size();
        off[i] = size;
        integer_.push_back(i);
        low.push_back(size);
        low.push_back(size + 1);
        size += len;
      }
      if (len == kScalarDigits) scalars_ = integer_.size();
    }
    digits = a.priv(Subfield{}, "r1cs.digits", size);
    assert_range(digits, Bound(kBase), "r1cs.range").max_table(Bound(kBase));
    for (size_t len : {kScalarDigits, L}) {
      const size_t b = len == kScalarDigits ? 0 : scalars_;
      const size_t e = len == kScalarDigits ? scalars_ : integer_.size();
      if (b == e) continue;
      const V d =
          V(digits).slice(off[integer_[b]], off[integer_[b]] + (e - b) * len);
      const V r = (d.reshape({e - b, len}) * powers.slice(0, len)).sum(1);
      const Index ids(integer_.begin() + b, integer_.begin() + e);
      assert_zero(V(wires).reindex(ids) - r,
                  "r1cs.recompose" + std::to_string(len))
          .pin(Placement::kCircuit);
    }
    if (!wide_.empty()) {
      carries = a.priv(Subfield{}, "r1cs.carries", wide_.size());
      assert_range(carries, Bound(2 * kOffset), "r1cs.carry.range");
      const V lo = (V(digits).reindex(low).reshape({integer_.size(), 2}) *
                    powers.slice(0, 2))
                       .sum(1);
      const V lp = (V(pub).slice(0, 2, 1) * powers.slice(0, 2)).sum(1);
      equations(a, wide_, lo.concat(lp).concat(end), row);
    }
    if (!t.ties.empty()) {
      Index di, bi;
      for (const auto &tie : t.ties) {
        for (size_t j = 0; j < L; ++j) di.push_back(off.at(tie.wire) + j);
        for (size_t j = 0; j < L * kWidth; ++j) bi.push_back(tie.first_bit + j);
      }
      std::vector<E> binary(kWidth);
      for (size_t j = 0; j < kWidth; ++j) binary[j] = f.of_scalar(1u << j);
      assert_zero(V(digits).reindex(di) -
                      (V(bits).reindex(bi).reshape({di.size(), kWidth}) *
                       a.constant(binary, Shape{kWidth}))
                          .sum(1),
                  "r1cs.ties")
          .pin(Placement::kCircuit);
    }
  }

  template <class Assignment>
  void assign(Assignment &w, const F &f, const r1cs::Values &v) const {
    const auto &t = *tape_;
    const size_t L = t.radix.L;
    if (v.digits.size() != t.wires * L || v.bits.size() != t.bits ||
        v.pub_digits.size() != t.pubs * L)
      throw std::logic_error("sqisign: wrong native assignment shape");
    std::vector<E> x, b, d, k;
    x.reserve(t.wires);
    for (size_t i = 0; i < t.wires; ++i) {
      const auto n = r1cs::limbs_of_digits(t.radix, &v.digits[i * L]);
      // A comparison slack can exceed p. Convert from its residue.
      x.push_back(E{F::N(fp::mont_mul(n, fp::r2().v))});
    }
    for (auto bit : v.bits) b.push_back(f.of_scalar(bit));
    for (size_t i = 0; i < integer_.size(); ++i) {
      const size_t len = i < scalars_ ? kScalarDigits : L;
      for (size_t j = 0; j < len; ++j)
        d.push_back(f.of_scalar(v.digits[integer_[i] * L + j]));
    }
    // Compute the shifted carry modulo 2^64. For an honest assignment
    // the shifted numerator lies in [0, 2 kOffset B) and B divides it.
    auto lo = [&](const Lc &lc) {
      uint64_t out = 0;
      for (const auto &u : lc.terms()) {
        if (u.shift >= 2) continue;
        uint64_t y = 1;
        size_t j = u.v.index();
        if (u.v.kind() == Kind::kBit) y = v.bits[j];
        if (u.v.kind() == Kind::kWire || u.v.kind() == Kind::kPub) {
          const auto &src = u.v.kind() == Kind::kWire ? v.digits : v.pub_digits;
          y = src[j * L] + kBase * src[j * L + 1];
        }
        out += (y * uint64_t(u.coeff)) << (kWidth * u.shift);
      }
      return out;
    };
    for (auto i : wide_) {
      const auto &c = t.cons[i];
      uint64_t z = kOffset * kB - lo(c.out);
      for (const auto &pr : c.prods) z += lo(pr.a) * lo(pr.b);
      k.push_back(f.of_scalar(z / kB));
    }
    w.set(wires, x);
    w.set(bits, b);
    w.set(digits, d);
    if (!k.empty()) w.set(carries, k);
  }

 private:
  // Vectorize constraints of the same shape. ROW empty means full
  // residues. Otherwise ROW maps a wire to its low-digit pair, terms
  // shifted past the pair vanish, and a carry is subtracted.
  void equations(Domain<F> &a, const Index &ids, const V &vars,
                 const Index &row) const {
    const auto &t = *tape_;
    const auto &f = a.field();
    const bool low = !row.empty();
    const size_t nw = low ? integer_.size() : t.wires;
    auto slot = [&](const r1cs::Var &v) -> size_t {
      switch (v.kind()) {
        case Kind::kWire:
          return low ? row.at(v.index()) : v.index();
        case Kind::kPub:
          return nw + v.index();
        case Kind::kBit:
          return nw + t.pubs + v.index();
        default:
          return nw + t.pubs + t.bits;
      }
    };
    std::map<Index, Index> groups;
    for (size_t i = 0; i < ids.size(); ++i) {
      const auto &c = t.cons[ids[i]];
      Index shape{c.out.size()};
      for (const auto &pr : c.prods) {
        shape.push_back(pr.a.size());
        shape.push_back(pr.b.size());
      }
      groups[shape].push_back(i);
    }
    size_t label = 0;
    for (const auto &[shape, group] : groups) {
      const size_t n = group.size();
      auto lc = [&](size_t j) -> V {
        if (!shape[j]) return a.constant(std::vector<E>(n, f.zero()), Shape{n});
        Index idx;
        std::vector<E> coeff;
        bool unit = true;
        for (auto i : group) {
          const auto &c = t.cons[ids[i]];
          const Lc &x = j == 0  ? c.out
                        : j % 2 ? c.prods[j / 2].a
                                : c.prods[j / 2 - 1].b;
          for (const auto &u : x.terms()) {
            idx.push_back(slot(u.v));
            const int64_t v = u.coeff;
            E r = f.of_scalar(v < 0 ? -v : v);
            if (v < 0) r = f.negf(r);
            if (low && u.shift >= 2)
              r = f.zero();
            else
              for (size_t k = 0; k < u.shift; ++k) f.mul(r, f.of_scalar(kBase));
            unit &= r == f.one();
            coeff.push_back(r);
          }
        }
        V val = vars.reindex(idx);
        if (!unit) val = val * a.constant(coeff, Shape{idx.size()});
        return shape[j] == 1 ? val : V(val.reshape({n, shape[j]}).sum(1));
      };
      V diff = lc(0);
      for (size_t j = 1; j < shape.size(); j += 2)
        diff = diff - lc(j) * lc(j + 1);
      if (low) diff = diff + (V(carries).reindex(group) - kOffset) * kB;
      assert_zero(diff,
                  (low ? "r1cs.low." : "r1cs.mod.") + std::to_string(label++))
          .pin(Placement::kCircuit);
    }
  }

  std::shared_ptr<const r1cs::Tape> tape_;
  Index integer_, wide_;
  size_t scalars_ = 0;
};

}  // namespace proofs::gordiehowe::examples::sqisign

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_NATIVE_H_
