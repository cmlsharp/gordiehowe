// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_WALLET_INTERPOLATION_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_WALLET_INTERPOLATION_H_

#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <span>
#include <utility>
#include <vector>

#include "algebra/reed_solomon_fp.h"
#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"
#include "gf2k/lch14_reed_solomon.h"

namespace proofs::gordiehowe::folding {

inline Fp64G4::Elt wallet_lift(const Fp64G4& f, Fp64G2::Elt x) {
  auto y = f.zero();
  y.e[0] = x.re;
  y.e[2] = x.im;
  return y;
}

// Evaluate the wallet polynomial basis at the root certified by
// SwitchFields.binary_root_relation. Four bits share one table lookup.
class WalletBinaryLift {
  using F = GF2_256<>;
  std::array<std::array<F::Elt, 16>, 32> digits_{};

 public:
  explicit WalletBinaryLift(const F& f) {
    const auto root = f.of_scalar_field({0x172672838721aefbULL, 0x1da69bdb254da449ULL,
                                         0xabd55c2988283d9fULL, 0x003eb106695b05c8ULL});
    auto power = f.one();
    for (auto& row : digits_) {
      row[0] = f.zero();
      for (size_t width = 1; width < row.size(); width *= 2) {
        for (size_t i = 0; i < width; ++i) row[width+i] = f.addf(row[i], power);
        f.mul(power, root);
      }
    }
  }

  F::Elt apply(const F& f, GF2_128<>::Elt x) const {
    const auto limbs = x.unpack().u64();
    auto y = f.zero();
    for (size_t i = 0; i < digits_.size(); ++i)
      f.add(y, digits_[i][(limbs[i/16] >> (4*(i%16))) & 15]);
    return y;
  }
};

inline GF2_256<>::Elt wallet_lift(const GF2_256<>& f, GF2_128<>::Elt x) {
  static const WalletBinaryLift basis(f);
  return basis.apply(f, x);
}

inline std::array<Fp64G2::Elt, 2> wallet_split(const Fp64G4&, const Fp64G2&, Fp64G4::Elt w) {
  return {Fp64G2::Elt{w.e[0], w.e[2]}, Fp64G2::Elt{w.e[1], w.e[3]}};
}

inline Fp64G4::Elt wallet_join(const Fp64G4&, Fp64G2::Elt a, Fp64G2::Elt b) {
  return {{a.re, b.re, a.im, b.im}};
}

inline GF2_256<>::Elt wallet_join(const GF2_256<>& f, GF2_128<>::Elt a, GF2_128<>::Elt b) {
  return f.addf(wallet_lift(f, a), f.mulf(f.of_scalar_field(2), wallet_lift(f, b)));
}

// Invert the fixed binary basis [e_i, X*e_i]. X is the outer polynomial
// generator and has degree 256, so it lies outside the embedded GF(2^128).
// This elimination is shared by all projection challenges in the process.
class WalletBinaryCoordinates {
  using Limbs = std::array<uint64_t, 4>;
  struct Pivot { Limbs value{}, coordinates{}; };
  std::array<Pivot, 256> pivots_{};

  static bool bit(const Limbs& x, size_t p) { return (x[p/64] >> (p%64)) & 1; }
  static void eliminate(Pivot& x, const Pivot& pivot) {
    for (size_t i = 0; i < x.value.size(); ++i) {
      x.value[i] ^= pivot.value[i];
      x.coordinates[i] ^= pivot.coordinates[i];
    }
  }

 public:
  WalletBinaryCoordinates(const GF2_256<>& f, const GF2_128<>& inner) {
    for (size_t i = 0; i < pivots_.size(); ++i) {
      std::array<uint64_t, 2> z{};
      z[(i%128)/64] = uint64_t{1} << (i%64);
      auto wide = wallet_lift(f, inner.of_scalar_field(z));
      if (i >= 128) f.mul(wide, f.of_scalar_field(2));
      Pivot row{wide.unpack().u64(), {}};
      row.coordinates[i/64] = uint64_t{1} << (i%64);
      bool independent = false;
      for (size_t p = pivots_.size(); p-- > 0;) {
        if (!bit(row.value, p)) continue;
        if (!bit(pivots_[p].value, p)) {
          pivots_[p] = row;
          independent = true;
          break;
        }
        eliminate(row, pivots_[p]);
      }
      check(independent, "wallet field basis must have full rank");
    }
  }
  std::array<GF2_128<>::Elt, 2> split(const GF2_128<>& inner, GF2_256<>::Elt w) const {
    Pivot row{w.unpack().u64(), {}};
    for (size_t p = pivots_.size(); p-- > 0;)
      if (bit(row.value, p)) eliminate(row, pivots_[p]);
    const auto& c = row.coordinates;
    return {inner.of_scalar_field({c[0], c[1]}), inner.of_scalar_field({c[2], c[3]})};
  }
};

inline auto wallet_split(const GF2_256<>& f, const GF2_128<>& inner, GF2_256<>::Elt w) {
  static const WalletBinaryCoordinates basis(f, inner);
  return basis.split(inner, w);
}

// Compute sum_l w_l * embed(x_l) using two inner-field accumulators per
// coordinate. Only the weights are split and only the final sums are lifted.
template <class F, class Inner>
class WalletProjection {
  using E = typename Inner::Elt;
  const F& f_;
  const Inner& inner_;
  std::vector<E> low_, high_;

 public:
  WalletProjection(const F& f, const Inner& inner, size_t n)
      : f_(f), inner_(inner), low_(n, inner.zero()), high_(n, inner.zero()) {}
  void add(typename F::Elt weight, std::span<const E> values) {
    check(values.size() == low_.size(), "wallet projection width");
    auto [lo, hi] = wallet_split(f_, inner_, weight);
    for (size_t j = 0; j < values.size(); ++j) {
      inner_.add(low_[j], inner_.mulf(lo, values[j]));
      inner_.add(high_[j], inner_.mulf(hi, values[j]));
    }
  }
  std::vector<typename F::Elt> values() const {
    std::vector<typename F::Elt> out(low_.size());
    for (size_t j = 0; j < out.size(); ++j) out[j] = wallet_join(f_, low_[j], high_[j]);
    return out;
  }
};

template <class F>
bool valid_wallet_interpolation(size_t k, size_t n) {
  if (!k || k > n) return false;
  if constexpr (F::kCharacteristicTwo) return n <= (size_t{1} << 16);
  return n <= (uint64_t{1} << 32) && (std::has_single_bit(k) || std::has_single_bit(k+1));
}

// Record the native encoder's linear butterflies. Constants are evaluated
// immediately. A wire number denotes a homogeneous linear form in the k
// systematic inputs. Reversing the recorded operations applies the adjoint
// in the encoder's own grid order, including partial final cosets.
template <class F>
class WalletRSTape {
  using Scalar = typename F::Elt;
  static constexpr size_t kConstant = std::numeric_limits<size_t>::max();
  enum class Kind { kAdd, kSubtract, kScale };
  struct Operation { Kind kind; size_t left, right; Scalar scale; };
  const F& f_;
  size_t inputs_;
  mutable std::vector<Operation> ops_;

 public:
  static constexpr bool kCharacteristicTwo = F::kCharacteristicTwo;
  static constexpr size_t kSubFieldBits = 16;
  struct Elt { size_t wire; Scalar value; };

  WalletRSTape(const F& f, size_t k) : f_(f), inputs_(k) {}
  Elt constant(Scalar v) const { return {kConstant, v}; }
  Elt input(size_t i) const { return {i, f_.zero()}; }
  Elt zero() const { return constant(f_.zero()); }
  Elt one() const { return constant(f_.one()); }
  Elt of_scalar(size_t n) const { return constant(f_.of_scalar(n)); }
  Elt beta(size_t i) const {
    static const GF2_128<> inner;
    return constant(wallet_lift(f_, inner.beta(i)));
  }

  Elt addf(Elt a, Elt b) const { return combine(a, b, Kind::kAdd); }
  Elt subf(Elt a, Elt b) const { return combine(a, b, Kind::kSubtract); }
  Elt mulf(Elt a, Elt b) const {
    if (a.wire == kConstant && b.wire == kConstant) return constant(f_.mulf(a.value, b.value));
    if (b.wire != kConstant) std::swap(a, b);
    check(b.wire == kConstant, "RS transform must be linear");
    if (b.value == f_.zero()) return zero();
    if (b.value == f_.one()) return a;
    return record(Kind::kScale, a.wire, kConstant, b.value);
  }
  Elt invertf(Elt a) const {
    check(a.wire == kConstant, "RS twiddle must be constant");
    return constant(f_.invertf(a.value));
  }
  void add(Elt& a, Elt b) const { a = addf(a, b); }
  void sub(Elt& a, Elt b) const { a = subf(a, b); }
  void mul(Elt& a, Elt b) const { a = mulf(a, b); }
  void neg(Elt& a) const { a = mulf(a, constant(f_.negf(f_.one()))); }

  std::vector<Scalar> transpose(std::span<const Elt> outputs,
                                std::span<const Scalar> u) const {
    std::vector<Scalar> weights(inputs_ + ops_.size(), f_.zero());
    for (size_t j = 0; j < u.size(); ++j) {
      if (outputs[j].wire != kConstant) f_.add(weights[outputs[j].wire], u[j]);
      else check(outputs[j].value == f_.zero(), "RS output must be homogeneous");
    }
    for (size_t i = ops_.size(); i-- > 0;) {
      const auto& op = ops_[i];
      const auto& w = weights[inputs_ + i];
      if (op.kind == Kind::kScale) {
        f_.add(weights[op.left], f_.mulf(w, op.scale));
      } else {
        f_.add(weights[op.left], w);
        if (op.kind == Kind::kAdd) f_.add(weights[op.right], w);
        else f_.sub(weights[op.right], w);
      }
    }
    weights.resize(inputs_);
    return weights;
  }

 private:
  Elt record(Kind kind, size_t left, size_t right, Scalar scale) const {
    ops_.push_back({kind, left, right, scale});
    return input(inputs_ + ops_.size() - 1);
  }
  Elt combine(Elt a, Elt b, Kind kind) const {
    const bool sum = kind == Kind::kAdd;
    if (a.wire == kConstant && b.wire == kConstant)
      return constant(sum ? f_.addf(a.value, b.value) : f_.subf(a.value, b.value));
    if (a.wire == kConstant) {
      check(a.value == f_.zero(), "RS transform must be homogeneous");
      if (!sum) neg(b);
      return b;
    }
    if (b.wire == kConstant) {
      check(b.value == f_.zero(), "RS transform must be homogeneous");
      return a;
    }
    return record(kind, a.wire, b.wire, f_.zero());
  }
};

// k and n select the actual V1/V2 ROM wallet encoder geometry. All adjoint
// weights can be arbitrary outer-field elements.
template <class F>
std::vector<typename F::Elt> wallet_interpolation_transpose(
    const F& f, size_t k, std::span<const typename F::Elt> u) {
  const size_t n = u.size();
  check(valid_wallet_interpolation<F>(k, n), "invalid wallet RS geometry");
  if (k == n) return {u.begin(), u.end()};
  WalletRSTape<F> tape(f, k);
  std::vector<typename WalletRSTape<F>::Elt> wires(n, tape.zero());
  for (size_t i = 0; i < k; ++i) wires[i] = tape.input(i);
  if constexpr (F::kCharacteristicTwo) {
    LCH14ReedSolomon<WalletRSTape<F>>(k, n, tape).interpolate(wires.data());
  } else {
    const auto root = tape.constant(f.of_scalar(goldilocks_root_2_32()));
    SubgroupReedSolomon<WalletRSTape<F>>(k, n, root, 32, tape).interpolate(wires.data());
  }
  return tape.transpose(wires, u);
}

}  // namespace proofs::gordiehowe::folding
#endif
