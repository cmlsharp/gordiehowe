// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_COLUMNS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_COLUMNS_H_

#include "gordiehowe/folding/quadratic_aggregate.h"
#include "gordiehowe/folding/signed_wallet_field_words.h"
#include "gordiehowe/folding/signed_wallet_layout.h"

namespace proofs::gordiehowe::folding {

// Materialize the native sent-column values on the decoded packet's field
// table. A full encoding must be outside the designated subfield: for A use
// its imaginary part, for H use x^(2^16) - x. An inverse witnesses nonzero.
class SignedWalletColumns {
  struct Run {
    size_t lane, cells, stride;
    SignedWalletLayout::ColumnRun bytes;
  };
  std::vector<Run> odd_, binary_;

  static GF2_256<>::Elt frobenius_difference(const GF2_256<>& f, GF2_256<>::Elt x) {
    auto y = x;
    for (size_t i = 0; i < 16; ++i) f.mul(y, y);
    return f.subf(y, x);
  }

  template <class F>
  static bool bind_domain(AggregateFieldProgram<F>& p, const F& f,
      std::span<const SignedWalletLayout> layouts, std::span<const size_t> packet_bits,
      size_t& next, std::vector<Run>& out) {
    constexpr bool binary = F::kCharacteristicTwo;
    const auto full_basis = wallet_word_basis(f), short_basis = wallet_word_basis(f, true);
    std::vector<typename F::Elt> outside(128, f.zero());
    if constexpr (binary) {
      for (size_t j = 0; j < 128; ++j) outside[j] = frobenius_difference(f, full_basis[j]);
    } else {
      for (size_t j = 0; j < 64; ++j) outside[64+j] = f.of_scalar(uint64_t{1} << j);
    }
    for (size_t i = 0; i < layouts.size(); ++i) {
      // Both signed domains require their first witness row to lie in the
      // subfield. The preceding sent row is R'. The native canonical run
      // kind exposes this condition without an extra field equation.
      constexpr size_t requests = binary ? 34 : 49;
      size_t index = 0;
      for (const auto& r : layouts[i].column_runs()[binary]) {
        if (!r.subfield && index < 2*requests && index + r.count > requests) return false;
        index += r.count;
        const auto& basis = r.subfield ? short_basis : full_basis;
        if (basis.size() != 8*r.width) return false;
        const size_t limbs = binary ? 0 : r.width / 8;
        const size_t stride = 1 + limbs + !r.subfield;
        if (r.count > (SIZE_MAX-next)/stride) return false;
        out.push_back({i, next, stride, r});
        for (size_t j = 0; j < r.count; ++j) {
          const size_t bit = packet_bits[i] + 8*(r.offset + j*r.width);
          bind_wallet_word(p, f, bit, next, basis);
          if constexpr (!binary) {
            for (size_t l = 0; l < limbs; ++l)
              canonical_wallet_limb(p, f, bit + 64*l, next + 1 + l);
          }
          if (!r.subfield) {
            const size_t row = p.equations++, inv = 1 + next + 1 + limbs;
            p.corners.push_back({row, 0, 0, f.mone()});
            for (size_t t = 0; t < outside.size(); ++t)
              if (outside[t] != f.zero()) p.corners.push_back({row, 1 + bit + t, inv, outside[t]});
          }
          next += stride;
        }
      }
    }
    return true;
  }

  template <class I, class F>
  static bool fill_domain(const I& inner, const F& f, const std::vector<Run>& bindings,
      std::span<const ByteVector> packets, std::vector<typename F::Elt>& cells) {
    for (const auto& r : bindings) {
      const auto& b = r.bytes;
      for (size_t i = 0; i < b.count; ++i) {
        const auto* bytes = packets[r.lane].data() + b.offset + i*b.width;
        const auto x = b.subfield ? inner.of_bytes_subfield(bytes) : inner.of_bytes_field(bytes);
        if (!x) return false;
        const size_t first = r.cells + i*r.stride;
        cells[first] = wallet_lift(f, *x);
        if constexpr (!I::kCharacteristicTwo) {
          for (size_t j = 0; j < b.width/8; ++j)
            cells[first + 1 + j] = wallet_limb_quotient(f, bytes + 8*j);
        }
        if (!b.subfield) {
          typename F::Elt difference;
          if constexpr (I::kCharacteristicTwo) difference = frobenius_difference(f, cells[first]);
          else difference = f.of_scalar(x->im);
          if (difference == f.zero()) return false;
          cells[first + r.stride - 1] = f.invertf(difference);
        }
      }
    }
    return true;
  }

 public:
  // Native row-major order, with all solved rows omitted by the serializer.
  std::optional<size_t> cell(size_t domain, size_t lane, size_t index) const {
    if (domain > 1) return std::nullopt;
    for (const auto& r : domain ? binary_ : odd_) {
      if (r.lane != lane) continue;
      if (index < r.bytes.count) return r.cells + r.stride * index;
      index -= r.bytes.count;
    }
    return std::nullopt;
  }

  bool bind(AggregateProgram& program, std::span<const SignedWalletLayout> layouts,
            std::span<const size_t> packet_bits, size_t& next_a, size_t& next_h) {
    return bind_domain(program.odd, Fp64G4{}, layouts, packet_bits, next_a, odd_) &&
           bind_domain(program.binary, GF2_256<>{}, layouts, packet_bits, next_h, binary_);
  }

  bool fill(std::span<const ByteVector> packets, AggregateAssignment& w) const {
    return fill_domain(Fp64G2{}, Fp64G4{}, odd_, packets, w.odd) &&
           fill_domain(GF2_128<>{}, GF2_256<>{}, binary_, packets, w.binary);
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
