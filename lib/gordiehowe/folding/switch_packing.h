// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SWITCH_PACKING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SWITCH_PACKING_H_

#include <array>
#include <cstdint>
#include <optional>
#include <span>

#include "gordiehowe/folding/aggregation_transcript.h"
#include "gordiehowe/folding/switch_domain.h"
#include "gordiehowe/folding/wallet_interpolation.h"

namespace proofs::gordiehowe::folding {

// A two-bit tag selects zero, a grid-field value, a wallet-field value
// or a full outer-field value. Merkle leaves always hash the expanded
// scalars. No subfield assumption is required of the witness.
inline unsigned pack_switch_value(const Fp64G4& f, size_t, const Fp64G4::Elt& x, uint8_t* out) {
  if (x == f.zero()) return 0;
  if (f.in_subfield(x)) {
    f.to_bytes_subfield(out, x);
    return 1;
  }
  if (x.e[1] == f.base_field().zero() && x.e[3] == f.base_field().zero()) {
    f.base_field().to_bytes_field(out, x.e[0]);
    f.base_field().to_bytes_field(out+8, x.e[2]);
    return 2;
  }
  f.to_bytes_field(out, x);
  return 3;
}

inline std::optional<Fp64G4::Elt> unpack_switch_value(
    const Fp64G4& f, size_t, unsigned tag, const uint8_t* data) {
  if (!tag) return f.zero();
  if (tag == 1) return f.of_bytes_subfield(data);
  if (tag == 2) {
    const auto lo = f.base_field().of_bytes_field(data);
    const auto hi = f.base_field().of_bytes_field(data+8);
    if (!lo || !hi) return std::nullopt;
    return wallet_lift(f, Fp64G2::Elt{*lo, *hi});
  }
  return f.of_bytes_field(data);
}

inline unsigned pack_switch_value(const GF2_256<>& f, size_t n, const GF2_256<>::Elt& x,
                                  uint8_t* out) {
  if (x == f.zero()) return 0;
  if (n <= 65536) {
    if (f.in_subfield(x)) {
      f.to_bytes_subfield(out, x);
      return 1;
    }
  } else {
    const auto& grid = switch_binary32();
    const GF2_256<5>::Elt value(x.n);
    if (grid.in_subfield(value)) {
      grid.to_bytes_subfield(out, value);
      return 1;
    }
  }
  static const GF2_128<> inner;
  const auto [lo, hi] = wallet_split(f, inner, x);
  if (hi == inner.zero()) {
    inner.to_bytes_field(out, lo);
    return 2;
  }
  f.to_bytes_field(out, x);
  return 3;
}

inline std::optional<GF2_256<>::Elt> unpack_switch_value(
    const GF2_256<>& f, size_t n, unsigned tag, const uint8_t* data) {
  if (!tag) return f.zero();
  if (tag == 1) {
    if (n <= 65536) return f.of_bytes_subfield(data);
    return GF2_256<>::Elt(switch_binary32().of_bytes_subfield(data)->n);
  }
  if (tag == 2) {
    static const GF2_128<> inner;
    return wallet_lift(f, *inner.of_bytes_field(data));
  }
  return f.of_bytes_field(data);
}

template <class F>
bool switch_packed_column(const F& f, AggregateIO& io, size_t n,
                          std::span<typename F::Elt> column, size_t omitted) {
  if (column.empty() || column.size() % 4 || column.size() > kMaxSwitchRows) return false;
  const size_t narrow = F::kCharacteristicTwo && n > 65536 ? 4 : F::kSubFieldBytes;
  const size_t widths[] = {0, narrow, 16, F::kBytes};
  std::array<uint8_t, kMaxSwitchRows / 4> tags{};
  std::array<std::array<uint8_t, F::kBytes>, kMaxSwitchRows> data;
  if (io.proving()) {
    for (size_t i = 0; i < column.size(); ++i)
      if (i != omitted)
        tags[i/4] |= pack_switch_value(f, n, column[i], data[i].data()) << (2*(i%4));
  }
  if (!io.raw(std::span(tags).first(column.size()/4))) return false;
  for (size_t i = 0; i < column.size(); ++i) {
    const unsigned tag = (tags[i/4] >> (2*(i%4))) & 3;
    if (i == omitted) {
      if (tag) return false;
      continue;
    }
    if (!io.raw(std::span(data[i]).first(widths[tag]))) return false;
    if (!io.proving()) {
      auto x = unpack_switch_value(f, n, tag, data[i].data());
      // Each individual representation is injective. Only the shortest
      // applicable one is canonical, including the tag of a zero.
      if (!x || tag != pack_switch_value(f, n, *x, data[i].data())) return false;
      column[i] = *x;
    }
  }
  return true;
}

}  // namespace proofs::gordiehowe::folding
#endif
