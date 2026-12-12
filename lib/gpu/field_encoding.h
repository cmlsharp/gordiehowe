// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// The fields whose elements the device reads in place (gpu_backend.h): an
// element's bytes in memory are its canonical encoding
// (Field::to_bytes_field), so a table of elements is a table of 32-bit
// little-endian words the hash kernels consume without a host conversion.
// GF(2^128) and GF(2^256) store their polynomial's coefficients, and the
// Goldilocks fields their canonical residues, each in little-endian 64-bit
// limbs. A field in Montgomery form, or with a packed element, is not
// listed and keeps its CPU routine.
//
// The list is a compile-time claim; memory_is_encoding confirms it once per
// field at run time, on sampled elements, before any table is handed over.

#ifndef PRIVACY_PROOFS_ZK_LIB_GPU_FIELD_ENCODING_H_
#define PRIVACY_PROOFS_ZK_LIB_GPU_FIELD_ENCODING_H_

#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <type_traits>

#include "gpu/gpu_backend.h"

namespace proofs {

template <size_t subfield_log_bits> class GF2_128;
template <size_t subfield_log_bits> class GF2_256;
class Fp64G;
class Fp64G2;
class Fp64G4;

namespace gpu {

template <class Field>
struct MemoryIsEncoding : std::false_type {};
template <size_t k>
struct MemoryIsEncoding<GF2_128<k>> : std::true_type {};
template <size_t k>
struct MemoryIsEncoding<GF2_256<k>> : std::true_type {};
template <>
struct MemoryIsEncoding<Fp64G> : std::true_type {};
template <>
struct MemoryIsEncoding<Fp64G2> : std::true_type {};
template <>
struct MemoryIsEncoding<Fp64G4> : std::true_type {};

// Whether F's elements are their encodings in memory: the list above, on a
// little-endian host, confirmed on sampled elements.
template <class Field>
bool memory_is_encoding(const Field& F) {
  using Elt = typename Field::Elt;
  if constexpr (!MemoryIsEncoding<Field>::value ||
                std::endian::native != std::endian::little ||
                sizeof(Elt) != Field::kBytes || Field::kBytes % 4 != 0 ||
                !std::is_trivially_copyable_v<Elt>) {
    return false;
  } else {
    static const bool ok = [&F] {
      uint8_t counter = 1;
      const auto fill = [&](size_t n, uint8_t* buf) {
        for (size_t i = 0; i < n; ++i)
          buf[i] = static_cast<uint8_t>(counter = counter * 167 + 13);
      };
      Elt samples[18];
      samples[0] = F.zero();
      samples[1] = F.one();
      for (size_t i = 2; i < 18; ++i) samples[i] = F.sample(fill);
      for (const Elt& e : samples) {
        uint8_t bytes[Field::kBytes];
        F.to_bytes_field(bytes, e);
        if (std::memcmp(bytes, &e, Field::kBytes) != 0) return false;
      }
      return true;
    }();
    return ok;
  }
}

// A row-major region of a tableau: NROW rows of ROW_LEN elements each, of
// which the columns [FIRST, FIRST + NCOL) are the view's.
template <class Field>
TableView row_major_view(const typename Field::Elt* tableau, size_t nrow,
                         size_t row_len, size_t first, size_t ncol) {
  const size_t L = Field::kBytes / 4;
  return {reinterpret_cast<const uint32_t*>(tableau + first), nrow, ncol, L,
          row_len * L, L};
}

// A column-major table: NCOL columns of NROW consecutive elements each.
template <class Field>
TableView column_major_view(const typename Field::Elt* table, size_t nrow,
                            size_t ncol) {
  const size_t L = Field::kBytes / 4;
  return {reinterpret_cast<const uint32_t*>(table), nrow, ncol, L, L,
          nrow * L};
}

}  // namespace gpu
}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_GPU_FIELD_ENCODING_H_
