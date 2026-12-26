// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_RAW_BYTES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_RAW_BYTES_H_

// Values a runtime file holds as their bytes in memory. Every writer of
// such bytes (state_io.h, recipes.h, view_map.h, index_map.h) goes through
// put_raw, which takes a type only when its bytes are a function of its
// value: padding is uninitialized memory, so a type with padding would make
// two compiles of one system write different files. A type that is refused
// lists its fields instead (state_io.h).

#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <type_traits>
#include <vector>

#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"

namespace proofs::gordiehowe::compiler {

// The types without unique object representations that are written raw all
// the same, each with its reason.
template <class T>
inline constexpr bool kRawBytesAllowed = false;
// A double has no padding; the trait is false because equal values can have
// different bytes (0.0 and -0.0) and NaNs many. The file's doubles are the
// error bounds in bits of a domain's opening (LigeroChoice, DomainPlan):
// computed from the domain's parameters by the same operations in every
// compile, so one binary on one machine writes the same bytes. None is a
// time or a measured rate, nor a cost computed from one. Their logarithms
// are the C library's, whose last bit may differ between versions of it.
// They are only reported: the system's digest, the transcript and the
// tableau read integers. The compile's hash of the realized program covers
// them too; the file's header stores that hash and no load compares it.
template <>
inline constexpr bool kRawBytesAllowed<double> = true;
// The binary fields' elements are vector registers' 128 or 256 bits, all of
// them the value; the trait is false for vector types.
template <>
inline constexpr bool kRawBytesAllowed<GF2_128<3>::Elt> = true;
template <>
inline constexpr bool kRawBytesAllowed<GF2_128<4>::Elt> = true;
template <>
inline constexpr bool kRawBytesAllowed<GF2_256<4>::Elt> = true;
static_assert(sizeof(GF2_128<3>::Elt) == 16 && sizeof(GF2_128<4>::Elt) == 16 &&
              sizeof(GF2_256<4>::Elt) == 32);

template <class T>
concept RawBytes =
    std::is_trivially_copyable_v<T> && std::endian::native == std::endian::little &&
    (std::has_unique_object_representations_v<T> || kRawBytesAllowed<T>);

// Appends the bytes of the N values at P to OUT.
template <RawBytes T>
void put_raw(std::vector<uint8_t> &out, const T *p, size_t n) {
  const auto *b = reinterpret_cast<const uint8_t *>(p);
  out.insert(out.end(), b, b + n * sizeof(T));
}
// The N values whose bytes put_raw wrote at B, into P.
template <RawBytes T>
void get_raw(const uint8_t *b, T *p, size_t n) {
  if (n > 0) std::memcpy(static_cast<void *>(p), b, n * sizeof(T));
}

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_RAW_BYTES_H_
