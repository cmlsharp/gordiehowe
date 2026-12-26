// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_ALGEBRA_MUL_BATCH_H_
#define PRIVACY_PROOFS_ZK_LIB_ALGEBRA_MUL_BATCH_H_

#include <stddef.h>

#include <type_traits>

namespace proofs {

// Independent products in batches. A field that multiplies several
// independent pairs at once declares kMulBatch, the number of products one
// step computes, and mul_batch(a, y, n) (a[i] *= y[i]) and mul_batch(a, y,
// n) with one Elt y (a[i] *= y), and mac_batch(acc, x, y, n) (acc += the
// sum of x[i] y[i]); every other field multiplies one pair at
// a time. Loops that feed these hooks gather kMulBatch operands, and their
// shapes depend on sizes alone.
template <class Field, class = void>
struct MulBatchWidth : std::integral_constant<size_t, 1> {};
template <class Field>
struct MulBatchWidth<Field, std::void_t<decltype(Field::kMulBatch)>>
    : std::integral_constant<size_t, Field::kMulBatch> {};
template <class Field>
inline constexpr size_t kMulBatch = MulBatchWidth<Field>::value;

// The length of the stages in which loops gather their operands for these
// hooks where the field batches. Loops keep their one-at-a-time form for
// every other field (measured: staging costs GF(2^128) time in the
// single-hand sumcheck's folds, combinations and monomial weights).
template <class Field>
inline constexpr size_t kBatchStage = 64;

// Whether the circuit evaluation (ProverLayers::eval_quad) stages its
// terms' products for these hooks: where the field batches, unless it
// declares kBatchEvaluation false (Fp24_6, whose one product is already in
// lanes: measured slower staged).
template <class Field, class = void>
struct BatchEvaluation : std::bool_constant<(kMulBatch<Field> > 1)> {};
template <class Field>
struct BatchEvaluation<Field, std::void_t<decltype(Field::kBatchEvaluation)>>
    : std::bool_constant<(kMulBatch<Field> > 1) && Field::kBatchEvaluation> {};
template <class Field>
inline constexpr bool kBatchEvaluation = BatchEvaluation<Field>::value;

// a[i] *= y[i] for i < n; A and Y may be the same array.
template <class Field>
void mul_batch(const Field& F, typename Field::Elt* a,
               const typename Field::Elt* y, size_t n) {
  if constexpr (kMulBatch<Field> > 1) {
    F.mul_batch(a, y, n);
  } else {
    for (size_t i = 0; i < n; ++i) F.mul(a[i], y[i]);
  }
}

// a[i] *= y for i < n.
template <class Field>
void scale_batch(const Field& F, typename Field::Elt* a,
                 const typename Field::Elt& y, size_t n) {
  if constexpr (kMulBatch<Field> > 1) {
    F.mul_batch(a, y, n);
  } else {
    for (size_t i = 0; i < n; ++i) F.mul(a[i], y);
  }
}

// a += x[0] y[0] + ... + x[n-1] y[n-1], in F's lazy sum (Accum).
template <class Field>
void mac_batch(const Field& F, typename Field::Accum& a,
               const typename Field::Elt* x, const typename Field::Elt* y,
               size_t n) {
  if constexpr (kMulBatch<Field> > 1) {
    F.mac_batch(a, x, y, n);
  } else {
    for (size_t i = 0; i < n; ++i) F.mac(a, x[i], y[i]);
  }
}

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_ALGEBRA_MUL_BATCH_H_
