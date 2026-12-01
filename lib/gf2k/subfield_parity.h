// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Membership in the designated subfield of GF(2^k) by parity checks, for a
// reader that tests many elements most of which lie outside it (the
// canonical reader of the opened columns, zk/zk_proof.h).
//
// The subfield is a subspace V of GF(2)^k of dimension d (the span of the
// field's basis beta(0), ..., beta(d - 1)), so an element x is in it iff
// h . x = 0 for each of k - d independent linear forms h that vanish on V.
// The forms are read off the reduced row-echelon form R of the basis, with
// pivot columns p_0 < ... < p_{d-1}: for every column c without a pivot,
//   h_c = e_c + SUM_{i : R[i][c] = 1} e_{p_i},
// which vanishes on each row of R (row i has a one at p_i, zeros at the
// other pivots, and R[i][c] at c). The test evaluates the forms in order
// and stops at the first that does not vanish: an element outside V fails
// each form it has not yet failed with probability 1/2 over a uniform
// element, so about two forms are evaluated, against the d row reductions
// of the field's own in_subfield. An element of V costs all k - d forms.
// The answer is the field's in_subfield's on every element.

#ifndef PRIVACY_PROOFS_ZK_LIB_GF2K_SUBFIELD_PARITY_H_
#define PRIVACY_PROOFS_ZK_LIB_GF2K_SUBFIELD_PARITY_H_

#include <cstddef>
#include <cstdint>
#include <type_traits>
#include <utility>
#include <vector>

#include "util/panic.h"

namespace proofs {

// FIELD is a GF(2^k) with its bit representation N1 (Elt::unpack) and the
// subfield basis beta(i), i < kSubFieldBits.
template <class Field>
class SubfieldParity {
 public:
  using Elt = typename Field::Elt;
  using Row = typename Field::N1;

  explicit SubfieldParity(const Field &f) {
    constexpr size_t d = Field::kSubFieldBits, k = Field::kBits;
    std::vector<Row> r;
    for (size_t i = 0; i < d; ++i) r.push_back(f.beta(i).unpack());
    // The reduced row-echelon form: each pivot column is cleared in every
    // other row.
    std::vector<size_t> pivot;
    std::vector<uint8_t> has_pivot(k, 0);
    for (size_t j = 0; j < k && pivot.size() < d; ++j) {
      const size_t at = pivot.size();
      size_t p = at;
      while (p < d && !r[p].bit(j)) ++p;
      if (p == d) continue;
      std::swap(r[at], r[p]);
      for (size_t i = 0; i < d; ++i)
        if (i != at && r[i].bit(j))
          for (size_t l = 0; l < Row::kLimbs; ++l) r[i].limb_[l] ^= r[at].limb_[l];
      pivot.push_back(j);
      has_pivot[j] = 1;
    }
    check(pivot.size() == d, "the subfield's basis has full rank");
    // One form per column without a pivot.
    for (size_t c = 0; c < k; ++c) {
      if (has_pivot[c]) continue;
      Row h(uint64_t{0});
      set(h, c);
      for (size_t i = 0; i < d; ++i)
        if (r[i].bit(c)) set(h, pivot[i]);
      forms_.push_back(h);
    }
    check(forms_.size() == k - d, "one form per column without a pivot");
  }

  // Whether E is in the subfield.
  bool in_subfield(const Elt &e) const {
    const Row x = e.unpack();
    for (const Row &h : forms_) {
      uint64_t a = 0;
      for (size_t l = 0; l < Row::kLimbs; ++l) a ^= h.limb_[l] & x.limb_[l];
      if (__builtin_parityll(a)) return false;
    }
    return true;
  }

 private:
  static void set(Row &h, size_t j) {
    constexpr size_t bits = 8 * sizeof(h.limb_[0]);
    auto &w = h.limb_[j / bits];
    w |= static_cast<std::remove_reference_t<decltype(w)>>(1) << (j % bits);
  }

  std::vector<Row> forms_;
};

// The subfield test of FIELD for a reader of many elements: the parity
// checks above over a field of characteristic two, the field's own
// in_subfield over any other (where it reads a coordinate).
template <class Field, bool = Field::kCharacteristicTwo>
class SubfieldTest {
 public:
  explicit SubfieldTest(const Field &f) : f_(f) {}
  bool operator()(const typename Field::Elt &e) const {
    return f_.in_subfield(e);
  }

 private:
  const Field &f_;
};
template <class Field>
class SubfieldTest<Field, true> {
 public:
  explicit SubfieldTest(const Field &f) : parity_(f) {}
  bool operator()(const typename Field::Elt &e) const {
    return parity_.in_subfield(e);
  }

 private:
  SubfieldParity<Field> parity_;
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_GF2K_SUBFIELD_PARITY_H_
