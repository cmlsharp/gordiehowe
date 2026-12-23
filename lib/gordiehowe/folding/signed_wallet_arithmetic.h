// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_ARITHMETIC_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_ARITHMETIC_H_

#include "gordiehowe/folding/signed_wallet_field_words.h"

namespace proofs::gordiehowe::folding {

// Store the same corner ranges used by the verifier so witness construction
// evaluates the defining rows in topological order. Slot zero is public one.
template <class F>
class SignedWalletArithmetic {
 protected:
  using E = typename F::Elt;
  struct Term { size_t left, right; E weight; };
  using Program = AggregateFieldProgram<F>;

  size_t gate(Program& p, size_t& next, std::span<const Term> rhs) {
    const size_t row = p.equations++, begin = p.corners.size(), slot = 1 + next++;
    for (const auto& t : rhs)
      if (t.weight != f_.zero()) p.corner(row, t.left, t.right, t.weight);
    gates_.push_back({slot, begin, p.corners.size()});
    p.corner(row, slot, 0, f_.mone());
    return slot;
  }

  // Append the records of OTHER, whose corners now follow FIRST_CORNER
  // earlier ones and whose slots SLOT renames.
  template <class Slot>
  void append_records(const SignedWalletArithmetic& other, size_t first_corner, Slot slot) {
    for (const auto& g : other.gates_)
      gates_.push_back({slot(g.slot), first_corner + g.begin, first_corner + g.end});
    for (const auto& [a, b] : other.equalities_) equalities_.emplace_back(slot(a), slot(b));
  }

  size_t gate(Program& p, size_t& next, std::initializer_list<Term> rhs) {
    return gate(p, next, std::span(rhs.begin(), rhs.size()));
  }

  void equal(Program& p, size_t a, size_t b) {
    const size_t row = p.equations++;
    p.corner(row, a, 0, f_.one());
    p.corner(row, b, 0, f_.mone());
    equalities_.emplace_back(a, b);
  }

  inline static const F f_{};

 private:
  struct Gate { size_t slot, begin, end; };
  std::vector<Gate> gates_;
  std::vector<std::pair<size_t, size_t>> equalities_;

 public:
  bool fill(const Program& p, std::vector<E>& w) const {
    auto value = [&](size_t slot) { return slot ? w[slot-1] : f_.one(); };
    for (const auto& gate : gates_) {
      E sum = f_.zero();
      for (size_t i = gate.begin; i < gate.end; ++i) {
        const auto& c = p.corners[i];
        f_.add(sum, f_.mulf(p.coefficient(c), f_.mulf(value(c.left), value(c.right))));
      }
      w[gate.slot-1] = sum;
    }
    for (const auto& [a,b] : equalities_) if (value(a) != value(b)) return false;
    return true;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
