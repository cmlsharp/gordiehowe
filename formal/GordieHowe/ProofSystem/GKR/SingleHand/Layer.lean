-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.Spec

@[expose] public section

/-!
# The single-hand layer: hands, term coefficients, the two passes

A layer's term `t` reads the wires of its two hands; the rounds bind one hand (`boundWire`) and
the other is read through the terminal's second claim (`otherWire`). The bound hand is the operand
with the larger wire index (`lib/sumcheck/single_hand.h`, `h[1]` of the normalized term); for a
square term both are the same wire. The coefficient of a
term (`termCoeff`) is the weight of its gate times its constant, or for an assertion term
(constant zero) its assertion weight, the `k`-th of the layer's assertion terms in term order
(`assertRank`). The bound-hand pass `boundTable` and the other-hand pass `otherTable` are those of
`lib/sumcheck/single_hand.h` (`bound_hand`, `other_hand`); `monomial` gives the weights
`mm[i] = Π_j z_j^(bit_j i)` of the round challenges, low bit first; `nextWeights` is
`a = mm + alpha qr`.

The relation the protocol checks is per term (`SatisfiedPerTerm`): every output is zero and every
assertion term's product vanishes. It implies the grouped relation `Circuit.Satisfied`
(`satisfied_of_satisfiedPerTerm`), and under one assertion term per gate it is equivalent to it
(`satisfiedPerTerm_iff`).
-/

namespace GordieHowe.GKR.SingleHand

open IOP
open scoped BigOperators

variable {F : Type} [Field F] {G W T : ℕ}

/-! ### Hands and coefficients -/

/-- **The bound hand** of a term: the operand with the larger wire index. -/
def boundWire (c : GKR.Layer.Corner F G W) : Fin W :=
  if c.left ≤ c.right then c.right else c.left

/-- **The other hand** of a term: the operand with the smaller wire index. -/
def otherWire (c : GKR.Layer.Corner F G W) : Fin W :=
  if c.left ≤ c.right then c.left else c.right

variable [DecidableEq F]

/-- **The rank of a term among the layer's assertion terms in the layer's term order**: the number
of assertion terms before it, the coordinate of the weights point that weights it (the remark at
`PointWeights`). -/
def assertRank (Q : GKR.Layer F G W T) (i : Fin T) : ℕ :=
  (Finset.univ.filter fun j : Fin T => j < i ∧ (Q j).coefficient = 0).card

/-- **The `k`-th assertion weight**, zero past the last. -/
def rhoAt {n : ℕ} (rho : Fin n → F) (k : ℕ) : F := if h : k < n then rho ⟨k, h⟩ else 0

/-- **The coefficient of a term**: its assertion weight for an assertion term, else its gate's
weight times its constant (`single_hand.h`, `coefficient`). -/
def termCoeff (Q : GKR.Layer F G W T) (a : Fin G → F) (rho : Fin (assertCount Q) → F)
    (i : Fin T) : F :=
  if (Q i).coefficient = 0 then rhoAt rho (assertRank Q i) else a (Q i).gate * (Q i).coefficient

/-- **The bound-hand table** `q[l] = Σ_{t : l_t = l} k_t W[r_t]`. -/
def boundTable (Q : GKR.Layer F G W T) (a : Fin G → F)
    (rho : Fin (assertCount Q) → F) (w : Fin W → F) : Fin W → F := fun l =>
  ∑ i, if boundWire (Q i) = l then termCoeff Q a rho i * w (otherWire (Q i)) else 0

/-- **The other-hand table** `qr[r] = Σ_{t : r_t = r} k_t mm[l_t]`. -/
def otherTable (Q : GKR.Layer F G W T) (a : Fin G → F)
    (rho : Fin (assertCount Q) → F) (mm : Fin W → F) : Fin W → F := fun r =>
  ∑ i, if otherWire (Q i) = r then termCoeff Q a rho i * mm (boundWire (Q i)) else 0

/-- **The monomial weight** of index `m` at the round challenges `z`, low bit first:
`Π_j z_j^(bit_j m)`. -/
def monomial {b : ℕ} (z : Fin b → F) (m : Fin (2 ^ b)) : F :=
  ∏ j : Fin b, if m.val.testBit j.val then z j else 1

/-- **The next layer's weights** `mm + alpha qr`. -/
def nextWeights {n : ℕ} (mm qr : Fin n → F) (alpha : F) : Fin n → F := fun i => mm i + alpha * qr i

/-! ### The relation checked per term -/

/-- **Every assertion term's product vanishes** throughout the circuit, on the values evaluated
from the input. -/
def AssertionTermsHold : {d : ℕ} → (C : GKR.Circuit F d) → (Fin (2 ^ C.inputDim) → F) → Prop
  | _, .input _, _ => True
  | _, .layer Q tail, x =>
    (∀ i, (Q i).coefficient = 0 → GKR.Layer.product Q (tail.eval x) i = 0) ∧
      AssertionTermsHold tail x

/-- **The relation the single-hand protocol checks**: every output is zero and every assertion
term's product vanishes. -/
def SatisfiedPerTerm {d : ℕ} (C : GKR.Circuit F d) (x : Fin (2 ^ C.inputDim) → F) : Prop :=
  (∀ g, C.eval x g = 0) ∧ AssertionTermsHold C x

/-- **One assertion term per gate** in every layer (`GKR.Layer.UniqueAssertions`). -/
def AllUniqueAssertions : {d : ℕ} → GKR.Circuit F d → Prop
  | _, .input _ => True
  | _, .layer Q tail => GKR.Layer.UniqueAssertions Q ∧ AllUniqueAssertions tail

omit [DecidableEq F] in
/-- The assertion terms of a layer and of the layers below it. -/
theorem assertionTermsHold_layer {o i T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ i) T)
    (tail : GKR.Circuit F i) (x : Fin (2 ^ tail.inputDim) → F) :
    AssertionTermsHold (.layer Q tail) x ↔
      (∀ t, (Q t).coefficient = 0 → GKR.Layer.product Q (tail.eval x) t = 0) ∧
        AssertionTermsHold tail x :=
  Iff.rfl

omit [DecidableEq F] in
/-- One assertion term per gate in a layer and in the layers below it. -/
theorem allUniqueAssertions_layer {o i T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ i) T)
    (tail : GKR.Circuit F i) :
    AllUniqueAssertions (.layer Q tail) ↔
      GKR.Layer.UniqueAssertions Q ∧ AllUniqueAssertions tail :=
  Iff.rfl

omit [DecidableEq F] in
/-- Every assertion term's product vanishing makes every grouped assertion table vanish. -/
theorem assertionsHold_of_assertionTermsHold : ∀ {d : ℕ} (C : GKR.Circuit F d)
    (x : Fin (2 ^ C.inputDim) → F), AssertionTermsHold C x → C.AssertionsHold x
  | _, .input _, _, _ => trivial
  | _, .layer Q tail, x, hx => by
    obtain ⟨h, ht⟩ := (assertionTermsHold_layer Q tail x).mp hx
    refine ⟨fun g => ?_, assertionsHold_of_assertionTermsHold tail x ht⟩
    rw [GKR.Layer.assertions]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · exact h i hi.1
    · rfl

omit [DecidableEq F] in
/-- Under one assertion term per gate, the assertion terms' products vanish exactly when the
grouped assertion tables do. -/
theorem assertionTermsHold_iff : ∀ {d : ℕ} (C : GKR.Circuit F d), AllUniqueAssertions C →
    ∀ x : Fin (2 ^ C.inputDim) → F, AssertionTermsHold C x ↔ C.AssertionsHold x
  | _, .input _, _, _ => Iff.rfl
  | _, .layer Q tail, hC, x =>
    (assertionTermsHold_layer Q tail x).trans
      (and_congr (GKR.Layer.assertions_zero_iff Q ((allUniqueAssertions_layer Q tail).mp hC).1
        _).symm (assertionTermsHold_iff tail ((allUniqueAssertions_layer Q tail).mp hC).2 x))

omit [DecidableEq F] in
/-- The per-term relation implies the grouped one. -/
theorem satisfied_of_satisfiedPerTerm {d : ℕ} (C : GKR.Circuit F d)
    (x : Fin (2 ^ C.inputDim) → F) (h : SatisfiedPerTerm C x) : C.Satisfied x :=
  ⟨h.1, assertionsHold_of_assertionTermsHold C x h.2⟩

omit [DecidableEq F] in
/-- Under one assertion term per gate, the per-term relation is the grouped one. -/
theorem satisfiedPerTerm_iff {d : ℕ} (C : GKR.Circuit F d) (hC : AllUniqueAssertions C)
    (x : Fin (2 ^ C.inputDim) → F) : SatisfiedPerTerm C x ↔ C.Satisfied x :=
  and_congr Iff.rfl (assertionTermsHold_iff C hC x)

/-- **The per-term relation of a layered circuit** on its input. -/
def _root_.GordieHowe.GKR.LayeredCircuit.SatisfiedPerTerm {d : ℕ} (S : LayeredCircuit F d)
    (input : Fin (2 ^ d) → F) : Prop :=
  GordieHowe.GKR.SingleHand.SatisfiedPerTerm S.circuit (input ∘ S.inputIndex)

end GordieHowe.GKR.SingleHand
