-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHABuffer

@[expose] public section

/-!
# Algebraic certificate for the native sparse gate emitter

`AggregateMerklePath::gate` drops products with the zero wire, replaces a
square by a linear term on Boolean wires, sorts factor indices, and removes
duplicate terms in characteristic two. Every rewrite preserves the GF2_256
corner sum. The final appended result corner makes that sum vanish when the
result wire is the Boolean XOR of the retained products.
-/

namespace GordieHowe.Folding.AggregateNativeSHAEmitter

open AggregateNativeSHAGates

variable {Wire : Type} [DecidableEq Wire]

abbrev Term (Wire : Type) := Wire × Wire

def termValue (v : Wire → GF2_256) (t : Term Wire) : GF2_256 :=
  v t.1 * v t.2

def termSum (v : Wire → GF2_256) (ts : List (Term Wire)) : GF2_256 :=
  (ts.map (termValue v)).sum

theorem term_swap (v : Wire → GF2_256) (x y : Wire) :
    termValue v (x,y) = termValue v (y,x) := mul_comm _ _

theorem term_zero (v : Wire → GF2_256) (zero x : Wire)
    (hz : v zero = 0) : termValue v (x,zero) = 0 := by
  simp [termValue, hz]

theorem term_square (v : Wire → GF2_256) (one x : Wire)
    (ho : v one = 1) (hx : v x = 0 ∨ v x = 1) :
    termValue v (x,x) = termValue v (x,one) := by
  rcases hx with hx | hx <;> simp [termValue, hx, ho]

theorem duplicate_cancel (v : Wire → GF2_256) (t : Term Wire)
    (ts : List (Term Wire)) :
    termSum v (t :: t :: ts) = termSum v ts := by
  simp only [termSum, List.map_cons, List.sum_cons]
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

def gateBool (bits : Wire → Bool) : List (Term Wire) → Bool
  | [] => false
  | t :: ts => (bits t.1 && bits t.2) ^^ gateBool bits ts

theorem gateBool_correct (bits : Wire → Bool) (ts : List (Term Wire)) :
    bit (gateBool bits ts) = termSum (fun x => bit (bits x)) ts := by
  induction ts with
  | nil => simp [gateBool, termSum, bit]
  | cons t ts ih =>
    simp only [gateBool, bit_xor, bit_and, termSum, List.map_cons, List.sum_cons]
    rw [ih]
    rfl

/-- The output corner has coefficient one, just like each retained native
source corner. On the honest Boolean gate value their row sum is zero. -/
theorem appended_gate_zero (bits : Wire → Bool) (ts : List (Term Wire)) :
    termSum (fun x => bit (bits x)) ts + bit (gateBool bits ts) = 0 := by
  rw [gateBool_correct]
  exact CharTwo.add_self_eq_zero _

/-- Conversely, an accepted native output row forces exactly the Boolean
gate value once its predecessor wires are Boolean. This is the step needed
for induction through the C++ wire allocation order. -/
theorem gate_row_iff (bits : Wire → Bool) (ts : List (Term Wire)) (out : GF2_256) :
    termSum (fun x => bit (bits x)) ts + out = 0 ↔
      out = bit (gateBool bits ts) := by
  constructor
  · intro h
    rw [← gateBool_correct] at h
    exact add_left_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)
  · intro h
    subst out
    exact appended_gate_zero bits ts

def extractedBits (v : ℕ → GF2_256) (j : ℕ) : Bool := decide (v j = 1)

theorem bit_extracted (v : ℕ → GF2_256) (j : ℕ)
    (h : v j = 0 ∨ v j = 1) : bit (extractedBits v j) = v j := by
  rcases h with hz | ho
  · simp [extractedBits, bit, hz]
  · simp [extractedBits, bit, ho]

/-- Generic forward soundness for a stream of append-only gate rows. Each
new output has numeric address `base+i`, and every input address is earlier.
The row equation uniquely determines a Boolean output. This is the causal
invariant needed by the native C++ gate allocator. -/
theorem sequential_outputs_boolean (base m : ℕ)
    (v : ℕ → GF2_256) (gates : Fin m → List (Term ℕ))
    (hbase : ∀ j < base, v j = 0 ∨ v j = 1)
    (hdeps : ∀ i, ∀ t ∈ gates i,
      t.1 < base + i.val ∧ t.2 < base + i.val)
    (hrows : ∀ i, termSum v (gates i) + v (base + i.val) = 0) :
    ∀ j < base + m, v j = 0 ∨ v j = 1 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hsmall : j < base
    · exact hbase j hsmall
    let i : Fin m := ⟨j - base, by omega⟩
    have haddr : base + i.val = j := by dsimp [i]; omega
    have hp (t : Term ℕ) (ht : t ∈ gates i) :
        v t.1 = bit (extractedBits v t.1) ∧
        v t.2 = bit (extractedBits v t.2) := by
      obtain ⟨h₁,h₂⟩ := hdeps i t ht
      rw [haddr] at h₁ h₂
      exact ⟨(bit_extracted v t.1 (ih t.1 h₁ (by omega))).symm,
        (bit_extracted v t.2 (ih t.2 h₂ (by omega))).symm⟩
    have hsum : termSum v (gates i) =
        termSum (fun x => bit (extractedBits v x)) (gates i) := by
      unfold termSum
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      obtain ⟨h₁,h₂⟩ := hp t ht
      simp [termValue, h₁, h₂]
    have hrow := hrows i
    rw [hsum,haddr] at hrow
    have hv := (gate_row_iff (extractedBits v) (gates i) (v j)).mp hrow
    cases hg : gateBool (extractedBits v) (gates i) with
    | false => exact Or.inl (by simpa [bit,hg] using hv)
    | true => exact Or.inr (by simpa [bit,hg] using hv)

theorem sequential_outputs_value (base m : ℕ)
    (v : ℕ → GF2_256) (gates : Fin m → List (Term ℕ))
    (hbase : ∀ j < base, v j = 0 ∨ v j = 1)
    (hdeps : ∀ i, ∀ t ∈ gates i,
      t.1 < base + i.val ∧ t.2 < base + i.val)
    (hrows : ∀ i, termSum v (gates i) + v (base + i.val) = 0)
    (i : Fin m) :
    v (base + i.val) = bit (gateBool (extractedBits v) (gates i)) := by
  have hall := sequential_outputs_boolean base m v gates hbase hdeps hrows
  have hsum : termSum v (gates i) =
      termSum (fun x => bit (extractedBits v x)) (gates i) := by
    unfold termSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    obtain ⟨h₁,h₂⟩ := hdeps i t ht
    have b₁ := bit_extracted v t.1 (hall t.1 (by have hi := i.isLt; omega))
    have b₂ := bit_extracted v t.2 (hall t.2 (by have hi := i.isLt; omega))
    simp [termValue, b₁, b₂]
  have hr := hrows i
  rw [hsum] at hr
  exact (gate_row_iff (extractedBits v) (gates i) _).mp hr

end GordieHowe.Folding.AggregateNativeSHAEmitter
