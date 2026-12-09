-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.Algebra.QuadraticSystem
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Quadratic Boolean gates for the outer SHA-256 verifier

Every subgate of an output expression is one committed cell and one equation.
The equations are Boolean input, fixed constants, NOT, AND, and XOR. This
gate layer is field independent; XOR uses `x+y-2xy`, so it works in the ROM
binary field and in the Goldilocks extension used by the signed payment.
-/

namespace GordieHowe.Folding.V2SHA256GateCore

open MvPolynomial
open scoped Classical

inductive Gate (ι : Type) where
  | input : ι → Gate ι
  | zero : Gate ι
  | one : Gate ι
  | inv : Gate ι → Gate ι
  | band : Gate ι → Gate ι → Gate ι
  | bxor : Gate ι → Gate ι → Gate ι
deriving DecidableEq

variable {ι K : Type} [DecidableEq ι] [Field K]

def Gate.subterms : Gate ι → Finset (Gate ι)
  | .input i => {.input i}
  | .zero => {.zero}
  | .one => {.one}
  | .inv x => insert (.inv x) x.subterms
  | .band x y => insert (.band x y) (x.subterms ∪ y.subterms)
  | .bxor x y => insert (.bxor x y) (x.subterms ∪ y.subterms)

theorem Gate.mem_subterms_self (g : Gate ι) : g ∈ g.subterms := by
  cases g <;> simp [Gate.subterms]

theorem Gate.mem_subterms_trans (r g e : Gate ι)
    (hg : g ∈ r.subterms) (he : e ∈ g.subterms) : e ∈ r.subterms := by
  induction r generalizing g e with
  | input i =>
    simp only [Gate.subterms, Finset.mem_singleton] at hg
    subst g
    exact he
  | zero =>
    simp only [Gate.subterms, Finset.mem_singleton] at hg
    subst g
    exact he
  | one =>
    simp only [Gate.subterms, Finset.mem_singleton] at hg
    subst g
    exact he
  | inv x ih =>
    simp only [Gate.subterms, Finset.mem_insert] at hg ⊢
    rcases hg with rfl | hx
    · simpa only [Gate.subterms, Finset.mem_insert] using he
    · exact Or.inr (ih g e hx he)
  | band x y ihx ihy =>
    simp only [Gate.subterms, Finset.mem_insert, Finset.mem_union] at hg ⊢
    rcases hg with rfl | hxy
    · simpa only [Gate.subterms, Finset.mem_insert, Finset.mem_union] using he
    · rcases hxy with hx | hy
      · exact Or.inr (Or.inl (ihx g e hx he))
      · exact Or.inr (Or.inr (ihy g e hy he))
  | bxor x y ihx ihy =>
    simp only [Gate.subterms, Finset.mem_insert, Finset.mem_union] at hg ⊢
    rcases hg with rfl | hxy
    · simpa only [Gate.subterms, Finset.mem_insert, Finset.mem_union] using he
    · rcases hxy with hx | hy
      · exact Or.inr (Or.inl (ihx g e hx he))
      · exact Or.inr (Or.inr (ihy g e hy he))

def Gate.eval (bits : ι → Bool) : Gate ι → Bool
  | .input i => bits i
  | .zero => false
  | .one => true
  | .inv x => !(x.eval bits)
  | .band x y => x.eval bits && y.eval bits
  | .bxor x y => x.eval bits ^^ y.eval bits

noncomputable def Gate.equation (g : Gate ι) : MvPolynomial (Gate ι) K :=
  match g with
  | .input _ => X g * (X g - 1)
  | .zero => X g
  | .one => X g - 1
  | .inv x => X g + X x - 1
  | .band x y => X g - X x * X y
  | .bxor x y => X g - (X x + X y - (2 : K) • (X x * X y))

theorem Gate.equation_eval_congr (g : Gate ι) (a b : Gate ι → K)
    (h : ∀ e ∈ g.subterms, a e = b e) :
    MvPolynomial.eval a (g.equation (K := K)) =
      MvPolynomial.eval b (g.equation (K := K)) := by
  have hg := h g (Gate.mem_subterms_self g)
  cases g with
  | input i => simp [Gate.equation, hg]
  | zero => simp [Gate.equation, hg]
  | one => simp [Gate.equation, hg]
  | inv x =>
    have hx := h x (by
      simp only [Gate.subterms, Finset.mem_insert]
      exact Or.inr (Gate.mem_subterms_self x))
    simp [Gate.equation, hg, hx]
  | band x y =>
    have hx := h x (by
      simp only [Gate.subterms, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (Gate.mem_subterms_self x)))
    have hy := h y (by
      simp only [Gate.subterms, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (Gate.mem_subterms_self y)))
    simp [Gate.equation, hg, hx, hy]
  | bxor x y =>
    have hx := h x (by
      simp only [Gate.subterms, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (Gate.mem_subterms_self x)))
    have hy := h y (by
      simp only [Gate.subterms, Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inr (Gate.mem_subterms_self y)))
    simp [Gate.equation, hg, hx, hy]

omit [DecidableEq ι] in
theorem Gate.equation_degree (g : Gate ι) :
    (g.equation (K := K)).totalDegree ≤ 2 := by
  cases g with
  | input i =>
    apply (totalDegree_mul _ _).trans
    have h := totalDegree_sub (X (Gate.input i) : MvPolynomial (Gate ι) K) 1
    simp at h ⊢
    omega
  | zero => simp [Gate.equation]
  | one =>
    exact (totalDegree_sub _ _).trans (by simp)
  | inv x =>
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_add _ _).trans (by simp)
    · simp
  | band x y =>
    exact (totalDegree_sub _ _).trans
      (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  | bxor x y =>
    apply (totalDegree_sub _ _).trans
    apply max_le (by simp)
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_add _ _).trans (by simp)
    · exact (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans (by simp))

noncomputable def system (root : Gate ι) : QuadraticSystem K (Gate ι) where
  Eq := {g : Gate ι // g ∈ root.subterms}
  polynomial e := e.1.equation
  degree e := e.1.equation_degree

noncomputable def inputBits (a : Gate ι → K) (i : ι) : Bool := decide (a (.input i) = 1)

def boolVal (b : Bool) : K := if b then 1 else 0

/-- Every honest Boolean input has a witness for every internal committed
gate cell. -/
def honest (bits : ι → Bool) (g : Gate ι) : K := boolVal (g.eval bits)

omit [DecidableEq ι] in
theorem inputBits_honest (bits : ι → Bool) :
    inputBits (honest (K := K) bits) = bits := by
  funext i
  cases h : bits i <;> simp [inputBits, honest, Gate.eval, boolVal, h]

theorem honest_holds (root : Gate ι) (bits : ι → Bool) :
    (system (K := K) root).Holds (honest bits) := by
  intro ⟨g, hg⟩
  cases g with
  | input i =>
    cases h : bits i <;> simp [system, Gate.equation, honest, boolVal, Gate.eval, h]
  | zero => simp [system, Gate.equation, honest, boolVal, Gate.eval]
  | one => simp [system, Gate.equation, honest, boolVal, Gate.eval]
  | inv x =>
    cases h : x.eval bits <;>
      simp [system, Gate.equation, honest, boolVal, Gate.eval, h]
  | band x y =>
    cases hx : x.eval bits <;> cases hy : y.eval bits <;>
      simp [system, Gate.equation, honest, boolVal, Gate.eval, hx, hy]
  | bxor x y =>
    cases hx : x.eval bits <;> cases hy : y.eval bits <;>
      simp [system, Gate.equation, honest, boolVal, Gate.eval, hx, hy]; ring

private theorem sound_rec (g : Gate ι) (a : Gate ι → K) :
    (∀ e ∈ g.subterms, MvPolynomial.eval a (e.equation (K := K)) = 0) →
    a g = boolVal (g.eval (inputBits a)) := by
  induction g with
  | input i =>
    intro h
    have he := h (.input i) (by simp [Gate.subterms])
    simp only [Gate.equation, map_mul, map_sub, eval_X, map_one] at he
    rcases mul_eq_zero.mp he with hz | ho
    · simp [Gate.eval, inputBits, boolVal, hz, zero_ne_one]
    · have h1 : a (.input i) = 1 := sub_eq_zero.mp ho
      simp [Gate.eval, inputBits, boolVal, h1]
  | zero =>
    intro h
    have he := h .zero (by simp [Gate.subterms])
    simpa [Gate.equation, Gate.eval, boolVal] using he
  | one =>
    intro h
    have he := h .one (by simp [Gate.subterms])
    simpa [Gate.equation, Gate.eval, boolVal] using sub_eq_zero.mp (by
      simpa [Gate.equation] using he)
  | inv x ih =>
    intro h
    have hx : a x = boolVal (x.eval (inputBits a)) :=
      ih (fun e he => h e (by simp [Gate.subterms, he]))
    have he := h (.inv x) (by simp [Gate.subterms])
    simp only [Gate.equation, map_sub, map_add, eval_X, map_one] at he
    cases hb : x.eval (inputBits a) <;>
      simp [Gate.eval, boolVal, hx, hb] at he ⊢ <;> linear_combination he
  | band x y ihx ihy =>
    intro h
    have hx : a x = boolVal (x.eval (inputBits a)) :=
      ihx (fun e he => h e (by simp [Gate.subterms, he]))
    have hy : a y = boolVal (y.eval (inputBits a)) :=
      ihy (fun e he => h e (by simp [Gate.subterms, he]))
    have he := h (.band x y) (by simp [Gate.subterms])
    simp only [Gate.equation, map_sub, map_mul, eval_X] at he
    cases hbx : x.eval (inputBits a) <;> cases hby : y.eval (inputBits a) <;>
      simp [Gate.eval, boolVal, hx, hy, hbx, hby] at he ⊢ <;>
      linear_combination he
  | bxor x y ihx ihy =>
    intro h
    have hx : a x = boolVal (x.eval (inputBits a)) :=
      ihx (fun e he => h e (by simp [Gate.subterms, he]))
    have hy : a y = boolVal (y.eval (inputBits a)) :=
      ihy (fun e he => h e (by simp [Gate.subterms, he]))
    have he := h (.bxor x y) (by simp [Gate.subterms])
    simp only [Gate.equation, map_sub, map_add, eval_X] at he
    cases hbx : x.eval (inputBits a) <;> cases hby : y.eval (inputBits a) <;>
      simp [Gate.eval, boolVal, hx, hy, hbx, hby] at he ⊢ <;>
      linear_combination he

/-- Satisfying all finite quadratic gates forces the output to equal the
Boolean circuit evaluated on its actual committed input cells. -/
theorem sound (root : Gate ι) (a : Gate ι → K)
    (h : (system (K := K) root).Holds a) :
    a root = boolVal (root.eval (inputBits a)) := by
  apply sound_rec root a
  intro e he
  exact h ⟨e, he⟩

/-- A finite collection of outputs shares one system of gate equations. -/
noncomputable def systemMany (roots : Finset (Gate ι)) :
    QuadraticSystem K (Gate ι) where
  Eq := {g : Gate ι // g ∈ roots.biUnion Gate.subterms}
  polynomial e := e.1.equation
  degree e := e.1.equation_degree

theorem honest_holds_many (roots : Finset (Gate ι)) (bits : ι → Bool) :
    (systemMany (K := K) roots).Holds (honest bits) := by
  intro ⟨g, hg⟩
  obtain ⟨r, hr, hgr⟩ := Finset.mem_biUnion.mp hg
  exact honest_holds (K := K) r bits ⟨g, hgr⟩

theorem sound_many (roots : Finset (Gate ι)) (a : Gate ι → K)
    (h : (systemMany (K := K) roots).Holds a)
    (r : Gate ι) (hr : r ∈ roots) :
    a r = boolVal (r.eval (inputBits a)) := by
  apply sound_rec r a
  intro g hg
  exact h ⟨g, Finset.mem_biUnion.mpr ⟨r, hr, hg⟩⟩

end GordieHowe.Folding.V2SHA256GateCore
