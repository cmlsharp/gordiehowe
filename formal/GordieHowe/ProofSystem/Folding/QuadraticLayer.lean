-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.Algebra.QuadraticSystem
public import GordieHowe.ProofSystem.GKR.SourceCircuit
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Lowering a finite quadratic system to a single ordinary GH layer

Emit one GH corner per nonzero monomial, with one output gate per equation.
The two input factors are either source variables or the public constant one.
Zero coefficients carry the special assertion meaning in GH, so only the
polynomial's support is emitted. Power-of-two padding contributes zero to
every output. Variable and equation indices may be empty.
-/

namespace GordieHowe.Folding.QuadraticLayer

open Finset GKR MvPolynomial
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι]

def width (α : Type) [Fintype α] := Nat.clog 2 (Fintype.card α)

noncomputable def slot (α : Type) [Fintype α] : α ↪ Fin (2 ^ width α) :=
  (Fintype.equivFin α).toEmbedding.trans
    (Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) _))

/-- The distinguished public input is one. Other occupied positions
read their source variables and unused positions are zero. -/
noncomputable def input (w : ι → K) : Fin (2 ^ width (Option ι)) → K :=
  Function.extend (slot (Option ι)) (fun o => o.elim 1 w) 0

theorem input_at (w : ι → K) (o : Option ι) :
    input w (slot (Option ι) o) = o.elim 1 w :=
  (slot (Option ι)).injective.extend_apply _ _ _

abbrev Term (S : QuadraticSystem K ι) := (e : S.Eq) × ↥(S.polynomial e).support

omit [Fintype ι] in
private theorem variables_product (m : ι →₀ ℕ) (w : ι → K) :
    (m.toMultiset.toList.map w).prod = m.prod (fun i n => w i ^ n) := by
  have hm : (m.toMultiset.map w).prod = m.prod (fun i n => w i ^ n) := by
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
    exact Finsupp.prod_mapDomain_index (fun x => pow_zero x) (fun x a b => pow_add x a b)
  calc
    _ = (Multiset.map w (m.toMultiset.toList : Multiset ι)).prod := rfl
    _ = _ := by rw [Multiset.coe_toList]; exact hm

omit [Fintype ι] in
private theorem pair_product (l : List ι) (h : l.length ≤ 2) (w : ι → K) :
    l[0]?.elim 1 w * l[1]?.elim 1 w = (l.map w).prod := by
  match l with
  | [] => simp
  | [a] => simp
  | [a,b] => simp
  | _ :: _ :: _ :: _ => simp at h

/-- An enumeration of the at most two variables in the monomial. Repeating
a variable represents a square. Empty slots are public constant inputs. -/
noncomputable def vars (S : QuadraticSystem K ι) (t : Term S) : List ι :=
  t.2.val.toMultiset.toList

omit [Fintype ι] in
theorem vars_length (S : QuadraticSystem K ι) (t : Term S) : (vars S t).length ≤ 2 := by
  rw [vars, Multiset.length_toList, Finsupp.card_toMultiset]
  exact (MvPolynomial.le_totalDegree t.2.property).trans (S.degree t.1)

noncomputable def corner (S : QuadraticSystem K ι) (t : Term S) :
    Layer.Corner K (2 ^ width S.Eq) (2 ^ width (Option ι)) where
  gate := slot S.Eq t.1
  left := slot (Option ι) (vars S t)[0]?
  right := slot (Option ι) (vars S t)[1]?
  coefficient := (S.polynomial t.1).coeff t.2.val

theorem coefficient_ne (S : QuadraticSystem K ι) (t : Term S) :
    (corner S t).coefficient ≠ 0 := MvPolynomial.mem_support_iff.mp t.2.property

noncomputable def layer (S : QuadraticSystem K ι) :
    Layer K (2 ^ width S.Eq) (2 ^ width (Option ι)) (Fintype.card (Term S)) :=
  fun i => corner S ((Fintype.equivFin (Term S)).symm i)

private theorem product_eq (S : QuadraticSystem K ι) (t : Term S) (w : ι → K) :
    input w (corner S t).left * input w (corner S t).right =
      t.2.val.prod (fun i n => w i ^ n) := by
  change input w (slot _ _) * input w (slot _ _) = _
  rw [input_at, input_at, pair_product _ (vars_length S t), vars, variables_product]

noncomputable def source (S : QuadraticSystem K ι) : LayeredCircuit K (width (Option ι)) where
  outDim := width S.Eq
  inDim := width (Option ι)
  terms := Fintype.card (Term S)
  layer := layer S
  tail := .input _
  inputDim := rfl

/-- Every occupied output is the corresponding evaluated polynomial.
Unoccupied outputs are zero. -/
theorem output_eq (S : QuadraticSystem K ι) (w : ι → K) (g : Fin (2 ^ width S.Eq)) :
    Circuit.output (layer S) (input w) g =
      ∑ e, if slot S.Eq e = g then MvPolynomial.eval w (S.polynomial e) else 0 := by
  classical
  let value (t : Term S) := if slot S.Eq t.1 = g then
    (S.polynomial t.1).coeff t.2.val * t.2.val.prod (fun i n => w i ^ n) else 0
  calc
    _ = ∑ i, value ((Fintype.equivFin (Term S)).symm i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Layer.product, layer]
      rw [product_eq]
      rfl
    _ = ∑ t, value t := (Fintype.equivFin (Term S)).symm.sum_comp value
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : slot S.Eq e = g
      · simp only [value, he, ite_true, MvPolynomial.eval_eq, Finsupp.prod]
        exact Finset.sum_coe_sort (S.polynomial e).support
          (fun m : ι →₀ ℕ => (S.polynomial e).coeff m * ∏ i ∈ m.support, w i ^ m i)
      · simp [value, he]

theorem assertions_zero (S : QuadraticSystem K ι) (w : ι → K) (g : Fin (2 ^ width S.Eq)) :
    Layer.assertions (layer S) (input w) g = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hn := coefficient_ne S ((Fintype.equivFin (Term S)).symm i)
  simp [layer, hn]

/-- The generated GH circuit accepts exactly the assignments satisfying
every input equation. This holds over both of the aggregate's fields. -/
theorem satisfied_iff (S : QuadraticSystem K ι) (w : ι → K) :
    (source S).Satisfied (input w) ↔ S.Holds w := by
  change ((∀ g, Circuit.output (layer S) (input w) g = 0) ∧
    (∀ g, Layer.assertions (layer S) (input w) g = 0) ∧ True) ↔ _
  constructor
  · intro hs e
    have h := hs.1 (slot S.Eq e)
    simpa [output_eq] using h
  · intro he
    unfold QuadraticSystem.Holds at he
    refine ⟨fun g => ?_, assertions_zero S w, trivial⟩
    rw [output_eq]
    simp [he]

end GordieHowe.Folding.QuadraticLayer
