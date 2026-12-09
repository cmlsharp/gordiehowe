-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.FoldedCodeMLE
public import GordieHowe.ProofSystem.Folding.ConstrainedSwitch

@[expose] public section

/-!
# Proximity in the indexing convention of the GH row sumcheck

The row index used by the sumcheck is a bounded integer. The first
challenge interpolates its lower and upper halves. This adapter identifies
that exact implementation of the MLE with successive correlated row
folds, and common-column agreement with the RS decoder's radius.
-/

namespace GordieHowe.Folding.SwitchProximity

open Finset Polynomial RSCode FoldedCodeMLE FoldedCodeLine ConstrainedSwitch
open scoped Classical

variable {K : Type} [Field K] {N : ℕ}

def index : (b : ℕ) → Bits b → Fin (2^b)
  | 0, _ => 0
  | b+1, (false, i) => PolyTest.Fold.lo (index b i)
  | b+1, (true, i) => PolyTest.Fold.hi (index b i)

theorem index_surjective (b : ℕ) : Function.Surjective (index b) := by
  induction b with
  | zero =>
    intro x
    refine ⟨PUnit.unit, Fin.ext ?_⟩
    have hx : x.val < 1 := x.isLt
    change 0 = x.val
    omega
  | succ b ih =>
    intro i
    by_cases h : i.val < 2^b
    · obtain ⟨a, ha⟩ := ih ⟨i.val, h⟩
      refine ⟨(false, a), Fin.ext ?_⟩
      exact congrArg (fun z : Fin (2^b) => z.val) ha
    · have hi : i.val < 2^b * 2 := i.isLt.trans_eq (pow_succ 2 b)
      obtain ⟨a, ha⟩ := ih ⟨i.val - 2^b, by omega⟩
      refine ⟨(true, a), Fin.ext ?_⟩
      change 2^b + (index b a).val = i.val
      rw [ha]
      simp only
      omega

def pack : (b : ℕ) → (Fin b → K) → Challenges K b
  | 0, _ => PUnit.unit
  | b+1, r => (r 0, pack b (Fin.tail r))

omit [Field K] in
theorem pack_injective (b : ℕ) : Function.Injective (pack (K := K) b) := by
  induction b with
  | zero => intro _ _ _; exact Subsingleton.elim _ _
  | succ b ih =>
    intro r s heq
    have h0 : r 0 = s 0 := congrArg Prod.fst heq
    have ht : Fin.tail r = Fin.tail s := ih (congrArg Prod.snd heq)
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

theorem foldAll_eq_received (b : ℕ) (U : Matrix K (2^b) N) (r : Fin b → K) :
    FoldedCodeMLE.foldAll b (fun i => U (index b i)) (pack b r) = received U r := by
  induction b with
  | zero =>
    funext j
    simp [foldAll, index, received, PolyTest.Fold.mle, PolyTest.Fold.eqWeight]
  | succ b ih =>
    let V : Matrix K (2^b) N := fun i j => PolyTest.Fold.fold (r 0) (fun m => U m j) i
    change foldAll b (fun i => V (index b i)) (pack b (Fin.tail r)) = _
    rw [ih]
    funext j
    exact (PolyTest.Fold.mle_fold (fun i => U i j) r).symm

theorem nearby_of_row_agreement (C : RSCode K N) (b : ℕ) (U : Matrix K (2^b) N)
    (h : HasAgreement C (A := N-C.e) (fun i => U (index b i))) :
    ∃ fs, Nearby C U fs := by
  classical
  obtain ⟨D, hD, P, hp, hag⟩ := h
  let a (i : Fin (2^b)) := (index_surjective b i).choose
  have ha (i : Fin (2^b)) : index b (a i) = i := (index_surjective b i).choose_spec
  refine ⟨fun i => P (a i), fun i => hp _, ?_⟩
  have hsub : columnErrors C U (fun i => P (a i)) ⊆ univ \ D := by
    intro j hj
    obtain ⟨i, hi⟩ := mem_columnErrors.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _, fun hmem => hi (by simpa only [ha] using (hag (a i) j hmem).symm)⟩
  have hcard := card_le_card hsub
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hcard
  omega

theorem scalar_agreement_of_nearby (C : RSCode K N) (U : Fin N → K) (p : K[X])
    (hp : p.natDegree < C.k) (he : errorCount C U p ≤ C.e) :
    HasAgreement C (A := N-C.e) (fun _ : PUnit => U) := by
  refine ⟨univ \ errorSet C U p, ?_, fun _ => p, fun _ => hp, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    exact Nat.sub_le_sub_left he N
  · intro _ j hj
    by_contra h
    exact (mem_sdiff.mp hj).2 ((mem_errorSet C U p j).mpr (Ne.symm h))

/-- A bound on the actual sumcheck challenge tuples, for any row dimension. -/
theorem far_count [Fintype K] (C : RSCode K N) (b : ℕ) (U : Matrix K (2^b) N)
    (hfar : ¬ ∃ fs, Nearby C U fs) :
    (univ.filter fun r : Fin b → K => ∃ p : K[X],
      p.natDegree < C.k ∧ errorCount C (received U r) p ≤ C.e).card ≤
      exceptionBudget N (Fintype.card K) b := by
  classical
  let T : Bits b → Fin N → K := fun i => U (index b i)
  have hfar' : ¬ HasAgreement C (A := N-C.e) T :=
    fun h => hfar (nearby_of_row_agreement C b U h)
  have hA : N ≤ N-C.e+C.e := by have := C.radius; omega
  have hcount := good_challenges_card_le C (N-C.e) N
    (lineCertificate_uniqueDecoding C hA) b T hfar'
  apply le_trans ?_ hcount
  apply card_le_card_of_injOn (pack b) _ (pack_injective b).injOn
  intro r hr
  obtain ⟨p, hp, he⟩ := (mem_filter.mp hr).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  simpa only [T, foldAll_eq_received] using scalar_agreement_of_nearby C (received U r) p hp he

/-- At most a 15N/|K| fraction of the four challenges for a far 16-row
parent yield any nearby degree-bounded candidate, even chosen afterwards. -/
theorem sixteen_row_far_count [Fintype K] (C : RSCode K N) (U : Matrix K 16 N)
    (hfar : ¬ ∃ fs, Nearby C U fs) :
    (univ.filter fun r : Fin 4 → K => ∃ p : K[X],
      p.natDegree < C.k ∧ errorCount C (received U r) p ≤ C.e).card ≤
      15 * N * Fintype.card K ^ 3 := by
  apply (far_count C 4 U hfar).trans_eq
  simp only [exceptionBudget, pow_zero, pow_succ]
  ring

end GordieHowe.Folding.SwitchProximity
