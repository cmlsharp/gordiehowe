-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatLocalCounts

@[expose] public section

/-!
# Scalar challenge counts on full committed flat tables

The verifier's four scalar rounds reuse one previously committed parent
table. Their sumcheck and agreement exceptions are counted against that
full table after fixing the preceding transcript prefix.
-/

namespace GordieHowe.Folding.SwitchFlatScalarCounts

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatEventDecomp
open GordieHowe.Folding.SwitchTerminalRBR RSCode
open Finset
open scoped NNReal Classical

variable {K : Type} [Field K] [Fintype K]

/-- For a fixed incoming state and all fixed round messages, at most two
field values make one sumcheck round change a false claim to a true one. -/
theorem roundBad_probability {current : State K} (S : Step current)
    (j : Fin 4) :
    Pr[x ← K : roundBad ({S with point := Function.update S.point j x}) j] ≤
      (2 / Fintype.card K : ℝ≥0) := by
  classical
  apply (card_le_iff_probUniform_le K _ _).mp
  exact S.sumcheck_error_count j

/-- The four first-agreement predicates with the current scalar varied
and all earlier scalars fixed. -/
def scalarFlip {current : State K} (S : Step current) (j : Fin 4) (x : K) : Prop :=
  if j = 0 then
    ¬ Good current.O.code (table₀ current.O.table) ∧
      Good current.O.code (table₁ current.O.table x)
  else if j = 1 then
    ¬ Good current.O.code (table₁ current.O.table (S.point 0)) ∧
      Good current.O.code (table₂ current.O.table (S.point 0) x)
  else if j = 2 then
    ¬ Good current.O.code (table₂ current.O.table (S.point 0) (S.point 1)) ∧
      Good current.O.code (table₃ current.O.table (S.point 0) (S.point 1) x)
  else
    ¬ Good current.O.code (table₃ current.O.table
      (S.point 0) (S.point 1) (S.point 2)) ∧
      Good current.O.code (table₄ current.O.table
        (S.point 0) (S.point 1) (S.point 2) x)

/-- The number of remaining row pairs at a fold coordinate. -/
def pairsAt (j : Fin 4) : ℕ := if j = 0 then 8 else if j = 1 then 4 else if j = 2 then 2 else 1

theorem pairsAt_le (j : Fin 4) : pairsAt j ≤ 8 := by fin_cases j <;> decide

theorem pairsAt_sum : ∑ j : Fin 4, pairsAt j = 15 := by decide

private theorem count_transition (event : K → Prop) (before : Prop) (after : K → Prop) (n : ℕ)
    (e : ∀ x, event x ↔ ¬before ∧ after x)
    (hb : ¬before → (univ.filter after).card ≤ n) :
    (univ.filter event).card ≤ n := by
  have hset : univ.filter event = univ.filter (fun x => ¬before ∧ after x) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,e]
  rw [hset]
  by_cases h : before
  · simp [h]
  · simpa only [h,not_false_eq_true,true_and] using hb h

/-- Each first-agreement event costs the number of surviving row pairs
times the column count. Over four rounds this charges exactly 15N. -/
theorem scalarFlip_count_at {current : State K} (S : Step current) (j : Fin 4) :
    (univ.filter (scalarFlip S j)).card ≤ pairsAt j * current.O.n := by
  classical
  fin_cases j
  · exact count_transition (scalarFlip S 0) _ _ _ (fun _ => by simp [scalarFlip])
      (flip₀_count current.O.code current.O.table)
  · exact count_transition (scalarFlip S 1) _ _ _ (fun _ => by simp [scalarFlip])
      (flip₁_count current.O.code current.O.table (S.point 0))
  · exact count_transition (scalarFlip S 2) _ _ _ (fun _ => by simp [scalarFlip])
      (flip₂_count current.O.code current.O.table (S.point 0) (S.point 1))
  · simpa [pairsAt] using count_transition (scalarFlip S 3) _ _ _ (fun _ => by simp [scalarFlip])
      (flip₃_count current.O.code current.O.table (S.point 0) (S.point 1) (S.point 2))

theorem scalarFlip_count {current : State K} (S : Step current) (j : Fin 4) :
    (univ.filter (scalarFlip S j)).card ≤ 8 * current.O.n :=
  (scalarFlip_count_at S j).trans (Nat.mul_le_mul_right current.O.n (pairsAt_le j))

theorem scalarFlip_probability_at {current : State K} (S : Step current) (j : Fin 4) :
    Pr[x ← K : scalarFlip S j x] ≤
      (((pairsAt j * current.O.n : ℕ) : ℝ≥0) / Fintype.card K : ℝ≥0) := by
  classical
  apply (card_le_iff_probUniform_le K _ _).mp
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K))]
  exact_mod_cast Nat.mul_le_mul_right (Fintype.card K) (scalarFlip_count_at S j)

/-- The field-uniform form of the four stage-local agreement counts. -/
theorem scalarFlip_probability {current : State K} (S : Step current) (j : Fin 4) :
    Pr[x ← K : scalarFlip S j x] ≤
      ((((8 * current.O.n : ℕ) : ℝ≥0) / Fintype.card K) : ℝ≥0) := by
  classical
  apply (card_le_iff_probUniform_le K _ _).mp
  rw [div_mul_eq_mul_div,
    le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K))]
  exact_mod_cast Nat.mul_le_mul_right (Fintype.card K) (scalarFlip_count S j)

/-- Round-badness reads only the weights, the messages through this
round, and the scalar values through this round. -/
theorem roundBad_congr {current : State K} (A B : Step current) (j : Fin 4)
    (hw : A.weights = B.weights)
    (hm : ∀ v : Fin 4, v.val ≤ j.val → A.roundMsg v = B.roundMsg v)
    (hr : ∀ v : Fin 4, v.val ≤ j.val → A.point v = B.point v) :
    roundBad A j ↔ roundBad B j := by
  have hmerged : A.merged = B.merged := by
    simp [Step.merged, hw]
  constructor <;> intro h
  · obtain ⟨fs, hn, hb⟩ := h
    refine ⟨fs, hn, ?_⟩
    rw [← hmerged]
    have hc₀ := PolyTest.Fold.claims_congr A.merged.target
      (msg := A.roundMsg) (msg' := B.roundMsg)
      (r := A.point) (r' := B.point) j.castSucc
      (fun v hv => hm v (by simp only [Fin.val_castSucc] at hv; omega))
      (fun v hv => hr v (by simp only [Fin.val_castSucc] at hv; omega))
    have hc₁ := PolyTest.Fold.claims_congr A.merged.target
      (msg := A.roundMsg) (msg' := B.roundMsg)
      (r := A.point) (r' := B.point) j.succ
      (fun v hv => hm v (by simp only [Fin.val_succ] at hv; omega))
      (fun v hv => hr v (by simp only [Fin.val_succ] at hv; omega))
    have hp₀ := PolyTest.Fold.partialSum_congr A.merged.weights
      (current.O.message fs) (j := j.val) (fun v hv => hr v (by omega))
    have hp₁ := PolyTest.Fold.partialSum_congr A.merged.weights
      (current.O.message fs) (j := j.val + 1) (fun v hv => hr v (by omega))
    simpa only [PolyTest.Fold.RoundBad, ← hc₀, ← hc₁, ← hp₀, ← hp₁] using hb

  · obtain ⟨fs, hn, hb⟩ := h
    refine ⟨fs, hn, ?_⟩
    rw [hmerged]
    have hc₀ := PolyTest.Fold.claims_congr B.merged.target
      (msg := B.roundMsg) (msg' := A.roundMsg)
      (r := B.point) (r' := A.point) j.castSucc
      (fun v hv => (hm v (by simp only [Fin.val_castSucc] at hv; omega)).symm)
      (fun v hv => (hr v (by simp only [Fin.val_castSucc] at hv; omega)).symm)
    have hc₁ := PolyTest.Fold.claims_congr B.merged.target
      (msg := B.roundMsg) (msg' := A.roundMsg)
      (r := B.point) (r' := A.point) j.succ
      (fun v hv => (hm v (by simp only [Fin.val_succ] at hv; omega)).symm)
      (fun v hv => (hr v (by simp only [Fin.val_succ] at hv; omega)).symm)
    have hp₀ := PolyTest.Fold.partialSum_congr B.merged.weights
      (current.O.message fs) (j := j.val)
      (fun v hv => (hr v (by omega)).symm)
    have hp₁ := PolyTest.Fold.partialSum_congr B.merged.weights
      (current.O.message fs) (j := j.val + 1)
      (fun v hv => (hr v (by omega)).symm)
    simpa only [PolyTest.Fold.RoundBad, ← hc₀, ← hc₁, ← hp₀, ← hp₁] using hb

theorem roundBad_congr_state {a b : State K} (hab : a = b)
    (A : Step a) (B : Step b) (j : Fin 4)
    (hw : HEq A.weights B.weights)
    (hm : ∀ v : Fin 4, v.val ≤ j.val → A.roundMsg v = B.roundMsg v)
    (hr : ∀ v : Fin 4, v.val ≤ j.val → A.point v = B.point v) :
    roundBad A j ↔ roundBad B j := by
  cases hab
  exact roundBad_congr A B j (eq_of_heq hw) hm hr

/-- A scalar agreement flip reads only its full parent table and earlier
scalar coordinates, all fixed before the current challenge. -/
theorem scalarFlip_congr_state {a b : State K} (hab : a = b)
    (A : Step a) (B : Step b) (j : Fin 4) (x : K)
    (hr : ∀ v : Fin 4, v.val < j.val → A.point v = B.point v) :
    scalarFlip A j x ↔ scalarFlip B j x := by
  cases hab
  fin_cases j
  · rfl
  · have h0 := hr 0 (by decide)
    simp [scalarFlip, h0]
  · have h0 := hr 0 (by decide)
    have h1 := hr 1 (by decide)
    simp [scalarFlip, h0, h1]
  · have h0 := hr 0 (by decide)
    have h1 := hr 1 (by decide)
    have h2 := hr 2 (by decide)
    simp [scalarFlip, h0, h1, h2]

end GordieHowe.Folding.SwitchFlatScalarCounts
