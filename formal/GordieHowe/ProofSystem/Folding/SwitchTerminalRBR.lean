-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchTerminalSPIOP

@[expose] public section

/-!
# Scalar agreement transitions in the terminal switch

Each sumcheck scalar is also one coordinate of the row MLE. The same scalar
folds every remaining row. The correlated line certificate gives a prefix
local count: when the current table has no common-column RS explanation,
at most `rows * N` scalar values make the next table explainable. The four
widths in the terminal switch are 8, 4, 2, and 1 rows.
-/

namespace GordieHowe.Folding.SwitchTerminalRBR

open Finset Polynomial RSCode FoldedCodeMLE FoldedCodeLine
open scoped Classical NNReal

variable {K : Type} [Field K] [Fintype K] {N : ℕ}

/-- Agreement of all remaining rows on one set of at least `N-C.e` columns. -/
def Good (C : RSCode K N) {b : ℕ} (T : Bits b → Fin N → K) : Prop :=
  HasAgreement C (A := N - C.e) T

/-- One scalar, with the actual MLE interpolation weights, moves a table
from lacking a common RS explanation to having one at most `2^b * N`
times, where `b` is the number of remaining row bits. -/
theorem scalar_flip_count (C : RSCode K N) (b : ℕ)
    (T : Bits (b + 1) → Fin N → K) (hbad : ¬ Good C T) :
    (univ.filter fun t : K => Good C (foldHead T t)).card ≤ 2 ^ b * N := by
  have h := far_pair_count_unique (C := C) (ι := Bits b)
    (fun bit lane j => T (bit, lane) j) hbad
  have hfold (t : K) :
      foldPair (fun bit lane j => T (bit, lane) j) t = foldHead T t := rfl
  change (univ.filter fun t : K => HasAgreement C (A := N-C.e) (foldHead T t)).card ≤
    2 ^ b * N
  simpa only [hfold, card_bits] using h

open GordieHowe.IOP in
/-- Prefix-local probability for a fresh scalar, including when the
candidate polynomial for the next table is selected after that scalar. -/
theorem scalar_flip_probability (C : RSCode K N) (b : ℕ)
    (T : Bits (b + 1) → Fin N → K) (hbad : ¬ Good C T) :
    Pr[t ← K : Good C (foldHead T t)] ≤
      (2 ^ b * N : ℝ≥0) / Fintype.card K := by
  classical
  rw [probUniform_eq_card_div]
  gcongr
  exact_mod_cast scalar_flip_count C b T hbad

/-- Prefix tables of the four scalar challenges. The row index matches the
GH sumcheck's low-half/high-half convention. -/
def table₀ (U : Matrix K 16 N) : Bits 4 → Fin N → K :=
  fun i => U (SwitchProximity.index 4 i)

def table₁ (U : Matrix K 16 N) (r₀ : K) : Bits 3 → Fin N → K :=
  foldHead (table₀ U) r₀

def table₂ (U : Matrix K 16 N) (r₀ r₁ : K) : Bits 2 → Fin N → K :=
  foldHead (table₁ U r₀) r₁

def table₃ (U : Matrix K 16 N) (r₀ r₁ r₂ : K) : Bits 1 → Fin N → K :=
  foldHead (table₂ U r₀ r₁) r₂

def table₄ (U : Matrix K 16 N) (r₀ r₁ r₂ r₃ : K) : Bits 0 → Fin N → K :=
  foldHead (table₃ U r₀ r₁ r₂) r₃

theorem flip₀_count (C : RSCode K N) (U : Matrix K 16 N)
    (hbad : ¬ Good C (table₀ U)) :
    (univ.filter fun r₀ : K => Good C (table₁ U r₀)).card ≤ 8 * N := by
  change (univ.filter fun r₀ : K => Good C (foldHead (table₀ U) r₀)).card ≤ 8 * N
  simpa only [show 2 ^ 3 = 8 by decide] using
    scalar_flip_count C 3 (table₀ U) hbad

theorem flip₁_count (C : RSCode K N) (U : Matrix K 16 N) (r₀ : K)
    (hbad : ¬ Good C (table₁ U r₀)) :
    (univ.filter fun r₁ : K => Good C (table₂ U r₀ r₁)).card ≤ 4 * N := by
  change (univ.filter fun r₁ : K => Good C (foldHead (table₁ U r₀) r₁)).card ≤ 4 * N
  simpa only [show 2 ^ 2 = 4 by decide] using
    scalar_flip_count C 2 (table₁ U r₀) hbad

theorem flip₂_count (C : RSCode K N) (U : Matrix K 16 N) (r₀ r₁ : K)
    (hbad : ¬ Good C (table₂ U r₀ r₁)) :
    (univ.filter fun r₂ : K => Good C (table₃ U r₀ r₁ r₂)).card ≤ 2 * N := by
  change (univ.filter fun r₂ : K => Good C (foldHead (table₂ U r₀ r₁) r₂)).card ≤ 2 * N
  simpa only [show 2 ^ 1 = 2 by decide] using
    scalar_flip_count C 1 (table₂ U r₀ r₁) hbad

theorem flip₃_count (C : RSCode K N) (U : Matrix K 16 N) (r₀ r₁ r₂ : K)
    (hbad : ¬ Good C (table₃ U r₀ r₁ r₂)) :
    (univ.filter fun r₃ : K => Good C (table₄ U r₀ r₁ r₂ r₃)).card ≤ N := by
  change (univ.filter fun r₃ : K => Good C (foldHead (table₃ U r₀ r₁ r₂) r₃)).card ≤ N
  simpa only [show 2 ^ 0 = 1 by decide, one_mul] using
    scalar_flip_count C 0 (table₃ U r₀ r₁ r₂) hbad

/-- The first agreement state is false when the parent is far from every
degree-bounded sixteen-row codeword. -/
theorem not_good₀_of_far (C : RSCode K N) (U : Matrix K 16 N)
    (hfar : ¬ ∃ fs, Nearby C U fs) : ¬ Good C (table₀ U) := by
  intro h
  exact hfar (SwitchProximity.nearby_of_row_agreement C 4 U h)

/-- The scalar sequence used by the typed terminal transcript. -/
def point (r₀ r₁ r₂ r₃ : K) : Fin 4 → K :=
  Fin.cases r₀ (fun i => Fin.cases r₁ (fun i => Fin.cases r₂
    (fun i => Fin.cases r₃ (fun i => i.elim0) i) i) i)

theorem final_table_eq_received (U : Matrix K 16 N) (r₀ r₁ r₂ r₃ : K) :
    table₄ U r₀ r₁ r₂ r₃ PUnit.unit =
      ConstrainedSwitch.received U (point r₀ r₁ r₂ r₃) := by
  have h := SwitchProximity.foldAll_eq_received 4 U (point r₀ r₁ r₂ r₃)
  have hp : SwitchProximity.pack 4 (point r₀ r₁ r₂ r₃) =
      (r₀, (r₁, (r₂, (r₃, PUnit.unit)))) := by rfl
  rw [hp] at h
  exact h

set_option maxHeartbeats 1000000

/-- A nearby final folded word makes the final one-row agreement state true. -/
theorem good₄_of_close (C : RSCode K N) (U : Matrix K 16 N)
    (r₀ r₁ r₂ r₃ : K) (p : K[X])
    (hp : p.natDegree < C.k)
    (he : errorCount C (ConstrainedSwitch.received U (point r₀ r₁ r₂ r₃)) p ≤ C.e) :
    Good C (table₄ U r₀ r₁ r₂ r₃) := by
  have h := SwitchProximity.scalar_agreement_of_nearby C
    (ConstrainedSwitch.received U (point r₀ r₁ r₂ r₃)) p hp he
  have heq : table₄ U r₀ r₁ r₂ r₃ =
      (fun _ : PUnit => ConstrainedSwitch.received U (point r₀ r₁ r₂ r₃)) := by
    funext u
    cases u
    exact final_table_eq_received U r₀ r₁ r₂ r₃
  change HasAgreement C (A := N-C.e) (table₄ U r₀ r₁ r₂ r₃)
  rw [heq]
  exact h

/-- A far parent and a nearby final word force a first scalar at which
common RS agreement appears. Each disjunct has a separate prefix-local
count above, so the witness is causal even though the final polynomial may
be selected after all four challenges. -/
theorem some_scalar_flip (C : RSCode K N) (U : Matrix K 16 N)
    (r₀ r₁ r₂ r₃ : K) (hfar : ¬ ∃ fs, Nearby C U fs)
    (hfinal : Good C (table₄ U r₀ r₁ r₂ r₃)) :
    (¬ Good C (table₀ U) ∧ Good C (table₁ U r₀)) ∨
    (¬ Good C (table₁ U r₀) ∧ Good C (table₂ U r₀ r₁)) ∨
    (¬ Good C (table₂ U r₀ r₁) ∧ Good C (table₃ U r₀ r₁ r₂)) ∨
    (¬ Good C (table₃ U r₀ r₁ r₂) ∧ Good C (table₄ U r₀ r₁ r₂ r₃)) := by
  have hfirst := not_good₀_of_far C U hfar
  by_cases h₁ : Good C (table₁ U r₀)
  · exact Or.inl ⟨hfirst, h₁⟩
  by_cases h₂ : Good C (table₂ U r₀ r₁)
  · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
  by_cases h₃ : Good C (table₃ U r₀ r₁ r₂)
  · exact Or.inr (Or.inr (Or.inl ⟨h₂, h₃⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h₃, hfinal⟩))

/-- The existing ideal `FoldError` on the extracted parent is charged at
one of the four scalar challenges, rather than as one noncausal four-tuple. -/
theorem fold_error_forces_scalar_flip {state : SwitchChain.State K}
    (S : SwitchChain.Step state) (hfold : S.FoldError) :
    let U := state.O.table
    let C := state.O.code
    let r₀ := S.point 0
    let r₁ := S.point 1
    let r₂ := S.point 2
    let r₃ := S.point 3
    (¬ Good C (table₀ U) ∧ Good C (table₁ U r₀)) ∨
    (¬ Good C (table₁ U r₀) ∧ Good C (table₂ U r₀ r₁)) ∨
    (¬ Good C (table₂ U r₀ r₁) ∧ Good C (table₃ U r₀ r₁ r₂)) ∨
    (¬ Good C (table₃ U r₀ r₁ r₂) ∧ Good C (table₄ U r₀ r₁ r₂ r₃)) := by
  obtain ⟨hfar, p, hp, he⟩ := hfold
  have hpoint : S.point = point (S.point 0) (S.point 1) (S.point 2) (S.point 3) := by
    funext j
    fin_cases j <;> rfl
  rw [hpoint] at he
  exact some_scalar_flip state.O.code state.O.table
    (S.point 0) (S.point 1) (S.point 2) (S.point 3) hfar
    (good₄_of_close state.O.code state.O.table _ _ _ _ p hp he)

/-- The final verifier samples a subtype of exact-cardinality subsets. The
query error count on that actual challenge type is the same hypergeometric
bound as the ideal step's powerset count. -/
theorem typed_query_error_count {state : SwitchChain.State K}
    (S : SwitchChain.Step state) :
    (univ.filter fun Q : AdaptiveSwitchProtocol.Query state.O.n =>
      ({S with queries := Q.val} : SwitchChain.Step state).QueryError).card ≤
      (state.O.n - state.O.code.e - 1).choose (min 178 state.O.n) := by
  classical
  have h := S.query_error_count (min 178 state.O.n)
  apply le_trans ?_ h
  apply Finset.card_le_card_of_injOn
    (fun Q : AdaptiveSwitchProtocol.Query state.O.n => Q.val)
  · intro Q hQ
    apply Finset.mem_filter.mpr
    constructor
    · simp [Finset.mem_powersetCard, Q.property]
    · exact (Finset.mem_filter.mp hQ).2
  · intro Q _ R _ heq
    exact Subtype.ext heq

/-- The number of possible terminal query challenges is exactly the
binomial denominator used by the hypergeometric bad-event probability. -/
theorem typed_query_card (n : ℕ) :
    Fintype.card (AdaptiveSwitchProtocol.Query n) = n.choose (min 178 n) := by
  classical
  rw [Fintype.card_subtype]
  have hset :
      (univ.filter fun Q : Finset (Fin n) => Q.card = min 178 n) =
      (univ : Finset (Fin n)).powersetCard (min 178 n) := by
    ext Q
    simp [Finset.mem_powersetCard]
  rw [hset, Finset.card_powersetCard]
  simp

open GordieHowe.IOP in
/-- The exact-size final query has the hypergeometric error probability
against any fixed child polynomial, including one chosen after all four
scalar challenges and before this query. -/
theorem typed_query_error_probability {state : SwitchChain.State K}
    (S : SwitchChain.Step state) :
    Pr[Q ← AdaptiveSwitchProtocol.Query state.O.n :
      ({S with queries := Q.val} : SwitchChain.Step state).QueryError] ≤
      ((state.O.n - state.O.code.e - 1).choose (min 178 state.O.n) : ℝ≥0) /
        state.O.n.choose (min 178 state.O.n) := by
  classical
  rw [probUniform_eq_card_div, typed_query_card]
  gcongr
  exact_mod_cast typed_query_error_count S

end GordieHowe.Folding.SwitchTerminalRBR
