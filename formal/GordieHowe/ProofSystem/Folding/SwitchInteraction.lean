-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AdaptiveSwitch
public import GordieHowe.ProofSystem.Folding.SwitchTerminalRBR
public import GordieHowe.Model.IOP.CausalPartN
public import GordieHowe.Model.QROM.Instability

@[expose] public section

/-!
# Error probability of an adaptive code switch

The prover sees each field challenge before sending the next sumcheck
message. Its child table may depend on all four coordinates, but must be
fixed before the distinct columns are sampled. The probability space below
uses exactly this causal strategy and these five successive field draws
(one coefficient vector and four scalar coordinates), followed by a subset.
-/

namespace GordieHowe.Folding.SwitchInteraction

open Finset SwitchChain AdaptiveSwitch IOP
open scoped Classical NNReal ENNReal

variable {K : Type} [Field K] [Fintype K] {state : State K}

abbrev Weights (s : State K) := Fin s.num → K
abbrev Point (K : Type) := Fin 4 → K
abbrev Coins (s : State K) := (Weights s × Point K) × AdaptiveSwitchProtocol.Query s.O.n

def step (A : Strategy state) (c : Coins state) : Step state :=
  A.step c.1.1 c.1.2 c.2.val

noncomputable def queryError (n e : ℕ) : ℝ≥0 :=
  ((n - e - 1).choose (min 178 n) : ℝ≥0) / n.choose (min 178 n)

/-- The coefficient vector has one bad linear equation. Each sumcheck
coordinate contributes at most two roots and the four correlated affine
folds contribute at most 15n exceptional tuples per field order. -/
noncomputable def error (state : State K) : ℝ≥0 :=
  queryError state.O.n state.O.code.e +
    ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K) + 1 / Fintype.card K)

private theorem uniform_ratio {T : Type} [Fintype T] [Nonempty T] (p : T → Prop)
    [DecidablePred p] (a d : ℕ) (hd : d ≠ 0)
    (h : (univ.filter p).card * d ≤ a * Fintype.card T) :
    Pr[x ← T : p x] ≤ ((a : ℝ≥0) / d : ℝ≥0) := by
  apply (card_le_iff_probUniform_le T p _).mp
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd)]
  exact_mod_cast h

theorem batch_probability (A : Strategy state) :
    Pr[w ← Weights state : (A.step w 0 ∅).BatchError] ≤
      (1 / Fintype.card K : ℝ≥0) := by
  let S := A.step 0 0 ∅
  have h : (univ.filter fun w : Weights state => (A.step w 0 ∅).BatchError).card *
      Fintype.card K ≤ 1 * Fintype.card (Weights state) := by
    rw [one_mul, Fintype.card_fun, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans S.batch_error_count
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  simpa only [Nat.cast_one] using uniform_ratio _ 1 _ Fintype.card_ne_zero h

def roundError (A : Strategy state) (w : Weights state) (j : Fin 4)
    (r : Point K) : Prop :=
  let S := A.step w r ∅
  ∃ fs, RSCode.Nearby state.O.code state.O.table fs ∧
    PolyTest.Fold.RoundBad S.merged.weights (state.O.message fs) S.merged.target S.roundMsg r j

omit [Fintype K] in
private theorem fixed_round (A : Strategy state) (w : Weights state) (r : Point K)
    (j : Fin 4) (x : K) (hb : roundError A w j (Function.update r j x)) :
    ∃ fs, RSCode.Nearby state.O.code state.O.table fs ∧
      PolyTest.Fold.RoundBad (A.step w r ∅).merged.weights (state.O.message fs)
        (A.step w r ∅).merged.target (A.step w r ∅).roundMsg (Function.update r j x) j := by
  obtain ⟨fs, hn, h₀, h₁⟩ := hb
  let r' := Function.update r j x
  let S := A.step w r ∅
  let S' := A.step w r' ∅
  have hmsg (i : Fin 4) (hi : i.val ≤ j.val) : S'.roundMsg i = S.roundMsg i := by
    apply congrArg (A.roundMsg w i)
    funext t
    apply Function.update_of_ne
    intro heq
    have hval := congrArg Fin.val heq
    change t.val = j.val at hval
    omega
  have hclaims (i : Fin 5) (hi : i.val ≤ j.val + 1) :
      PolyTest.Fold.claims S.merged.target S'.roundMsg r' i =
        PolyTest.Fold.claims S.merged.target S.roundMsg r' i :=
    PolyTest.Fold.claims_congr _ _ (fun v hv => hmsg v (by omega)) (fun _ _ => rfl)
  refine ⟨fs, hn, ?_, ?_⟩
  · exact fun heq => h₀ ((hclaims j.castSucc (by simp)).trans heq)
  · exact (hclaims j.succ (by simp)).symm.trans h₁

theorem round_probability (A : Strategy state) (w : Weights state) (j : Fin 4) :
    Pr[r ← Point K : roundError A w j r] ≤ (2 / Fintype.card K : ℝ≥0) := by
  apply probUniform_pi_le_of_update j (roundError A w j)
  intro r
  exact (QROM.probUniform_mono (fixed_round A w r j)).trans
    ((card_le_iff_probUniform_le K _ _).mp ((A.step w r ∅).sumcheck_error_count j))

theorem sumcheck_probability (A : Strategy state) (w : Weights state) :
    Pr[r ← Point K : (A.step w r ∅).SumcheckError] ≤ (8 / Fintype.card K : ℝ≥0) := by
  refine (QROM.probUniform_mono (E' := fun r => ∃ j, roundError A w j r) ?_).trans ?_
  · rintro r ⟨fs, hn, j, hj⟩
    exact ⟨j, fs, hn, hj⟩
  · refine (QROM.probUniform_exists_le (roundError A w)).trans
      ((Finset.sum_le_sum (fun j _ => round_probability A w j)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_cast
    ring

theorem fold_probability (A : Strategy state) (w : Weights state) :
    Pr[r ← Point K : (A.step w r ∅).FoldError] ≤
      ((15 * state.O.n) / Fintype.card K : ℝ≥0) := by
  let S := A.step w 0 ∅
  have h := Nat.mul_le_mul_right (Fintype.card K) S.fold_error_count
  norm_cast
  apply uniform_ratio _ (15 * state.O.n) (Fintype.card K) Fintype.card_ne_zero
  have hc : 15 * state.O.n * Fintype.card (Point K) =
      15 * state.O.n * Fintype.card K ^ 3 * Fintype.card K := by
    simp only [Point, Fintype.card_fun, Fintype.card_fin, pow_succ, mul_assoc]
  rw [hc]
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans h
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩

/-- The complete probability for one arbitrary causal strategy on a fixed
parent oracle. The query term counts exact-size subsets without replacement. -/
theorem bad_probability (A : Strategy state) :
    Pr[c ← Coins state : (step A c).Bad] ≤ error state := by
  classical
  let pre (p : Weights state × Point K) : Prop :=
    let S := A.step p.1 p.2 ∅
    S.BatchError ∨ S.SumcheckError ∨ S.FoldError
  have hpre : Pr[p ← (Weights state × Point K) : pre p] ≤
      ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K) +
        1 / Fintype.card K : ℝ≥0) := by
    refine (probUniform_prod_le_add pre (fun w => (A.step w 0 ∅).BatchError)
      (c := ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K : ℝ≥0) : ℝ≥0∞)) ?_).trans ?_
    · intro w hw
      exact (QROM.probUniform_mono (fun r h => Or.resolve_left h hw)).trans
        (probUniform_or_le_add (sumcheck_probability A w) (fold_probability A w))
    · simpa only [ENNReal.coe_add] using
        add_le_add_right (batch_probability A) ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K : ℝ≥0) : ℝ≥0∞)
  refine (probUniform_prod_le_add (fun c : Coins state => (step A c).Bad) pre
    (c := (queryError state.O.n state.O.code.e : ℝ≥0∞)) ?_).trans ?_
  · intro p hp
    have hd : ((state.O.n.choose (min 178 state.O.n) : ℕ) : ℝ≥0) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (min_le_right 178 state.O.n)).ne'
    rw [queryError, ENNReal.coe_div hd]
    refine (QROM.probUniform_mono (E' := fun q : AdaptiveSwitchProtocol.Query state.O.n =>
        ({ A.step p.1 p.2 ∅ with queries := q.val } : Step state).QueryError) ?_).trans ?_
    swap
    · simpa only [ENNReal.coe_natCast] using
        SwitchTerminalRBR.typed_query_error_probability (A.step p.1 p.2 ∅)
    intro q h
    rcases h with h | h | h | h
    · exact (hp (Or.inl h)).elim
    · exact (hp (Or.inr (Or.inl h))).elim
    · exact (hp (Or.inr (Or.inr h))).elim
    · exact h
  · simpa only [error, ENNReal.coe_add] using
      add_le_add_right hpre (queryError state.O.n state.O.code.e : ℝ≥0∞)

end GordieHowe.Folding.SwitchInteraction
