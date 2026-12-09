-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.QuarticRounds
public import GordieHowe.ProofSystem.Zerocheck.FieldSkip

@[expose] public section

/-!
# Quartic selector-free field skip and terminal

This composes the generic degree-four skip domain with the native
selector-free round update and masked quartic terminal. Every bad event is
a polynomial root event at the challenge where the false claim can become
true. The one-message versus coordinate zerocheck-point schedule is handled
by `QuarticProtocol.phaseQuartic`.
-/

namespace GordieHowe.BatchedZerocheck.Quartic

open Polynomial Sumcheck Sumcheck.FieldSkip
open GordieHowe.BatchedZerocheck.Linear
open GKR.ClaimEvaluation (binaryLabelEquiv)
open IOP (oneValue)
open GordieHowe.RealizedProgram (BatchPoint)
open scoped NNReal Classical

variable {K : Type} [Field K] {w n k : ℕ}

theorem eqSuffix_zero (ρ : Fin n → K) :
    eqSuffix ρ 0 = GordieHowe.EqPolynomial.eqPoly ρ := by
  simp [eqSuffix, eqVar, GordieHowe.EqPolynomial.eqPoly]

theorem trueInitial_eq_zeroPoly (R : Relation K k 4)
    (ops : Operands K w n k) (dom : SkipPoints K w 4)
    (ρ s : Fin n → K) (rs : K) :
    sfTrueClaim (residualMle R ops dom rs) ρ s 0 =
      (zeroPoly R ops dom ρ).eval rs := by
  simp only [sfTrueClaim, Fin.val_zero, eqSuffix_zero]
  rw [mul_comm (residualMle R ops dom rs) (GordieHowe.EqPolynomial.eqPoly ρ)]
  exact sum_summand R ops dom ρ s rs

theorem trueFinal_eq_relation (R : Relation K k 4)
    (ops : Operands K w n k) (dom : SkipPoints K w 4)
    (ρ s : Fin n → K) (rs : K) :
    sfTrueClaim (residualMle R ops dom rs) ρ s (Fin.last n) =
      MvPolynomial.eval (trueTerminal ops dom s rs) R.Q := by
  rw [sfTrueClaim_last]
  simp only [residualMle, MvPolynomial.eval_aeval,
    GKR.ClaimEvaluation.eval_mle, value_opTable]
  rfl

/-- The complete selector-free degree-four field-skip algebra, including the
native masked terminal and opening. All sent skip and round values here are
the effective values after subtracting their committed pads. The terminal
middle vector and top product are fixed before the nonzero challenge.

An accepted false batch yields one of the native challenge events: the
zerocheck point, skip interpolation, a degree-four round, the degree-four
terminal, or the linear opening. -/
theorem full_sound (R : MonoRelation K k 4)
    (ops : Operands K w n k) (dom : SkipPoints K w 4)
    (ρ s : Fin n → K) (rs : K)
    (skip : Fin ((4-1)*(w-1)) → K) (q : Fin n → Fin 4 → K)
    (p : Fin k → K) (d b : Fin 3 → K) (top r : K)
    (m u : Fin k → K) (hr : r ≠ 0)
    (h : OpenOut R
      (claims (dom.skipClaim skip rs) ρ q s (Fin.last n))
      (trueTerminal ops dom s rs) p d b top r m u) :
    Holds R.toRelation ops ∨
      (rhoEvent R.toRelation ops).BadAt ρ ∨
      (rEvent R.toRelation ops dom ρ skip).BadAt rs ∨
      (∃ i, (roundEvent (residualMle R.toRelation ops dom rs)
        (residualMle_degreeOf_le R.toRelation ops dom rs)
        (dom.skipClaim skip rs) ρ q s i).BadAt (s i)) ∨
      Bad R (claims (dom.skipClaim skip rs) ρ q s (Fin.last n))
        (trueTerminal ops dom s rs) p d b top r ∨
      Linear.OpenBad
        (fun j => m j - r*p j - trueTerminal ops dom s rs j) u := by
  let c := claims (dom.skipClaim skip rs) ρ q s (Fin.last n)
  let x := trueTerminal ops dom s rs
  let f := residualMle R.toRelation ops dom rs
  have hf : ∀ v, f.degreeOf v ≤ 4 := residualMle_degreeOf_le R.toRelation ops dom rs
  rcases openOut_sound_or_bad R c x p d b top r m u hr h with hgood | hbad | hbad
  · have hval : MvPolynomial.eval s f = MvPolynomial.eval x R.toRelation.Q := by
      exact (sfTrueClaim_last f ρ s).symm.trans
        (trueFinal_eq_relation R.toRelation ops dom ρ s rs)
    have hfin : c = MvPolynomial.eval s f := by
      exact hgood.trans ((R.eval_toRelation x).symm.trans hval.symm)
    rcases sound f hf (dom.skipClaim skip rs) ρ q s hfin with hinit | hround
    · rw [trueInitial_eq_zeroPoly R.toRelation ops dom ρ s rs, dom.skipClaim_eq] at hinit
      by_cases hP : zeroPoly R.toRelation ops dom ρ - dom.skipPoly skip = 0
      swap
      · refine Or.inr (Or.inr (Or.inl ⟨hP, ?_⟩))
        change (zeroPoly R.toRelation ops dom ρ - dom.skipPoly skip).eval rs = 0
        rw [eval_sub, ← hinit, sub_self]
      have hzp : zeroPoly R.toRelation ops dom ρ = dom.skipPoly skip := sub_eq_zero.mp hP
      by_cases hH : Holds R.toRelation ops
      · exact Or.inl hH
      refine Or.inr (Or.inl ?_)
      obtain ⟨z, hpoly, row, hrow⟩ := rhoEvent_of_not_holds R.toRelation ops hH
      have hv : GKR.ClaimEvaluation.value
          (fun b => Sumcheck.FieldSkip.residual R.toRelation ops
            ((binaryLabelEquiv n).symm b) z) ρ =
          GKR.ClaimEvaluation.evalTable (fun row =>
            Sumcheck.FieldSkip.residual R.toRelation ops row z) ρ :=
        (GKR.ClaimEvaluation.evalTable_eq_value
          (fun row => Sumcheck.FieldSkip.residual R.toRelation ops row z) ρ).symm
      refine ⟨?_, ?_⟩
      · rw [hpoly]
        exact GKR.ClaimEvaluation.mle_ne_zero _
          ⟨binaryLabelEquiv n row, by simpa using hrow⟩
      · rw [hpoly, GKR.ClaimEvaluation.eval_mle, hv,
          ← zeroPoly_eval_pt, hzp, dom.skipPoly_eval_pt]
    · exact Or.inr (Or.inr (Or.inr (Or.inl hround)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbad))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hbad))))

/-! ### Projection from the actual V2 message schedule -/

def rhoOf {pt : BatchPoint} (tr : FullQuartic K w n k pt) : Fin n → K :=
  Linear.pointOf pt tr.left

def skipOf {pt : BatchPoint} (tr : FullQuartic K w n k pt) :
    Fin (3*(w-1)) → K := oneValue tr.right.left

def skipChallengeOf {pt : BatchPoint} (tr : FullQuartic K w n k pt) : K :=
  oneValue tr.right.right.left

def roundValsOf {pt : BatchPoint} (tr : FullQuartic K w n k pt) :
    Fin n → (Fin 4 → K) × K :=
  HashCircuit.Skip.altValues _ _ n tr.right.right.right.left

/-- The full V2 transcript uses the native skip and round messages in their
physical order. Subtracting committed skip and round pads gives the inputs to
`full_sound`; the accepted terminal/opening rows are read from its suffix. -/
theorem full_sound_transcript (R : MonoRelation K k 4)
    (ops : Operands K w n k) (dom : SkipPoints K w 4)
    {pt : BatchPoint} (tr : FullQuartic K w n k pt)
    (pskip : Fin (3*(w-1)) → K) (pround : Fin n → Fin 4 → K)
    (p : Fin k → K) (b : Fin 3 → K) (top : K)
    (h : OpenOut R
      (claims (dom.skipClaim (skipOf tr - pskip) (skipChallengeOf tr))
        (rhoOf tr) (fun i => (roundValsOf tr i).1 - pround i)
        (fun i => (roundValsOf tr i).2) (Fin.last n))
      (trueTerminal ops dom (fun i => (roundValsOf tr i).2) (skipChallengeOf tr))
      p (terminalOf (terminalSuffix tr)).middle b top
      (terminalOf (terminalSuffix tr)).challenge.val
      (terminalOf (terminalSuffix tr)).terminal
      (terminalOf (terminalSuffix tr)).opening) :
    Holds R.toRelation ops ∨
      (rhoEvent R.toRelation ops).BadAt (rhoOf tr) ∨
      (rEvent R.toRelation ops dom (rhoOf tr) (skipOf tr - pskip)).BadAt
        (skipChallengeOf tr) ∨
      (∃ i, (roundEvent
        (residualMle R.toRelation ops dom (skipChallengeOf tr))
        (residualMle_degreeOf_le R.toRelation ops dom (skipChallengeOf tr))
        (dom.skipClaim (skipOf tr - pskip) (skipChallengeOf tr))
        (rhoOf tr) (fun i => (roundValsOf tr i).1 - pround i)
        (fun i => (roundValsOf tr i).2) i).BadAt (roundValsOf tr i).2) ∨
      Bad R
        (claims (dom.skipClaim (skipOf tr - pskip) (skipChallengeOf tr))
          (rhoOf tr) (fun i => (roundValsOf tr i).1 - pround i)
          (fun i => (roundValsOf tr i).2) (Fin.last n))
        (trueTerminal ops dom (fun i => (roundValsOf tr i).2) (skipChallengeOf tr))
        p (terminalOf (terminalSuffix tr)).middle b top
        (terminalOf (terminalSuffix tr)).challenge.val ∨
      Linear.OpenBad
        (fun j => (terminalOf (terminalSuffix tr)).terminal j -
          (terminalOf (terminalSuffix tr)).challenge.val*p j -
          trueTerminal ops dom (fun i => (roundValsOf tr i).2) (skipChallengeOf tr) j)
        (terminalOf (terminalSuffix tr)).opening :=
  full_sound R ops dom (rhoOf tr) (fun i => (roundValsOf tr i).2)
    (skipChallengeOf tr) (skipOf tr - pskip)
    (fun i => (roundValsOf tr i).1 - pround i) p
    (terminalOf (terminalSuffix tr)).middle b top
    (terminalOf (terminalSuffix tr)).challenge.val
    (terminalOf (terminalSuffix tr)).terminal
    (terminalOf (terminalSuffix tr)).opening
    (FieldProof.nonzeroEmb_ne_zero K (terminalOf (terminalSuffix tr)).challenge) h

/-- All five local challenge counts used by the full disjunction. The terminal
denominator is the successful nonzero sampler's `|K|-1` values; the opening
uses a whole-field `k`-tuple. These are the per-move values for an RBR error
schedule once the physical message indices are transported into `phaseQuartic`. -/
theorem local_counts [Fintype K] [DecidableEq K]
    (R : MonoRelation K k 4) (ops : Operands K w n k)
    (dom : SkipPoints K w 4) (ρ s : Fin n → K) (rs : K)
    (skip : Fin (3*(w-1)) → K) (q : Fin n → Fin 4 → K)
    (init : K) (x p : Fin k → K) (d b : Fin 3 → K)
    (top r : K) (m : Fin k → K) :
    ((Finset.univ.filter (rhoEvent R.toRelation ops).BadAt).card : ℝ≥0) ≤
      (n / Fintype.card K : ℝ≥0) * Fintype.card (Fin n → K) ∧
    ((Finset.univ.filter (rEvent R.toRelation ops dom ρ skip).BadAt).card : ℝ≥0) ≤
      ((4*(w-1) : ℕ) / Fintype.card K : ℝ≥0) * Fintype.card K ∧
    (∀ i : Fin n,
      ((Finset.univ.filter fun z : K =>
        (roundEvent (residualMle R.toRelation ops dom rs)
          (residualMle_degreeOf_le R.toRelation ops dom rs)
          init ρ q (Function.update s i z) i).BadAt z).card : ℝ≥0) ≤
        (4 / Fintype.card K : ℝ≥0) * Fintype.card K) ∧
    (((Finset.univ.filter fun z : FieldProof.NonzeroCh K =>
      Bad R init x p d b top (FieldProof.nonzeroEmb K z)).card : ℝ≥0) /
        (Fintype.card K - 1 : ℕ)) ≤
        (4 / (Fintype.card K - 1 : ℕ) : ℝ≥0) ∧
    ((Finset.univ.filter (Linear.OpenBad
      (fun j => m j - r*p j - x j))).card : ℝ≥0) ≤
      (1 / Fintype.card K : ℝ≥0) * Fintype.card (Fin k → K) := by
  constructor
  · simpa only [rhoEvent_deg] using (rhoEvent R.toRelation ops).card_badAt_le_nnreal
  constructor
  · simpa only [rEvent_deg] using (rEvent R.toRelation ops dom ρ skip).card_filter_badAt_le
  constructor
  · intro i
    exact roundEvent_count (residualMle R.toRelation ops dom rs)
      (residualMle_degreeOf_le R.toRelation ops dom rs) init ρ q s i
  constructor
  · exact bad_fraction_field_card_le R init x p d b top
  · exact Linear.card_openBad_le (fun j => m j - r*p j - x j)

end GordieHowe.BatchedZerocheck.Quartic
