-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatScalarCounts

@[expose] public section

/-!
# Scalar events at typed flat transcript prefixes

Each scalar round's earlier parent, batch and prover round message are
fixed by its typed prefix. The current scalar is the only varying field
input in the corresponding sumcheck and agreement events.
-/

namespace GordieHowe.Folding.SwitchFlatScalarLocal

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatRead
open GordieHowe.Folding.SwitchFlatStageTransport
open GordieHowe.Folding.SwitchFlatBadEvents
open GordieHowe.Folding.SwitchFlatEventDecomp
open GordieHowe.Folding.SwitchFlatEventAddress
open GordieHowe.Folding.SwitchFlatPrefix
open GordieHowe.Folding.SwitchFlatLocalCounts
open GordieHowe.Folding.SwitchFlatScalarCounts
open GordieHowe.Folding.SwitchFlatCausalEvents
open Finset
open scoped NNReal Classical

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh) term

def pointEquiv (s : Fin d) (j : Fin 4) :
    (spec state d sh).Challenge (pointIndex state d sh s j) ≃ K :=
  Equiv.cast (point_type state d sh s j)

theorem point_eq_of_challenge (f : Full state d sh)
    (s : Fin d) (j : Fin 4)
    (ch : (spec state d sh).Challenge (pointIndex state d sh s j))
    (hch : f (.here PUnit.unit) (pointIndex state d sh s j).1 = ch) :
    point state d sh (f (.here PUnit.unit)) s j =
      pointEquiv state d sh s j ch := by
  unfold point pointEquiv
  change f (.here PUnit.unit)
    (stageRound d s ⟨2*j.val+2, by omega⟩) = ch at hch
  rw [hch]
  rfl

/-- A sumcheck exception at the actual scalar round is contained in the
exception for one fixed incoming state, one fixed set of prover round
messages, and the current scalar substituted into that fixed step. -/
theorem roundBad_of_prefix (f g : Full state d sh)
    (s : Fin d) (j : Fin 4)
    (h : SamePrefix state d sh f g
      (pointIndex state d sh s j).1.castSucc)
    (x : K) (hx : point state d sh (f (.here PUnit.unit)) s j = x)
    (hbad : roundBad (stepAt state d sh f s (claimsOf state d sh f s)) j) :
    roundBad ({stepAt state d sh g s (claimsOf state d sh g s) with
      point := Function.update
        (stepAt state d sh g s (claimsOf state d sh g s)).point j x}) j := by
  let k := (pointIndex state d sh s j).1.castSucc
  let A := stepAt state d sh f s (claimsOf state d sh f s)
  let B := stepAt state d sh g s (claimsOf state d sh g s)
  have hstate : stateAt state d sh f s (claimsOf state d sh f s) =
      stateAt state d sh g s (claimsOf state d sh g s) := by
    apply stateAt_eq_of_prefix state d sh f g k h s
    change 11*s.val+1+0 ≤ 11*s.val+1+(2*j.val+2)
    omega
  have hweights := weights_eq_of_prefix state d sh f g k h s (by
    change 11*s.val+1+0 < 11*s.val+1+(2*j.val+2)
    omega)
  have hw : HEq A.weights B.weights := by
    apply heq_of_eq
    change weights state d sh (f (.here PUnit.unit)) s =
      weights state d sh (g (.here PUnit.unit)) s
    exact hweights
  have hm (v : Fin 4) (hv : v.val ≤ j.val) :
      A.roundMsg v = B.roundMsg v := by
    change roundMsg state d sh (f (.here PUnit.unit)) s v =
      roundMsg state d sh (g (.here PUnit.unit)) s v
    apply roundMsg_eq_of_prefix state d sh f g k h s v
    change 11*s.val+1+(2*v.val+1) < 11*s.val+1+(2*j.val+2)
    omega
  have hr (v : Fin 4) (hv : v.val ≤ j.val) :
      A.point v = (Function.update B.point j x) v := by
    by_cases heq : v = j
    · subst v
      simpa only [Function.update_self, A, stepAt, SwitchFlatSemantics.stageStep] using hx
    · have hlt : v.val < j.val := by
        have hvne : v.val ≠ j.val := fun he => heq (Fin.ext he)
        omega
      have hp := point_eq_of_prefix state d sh f g k h s v (by
        change 11*s.val+1+(2*v.val+2) < 11*s.val+1+(2*j.val+2)
        omega)
      simpa only [Function.update_of_ne heq, A, B, stepAt,
        SwitchFlatSemantics.stageStep] using hp
  exact (roundBad_congr_state hstate A
    ({B with point := Function.update B.point j x}) j hw hm hr).mp hbad

theorem flipAt_iff_scalarFlip (f : Full state d sh)
    (s : Fin d) (j : Fin 4) :
    flipAt state d sh f s j ↔
      scalarFlip (stepAt state d sh f s (claimsOf state d sh f s)) j
        ((stepAt state d sh f s (claimsOf state d sh f s)).point j) := by
  fin_cases j <;> rfl

theorem flipAt_of_prefix (f g : Full state d sh)
    (s : Fin d) (j : Fin 4)
    (h : SamePrefix state d sh f g
      (pointIndex state d sh s j).1.castSucc)
    (x : K) (hx : point state d sh (f (.here PUnit.unit)) s j = x)
    (hflip : flipAt state d sh f s j) :
    scalarFlip (stepAt state d sh g s (claimsOf state d sh g s)) j x := by
  let k := (pointIndex state d sh s j).1.castSucc
  let A := stepAt state d sh f s (claimsOf state d sh f s)
  let B := stepAt state d sh g s (claimsOf state d sh g s)
  have hstate : stateAt state d sh f s (claimsOf state d sh f s) =
      stateAt state d sh g s (claimsOf state d sh g s) := by
    apply stateAt_eq_of_prefix state d sh f g k h s
    change 11*s.val+1+0 ≤ 11*s.val+1+(2*j.val+2)
    omega
  have hr (v : Fin 4) (hv : v.val < j.val) : A.point v = B.point v := by
    change point state d sh (f (.here PUnit.unit)) s v =
      point state d sh (g (.here PUnit.unit)) s v
    apply point_eq_of_prefix state d sh f g k h s v
    change 11*s.val+1+(2*v.val+2) < 11*s.val+1+(2*j.val+2)
    omega
  have ha : scalarFlip A j x := by
    have hf := (flipAt_iff_scalarFlip state d sh f s j).mp hflip
    rw [← hx]
    exact hf
  exact (scalarFlip_congr_state hstate A B j x hr).mp ha

/-- At each of the four scalar positions of every stage, the actual
causal event has at most two sumcheck roots plus at most `8N` agreement
flips on the full committed parent table. -/
theorem all_point_local_count_at (s : Fin d) (j : Fin 4)
    (tr : (spec state d sh).Transcript
      (pointIndex state d sh s j).1.castSucc) :
    Pr[ch ← (spec state d sh).Challenge (pointIndex state d sh s j) :
      localEvent state d sh (pointIndex state d sh s j)
        PUnit.unit tr ch] ≤
      ((2 / Fintype.card K : ℝ≥0) +
        (((pairsAt j * sh.nodeN state.O.n ⟨s.val, by omega⟩ : ℕ) : ℝ≥0) /
          Fintype.card K : ℝ≥0) : ℝ≥0) := by
  classical
  let i := pointIndex state d sh s j
  let e := pointEquiv state d sh s j
  let E : (spec state d sh).Challenge i → Prop :=
    fun ch => localEvent state d sh i PUnit.unit tr ch
  by_cases hsome : ∃ ch, E ch
  · obtain ⟨ch₀, f₀, hf₀, _⟩ := hsome
    let A := stepAt state d sh f₀ s (claimsOf state d sh f₀ s)
    let bad : K → Prop := fun x =>
      roundBad ({A with point := Function.update A.point j x}) j ∨ scalarFlip A j x
    have hfreeze : ∀ ch, E ch → bad (e ch) := by
      intro ch hE
      obtain ⟨f, hf, he⟩ := hE
      have hbefore₀ := witness_before state d sh i tr ch₀ f₀ hf₀
      have hbefore := witness_before state d sh i tr ch f hf
      have hpref : SamePrefix state d sh f f₀ i.1.castSucc :=
        hbefore.trans hbefore₀.symm
      have hch := witness_challenge state d sh i tr ch f hf
      have hx := point_eq_of_challenge state d sh f s j ch hch
      rcases (eventAt_point_iff state d sh f s j).mp he with hr | hflip
      · exact Or.inl (roundBad_of_prefix state d sh f f₀ s j hpref (e ch) hx hr)
      · exact Or.inr (flipAt_of_prefix state d sh f f₀ s j hpref (e ch) hx hflip)
    have hbound : Pr[ch ← (spec state d sh).Challenge i : E ch] ≤
        ((2 / Fintype.card K : ℝ≥0) +
          (((pairsAt j * (stateAt state d sh f₀ s (claimsOf state d sh f₀ s)).O.n : ℕ) : ℝ≥0) /
            Fintype.card K : ℝ≥0) : ℝ≥0) := by
      calc
        Pr[ch ← (spec state d sh).Challenge i : E ch] =
            Pr[x ← K : E (e.symm x)] := by
              simpa only [Equiv.symm_apply_apply] using
                (GordieHowe.QROM.probUniform_equiv e (fun x => E (e.symm x)))
        _ ≤ Pr[x ← K : bad x] := by
              apply GordieHowe.QROM.probUniform_mono
              intro x hx
              simpa only [Equiv.apply_symm_apply] using hfreeze (e.symm x) hx
        _ ≤ _ := by
              exact (GordieHowe.QROM.probUniform_or_le _ _).trans
                (add_le_add (roundBad_probability A j) (scalarFlip_probability_at A j))
    simpa only [stateAt_n] using hbound
  · have hnone : ∀ ch, ¬ E ch := by
      intro ch hc
      exact hsome ⟨ch,hc⟩
    have hempty : (univ.filter E) = ∅ := by
      ext ch
      simp [hnone ch]
    simp only [probUniform_eq_card_div]
    rw [hempty]
    simp

theorem all_point_local_count (s : Fin d) (j : Fin 4)
    (tr : (spec state d sh).Transcript
      (pointIndex state d sh s j).1.castSucc) :
    Pr[ch ← (spec state d sh).Challenge (pointIndex state d sh s j) :
      localEvent state d sh (pointIndex state d sh s j)
        PUnit.unit tr ch] ≤
      ((2 / Fintype.card K : ℝ≥0) +
        (((8 * sh.nodeN state.O.n ⟨s.val, by omega⟩ : ℕ) : ℝ≥0) /
          Fintype.card K : ℝ≥0) : ℝ≥0) := by
  apply (all_point_local_count_at state d sh s j tr).trans
  apply ENNReal.coe_le_coe.mpr
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mul_le_mul_right (sh.nodeN state.O.n ⟨s.val,by omega⟩) (pairsAt_le j)

end GordieHowe.Folding.SwitchFlatScalarLocal
