-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.ProjectedQuadratics

@[expose] public section

/-!
# Sequential composition with all prior coins visible

The second field prover sees the complete GKR transcript and all switch
coins of the first field. Both commitments were already fixed. The joint
verifier accepts exactly when both interactive executions accept.
-/

namespace GordieHowe.Folding.SwitchHistory

open GKR IOP SwitchChain SwitchGame SwitchInteraction ProjectedQuadratics GKRClaims
open scoped Classical ENNReal NNReal

variable {K : Type} [Field K] [Fintype K]

def History : {s : State K} → {bs : List ℝ≥0} → Game s bs → Type
  | _, _, .disclose _ => PUnit
  | _, _, .next _ _ rest => (c : Coins _) × History (rest c)

noncomputable def play {β : Type} {s : State K} {bs : List ℝ≥0} (G : Game s bs) :
    (History G → Bool → PMF β) → PMF β :=
  match G with
  | .disclose M => fun f => f PUnit.unit (decide (baseAccepts _ M))
  | .next _ _ rest => fun f => (PMF.uniformOfFintype (Coins _)).bind fun c =>
      play (rest c) (fun h b => f ⟨c,h⟩ b)

theorem bind_le {α : Type} (μ : PMF α) (f g : α → PMF Bool)
    (h : ∀ x, f x true ≤ g x true) : (μ.bind f) true ≤ (μ.bind g) true := by
  simp only [PMF.bind_apply]
  exact ENNReal.tsum_le_tsum (fun x => by gcongr <;> exact h x)

theorem bind_le_const {α : Type} (μ : PMF α) (f : α → PMF Bool)
    (δ : ℝ≥0∞) (h : ∀ x, f x true ≤ δ) : (μ.bind f) true ≤ δ := by
  rw [PMF.bind_apply]
  calc _ ≤ ∑' x, μ x * δ := ENNReal.tsum_le_tsum fun x => by gcongr <;> exact h x
       _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem play_le_verdict {s : State K} {bs : List ℝ≥0} (G : Game s bs)
    (f : History G → Bool → PMF Bool) (reject : ∀ h, f h false true = 0) :
    play G f true ≤ verdict G true := by
  induction G with
  | @disclose s M =>
    by_cases hm : baseAccepts s M
    · simpa [play, verdict, hm, PMF.pure_apply] using (f PUnit.unit true).coe_le_one true
    · simpa [play, verdict, hm, PMF.pure_apply] using reject PUnit.unit
  | next A h rest ih =>
    exact bind_le _ _ _ (fun c => ih c (fun t b => f ⟨c,t⟩ b) (fun t => reject ⟨c,t⟩))

theorem play_le_const {s : State K} {bs : List ℝ≥0} (G : Game s bs)
    (f : History G → Bool → PMF Bool) (δ : ℝ≥0∞) (hδ : ∀ h b, f h b true ≤ δ) :
    play G f true ≤ δ := by
  induction G with
  | disclose M => exact hδ PUnit.unit _
  | next A h rest ih =>
    exact bind_le_const _ _ δ (fun c => ih c (fun t b => f ⟨c,t⟩ b) (fun t => hδ ⟨c,t⟩))

variable [DecidableEq K] {Cell : Type} [Fintype Cell] {O : Oracle K} {S : QuadraticSystem K Cell}
  {f : Cell → AffineForm K (Coordinate O.code.k)} {n : ℕ}
  {extra : Fin n → SwitchLink.Claim K O.code.k 16}

def Full (E : Execution O S f extra) :=
  (ch : SwitchCircuitGame.Challenges (QuadraticLayer.source S) E.nodes) ×
    History (E.switches (E.prover.run () ch))

noncomputable def both (E : Execution O S f extra) (next : Full E → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype (SwitchCircuitGame.Challenges (QuadraticLayer.source S) E.nodes)).bind
    fun ch => play (E.switches (E.prover.run () ch))
      (fun t left => if left then next ⟨ch,t⟩ else PMF.pure false)

theorem both_le_left (E : Execution O S f extra) (next : Full E → PMF Bool) :
    both E next true ≤ E.verdict true := by
  apply bind_le
  intro ch
  apply play_le_verdict
  simp [PMF.pure_apply]

theorem both_le_right (E : Execution O S f extra) (next : Full E → PMF Bool)
    (δ : ℝ≥0∞) (hδ : ∀ h, next h true ≤ δ) : both E next true ≤ δ := by
  apply bind_le_const
  intro ch
  apply play_le_const
  intro t b
  cases b
  · simp [PMF.pure_apply]
  · exact hδ ⟨ch,t⟩

end GordieHowe.Folding.SwitchHistory
