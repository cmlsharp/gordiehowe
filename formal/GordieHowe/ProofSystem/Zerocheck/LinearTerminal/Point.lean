-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Rounds
public import GordieHowe.ProofSystem.Zerocheck.SkipBatch
public import GordieHowe.Model.IOP.Coords
public import GordieHowe.Model.IOP.PhaseReduction
public import GordieHoweNative.Language.ProofForms

@[expose] public section

/-!
# The zerocheck point of a batch under the linear terminal

A batch draws its zerocheck point `ρ ∈ K^n` in one of two forms (`BatchPoint`;
`lib/gordiehowe/compiler/field_skip.h`, `MaskedFieldSkip::draw_point`, `coordinate_points`):

| form | moves (`pointSpec`) | error per move (`pointError`) |
|---|---|---|
| `oneMessage` | `ρ` in one verifier move | `n/|K|` (`rhoEvent`) |
| `coordinates` | `ρ_0, …, ρ_{n−1}` in `n` verifier moves (`coords`) | `1/|K|` |

The prover sends nothing during the point. For both forms, the point's draw is a claim reduction
(`pointRed`) from the relation on the operands to the zerocheck's polynomial vanishing on the skip
domain at the point, the state after the batch's point in `soundRedLin`.

The coordinates' reduction (`coordsRed`): with the residual tables `W z` (one per skip point `z`),
the state before coordinate `i` is that every table folded at `ρ_0, …, ρ_{i−1}` (low bit first,
`foldLowMle`) is zero. A nonzero table's fold vanishes at one coordinate at most
(`eq_of_foldLowMle_eq_zero`), so each coordinate turns the state true with error `1/|K|`. After
the `n` coordinates the state is the extensions' vanishing at `ρ` (`evalTable_foldLowMle`), which is
the zerocheck's polynomial's vanishing on the skip domain (`zeroPoly_eval_pt`).

The honest point is the challenges (`pointT`); a family after it is a value family with the same
value (`valuesBijective_pointT_appendDep`).
-/

namespace GordieHowe.BatchedZerocheck.Linear

open IOP IOP.ProtocolSpec IOP.CausalTranscript GKR.ClaimEvaluation Sumcheck Sumcheck.FieldSkip
open GordieHowe.RealizedProgram (BatchPoint)
open scoped NNReal

/-! ### The moves -/

section Spec

/-- **The moves of the zerocheck point of `n` coordinates in the form `pt`**: one, or `n`. -/
def pointLength (n : ℕ) : BatchPoint → ℕ
  | .oneMessage => 1
  | .coordinates => coordLength n

variable (K : Type) (n : ℕ)

/-- **The zerocheck point's moves in the form `pt`**: `ρ ∈ K^n` in one verifier move, or its `n`
coordinates in `n` verifier moves, `ρ_0` first (`coords`). -/
def pointSpec : (pt : BatchPoint) → ProtocolSpec (pointLength n pt)
  | .oneMessage => one .V_to_P (Fin n → K)
  | .coordinates => coords K n

variable {K n}

/-- **The zerocheck point** of a transcript of the point's moves. -/
def pointOf : (pt : BatchPoint) → (pointSpec K n pt).Transcript (Fin.last (pointLength n pt)) →
    Fin n → K
  | .oneMessage, tr => oneValue tr
  | .coordinates, tr => coordsOf n tr

variable (K n)

/-- The challenge types of the point's moves are finite. -/
instance pointSpec_fintype [Fintype K] :
    (pt : BatchPoint) → ∀ i : (pointSpec K n pt).ChallengeIdx,
      Fintype ((pointSpec K n pt).Challenge i)
  | .oneMessage => one_fintype
  | .coordinates => coords_fintype K n

/-- The challenge types of the point's moves have decidable equality. -/
instance pointSpec_decidableEq [DecidableEq K] : (pt : BatchPoint) →
    ∀ i : (pointSpec K n pt).ChallengeIdx, DecidableEq ((pointSpec K n pt).Challenge i)
  | .oneMessage => one_decidableEq
  | .coordinates => coords_decidableEq K n

/-- The challenge types of the point's moves are nonempty. -/
instance pointSpec_nonempty [Nonempty K] : (pt : BatchPoint) →
    ∀ i : (pointSpec K n pt).ChallengeIdx, Nonempty ((pointSpec K n pt).Challenge i)
  | .oneMessage => one_nonempty
  | .coordinates => coords_challengeNonempty K n

/-- The default challenges of the point's moves: `0`. -/
instance pointSpec_inhabited [Zero K] : (pt : BatchPoint) →
    ∀ i : (pointSpec K n pt).ChallengeIdx, Inhabited ((pointSpec K n pt).Challenge i)
  | .oneMessage => one_challenge_inhabitedOfZero
  | .coordinates => coords_challengeInhabited K n

/-- The message types of the point's moves are finite. -/
instance pointSpec_typeFintype [Fintype K] :
    (pt : BatchPoint) → ∀ i, Fintype ((pointSpec K n pt).Type i)
  | .oneMessage => one_typeFintype
  | .coordinates => coords_typeFintype K n

/-- The message types of the point's moves are nonempty. -/
instance pointSpec_typeNonempty [Nonempty K] :
    (pt : BatchPoint) → ∀ i, Nonempty ((pointSpec K n pt).Type i)
  | .oneMessage => one_typeNonempty
  | .coordinates => coords_typeNonempty K n

/-- **The errors of the zerocheck point in the form `pt`**: `n/|K|` at the point drawn in one
move (a nonzero multilinear polynomial in `n` variables vanishes there, `rhoEvent`), `1/|K|` at
each coordinate (`coordsRed`). -/
noncomputable def pointError [Fintype K] :
    (pt : BatchPoint) → (pointSpec K n pt).ChallengeIdx → ℝ≥0
  | .oneMessage => fun _ => (n : ℝ≥0) / Fintype.card K
  | .coordinates => fun _ => 1 / Fintype.card K

end Spec

/-! ### Soundness -/

section Sound

variable {K : Type} [Field K] {k w n D : ℕ}

/-- The `ρ` event's count: degree `n` over the field size. -/
theorem card_rhoEvent_le [Fintype K] [DecidableEq K] (R : MonoRelation K k D)
    (ops : Operands K w n k)
    (inst : DecidablePred fun ρ : Fin n → K => (rhoEvent R.toRelation ops).BadAt ρ) :
    ((Finset.univ.filter fun ρ : Fin n → K => (rhoEvent R.toRelation ops).BadAt ρ).card : ℝ≥0) ≤
      ((n : ℝ≥0) / Fintype.card K) * Fintype.card (Fin n → K) := by
  classical
  have h := (rhoEvent R.toRelation ops).card_badAt_le_nnreal
  rw [rhoEvent_deg] at h
  convert h using 3
  ext ρ
  simp

/-- **The state after `ρ` gives the relation or the `ρ` event**: if the zerocheck's polynomial
vanishes on the skip domain, the relation holds or `ρ` is a root of the `ρ` event. -/
theorem holds_or_rhoEvent (dom : SkipPoints K w D) (R : MonoRelation K k D)
    (ops : Operands K w n k) (ρ : Fin n → K)
    (h : ∀ t, (zeroPoly R.toRelation ops dom ρ).eval (dom.pt t) = 0) :
    Holds R.toRelation ops ∨ (rhoEvent R.toRelation ops).BadAt ρ := by
  by_cases hH : Holds R.toRelation ops
  · exact Or.inl hH
  refine Or.inr ?_
  obtain ⟨z, hpoly, row, hrow⟩ := rhoEvent_of_not_holds R.toRelation ops hH
  have hv : value (fun b => residual R.toRelation ops ((binaryLabelEquiv n).symm b) z) ρ =
      evalTable (fun row => residual R.toRelation ops row z) ρ :=
    (evalTable_eq_value (fun row => residual R.toRelation ops row z) ρ).symm
  refine ⟨?_, ?_⟩
  · rw [hpoly]
    exact mle_ne_zero _ ⟨binaryLabelEquiv n row, by simpa using hrow⟩
  · rw [hpoly, eval_mle, hv, ← zeroPoly_eval_pt, h z]

/-- **A coordinate is bad for at most one value**: the coordinates `r` at which some table is
nonzero and every table's fold at `r` is zero are at most one, `1/|K|` of the field. -/
theorem card_coordBad_le [Fintype K] {ι : Type} {m : ℕ} (W : ι → Fin (2 ^ (m + 1)) → K)
    (inst : DecidablePred fun r : K => ¬ (∀ z, W z = 0) ∧ ∀ z, foldLowMle r (W z) = 0) :
    ((Finset.univ.filter fun r : K => ¬ (∀ z, W z = 0) ∧ ∀ z, foldLowMle r (W z) = 0).card :
        ℝ≥0) ≤ (1 / Fintype.card K) * Fintype.card K := by
  have : Nonempty K := ⟨0⟩
  have hK : (Fintype.card K : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [one_div, inv_mul_cancel₀ hK]
  have h : (Finset.univ.filter fun r : K => ¬ (∀ z, W z = 0) ∧
      ∀ z, foldLowMle r (W z) = 0).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨z, hz⟩ := not_forall.mp ha.1
    exact eq_of_foldLowMle_eq_zero hz (ha.2 z) (hb.2 z)
  exact_mod_cast h

/-- **The coordinates as a claim reduction** on tables `W c z : Fin (2 ^ m) → K`: from every
table being zero to every table's extension vanishing at the coordinates, `1/|K|` per
coordinate. The state before coordinate `i` is that every table folded at the earlier
coordinates is zero.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def coordsRed [Fintype K] {ι : Type} :
    (m : ℕ) → {Ctx : Type} → (W : Ctx → ι → Fin (2 ^ m) → K) →
    ClaimReduction.Between (coords K m) Ctx (fun _ => 1 / Fintype.card K)
      (fun c => ∀ z, W c z = 0) (fun c tr => ∀ z, evalTable (W c z) (coordsOf m tr) = 0)
  | 0, _, W =>
    { red := passRed (coords K 0) _ (fun c => ∀ z, W c z = 0)
        (fun c tr => ∀ z, evalTable (W c z) (coordsOf 0 tr) = 0)
        (fun c tr h z => by
          funext i
          have hi : i = ⟨0, Nat.two_pow_pos 0⟩ :=
            Fin.ext (by have := i.isLt; simp at this; omega)
          rw [hi, ← evalTable_zero (W c z) (coordsOf 0 tr)]
          exact h z)
      claim_iff := fun _ => Iff.rfl
      out_iff := fun _ _ => Iff.rfl }
  | m + 1, Ctx, W =>
    let R₂ := coordsRed m (Ctx := AppendContext Ctx (one .V_to_P K))
      (fun c1 z => foldLowMle (oneValue c1.transcript) (W c1.ctx z))
    let R₁ : ClaimReduction (one .V_to_P K) Ctx fun _ => 1 / Fintype.card K :=
      chRed (1 / Fintype.card K) (fun c => ∀ z, W c z = 0)
        (fun c r => ∀ z, foldLowMle r (W c z) = 0)
        (fun c r => ¬ (∀ z, W c z = 0) ∧ ∀ z, foldLowMle r (W c z) = 0)
        (fun c inst => card_coordBad_le (W c) inst)
        fun c _ h => (em (∀ z, W c z = 0)).imp_right fun hn => ⟨hn, h⟩
    { red := monoRed (R₁.seq R₂.red fun c tr h => (R₂.claim_iff ⟨c, tr⟩).mp h) _
        (appendError_le (fun _ => le_rfl) fun _ => le_rfl)
      claim_iff := fun _ => Iff.rfl
      out_iff := fun c tr => (R₂.out_iff ⟨c, tr.left⟩ tr.right).trans (forall_congr' fun z => by
        rw [show coordsOf (m + 1) tr = Fin.cons (oneValue tr.left) (coordsOf m tr.right) from rfl,
          evalTable_foldLowMle, Fin.cons_zero, Fin.tail_cons]) }

/-- **The zerocheck point's draw as a claim reduction** in the form `pt`, from the relation on the
operands `ops c` to the zerocheck's polynomial vanishing on the skip domain at the point, with
the errors `pointError`: the `ρ` event at the point in one move, `coordsRed` on the residual
tables for the coordinates.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def pointRed [Fintype K] [DecidableEq K] (dom : SkipPoints K w D)
    (R : MonoRelation K k D) {Ctx : Type} (ops : Ctx → Operands K w n k) :
    (pt : BatchPoint) →
    ClaimReduction.Between (pointSpec K n pt) Ctx (pointError K n pt)
      (fun c => Holds R.toRelation (ops c))
      (fun c tr => ∀ t, (zeroPoly R.toRelation (ops c) dom (pointOf pt tr)).eval (dom.pt t) = 0)
  | .oneMessage =>
    { red := chRed ((n : ℝ≥0) / Fintype.card K) (fun c => Holds R.toRelation (ops c))
        (fun c ρ => ∀ t, (zeroPoly R.toRelation (ops c) dom ρ).eval (dom.pt t) = 0)
        (fun c ρ => (rhoEvent R.toRelation (ops c)).BadAt ρ)
        (fun c inst => card_rhoEvent_le R _ inst)
        (fun c ρ h => holds_or_rhoEvent dom R _ _ h)
      claim_iff := fun _ => Iff.rfl
      out_iff := fun _ _ => Iff.rfl }
  | .coordinates =>
    let Rc := coordsRed n fun c z r => residual R.toRelation (ops c) r z
    { red := Rc.red
      claim_iff := fun c => (Rc.claim_iff c).trans
        ⟨fun h r z => congrFun (h z) r, fun h z => funext fun r => h r z⟩
      out_iff := fun c tr => (Rc.out_iff c tr).trans (forall_congr' fun z => by
        rw [zeroPoly_eval_pt]
        rfl) }

end Sound

/-! ### The honest point -/

section Honest

variable (K : Type) (n : ℕ)

/-- **The honest point in the form `pt`**: the challenges; the prover sends nothing.

Running time: constant per move. This running time is argued here, not proved in Lean. -/
def pointT : (pt : BatchPoint) → CausalTranscript (pointSpec K n pt)
  | .oneMessage => chT (Fin n → K)
  | .coordinates => coordsT K n

/-- **The honest point has no value.** -/
theorem valuesBijective_pointT : (pt : BatchPoint) → ValuesBijective fun _ : Unit => pointT K n pt
  | .oneMessage => valuesBijective_chT _
  | .coordinates => valuesBijective_coordsT K n

variable {K n}

/-- **A dependent family after the honest point is a value family** with the same value. -/
theorem valuesBijective_pointT_appendDep {V : Type} {n₂ : ℕ} {P₂ : ProtocolSpec n₂}
    (pt : BatchPoint)
    (f : (pointSpec K n pt).Transcript (Fin.last (pointLength n pt)) → V → CausalTranscript P₂)
    (h : ∀ t, ValuesBijective (f t)) :
    ValuesBijective fun v : V => (pointT K n pt).append fun t => f t v :=
  valuesBijective_unit_appendDep _ (valuesBijective_pointT K n pt) f h

end Honest

end GordieHowe.BatchedZerocheck.Linear
