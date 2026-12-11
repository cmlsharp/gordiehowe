-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.Rows
public import GordieHowe.ProofSystem.GKR.SingleHand.Events
public import GordieHowe.ProofSystem.FieldProof.MaskedReduction
public import GordieHowe.ProofSystem.FieldProof.ClaimSupport
public import GordieHowe.ProofSystem.GKR.SingleHand.Sound

@[expose] public section

/-!
# The single-hand GKR as a masked reduction

`GordieHowe.GKR.LayeredCircuit.maskedReductionSH` is the single-hand GKR with a linear terminal
(`lib/sumcheck/single_hand.h`, `lib/zk/zk_single_hand.h`) on a layered circuit, with its input
claim on the coordinates `Z` of a level `L` over the cells: the rows on the cells are the
terminal rows of the layers (`Lin := Fin depth`), there are no product rows (`Q := Empty`), and the
input row is the one claim. It is parametric in the index of the
output weights (`outIdx : Out ↪ Fin (2 ^ outDim)`), and in the terminal challenges' type `Ch`
embedded in the field by `e`.

* `maskedSoundSH`: a round-by-round reduction from the per-term relation (`SatisfiedPerTerm`) with
  the errors `SingleHand.error` (`soundRed`).
-/

namespace GordieHowe.GKR.LayeredCircuit

open IOP GKR.SingleHand GKR.Schedule

variable {F ι Z Pub Ch Out : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
  [Fintype Ch] [DecidableEq Ch] [Inhabited Ch] [Fintype Out] [DecidableEq Out] {d : ℕ}

/-- **The single-hand GKR with its input claim on a level**: the terminal rows of the layers on the
cells, no product rows, and the input claim on `Z` (pads renamed by `L.cell`).

Running time: the verifier's readout, one pass over each layer's terms per layer
(`otherTable`) and the monomial weights. This running time is argued here, not proved in Lean. -/
def maskedReductionSH (S : LayeredCircuit F d) (e : Ch ↪ F)
    (outIdx : Out ↪ Fin (2 ^ S.outDim)) (I : SourceInput.InputForms F Z Pub d)
    (pad : Fin S.shPads → ι) (L : Level F ι Z) :
    FieldProof.MaskedReduction F ι Pub (ι → F) id Z 1 where
  n := length F S
  spec := spec F Ch Out S
  Lin := Fin S.circuit.depth
  linear _ tr := (readout e S outIdx pad tr).1
  Q := Empty
  products := ⟨Empty.elim⟩
  claims p tr _ := inputClaim S I L.cell p (readout e S outIdx pad tr).2

variable (S : LayeredCircuit F d) (e : Ch ↪ F) (outIdx : Out ↪ Fin (2 ^ S.outDim))
  (I : SourceInput.InputForms F Z Pub d) (pad : Fin S.shPads → ι) (L : Level F ι Z)

/-- The message types of the single-hand GKR are finite. -/
instance maskedReductionSH_typeFintype :
    ∀ i, Fintype ((maskedReductionSH S e outIdx I pad L).spec.Type i) :=
  spec_typeFintype S

/-- The message types of the single-hand GKR are nonempty. -/
instance maskedReductionSH_typeNonempty :
    ∀ i, Nonempty ((maskedReductionSH S e outIdx I pad L).spec.Type i) :=
  spec_typeNonempty S

/-- **The input claim reads what the input forms read and the cells.** -/
theorem readsOnly_maskedReductionSH [DecidableEq ι] [DecidableEq Z] {T : Z → Prop}
    (hI : ∀ p x, (I.form p x).ReadsOnly T) (hT : ∀ i, T (L.cell i)) :
    (maskedReductionSH S e outIdx I pad L).ReadsOnly fun _ => T := fun p tr _ =>
  (AffineForm.ReadsOnly.sumFin fun _ => (hI p _).smul _).sub
    (AffineForm.ReadsOnly.rename (S := fun _ => True)
      (AffineForm.ReadsOnly.of_forall fun _ => trivial) fun i _ => hT i)

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq Ch] [Inhabited Ch] [DecidableEq Out] in
/-- The output weights placed by `outIdx`, against the outputs. -/
theorem sum_outWeights (w : Out → F) (V : Fin (2 ^ S.outDim) → F) :
    ∑ g, (∑ o, if outIdx o = g then w o else 0) * V g = ∑ o, w o * V (outIdx o) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp [ite_mul]

/-- **The single-hand GKR as one claim reduction** of the per-term relation to the masked
reduction's output, phase by phase: the first layer (its weights point at `1/|F|`,
`card_weightsBad_le`), then the later layers and the last `alpha` (`tailRed`).

Running time: not an algorithm (a reduction of claims). -/
noncomputable def soundRed (hout : ∀ i, (S.layer i).gate ∈ Set.range outIdx) :
    {R : ClaimReduction (spec F Ch Out S) (FieldProof.MaskedRowReduction.Instance Pub (ι → F))
        (SingleHand.error S) //
      (∀ c, R.claim c → S.SatisfiedPerTerm (I.input c.pub (L.view c.wit))) ∧
        ∀ c tr, (maskedReductionSH S e outIdx I pad L).OutHolds L.view c.pub tr c.wit →
          R.claimOut c tr} :=
  let u : FieldProof.MaskedRowReduction.Instance Pub (ι → F) → Fin (2 ^ S.tail.inputDim) → F :=
    fun c y => I.input c.pub (L.view c.wit) (S.inputIndex y)
  let aOf : FirstWeights F Out (assertCount S.layer) → Fin (2 ^ S.outDim) → F := fun w g =>
    ∑ o, if outIdx o = g then w.out o else 0
  let Lr := layerRed (Wt := FirstWeights F Out (assertCount S.layer)) e S.layer
    (pad ∘ Fin.castAdd _) (fun c => c.wit) (fun c => S.tail.eval (u c)) (fun _ w => aOf w)
    (fun _ w => w.rho) (fun _ _ => 0) (1 / Fintype.card F)
    (fun c => (∀ g, GKR.Circuit.output S.layer (S.tail.eval (u c)) g = 0) ∧
      ∀ t, (S.layer t).coefficient = 0 → GKR.Layer.product S.layer (S.tail.eval (u c)) t = 0)
    (fun c w => WeightsBad (fun o => GKR.Circuit.output S.layer (S.tail.eval (u c)) (outIdx o))
      (assertErr S.layer (S.tail.eval (u c))) w)
    (fun c inst => @card_weightsBad_le F _ _ _ Out _ _ _ _ _ inst)
    (fun c w h => by
      rw [sum_boundTable, sum_outWeights] at h
      simp only [AffineForm.eval_zero] at h
      by_cases hz : (∀ o, GKR.Circuit.output S.layer (S.tail.eval (u c)) (outIdx o) = 0) ∧
          ∀ k, assertErr S.layer (S.tail.eval (u c)) k = 0
      · refine Or.inl (And.intro (fun g => ?_) ((assertErr_eq_zero_iff _ _).mp hz.2))
        by_cases hg : ∃ o, outIdx o = g
        · obtain ⟨o, rfl⟩ := hg
          exact hz.1 o
        · rw [GKR.Circuit.output]
          refine Finset.sum_eq_zero fun t _ => ite_eq_right fun he => hg ?_
          obtain ⟨o, ho⟩ := hout t
          exact ⟨o, ho.trans he⟩
      · refine Or.inr (And.intro ?_ ?_)
        · rcases not_and_or.mp hz with h1 | h1
          · push Not at h1
            exact Or.inl h1
          · push Not at h1
            exact Or.inr h1
        · linear_combination -h)
  let carry' : AppendContext (FieldProof.MaskedRowReduction.Instance Pub (ι → F))
      (layerPhase F Ch (FirstWeights F Out (assertCount S.layer)) S.inDim) →
      Carry F ι (2 ^ S.inDim) := fun c' =>
    (layerStep e S.layer (aOf (oneValue c'.transcript.left))
      (oneValue c'.transcript.left).rho 0 (pad ∘ Fin.castAdd _) c'.transcript).2
  let row : AppendContext (FieldProof.MaskedRowReduction.Instance Pub (ι → F))
      (layerPhase F Ch (FirstWeights F Out (assertCount S.layer)) S.inDim) → Prop := fun c' =>
    (layerStep e S.layer (aOf (oneValue c'.transcript.left))
      (oneValue c'.transcript.left).rho 0 (pad ∘ Fin.castAdd _) c'.transcript).1.eval
        c'.ctx.wit = 0
  let Rt := tailRed e S.tail (fun c' => c'.ctx.wit) (fun c' => u c'.ctx)
    (pad ∘ Fin.natAdd _) carry'
  ⟨(Lr.andConst fun c => AssertionTermsHold S.tail (u c)).seq (Rt.1.andConst row)
      (by
        intro c tr h
        exact And.intro (And.intro (And.right h) (And.left (Rt.2.1 ⟨c, tr⟩ (And.left h))))
          (And.right (Rt.2.1 ⟨c, tr⟩ (And.left h)))),
    fun c h => And.intro (And.left (And.left h))
      ((assertionTermsHold_layer S.layer S.tail (u c)).mpr
        (And.intro (And.right (And.left h)) (And.right h))),
    fun c tr hO => by
      have hrows := hO.rows.linear
      have hcl := hO.claims 0
      change (inputClaim S I L.cell c.pub (readout e S outIdx pad tr).2).eval
        (L.view c.wit) = 0 at hcl
      simp only [inputClaim, AffineForm.eval_sub, AffineForm.eval_sumFin, AffineForm.eval_smul,
        AffineForm.eval_rename] at hcl
      have hv : L.view c.wit ∘ L.cell = c.wit := funext fun i => L.view_cell c.wit i
      rw [hv] at hcl
      refine And.intro (Rt.2.2 ⟨c, tr.left⟩ tr.right (And.intro (fun l => ?_) ?_)) ?_
      · exact hrows l.succ
      · exact sub_eq_zero.mp hcl
      · exact hrows ⟨0, Nat.succ_pos _⟩⟩

/-- **Soundness of the single-hand GKR**: a round-by-round reduction from the per-term relation
on the input of the logical assignment, with `1/|F|` at the first weights point, `2/|F|` at the
later weights points and the rounds, `2/|Ch|` at the terminals and `1/|F|` at the last `alpha`.
Every gate of the first layer is weighted (`hout`).

Running time: not an algorithm (a reduction of claims). -/
noncomputable def maskedSoundSH (hout : ∀ i, (S.layer i).gate ∈ Set.range outIdx) :
    (maskedReductionSH S e outIdx I pad L).Sound L.view
      (fun p x => S.SatisfiedPerTerm (I.input p (L.view x))) (SingleHand.error (Out := Out) S) :=
  let R := soundRed S e outIdx I pad L hout
  { reduction := (R.1.weakenClaim (fun c => S.SatisfiedPerTerm (I.input c.pub (L.view c.wit)))
        R.2.1).strengthenOut
      (fun c tr => (maskedReductionSH S e outIdx I pad L).OutHolds L.view c.pub tr c.wit)
      R.2.2
    claim_iff := fun _ _ => Iff.rfl
    claimOut_iff := fun _ _ _ => Iff.rfl }

end GordieHowe.GKR.LayeredCircuit
