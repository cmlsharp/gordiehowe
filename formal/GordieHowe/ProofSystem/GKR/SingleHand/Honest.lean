-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.MaskedReduction
public import GordieHowe.ProofSystem.GKR.SingleHand.Complete
public import GordieHowe.ProofSystem.FieldProof.UniformSim

@[expose] public section

/-!
# The honest single-hand GKR

* `maskedSimSH`: the simulator, the honest prover `shProver` at zero circuit values on the free
  pads.
* `maskedHonestSH`: the honest prover on a logical assignment whose input satisfies the per-term
  relation, complete (`outHolds_shProver`) and simulated by `maskedSimSH` for terminal challenges
  outside zero.
* `hvzkSH`: honest-verifier zero knowledge with error `0` (the uniform simulator), for terminal
  challenges outside zero.

The simulation is exact: at every challenge vector both the honest transcript and the simulated
one are bijections of the free pads onto the transcripts with those challenges
(`valuesBijective_shProver`), so they have the same law under uniform pads
(`identDistrib_of_valuesBijective`).
-/

namespace GordieHowe.GKR.LayeredCircuit

open IOP GKR.SingleHand GKR.Schedule IOP.CausalTranscript

variable {F ι Z Pub Ch Out : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
  [Fintype Ch] [DecidableEq Ch] [Inhabited Ch] [Fintype Out] [DecidableEq Out] {d : ℕ}

variable (S : LayeredCircuit F d) (e : Ch ↪ F) (outIdx : Out ↪ Fin (2 ^ S.outDim))
  (I : SourceInput.InputForms F Z Pub d) (pad : Fin S.shPads → ι) (L : Level F ι Z)

/-- **The single-hand GKR's simulator**: the honest prover at zero circuit values, on the free
pads as its coins.

Running time: that of `shProver`: linear in the circuit's terms and wires per layer. This running
time is argued here, not proved in Lean. -/
def maskedSimSH : (maskedReductionSH S e outIdx I pad L).Sim where
  SimCoins := Fin S.shFree → F
  sim _ ch v := (shProver e S outIdx 0 v).transcript ch

/-- **The cells commit a logical assignment and the single-hand pads**: the pad cells carry
`S.shPadValues v`, the free pads with the product slot `p_AB` of each layer equal to the product of
its two mask slots `p_A`, `p_B` (so the pad slots must sit in cells that the condition can fill,
distinct cells in particular), and the logical assignment of the cells gives the same circuit
input. -/
structure ClaimCommitsSH (p : Pub) (z : Z → F) (v : Fin S.shFree → F) (x : ι → F) : Prop where
  /-- The pad cells hold the pads. -/
  pads : x ∘ pad = S.shPadValues v
  /-- The logical assignment gives the circuit input of `z`. -/
  input : I.input p (L.view x) = I.input p z

omit [Fintype F] [Fintype Ch] [DecidableEq Ch] [Inhabited Ch] [DecidableEq Out] in
/-- The first phase of the honest prover is the first layer's prover. -/
theorem shProver_left (u : Fin (2 ^ S.tail.inputDim) → F) (v : Fin S.shFree → F)
    (ch : (spec F Ch Out S).Challenges) :
    ((shProver e S outIdx u v).transcript ch).left =
      (layerProver e S.layer (fun w g => ∑ o, if outIdx o = g then w.out o else 0) (fun w => w.rho)
        (S.tail.eval u) (appendSplit F (layerFree S.inDim) (freeOf S.tail) v).1).transcript
        ch.left := by
  rw [shProver]
  exact append_left _ _ ch

omit [Fintype F] [Fintype Ch] [DecidableEq Ch] [Inhabited Ch] [DecidableEq Out] in
/-- After the first layer, the honest prover runs the later layers. -/
theorem shProver_right (u : Fin (2 ^ S.tail.inputDim) → F) (v : Fin S.shFree → F)
    (ch : (spec F Ch Out S).Challenges) :
    ((shProver e S outIdx u v).transcript ch).right =
      (tailProver e S.tail u
        (monomial (roundsChallenges S.inDim (((shProver e S outIdx u v).transcript
          ch).left).right.left))
        (otherTable S.layer
          (fun g => ∑ o, if outIdx o = g then (oneValue (((shProver e S outIdx u v).transcript
            ch).left).left).out o else 0)
          (oneValue (((shProver e S outIdx u v).transcript ch).left).left).rho
          (monomial (roundsChallenges S.inDim (((shProver e S outIdx u v).transcript
            ch).left).right.left)))
        (appendSplit F (layerFree S.inDim) (freeOf S.tail) v).2).transcript ch.right := by
  rw [shProver_left]
  rw [shProver]
  exact append_right _ _ ch

/-- **Completeness of the honest single-hand prover**: on a logical assignment whose circuit
input satisfies the per-term relation, with cells that commit it and the pads, the honest
transcript's output holds. -/
theorem outHolds_shProver (p : Pub) (z : Z → F) (hz : S.SatisfiedPerTerm (I.input p z))
    (v : Fin S.shFree → F) (x : ι → F) (hx : ClaimCommitsSH S I pad L p z v x)
    (ch : (spec F Ch Out S).Challenges) :
    (maskedReductionSH S e outIdx I pad L).OutHolds L.view p
      ((shProver e S outIdx (fun y => I.input p z (S.inputIndex y)) v).transcript ch) x := by
  set u : Fin (2 ^ S.tail.inputDim) → F := fun y => I.input p z (S.inputIndex y)
  obtain ⟨hout, hA⟩ := hz
  obtain ⟨hA1, hA2⟩ := (assertionTermsHold_layer S.layer S.tail u).mp hA
  have hp : ∀ k, x (pad k) = S.shPadValues v k := fun k => congrFun hx.pads k
  have hL := layerOut_layerProver e S.layer (pad ∘ Fin.castAdd _) x (S.tail.eval u)
    (fun w g => ∑ o, if outIdx o = g then w.out o else 0) (fun w => w.rho) (fun _ => 0)
    (appendSplit F (layerFree S.inDim) (freeOf S.tail) v).1
    (fun k => (hp _).trans (Fin.append_left _ _ k))
    (fun w => by
      rw [sum_boundTable]
      have h0 := (assertErr_eq_zero_iff S.layer (S.tail.eval u)).mpr hA1
      have ho : ∀ g, GKR.Circuit.output S.layer (S.tail.eval u) g = 0 := hout
      simp only [h0, ho, mul_zero, Finset.sum_const_zero, add_zero, AffineForm.eval_zero])
    ch.left
  have hT := tailOut_tailProver e S.tail (pad ∘ Fin.natAdd _) x u _
    (appendSplit F (layerFree S.inDim) (freeOf S.tail) v).2
    (fun k => (hp _).trans (Fin.append_right _ _ k)) hL.2 hA2 ch.right
  have hv : L.view x ∘ L.cell = x := funext fun i => L.view_cell x i
  have hin : ∀ y, I.input p (L.view x) (S.inputIndex y) = u y := fun y => by rw [hx.input]
  beta_reduce at hL hT
  refine ⟨⟨fun l => ?_, fun q => q.elim⟩, fun _ => ?_⟩
  · show ((readout e S outIdx pad _).1 l).eval x = 0
    rw [readout]
    erw [shProver_right, shProver_left]
    refine Fin.cases ?_ (fun l => ?_) l
    · exact hL.1
    · exact hT.1 l
  · show (inputClaim S I L.cell p (readout e S outIdx pad _).2).eval (L.view x) = 0
    rw [readout]
    erw [shProver_right, shProver_left]
    simp only [inputClaim, AffineForm.eval_sub, AffineForm.eval_sumFin, AffineForm.eval_smul,
      AffineForm.eval_rename, hv]
    have h2 := hT.2
    simp only [FinalOK] at h2
    rw [sub_eq_zero]
    exact (Finset.sum_congr rfl fun y _ => congrArg _ (hin y)).trans h2

/-- **The honest single-hand GKR**: the prover on a logical assignment whose circuit input
satisfies the per-term relation, with uniform free pads, simulated by `maskedSimSH` for terminal
challenges outside zero. -/
def maskedHonestSH (he : ∀ c, e c ≠ 0) :
    (maskedReductionSH S e outIdx I pad L).Honest L.view (Z → F)
      (fun p z => S.SatisfiedPerTerm (I.input p z)) (maskedSimSH S e outIdx I pad L) where
  Pads := Fin S.shFree → F
  prover p z v := shProver e S outIdx (fun y => I.input p z (S.inputIndex y)) v
  Commits p z v x := ClaimCommitsSH S I pad L p z v x
  complete p z hz v x hx ch := outHolds_shProver S e outIdx I pad L p z hz v x hx ch
  identDistrib _ _ ch := identDistrib_of_valuesBijective
    (valuesBijective_shProver he S outIdx _) (valuesBijective_shProver he S outIdx 0) ch

/-- **The single-hand GKR is honest-verifier zero knowledge with error `0`** with respect to the
uniform simulator, for terminal challenges outside zero: under uniform challenges and uniform
free pads, the honest transcript is a uniform full transcript. -/
theorem hvzkSH (he : ∀ c, e c ≠ 0) :
    (maskedHonestSH S e outIdx I pad L he).UniformHVZK :=
  FieldProof.MaskedReduction.Honest.SimBijective.uniformHVZK fun _ =>
    valuesBijective_shProver he S outIdx 0

end GordieHowe.GKR.LayeredCircuit
