-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationFieldProof
public import GordieHowe.ProofSystem.Folding.SwitchCircuitComplete
public import GordieHowe.Model.IOP.ValueFamily

@[expose] public section

/-!
# Causal prover for the GKR and switch branch

The early root is the encoding of the circuit witness. After GKR the
prover discloses the two factors per layer and continues with the flat
switch on the resulting claim vector. Restoring the early root exactly
recovers the full switch transcript for every subsequent challenge.
-/

namespace GordieHowe.Folding.AggregationHonestField

open IOP GKR GKRClaims SwitchChain SwitchLink SwitchFlatSchedule ProtocolSpec
  AggregationFieldProtocol AggregationFieldProof

variable {K : Type} [Field K]

noncomputable def encoded (O : Oracle K) (M : Message K O.code.k 16) :
    Fin O.n → Fin 16 → K := fun j row => (O.encode M).table row j

structure FlatFamily (K : Type) [Field K] [Fintype K] [DecidableEq K] where
  family (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d) (M : Message K s.O.code.k 16) :
    CausalTranscript (spec s d sh)
  root (s d sh M c) : (family s d sh M).transcript c ⟨0,by simp⟩ = encoded s.O M
  accept (s d sh M) (pos : 0 < d) (claims : ∀ j, (s.claim j).Holds M) (c) :
    (SwitchFlatRecursive.physicalModel s d sh pos).V PUnit.unit (fun _ => (family s d sh M).transcript c) = true

variable [Fintype K] [DecidableEq K] (flat : FlatFamily K)
  {p a d : ℕ} (O : Oracle K) (S : LayeredCircuit K p) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Unit p) (pad : S.PadIdx → Coordinate O.code.k)
  (M : Message K O.code.k 16) (π : PadTranslation.FreePads S.circuit)
  (extra : Fin a → Claim K O.code.k 16) (sh : ShapeChain K O.code.k d)

noncomputable def frontFamily : CausalTranscript (front S nodes) :=
  (S.family nodes I pad () (assignment M) π).append fun _ => CausalTranscript.msgT (UnmaskedGKR.honestFactors S pad M)

theorem gkr_front (c : (front S nodes).Challenges) :
    ((frontFamily O S nodes I pad M π).transcript c).left =
      (S.family nodes I pad () (assignment M) π).transcript c.left := CausalTranscript.append_left _ _ _

theorem factors_front (c : (front S nodes).Challenges) :
    oneValue ((frontFamily O S nodes I pad M π).transcript c).right = UnmaskedGKR.honestFactors S pad M :=
  congrArg oneValue (CausalTranscript.append_right _ _ _)

noncomputable def incoming (f : FrontTape S nodes) : State K :=
  SwitchExtraClaims.append (UnmaskedGKR.initial O S nodes I pad () f.left (oneValue f.right)) extra

noncomputable def branch : CausalTranscript (branchSpec (a := a) O S nodes sh) :=
  (frontFamily O S nodes I pad M π).append fun f =>
    (flat.family (incoming O S nodes I pad extra f) d sh M).dropMsg (s := 0) rfl

theorem restored (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d) (M : Message K s.O.code.k 16)
    (c : (Tail s d sh).Challenges) :
    restore s d sh (encoded s.O M) (((flat.family s d sh M).dropMsg (s := 0) rfl).transcript c) =
      (fun _ => (flat.family s d sh M).transcript (dropChEquiv (s := 0) rfl c)) := by
  let u := (flat.family s d sh M).transcript (dropChEquiv (P := spec s d sh) (s := 0) rfl c)
  have e : u (0 : Fin (11*d+1)) = encoded s.O M := flat.root s d sh M _
  funext _
  change dropFull (P := spec s d sh) (s := 0) (encoded s.O M) (dropT (s := 0) u) = u
  exact (congrArg (fun z : (spec s d sh).Type 0 => dropFull (s := 0) z (dropT (s := 0) u)) e.symm).trans
    (dropFull_dropT (s := 0) u)

theorem incoming_holds (hpad : assignment M ∘ pad = S.padValues π)
    (hs : S.Satisfied (I.input () (assignment M))) (he : ∀ j, (extra j).Holds M)
    (c : (front S nodes).Challenges) :
    ∀ j, ((incoming O S nodes I pad extra ((frontFamily O S nodes I pad M π).transcript c)).claim j).Holds M := by
  have hb := SwitchCircuitComplete.honest_initial O S nodes I pad () M π hpad hs c.left
  have ha := (SwitchExtraClaims.base_accepts (SwitchCircuitComplete.root O S nodes I pad () M π c.left)
    M extra hb he).2
  unfold incoming
  rw [gkr_front,factors_front]
  exact ha

noncomputable def verifyFront (f : FrontTape S nodes) (tail : (Tail (geometry O S a) d sh).Transcript (Fin.last _))
    (root : Fin O.n → Fin 16 → K) (positive : 0 < d) : Bool :=
  let s := incoming O S nodes I pad extra f
  (SwitchFlatRecursive.physicalModel s d sh positive).V PUnit.unit (restore s d sh root tail)

theorem verify_split (t : BranchTape (a := a) O S nodes sh) (root : Fin O.n → Fin 16 → K) (positive : 0 < d) :
    check O S nodes I pad extra sh positive root t = verifyFront O S nodes I pad extra sh t.left t.right root positive := rfl

theorem accepts (positive : 0 < d) (hpad : assignment M ∘ pad = S.padValues π)
    (hs : S.Satisfied (I.input () (assignment M))) (he : ∀ j, (extra j).Holds M)
    (c : (branchSpec (a := a) O S nodes sh).Challenges) :
    check O S nodes I pad extra sh positive (encoded O M) ((branch flat O S nodes I pad M π extra sh).transcript c)
      = true := by
  let f := (frontFamily O S nodes I pad M π).transcript c.left
  let s := incoming O S nodes I pad extra f
  rw [verify_split]
  have hf : ((branch flat O S nodes I pad M π extra sh).transcript c).left = f :=
    CausalTranscript.append_left _ _ c
  have ht : ((branch flat O S nodes I pad M π extra sh).transcript c).right =
      ((flat.family s d sh M).dropMsg (s := 0) rfl).transcript c.right := CausalTranscript.append_right _ _ c
  rw [hf,ht]
  change (SwitchFlatRecursive.physicalModel s d sh positive).V PUnit.unit
    (restore s d sh (encoded s.O M) (((flat.family s d sh M).dropMsg (s := 0) rfl).transcript c.right)) = true
  exact (congrArg ((SwitchFlatRecursive.physicalModel s d sh positive).V PUnit.unit)
    (restored flat s d sh M c.right)).trans
    (flat.accept s d sh M positive (incoming_holds O S nodes I pad M π extra hpad hs he c.left) _)

end GordieHowe.Folding.AggregationHonestField
