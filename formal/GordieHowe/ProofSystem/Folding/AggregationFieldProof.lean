-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationSwitchProof

@[expose] public section

/-!
# Composing GKR and the recursive switch at an early root

The GKR claim uses the unique decode of the early commitment. All
supplementary openings are carried as facts about this fixed message.
Only the recursive switch determines the physical verifier's verdict.
-/

namespace GordieHowe.Folding.AggregationFieldProof

open IOP GKR GKRClaims AggregationFieldProtocol AggregationSwitchProof
  SwitchChain SwitchFlatSchedule SwitchLink
open scoped Classical ENNReal NNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p a d : ℕ}
  (O : Oracle K) (S : LayeredCircuit K p) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Unit p)
  (pad : S.PadIdx → Coordinate O.code.k)

structure Context (O : Oracle K) (a : ℕ) where
  root : Fin O.n → Fin 16 → K
  extra : Fin a → Claim K O.code.k 16

noncomputable def candidate (c : Context O a) : Message K O.code.k 16 :=
  (withColumns O c.root).decodeMessage.getD (fun _ _ => 0)

def opened (c : Context O a) : Prop :=
  (withColumns O c.root).decodeMessage = some (candidate O c) ∧ ∀ j, (c.extra j).Holds (candidate O c)

def good (c : Context O a) : Prop :=
  ∃ M, (withColumns O c.root).decodeMessage = some M ∧ S.Satisfied (I.input () (assignment M)) ∧
    ∀ j, (c.extra j).Holds M

abbrev front := (S.interaction nodes).spec ++ one .P_to_V (UnmaskedGKR.Factors S)
abbrev FrontTape := (front S nodes).Transcript (Fin.last _)

noncomputable def red := ((sourceSound S nodes I pad).reduction.comap
  (fun c : Context O a => ((),candidate O c))).andConst (opened O)

def trivialFactors {C : Type} (S : LayeredCircuit K p) :
    ClaimReduction (one .P_to_V (UnmaskedGKR.Factors S)) C (fun _ => 0) where
  claim _ := True
  claimOut _ _ := True
  S _ _ _ := True
  start _ _ h := fun _ => h trivial
  next _ _ _ _ _ h := fun _ => h trivial
  full _ _ _ := trivial
  rbr _ i _ := False.elim (by have h := i.2; contradiction)

noncomputable def frontRed := (red (a := a) O S nodes I pad).and (trivialFactors S)

theorem input_claim (c : Context O a) : (frontRed O S nodes I pad).claim c ↔ good O S I c := by
  constructor
  · rintro ⟨⟨hc,hd,he⟩,_⟩
    exact ⟨_,hd,((sourceSound S nodes I pad).claim_iff () _).mp hc,he⟩
  · rintro ⟨M,hd,hc,he⟩
    have eqm : candidate O c = M := by rw [candidate,hd]; rfl
    refine ⟨⟨((sourceSound S nodes I pad).claim_iff () _).mpr (eqm.symm ▸ hc),?_⟩,trivial⟩
    exact ⟨eqm.symm ▸ hd,eqm.symm ▸ he⟩

def initial (c : Context O a) (t : FrontTape S nodes) : State K :=
  SwitchExtraClaims.append (UnmaskedGKR.initial O S nodes I pad () t.left (oneValue t.right)) c.extra

theorem valid_front (c : Context O a) (t : FrontTape S nodes)
    (valid : rootValid (initial O S nodes I pad c t) c.root) :
    (frontRed O S nodes I pad).claimOut c t := by
  let U := withColumns O c.root
  let base := UnmaskedGKR.initial U S nodes I pad () t.left (oneValue t.right)
  obtain ⟨fs,hn,hbase,hopen⟩ := SwitchExtraClaims.appended base c.extra valid
  obtain ⟨gs,hg,out⟩ := UnmaskedGKR.valid_output U S nodes I pad () _ _ ⟨fs,hn,hbase⟩
  obtain rfl := RSCode.nearby_unique hg hn
  have hd := U.decodeMessage_of_nearby hn
  have eqm : candidate O c = U.message gs := by
    change U.decodeMessage.getD _ = _
    rw [hd]
    rfl
  refine ⟨⟨?_,?_⟩,trivial⟩
  · change (sourceSound S nodes I pad).reduction.claimOut ((),candidate O c) t.left
    rw [eqm]
    exact out
  · unfold opened
    rw [eqm]
    exact ⟨hd,hopen⟩

variable (sh : ShapeChain K O.code.k d) (positive : 0 < d)

abbrev BaseSpec (O : Oracle K) (S : LayeredCircuit K p) (a : ℕ) (sh : ShapeChain K O.code.k d) :=
  SwitchFlatSchedule.spec (geometry O S a) d sh

noncomputable instance baseFintype (i : (BaseSpec O S a sh).ChallengeIdx) :
    Fintype ((BaseSpec O S a sh).Challenge i) :=
  SwitchFlatReaders.challengeFintype (geometry O S a) d sh i

instance baseNonempty (i : (BaseSpec O S a sh).ChallengeIdx) : Nonempty ((BaseSpec O S a sh).Challenge i) :=
  SwitchFlatCompiler.challengeNonempty (geometry O S a) d sh i

def LocalCounts (ε : (BaseSpec O S a sh).ChallengeIdx → ℝ≥0) : Prop :=
  ∀ (c : Context O a) (t : FrontTape S nodes) (i : (BaseSpec O S a sh).ChallengeIdx)
    (past : (BaseSpec O S a sh).Transcript i.1.castSucc),
    IOP.probUniform ((BaseSpec O S a sh).Challenge i)
      (SwitchFlatCausalEvents.localEvent (initial O S nodes I pad c t) d sh i PUnit.unit.{1} past) ≤ ε i

def atContext {n : ℕ} {P : ProtocolSpec n} [∀ i, Fintype (P.Challenge i)]
    {ε : P.ChallengeIdx → ℝ≥0} {C T : Type} (proof : C → ClaimProof P T ε) (select : C → T) : ClaimProof P C ε where
  claim c := (proof c).claim (select c)
  V c := (proof c).V (select c)
  S k c := (proof c).S k (select c)
  start c := (proof c).start (select c)
  next j hj c := (proof c).next j hj (select c)
  full c := (proof c).full (select c)
  rbr c := (proof c).rbr (select c)

variable (ε : (BaseSpec O S a sh).ChallengeIdx → ℝ≥0)
  (localCounts : LocalCounts O S nodes I pad sh ε)

noncomputable def switchProof := atContext (P := Tail (geometry O S a) d sh)
  (T := Fin O.n → Fin 16 → K) (ε := fun i => ε (ProtocolSpec.dropChallengeIdx
    (P := BaseSpec O S a sh) (s := 0) i))
  (fun ct : AppendContext (Context O a) (front S nodes) =>
    tailProof (initial O S nodes I pad ct.ctx ct.transcript) d sh positive ε (localCounts ct.ctx ct.transcript))
  (fun ct => ct.ctx.root)

noncomputable def proof := (frontRed O S nodes I pad).append
  (switchProof O S nodes I pad sh positive ε localCounts) (valid_front O S nodes I pad)

theorem proof_claim (c : Context O a) :
    (proof O S nodes I pad sh positive ε localCounts).claim c ↔ good O S I c :=
  input_claim O S nodes I pad c

theorem proof_verifier (c : Context O a) (t : BranchTape (a := a) O S nodes sh) :
    (proof O S nodes I pad sh positive ε localCounts).V c t =
      check O S nodes I pad c.extra sh positive c.root t :=
  tail_verifier (initial O S nodes I pad c t.left) d sh positive ε (localCounts c t.left) c.root t.right

end GordieHowe.Folding.AggregationFieldProof
