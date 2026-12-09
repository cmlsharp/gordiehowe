-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariablePairProtocol
public import GordieHowe.ProofSystem.Folding.AggregationVariableFieldProof
public import GordieHowe.ProofSystem.Folding.AggregationKnowledge

@[expose] public section

namespace GordieHowe.Folding.AggregationVariablePairKnowledge

open IOP GKRClaims WalletPairGame WalletBitEquality SwitchChain ProjectedQuadratics
  AggregationVariableFieldProtocol AggregationVariableFieldEvents AggregationVariableFieldProof
  AggregationVariablePairProtocol AggregationFieldProof
open AggregationProtocol (header Roots rebase)
open scoped Classical NNReal ENNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m b n : ℕ}
  {O : Oracle K} (C : Batch K (Coordinate O.code.k) b) (V : Schedule O C)

noncomputable abbrev number (C : Batch K (Coordinate O.code.k) b) (n : ℕ) :=
  Fintype.card (ProjectedRootClaims.Index C) + n

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : Schedule A (Odd P)) (R : Schedule H (Binary P))

instance oddBound : Fact (∀ s, L.q s ≤ L.shapes.nodeN A.n s.castSucc) := ⟨L.qBound⟩
instance binaryBound : Fact (∀ s, R.q s ≤ R.shapes.nodeN H.n s.castSucc) := ⟨R.qBound⟩

noncomputable instance tailFintype {F : Type} [Field F] [Fintype F]
    (s : State F) (d : ℕ) (sh : SwitchFlatSchedule.ShapeChain F s.O.code.k d)
    (q : Fin d → ℕ) (i : (Tail s d sh q).ChallengeIdx) :
    Fintype ((Tail s d sh q).Challenge i) :=
  SwitchVariableFlatReaders.challengeFintype s d sh q (ProtocolSpec.dropChallengeIdx i)

noncomputable instance baseFintype {F : Type} [Field F] [Fintype F]
    (s : State F) (d : ℕ) (sh : SwitchFlatSchedule.ShapeChain F s.O.code.k d)
    (q : Fin d → ℕ) (i : (SwitchVariableFlatSchedule.spec s d sh q).ChallengeIdx) :
    Fintype ((SwitchVariableFlatSchedule.spec s d sh q).Challenge i) :=
  SwitchVariableFlatReaders.challengeFintype s d sh q i

instance baseNonempty {F : Type} [Field F] [Fintype F]
    (s : State F) (d : ℕ) (sh : SwitchFlatSchedule.ShapeChain F s.O.code.k d)
    (q : Fin d → ℕ)
    [hcert : Fact (∀ stage, q stage ≤ sh.nodeN s.O.n ⟨stage.val, by omega⟩)]
    (i : (SwitchVariableFlatSchedule.spec s d sh q).ChallengeIdx) :
    Nonempty ((SwitchVariableFlatSchedule.spec s d sh q).Challenge i) := by
  change Nonempty ((SwitchVariableFlatSchedule.spec s d sh q).Type i.1)
  simp only [SwitchVariableFlatSchedule.spec]
  split
  · infer_instance
  · split
    · split <;> first
        | infer_instance
        | (apply Fintype.card_pos_iff.mp
           rw [SwitchVariableQuery.query_card]
           exact Nat.choose_pos (hcert.out
             ⟨SwitchFlatSchedule.stageOf d i.1, by omega⟩))
        | (split <;> infer_instance)
    · infer_instance

noncomputable instance oddFintype : ∀ i : (oddSpec P L).ChallengeIdx, Fintype ((oddSpec P L).Challenge i) := by
  unfold oddSpec branchSpec
  exact appendFintype (by infer_instance)
    (fun i => SwitchVariableFlatReaders.challengeFintype
      (AggregationVariableFieldProtocol.geometry A L.presentation.source
        (number (Odd P) 256)) L.depth L.shapes L.q
      (ProtocolSpec.dropChallengeIdx i))

noncomputable instance binaryFintype : ∀ i : (binarySpec P R).ChallengeIdx, Fintype ((binarySpec P R).Challenge i) := by
  unfold binarySpec branchSpec
  exact appendFintype (by infer_instance)
    (fun i => SwitchVariableFlatReaders.challengeFintype
      (AggregationVariableFieldProtocol.geometry H R.presentation.source
        (number (Binary P) 1)) R.depth R.shapes R.q
      (ProtocolSpec.dropChallengeIdx i))

noncomputable instance specFintype :
    ∀ i : (AggregationVariablePairProtocol.spec P L R).ChallengeIdx, Fintype ((AggregationVariablePairProtocol.spec P L R).Challenge i) := by
  unfold AggregationVariablePairProtocol.spec
  infer_instance

instance tailNonempty {K : Type} [Field K] [Fintype K] (s : State K) (d : ℕ)
    (sh : SwitchFlatSchedule.ShapeChain K s.O.code.k d) (q : Fin d → ℕ)
    [Fact (∀ stage, q stage ≤ sh.nodeN s.O.n ⟨stage.val, by omega⟩)]
    (i : (Tail s d sh q).ChallengeIdx) :
    Nonempty ((Tail s d sh q).Challenge i) :=
  baseNonempty s d sh q (ProtocolSpec.dropChallengeIdx i)

instance headNonempty (i : (header A H b m).ChallengeIdx) : Nonempty ((header A H b m).Challenge i) :=
  (AggregationHeaderPhase.uniqueIndex i).symm ▸ (inferInstanceAs (Nonempty (Coins b)) :
    Nonempty ((header A H b m).Challenge (AggregationHeaderPhase.index A H b m)))

instance oddNonempty : ∀ i : (oddSpec P L).ChallengeIdx, Nonempty ((oddSpec P L).Challenge i) := by
  unfold oddSpec branchSpec
  letI : Fact (∀ s, L.q s ≤ L.shapes.nodeN
      (AggregationVariableFieldProtocol.geometry A L.presentation.source
        (number (Odd P) 256)).O.n ⟨s.val, by omega⟩) := ⟨L.qBound⟩
  letI : ∀ i, Nonempty ((Tail (AggregationVariableFieldProtocol.geometry A L.presentation.source
      (number (Odd P) 256)) L.depth L.shapes L.q).Challenge i) :=
    fun i => @baseNonempty _ inferInstance inferInstance
      (AggregationVariableFieldProtocol.geometry A L.presentation.source
        (number (Odd P) 256)) L.depth L.shapes L.q ⟨L.qBound⟩
      (ProtocolSpec.dropChallengeIdx i)
  infer_instance

instance binaryNonempty : ∀ i : (binarySpec P R).ChallengeIdx, Nonempty ((binarySpec P R).Challenge i) := by
  unfold binarySpec branchSpec
  letI : Fact (∀ s, R.q s ≤ R.shapes.nodeN
      (AggregationVariableFieldProtocol.geometry H R.presentation.source
        (number (Binary P) 1)).O.n ⟨s.val, by omega⟩) := ⟨R.qBound⟩
  letI : ∀ i, Nonempty ((Tail (AggregationVariableFieldProtocol.geometry H R.presentation.source
      (number (Binary P) 1)) R.depth R.shapes R.q).Challenge i) :=
    fun i => @baseNonempty _ inferInstance inferInstance
      (AggregationVariableFieldProtocol.geometry H R.presentation.source
        (number (Binary P) 1)) R.depth R.shapes R.q ⟨R.qBound⟩
      (ProtocolSpec.dropChallengeIdx i)
  infer_instance

instance specNonempty :
    ∀ i : (AggregationVariablePairProtocol.spec P L R).ChallengeIdx, Nonempty ((AggregationVariablePairProtocol.spec P L R).Challenge i) := by
  unfold AggregationVariablePairProtocol.spec
  infer_instance

abbrev After (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) (b m : ℕ) := AppendContext Unit (header A H b m)

noncomputable def oddCtx (x : After A H b m) :=
  let t := x.transcript
  let c := AggregationHeaderPhase.drawAt t (by decide)
  AggregationKnowledge.context (Odd P) c.2.1 (WalletBitClaims.odd c.1 (AggregationHeaderPhase.countsAt t) P.aLoc)
    (AggregationHeaderPhase.rootAt t (by decide)).1

noncomputable def binaryCtx (x : After A H b m) :=
  let t := x.transcript
  let c := AggregationHeaderPhase.drawAt t (by decide)
  AggregationKnowledge.context (Binary P) c.2.2 (WalletBitClaims.binary c.1 (AggregationHeaderPhase.countsAt t) P.hLoc)
    (AggregationHeaderPhase.rootAt t (by decide)).2

noncomputable def branchErrors (n : ℕ) :=
  ProtocolSpec.appendError (P₁ := (V.presentation.source.interaction V.nodes).spec ++
      one .P_to_V (UnmaskedGKR.Factors V.presentation.source))
    (P₂ := Tail (geometry O V.presentation.source (number C n)) V.depth V.shapes V.q)
    (ProtocolSpec.appendError (P₂ := one .P_to_V (UnmaskedGKR.Factors V.presentation.source))
      (V.presentation.source.error V.nodes) (fun _ => 0))
    (fun i => SwitchVariableFlatAllCounts.errorAt (geometry O V.presentation.source (number C n)) V.depth V.shapes V.q (ProtocolSpec.dropChallengeIdx i))


noncomputable def leftProof : ClaimProof (oddSpec P L) (After A H b m) (branchErrors (Odd P) L 256) :=
  by
    letI : ∀ i : (oddSpec P L).ChallengeIdx, Fintype ((oddSpec P L).Challenge i) := oddFintype P L
    letI : Fact (∀ s, L.q s ≤ L.shapes.nodeN A.n s.castSucc) := ⟨L.qBound⟩
    refine ClaimProof.comap (P := oddSpec P L) ?_ (oddCtx P)
    exact AggregationVariableFieldProof.proof (a := number (Odd P) 256)
      A L.presentation.source L.nodes
      L.presentation.inputs L.pad L.shapes L.q L.positive

noncomputable def rightProof : ClaimProof (binarySpec P R) (After A H b m) (branchErrors (Binary P) R 1) :=
  by
    letI : ∀ i : (binarySpec P R).ChallengeIdx, Fintype ((binarySpec P R).Challenge i) := binaryFintype P R
    letI : Fact (∀ s, R.q s ≤ R.shapes.nodeN H.n s.castSucc) := ⟨R.qBound⟩
    refine ClaimProof.comap (P := binarySpec P R) ?_ (binaryCtx P)
    exact AggregationVariableFieldProof.proof (a := number (Binary P) 1)
      H R.presentation.source R.nodes
      R.presentation.inputs R.pad R.shapes R.q R.positive

noncomputable def fields : ClaimProof (oddSpec P L ++ binarySpec P R) (After A H b m)
    (ProtocolSpec.appendError (P₁ := oddSpec P L) (P₂ := binarySpec P R)
      (branchErrors (Odd P) L 256) (branchErrors (Binary P) R 1)) :=
  (leftProof P L).and (rightProof P R)

theorem fields_claim (x : After A H b m) :
    (fields P L R ).claim x ↔ AggregationHeaderPhase.claim P x.transcript := by
  apply and_congr
  · exact (AggregationVariableFieldProof.proof_claim A L.presentation.source L.nodes L.presentation.inputs L.pad L.shapes L.q L.positive
      (oddCtx P x)).trans (AggregationKnowledge.good_iff (Odd P) L.toFieldSchedule _ _ _)
  · exact (AggregationVariableFieldProof.proof_claim H R.presentation.source R.nodes R.presentation.inputs R.pad R.shapes R.q R.positive
      (binaryCtx P x)).trans (AggregationKnowledge.good_iff (Binary P) R.toFieldSchedule _ _ _)

theorem fields_verify (tr : AggregationVariablePairProtocol.Transcript P L R) :
    (fields P L R ).V ⟨(),tr.left⟩ tr.right = AggregationVariablePairProtocol.check P L R tr := by
  exact congrArg₂ Bool.and
    (AggregationVariableFieldProof.proof_verifier A L.presentation.source L.nodes L.presentation.inputs L.pad L.shapes L.q L.positive
      (oddCtx P ⟨(),tr.left⟩) tr.right.left)
    (AggregationVariableFieldProof.proof_verifier H R.presentation.source R.nodes R.presentation.inputs R.pad R.shapes R.q R.positive
      (binaryCtx P ⟨(),tr.left⟩) tr.right.right)

variable {W : Type} [Inhabited W] (decode : Roots A H → W) (rel : Set (Unit × W))
  (literal : ∀ rs, (rebase P rs).Literal → ((),decode rs) ∈ rel) (size : m * 256 < pGold)


noncomputable def errors : (AggregationVariablePairProtocol.spec P L R).ChallengeIdx → ℝ≥0 :=
  ProtocolSpec.appendError (P₁ := header A H b m) (P₂ := oddSpec P L ++ binarySpec P R)
    (fun _ => AggregationHeaderPhase.budget b m)
    (ProtocolSpec.appendError (P₁ := oddSpec P L) (P₂ := binarySpec P R)
      (branchErrors (Odd P) L 256) (branchErrors (Binary P) R 1))

include literal size in
theorem round_by_round :
    ∃ st : KnowledgeStateFunction (fun _ : Unit => AggregationVariablePairProtocol.check P L R),
      RBRKnowledgeSound rel (fun _ => AggregationVariablePairProtocol.check P L R)
        (AggregationHeaderPhase.extractor (b := b) (m := m) decode).appendLeft st (errors P L R ) := by
  let phase := AggregationHeaderPhase.phase P decode rel literal size
  let pair := fields P L R
  have cl (x : Unit) (tr : (header A H b m).Transcript (Fin.last _)) : pair.claim ⟨x,tr⟩ ↔ phase.claim x tr := by
    cases x
    exact fields_claim P L R  ⟨(),tr⟩
  have eqv : (fun (x : Unit) (tr : AggregationVariablePairProtocol.Transcript P L R) => pair.V ⟨x,tr.left⟩ tr.right) =
      fun _ => AggregationVariablePairProtocol.check P L R := by
    funext x tr
    cases x
    exact fields_verify P L R  tr
  rw [← eqv]
  exact ⟨phase.appendStateFn pair cl,phase.append_rbrKnowledgeSound pair cl⟩

end GordieHowe.Folding.AggregationVariablePairKnowledge
