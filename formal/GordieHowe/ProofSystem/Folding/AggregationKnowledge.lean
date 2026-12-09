-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationHeaderPhase
public import GordieHowe.ProofSystem.Folding.AggregationFieldProof

@[expose] public section

/-!
# Knowledge soundness of the joint physical protocol

Both GKR reductions, the initial projection and the cross-field tape test
use their proved per-round bounds. The only error premises here concern
the scalar, batching and query events of the recursive switch, at
adversarial prefixes. The extractor is the function of the header roots.
-/

namespace GordieHowe.Folding.AggregationKnowledge

open IOP GKRClaims WalletPairGame WalletBitEquality SwitchChain ProjectedQuadratics
  AggregationFieldProtocol AggregationFieldEvents AggregationFieldProof AggregationProtocol
open scoped Classical NNReal ENNReal

noncomputable instance tailFintype {K : Type} [Field K] [Fintype K] (s : State K) (d : ℕ)
    (sh : SwitchFlatSchedule.ShapeChain K s.O.code.k d) (i : (Tail s d sh).ChallengeIdx) :
    Fintype ((Tail s d sh).Challenge i) :=
  SwitchFlatReaders.challengeFintype s d sh (ProtocolSpec.dropChallengeIdx i)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m b n : ℕ}
  {O : Oracle K} (C : Batch K (Coordinate O.code.k) b) (V : FieldSchedule O C)

abbrev number (C : Batch K (Coordinate O.code.k) b) (n : ℕ) :=
  Fintype.card (ProjectedRootClaims.Index C) + n

structure Bounds (n : ℕ) where
  error : (BaseSpec O V.presentation.source (number C n) V.shapes).ChallengeIdx → ℝ≥0
  counts : LocalCounts O V.presentation.source V.nodes V.presentation.inputs V.pad V.shapes error

noncomputable def context (r : Fin b → K) (opening : Fin n → SwitchLink.Claim K O.code.k 16)
    (root : Fin O.n → Fin 16 → K) : Context O (number C n) :=
  ⟨root,ProjectedRootClaims.combined C r opening⟩

omit [Fintype K] [DecidableEq K] in
theorem source_satisfied (M : SwitchLink.Message K O.code.k 16) :
    V.presentation.source.Satisfied (V.presentation.inputs.input () (assignment M)) ↔ C.localEquations.Holds (assignment M) :=
  V.presentation.correct _

omit [Fintype K] in
theorem good_iff (r : Fin b → K) (opening : Fin n → SwitchLink.Claim K O.code.k 16)
    (root : Fin O.n → Fin 16 → K) :
    good O V.presentation.source V.presentation.inputs (context C r opening root) ↔
      branchGood (withColumns O root) (C.system r) opening := by
  constructor
  · rintro ⟨M,hd,hs,hc⟩
    exact ⟨M,hd,(ProjectedRootClaims.checked_iff C r opening M).mp ⟨(source_satisfied C V M).mp hs,hc⟩⟩
  · rintro ⟨M,hd,hs,hc⟩
    obtain ⟨hl,he⟩ := (ProjectedRootClaims.checked_iff C r opening M).mpr ⟨hs,hc⟩
    exact ⟨M,hd,(source_satisfied C V M).mpr hl,he⟩

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))
  (lb : Bounds (Odd P) L 256) (hb : Bounds (Binary P) R 1)

noncomputable instance oddFintype : ∀ i : (oddSpec P L).ChallengeIdx, Fintype ((oddSpec P L).Challenge i) := by
  unfold oddSpec branchSpec
  infer_instance

noncomputable instance binaryFintype : ∀ i : (binarySpec P R).ChallengeIdx, Fintype ((binarySpec P R).Challenge i) := by
  unfold binarySpec branchSpec
  infer_instance

noncomputable instance specFintype :
    ∀ i : (AggregationProtocol.spec P L R).ChallengeIdx, Fintype ((AggregationProtocol.spec P L R).Challenge i) := by
  unfold AggregationProtocol.spec
  infer_instance

instance tailNonempty {K : Type} [Field K] (s : State K) (d : ℕ)
    (sh : SwitchFlatSchedule.ShapeChain K s.O.code.k d) (i : (Tail s d sh).ChallengeIdx) :
    Nonempty ((Tail s d sh).Challenge i) :=
  SwitchFlatCompiler.challengeNonempty s d sh (ProtocolSpec.dropChallengeIdx i)

instance headNonempty (i : (header A H b m).ChallengeIdx) : Nonempty ((header A H b m).Challenge i) :=
  (AggregationHeaderPhase.uniqueIndex i).symm ▸ (inferInstanceAs (Nonempty (Coins b)) :
    Nonempty ((header A H b m).Challenge (AggregationHeaderPhase.index A H b m)))

instance oddNonempty : ∀ i : (oddSpec P L).ChallengeIdx, Nonempty ((oddSpec P L).Challenge i) := by
  unfold oddSpec branchSpec
  infer_instance

instance binaryNonempty : ∀ i : (binarySpec P R).ChallengeIdx, Nonempty ((binarySpec P R).Challenge i) := by
  unfold binarySpec branchSpec
  infer_instance

instance specNonempty :
    ∀ i : (AggregationProtocol.spec P L R).ChallengeIdx, Nonempty ((AggregationProtocol.spec P L R).Challenge i) := by
  unfold AggregationProtocol.spec
  infer_instance

abbrev After (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) (b m : ℕ) := AppendContext Unit (header A H b m)

noncomputable def oddCtx (x : After A H b m) :=
  let t := x.transcript
  let c := AggregationHeaderPhase.drawAt t (by decide)
  context (Odd P) c.2.1 (WalletBitClaims.odd c.1 (AggregationHeaderPhase.countsAt t) P.aLoc)
    (AggregationHeaderPhase.rootAt t (by decide)).1

noncomputable def binaryCtx (x : After A H b m) :=
  let t := x.transcript
  let c := AggregationHeaderPhase.drawAt t (by decide)
  context (Binary P) c.2.2 (WalletBitClaims.binary c.1 (AggregationHeaderPhase.countsAt t) P.hLoc)
    (AggregationHeaderPhase.rootAt t (by decide)).2

noncomputable def branchErrors (D : Bounds C V n) :=
  ProtocolSpec.appendError (P₁ := (V.presentation.source.interaction V.nodes).spec ++
      one .P_to_V (UnmaskedGKR.Factors V.presentation.source))
    (P₂ := Tail (geometry O V.presentation.source (number C n)) V.depth V.shapes)
    (ProtocolSpec.appendError (P₂ := one .P_to_V (UnmaskedGKR.Factors V.presentation.source))
      (V.presentation.source.error V.nodes) (fun _ => 0))
    (fun i => D.error (ProtocolSpec.dropChallengeIdx i))


noncomputable def leftProof : ClaimProof (oddSpec P L) (After A H b m) (branchErrors (Odd P) L lb) :=
  (AggregationFieldProof.proof A L.presentation.source L.nodes L.presentation.inputs L.pad L.shapes L.positive lb.error lb.counts).comap (oddCtx P)

noncomputable def rightProof : ClaimProof (binarySpec P R) (After A H b m) (branchErrors (Binary P) R hb) :=
  (AggregationFieldProof.proof H R.presentation.source R.nodes R.presentation.inputs R.pad R.shapes R.positive hb.error hb.counts).comap (binaryCtx P)

noncomputable def fields : ClaimProof (oddSpec P L ++ binarySpec P R) (After A H b m)
    (ProtocolSpec.appendError (P₁ := oddSpec P L) (P₂ := binarySpec P R)
      (branchErrors (Odd P) L lb) (branchErrors (Binary P) R hb)) :=
  (leftProof P L lb).and (rightProof P R hb)

theorem fields_claim (x : After A H b m) :
    (fields P L R lb hb).claim x ↔ AggregationHeaderPhase.claim P x.transcript := by
  apply and_congr
  · exact (AggregationFieldProof.proof_claim A L.presentation.source L.nodes L.presentation.inputs L.pad L.shapes L.positive
      lb.error lb.counts (oddCtx P x)).trans (good_iff (Odd P) L _ _ _)
  · exact (AggregationFieldProof.proof_claim H R.presentation.source R.nodes R.presentation.inputs R.pad R.shapes R.positive
      hb.error hb.counts (binaryCtx P x)).trans (good_iff (Binary P) R _ _ _)

theorem fields_verify (tr : AggregationProtocol.Transcript P L R) :
    (fields P L R lb hb).V ⟨(),tr.left⟩ tr.right = AggregationProtocol.check P L R tr := by
  exact congrArg₂ Bool.and
    (AggregationFieldProof.proof_verifier A L.presentation.source L.nodes L.presentation.inputs L.pad L.shapes L.positive
      lb.error lb.counts (oddCtx P ⟨(),tr.left⟩) tr.right.left)
    (AggregationFieldProof.proof_verifier H R.presentation.source R.nodes R.presentation.inputs R.pad R.shapes R.positive
      hb.error hb.counts (binaryCtx P ⟨(),tr.left⟩) tr.right.right)

variable {W : Type} [Inhabited W] (decode : Roots A H → W) (rel : Set (Unit × W))
  (literal : ∀ rs, (rebase P rs).Literal → ((),decode rs) ∈ rel) (size : m * 256 < pGold)


noncomputable def errors : (AggregationProtocol.spec P L R).ChallengeIdx → ℝ≥0 :=
  ProtocolSpec.appendError (P₁ := header A H b m) (P₂ := oddSpec P L ++ binarySpec P R)
    (fun _ => AggregationHeaderPhase.budget b m)
    (ProtocolSpec.appendError (P₁ := oddSpec P L) (P₂ := binarySpec P R)
      (branchErrors (Odd P) L lb) (branchErrors (Binary P) R hb))

include literal size in
theorem round_by_round :
    ∃ st : KnowledgeStateFunction (fun _ : Unit => AggregationProtocol.check P L R),
      RBRKnowledgeSound rel (fun _ => AggregationProtocol.check P L R)
        (AggregationHeaderPhase.extractor (b := b) (m := m) decode).appendLeft st (errors P L R lb hb) := by
  let phase := AggregationHeaderPhase.phase P decode rel literal size
  let pair := fields P L R lb hb
  have cl (x : Unit) (tr : (header A H b m).Transcript (Fin.last _)) : pair.claim ⟨x,tr⟩ ↔ phase.claim x tr := by
    cases x
    exact fields_claim P L R lb hb ⟨(),tr⟩
  have eqv : (fun (x : Unit) (tr : AggregationProtocol.Transcript P L R) => pair.V ⟨x,tr.left⟩ tr.right) =
      fun _ => AggregationProtocol.check P L R := by
    funext x tr
    cases x
    exact fields_verify P L R lb hb tr
  rw [← eqv]
  exact ⟨phase.appendStateFn pair cl,phase.append_rbrKnowledgeSound pair cl⟩

end GordieHowe.Folding.AggregationKnowledge
