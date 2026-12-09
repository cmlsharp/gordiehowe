-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationOpeningSchedule

@[expose] public section

/-!
# Data that the joint verifier reads in full

Agreement of challenges and plain writes fixes both complete GKR
transcripts, factor disclosures, projected weights and reconciliation
counts. Each queried header leaf supplies one original root column.
-/

namespace GordieHowe.Folding.AggregationViewAgreement

open IOP SPBCS ProtocolSpec AggregationShape AggregationPositions AggregationOpeningSchedule
  WalletPairGame SwitchChain AggregationProtocol AggregationFieldProtocol

variable {n m : ℕ} {P : ProtocolSpec n} {Q : ProtocolSpec m}

abbrev SameChallenges (t u : P.Transcript (Fin.last _)) := ∀ i : P.ChallengeIdx, t i.1 = u i.1
abbrev SamePlain (sh : Shapes P) (t u : P.Transcript (Fin.last _)) :=
  ∀ i : P.MessageIdx, plainAt sh t u i

theorem challenges_left {t u : (P ++ Q).Transcript (Fin.last _)} (h : SameChallenges t u) :
    SameChallenges t.left u.left := fun i => congrArg (cast (append_Challenge_inl i)) (h (ChallengeIdx.inl i))

theorem challenges_right {t u : (P ++ Q).Transcript (Fin.last _)} (h : SameChallenges t u) :
    SameChallenges t.right u.right := fun i => congrArg (cast (append_Challenge_inr i)) (h (ChallengeIdx.inr i))

theorem plains_left {l : Shapes P} {r : Shapes Q} {t u : (P ++ Q).Transcript (Fin.last _)}
    (h : SamePlain (AggregationShape.append l r) t u) : SamePlain l t.left u.left :=
  fun i => (plain_left l r t u i).mp (h _)

theorem plains_right {l : Shapes P} {r : Shapes Q} {t u : (P ++ Q).Transcript (Fin.last _)}
    (h : SamePlain (AggregationShape.append l r) t u) : SamePlain r t.right u.right :=
  fun i => (plain_right l r t u i).mp (h _)

theorem transcript_eq {t u : P.Transcript (Fin.last _)} (hc : SameChallenges t u)
    (hp : SamePlain (plain P) t u) : t = u := by
  funext i
  cases hi : P.dir i with
  | P_to_V => exact hp ⟨i,hi⟩
  | V_to_P => exact hc ⟨i,hi⟩

variable {b w : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (pair : Pair A H b w)
  (L : FieldSchedule A (Odd pair)) (R : FieldSchedule H (Binary pair))
  {t u : AggregationProtocol.Transcript pair L R}

theorem control (hc : SameChallenges t u) (hp : SamePlain (shapes pair L R) t u) :
    t.left.right = u.left.right ∧ t.right.left.left = u.right.left.left ∧
      t.right.right.left = u.right.right.left := by
  refine ⟨transcript_eq (challenges_right (challenges_left hc)) ?_,
    transcript_eq (challenges_left (challenges_left (challenges_right hc))) ?_,
    transcript_eq (challenges_left (challenges_right (challenges_right hc))) ?_⟩
  · exact plains_right (plains_left hp)
  · exact plains_left (plains_left (plains_right hp))
  · exact plains_left (plains_right (plains_right hp))

theorem odd_header (j : Fin A.n) (t u : (header A H b w).Transcript (Fin.last _)) :
    leafAt (headShapes A H b w) t u (oddHead j) ↔ (oneValue t.left).1 j = (oneValue u.left).1 j :=
  leaf_left (rootShapePhase A H) (plain _) t u ⟨⟨0,rfl⟩,(0 : Fin 2),j⟩

theorem binary_header (j : Fin H.n) (t u : (header A H b w).Transcript (Fin.last _)) :
    leafAt (headShapes A H b w) t u (binaryHead j) ↔ (oneValue t.left).2 j = (oneValue u.left).2 j :=
  leaf_left (rootShapePhase A H) (plain _) t u ⟨⟨0,rfl⟩,(1 : Fin 2),j⟩

end GordieHowe.Folding.AggregationViewAgreement
