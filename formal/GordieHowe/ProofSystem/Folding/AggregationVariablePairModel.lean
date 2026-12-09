-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariablePairFieldReads
public import GordieHowe.ProofSystem.Folding.AggregationVariablePairKnowledge

@[expose] public section

/-!
# The sparse IOP for the complete two-field aggregation protocol

One serial component has two trees in the header. The odd and binary
branches each supply the sampled child columns requested by their own
challenge stream. The verifier's decision factors through these reads.
-/

namespace GordieHowe.Folding.AggregationVariablePairModel

open IOP SPBCS ProtocolSpec WalletPairGame SwitchChain AggregationVariablePairProtocol AggregationVariablePairShape
  AggregationPositions AggregationVariablePairOpeningSchedule AggregationViewAgreement AggregationVariablePairFieldReads
open scoped Classical

variable {b m : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : Schedule A (Odd P)) (R : Schedule H (Binary P))
  (t u : AggregationVariablePairProtocol.Transcript P L R)

theorem control {t u : AggregationVariablePairProtocol.Transcript P L R}
    (hc : SameChallenges t u) (hp : SamePlain (shapes P L R) t u) :
    t.left.right = u.left.right ∧ t.right.left.left = u.right.left.left ∧
      t.right.right.left = u.right.right.left := by
  refine ⟨transcript_eq (challenges_right (challenges_left hc)) ?_,
    transcript_eq (challenges_left (challenges_left (challenges_right hc))) ?_,
    transcript_eq (challenges_left (challenges_right (challenges_right hc))) ?_⟩
  · exact plains_right (plains_left hp)
  · exact plains_left (plains_left (plains_right hp))
  · exact plains_left (plains_right (plains_right hp))

noncomputable abbrev chs : (AggregationVariablePairProtocol.spec P L R).Challenges := fun i => t i.1
abbrev OpenReads := ∀ p ∈ requests P L R (chs P L R t), leafAt (shapes P L R) t u p

theorem odd_read (h : OpenReads P L R t u) {x} (hx : x ∈ set (Odd P) L (chs P L R t).right.left) :
    byPlace (Odd P) L (roots P L R t).1 (roots P L R u).1 t.right.left u.right.left x := by
  have v := h _ (odd_mem P L R (chs P L R t) hx)
  unfold byPlace
  unfold oddPos at v
  cases e : place (Odd P) L x with
  | inl j =>
    rw [e] at v
    exact (odd_header _ _ _).mp ((leaf_left _ _ _ _ _).mp v)
  | inr p =>
    rw [e] at v
    exact (leaf_left _ _ _ _ _).mp ((leaf_right _ _ _ _ _).mp v)

theorem binary_read (h : OpenReads P L R t u) {x} (hx : x ∈ set (Binary P) R (chs P L R t).right.right) :
    byPlace (Binary P) R (roots P L R t).2 (roots P L R u).2 t.right.right u.right.right x := by
  have v := h _ (binary_mem P L R (chs P L R t) hx)
  unfold byPlace
  unfold binaryPos at v
  cases e : place (Binary P) R x with
  | inl j =>
    rw [e] at v
    exact (binary_header _ _ _).mp ((leaf_left _ _ _ _ _).mp v)
  | inr p =>
    rw [e] at v
    exact (leaf_right _ _ _ _ _).mp ((leaf_right _ _ _ _ _).mp v)

theorem agree (hc : SameChallenges t u) (hp : SamePlain (shapes P L R) t u) (hl : OpenReads P L R t u) :
    AggregationVariablePairProtocol.check P L R t = AggregationVariablePairProtocol.check P L R u := by
  obtain ⟨head,oddFront,binaryFront⟩ := control P L R hc hp
  have drawEq : draw P L R t = draw P L R u := by unfold draw; rw [head]
  have countEq : counts P L R t = counts P L R u := by unfold counts; rw [head]
  apply congrArg₂ Bool.and
  · apply AggregationVariablePairFieldReads.check_agree (Odd P) L
    · rw [drawEq,countEq]
    · exact oddFront
    · exact challenges_left (challenges_right hc)
    · exact plains_left (plains_right hp)
    · exact fun _ hx => odd_read P L R t u hl hx
  · apply AggregationVariablePairFieldReads.check_agree (Binary P) R
    · rw [drawEq,countEq]
    · exact binaryFront
    · exact challenges_right (challenges_right hc)
    · exact plains_right (plains_right hp)
    · exact fun _ hx => binary_read P L R t u hl hx

noncomputable abbrev Stream := fun _ : Unit => AggregationVariablePairProtocol.spec P L R
abbrev T := SPTerm.leaf ()

noncomputable def wrap (p : Pos (shapes P L R)) :
    CausalPos (t := T) (comp := fun _ => AggregationVariablePairShape.component P L R) := ⟨.here (),p⟩

theorem wrap_injective : Function.Injective (wrap P L R) := fun _ _ h => congrArg CausalPos.pos h

noncomputable def model : SPIOP (Stream P L R) T Unit where
  comp _ := AggregationVariablePairShape.component P L R
  V _ f := AggregationVariablePairProtocol.check P L R (f (.here ()))
  pos c := (requests P L R (fun i => c ⟨.here (),i⟩)).map (wrap P L R)
  pos_nodup _ := (requests_nodup P L R _).map (wrap_injective P L R)
  reads _ f g hc hp hl := agree P L R (f (.here ())) (g (.here ()))
    (fun i => hc ⟨.here (),i⟩) (hp (.here ())) (fun p h => hl (wrap P L R p)
      (List.mem_map.mpr ⟨p,h,rfl⟩))

theorem verifier (f : FullTr (Stream P L R) T) :
    (model P L R).V () f = AggregationVariablePairProtocol.check P L R (f (.here ())) := rfl

end GordieHowe.Folding.AggregationVariablePairModel
