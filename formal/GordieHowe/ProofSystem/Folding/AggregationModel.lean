-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationFieldReads
public import GordieHowe.ProofSystem.Folding.AggregationCompiled

@[expose] public section

/-!
# The sparse IOP for the complete two-field aggregation protocol

One serial component has two trees in the header. The odd and binary
branches each supply the sampled child columns requested by their own
challenge stream. The verifier's decision factors through these reads.
-/

namespace GordieHowe.Folding.AggregationModel

open IOP SPBCS ProtocolSpec WalletPairGame SwitchChain AggregationProtocol AggregationShape
  AggregationPositions AggregationOpeningSchedule AggregationViewAgreement AggregationFieldReads
open scoped Classical

variable {b m : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))
  (t u : AggregationProtocol.Transcript P L R)

noncomputable abbrev chs : (AggregationProtocol.spec P L R).Challenges := fun i => t i.1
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
    AggregationProtocol.check P L R t = AggregationProtocol.check P L R u := by
  obtain ⟨head,oddFront,binaryFront⟩ := control P L R hc hp
  have drawEq : draw P L R t = draw P L R u := by unfold draw; rw [head]
  have countEq : counts P L R t = counts P L R u := by unfold counts; rw [head]
  apply congrArg₂ Bool.and
  · apply AggregationFieldReads.check_agree (Odd P) L
    · rw [drawEq,countEq]
    · exact oddFront
    · exact challenges_left (challenges_right hc)
    · exact plains_left (plains_right hp)
    · exact fun _ hx => odd_read P L R t u hl hx
  · apply AggregationFieldReads.check_agree (Binary P) R
    · rw [drawEq,countEq]
    · exact binaryFront
    · exact challenges_right (challenges_right hc)
    · exact plains_right (plains_right hp)
    · exact fun _ hx => binary_read P L R t u hl hx

noncomputable abbrev Stream := AggregationCompiled.stream P L R
abbrev T := AggregationCompiled.term

noncomputable def wrap (p : Pos (shapes P L R)) :
    CausalPos (t := T) (comp := fun _ => AggregationShape.component P L R) := ⟨.here (),p⟩

theorem wrap_injective : Function.Injective (wrap P L R) := fun _ _ h => congrArg CausalPos.pos h

noncomputable def model : SPIOP (Stream P L R) T Unit where
  comp _ := AggregationShape.component P L R
  V _ f := AggregationProtocol.check P L R (f (.here ()))
  pos c := (requests P L R (fun i => c ⟨.here (),i⟩)).map (wrap P L R)
  pos_nodup _ := (requests_nodup P L R _).map (wrap_injective P L R)
  reads _ f g hc hp hl := agree P L R (f (.here ())) (g (.here ()))
    (fun i => hc ⟨.here (),i⟩) (hp (.here ())) (fun p h => hl (wrap P L R p)
      (List.mem_map.mpr ⟨p,h,rfl⟩))

theorem verifier (f : FullTr (Stream P L R) T) :
    (model P L R).V () f = AggregationProtocol.check P L R (f (.here ())) := rfl

end GordieHowe.Folding.AggregationModel
