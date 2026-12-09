-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.IssuedAggregationGame
public import GordieHowe.ProofSystem.Folding.V2WalletSealReplay

@[expose] public section

/-!
# Issued signed V2 wallet bytes as the two-field output relation

The odd and binary roots use the actual wider challenge fields. The
original field readers, response extensions, canonical Merkle checks,
transcript and final seal run on the recovered proof bytes. The circuit's
local realizations and both pre-gamma reductions are explicit arguments.
-/

namespace GordieHowe.Folding.V2IssuedAggregation

open IssuedAggregationGame IssuedWalletProof VerifierReplay V2SignedOpeningPair
open SwitchChain V2WalletWireNativeTranscript
open scoped Classical ENNReal NNReal

private theorem finish_lift {F K W Statement S : Type} [Field F] [Field K] {n : ℕ} (e : F →+* K)
    (P : Program F W Statement S n) (pub : W × Statement × ByteArray) :
    (LiftedReplay.program e P).finish ((LiftedReplay.program e P).run pub (Fin.last n)) =
      P.finish (P.run pub (Fin.last n)) := by
  rw [LiftedReplay.run_eq]
  rfl

variable {B b m : ℕ} (cap : ℕ) (sys : SystemMeta) (R : Reductions) (xs : Fin B → ByteArray)

noncomputable def sealedPackets (ps : ProofBytes B) : Prop :=
  ∀ i, V2WalletSealReplay.sealOnPacket cap sys R ((),xs i,ps i) = true

theorem accepted_iff (ps : ProofBytes B) :
    Accepted (outerA cap sys R) (outerH cap sys R) (fun _ => ()) xs (sealedPackets cap sys R xs) ps ↔
      PairedWalletReplay.accepts (aProgram cap sys R) (hProgram cap sys R) (joint sys)
        (fun _ => ()) xs ps := by
  constructor
  · rintro ⟨hj,h⟩ i
    refine ⟨(finish_lift _ _ _).symm.trans (h i).1,(finish_lift _ _ _).symm.trans (h i).2,?_⟩
    exact (V2WalletSealReplay.seal_eq cap sys R _).trans (hj i)
  · intro h
    refine ⟨fun i => (V2WalletSealReplay.seal_eq cap sys R _).symm.trans (h i).2.2,fun i => ?_⟩
    exact ⟨(finish_lift _ _ _).trans (h i).1,(finish_lift _ _ _).trans (h i).2.1⟩

variable {OA : Oracle GoldilocksExt4} {OH : Oracle GF2_256} (lanes : VerifierReplay.Layout B b)
  (left : Part (outerA cap sys R) lanes (fun _ => ()) xs (sealedPackets cap sys R xs) OA.code.k m)
  (right : Part (outerH cap sys R) lanes (fun _ => ()) xs (fun _ => True) OH.code.k m)

local notation "C" => circuit (OA := OA) (OH := OH) (outerA cap sys R) (outerH cap sys R)
  lanes (fun _ => ()) xs (sealedPackets cap sys R xs) left right

theorem extraction_probability (s : WalletPairGame.Coins b → WalletBitEquality.Counts m)
    (L : (c : WalletPairGame.Coins b) → (C).AExec c (s c))
    (H : (c : WalletPairGame.Coins b) → SwitchHistory.Full (L c) → (C).HExec c (s c))
    (size : m * 256 < pGold) (δ : ℝ≥0) (ba : ∀ c, (L c).error ≤ δ) (bh : ∀ c hist, (H c hist).error ≤ δ)
    (failure : ¬∃ ps, decoded (OA := OA) (outerA cap sys R) lanes (fun _ => ()) xs
      (sealedPackets cap sys R xs) left = some ps ∧
      PairedWalletReplay.accepts (aProgram cap sys R) (hProgram cap sys R) (joint sys) (fun _ => ()) xs ps) :
    (C).verdict s L H true ≤ (δ : ℝ≥0∞) + WalletPairGame.Pair.challengeError b m :=
  IssuedAggregationGame.extraction_probability (OA := OA) (OH := OH)
    (outerA cap sys R) (outerH cap sys R) lanes (fun _ => ()) xs
    (sealedPackets cap sys R xs) left right s L H size δ ba bh
    (fun ⟨ps,hd,hp⟩ => failure ⟨ps,hd,(accepted_iff cap sys R xs ps).mp hp⟩)

end GordieHowe.Folding.V2IssuedAggregation
