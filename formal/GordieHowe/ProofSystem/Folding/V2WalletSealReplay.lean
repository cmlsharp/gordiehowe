-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedOpeningPair

@[expose] public section

/-!
# Computing the signed V2 join without either projected RS extension

The two response extensions populate the E and H value tables. Neither
changes the authenticated transcript prefix used by the branch's final
Fiat--Shamir close. Thus the native joint seal is an ordinary predicate
of the original public statement and proof bytes. It can be checked once.
-/

namespace GordieHowe.Folding.V2WalletSealReplay

open VerifierReplay PairedWalletReplay V2SignedOpeningPair SPBCS V2WalletWireNativeTranscript

private theorem observer {K W X S T : Type} [Field K] {n : ℕ} (P : Program K W X S n)
    (f : S → T) (stable : ∀ i s v, f (P.resume i s v) = f s) (x : Public W X)
    (i : Fin (n+1)) : f (P.run x i) = f (P.start x) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (stable i _ _).trans ih

variable (cap : ℕ) (sys : SystemMeta) (R : Reductions) (x : Public Unit ByteArray)

theorem a_final (i : Fin 3) :
    ((aProgram cap sys R).run x i >>= branchInput Codec.FieldBytes.goldilocksExt2) =
      ((aProgram cap sys R).start x >>= branchInput Codec.FieldBytes.goldilocksExt2) := by
  apply observer (aProgram cap sys R) (fun z => z >>= branchInput Codec.FieldBytes.goldilocksExt2)
  intro j s v
  cases s with
  | none => rfl
  | some st =>
    by_cases hj : j = 0 <;>
      simp [aProgram, onPacket, V2OpeningReplay.program, hj, branchInput]

theorem h_final (i : Fin 3) :
    ((hProgram cap sys R).run x i >>= branchInput Codec.FieldBytes.gf2_128) =
      ((hProgram cap sys R).start x >>= branchInput Codec.FieldBytes.gf2_128) := by
  apply observer (hProgram cap sys R) (fun z => z >>= branchInput Codec.FieldBytes.gf2_128)
  intro j s v
  cases s with
  | none => rfl
  | some st =>
    by_cases hj : j = 0 <;>
      simp [hProgram, onPacket, V2OpeningReplay.program, hj, branchInput]

noncomputable def sealOnPacket : Bool :=
  joint sys x ((aProgram cap sys R).start x) ((hProgram cap sys R).start x)

theorem seal_eq :
    joint sys x ((aProgram cap sys R).run x (Fin.last 2)) ((hProgram cap sys R).run x (Fin.last 2)) =
      sealOnPacket cap sys R x := by
  unfold sealOnPacket joint
  rw [a_final cap sys R x, h_final cap sys R x]

end GordieHowe.Folding.V2WalletSealReplay
