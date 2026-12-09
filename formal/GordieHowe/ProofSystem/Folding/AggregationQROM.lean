-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0
module

public import GordieHowe.ProofSystem.Folding.AggregationVerified

@[expose] public section

/-!
# Quantum random-oracle knowledge of the fixed 32-byte aggregate

This theorem applies the quantum compiler to the same protocol and actual
Merkle query schedule as the classical theorem. Its loss includes the
compressed-oracle extraction terms. The 64-byte-field estimates describe
a separate parameter setting.
-/
namespace GordieHowe.Folding.AggregationQROM

open IOP SPBCS QROM SwitchChain WalletPairGame AggregationProtocol
  AggregationFormat AggregationROM AggregationKnowledge
open scoped Classical ENNReal NNReal

variable {b m : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (P : Pair A H b m) (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))
  (fits : m * 256 < 2^32) {B : ℕ} (x : AggregationContext.Block B)
  (lengths : Option (Fin B → Fin (2^64))) (grant : ℕ)

noncomputable abbrev roundErrors := errLeaf (P := AggregationModel.Stream P L R) (j := ())
  (errors P L R (AggregationSecurity.bounds (Odd P) L 256) (AggregationSecurity.bounds (Binary P) R 1))

local notation "F" => config P L R fits x lengths grant
local notation "v" => verifierBudget P L R
section Application
variable {W : Type} [Inhabited W] (decode : Roots A H → W) (rel : Set (Unit × W))
  (recover : ∀ rs, (rebase P rs).Literal → ((),decode rs) ∈ rel)

local notation "E" => AggregationCompiled.extractor P L R decode

include recover in
theorem knowledge_of_recovery {SideInfo : Type} {q : ℕ}
    (adv : (F).QROMAdversary (Claim Unit (F).model.NIProof × SideInfo) q) :
    adv.OnlineExtracts ((F).model.toQVerifier (F).queries v) NARG.QROM.compressedSim
      rel (NARG.QROM.compressedExt ((F).model.dbExtractBits E)) 0
      (knowledgeError 32 grant v (q+v) (F).model.senc.digestsPerInput (Merges.none AggregationModel.T).nJ
        (maxError (roundErrors P L R))) := by
  obtain ⟨st,h⟩ := AggregationCompiled.causal P L R (AggregationSecurity.bounds (Odd P) L 256)
    (AggregationSecurity.bounds (Binary P) R 1) decode rel recover (fits.trans_le (by rw [pGold_eq]; decide))
  change CausalRBRKnowledgeSound rel (AggregationModel.model P L R).V E st (roundErrors P L R) at h
  exact (F).model.onlineExtracts_toQVerifier h (verifier_bound P L R fits x lengths grant) adv
end Application

theorem knowledge {SideInfo : Type} {q : ℕ} (adv : (F).QROMAdversary (Claim Unit (F).model.NIProof × SideInfo) q) :
    adv.OnlineExtracts ((F).model.toQVerifier (F).queries v) NARG.QROM.compressedSim
      (AggregationVerified.relation P) (NARG.QROM.compressedExt ((F).model.dbExtractBits
        (AggregationCompiled.extractor P L R (AggregationVerified.decode A H)))) 0
      (knowledgeError 32 grant v (q+v) (F).model.senc.digestsPerInput (Merges.none AggregationModel.T).nJ
        (maxError (roundErrors P L R))) :=
  knowledge_of_recovery P L R fits x lengths grant (AggregationVerified.decode A H)
    (AggregationVerified.relation P) (AggregationVerified.recover P) adv

end GordieHowe.Folding.AggregationQROM
