-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0
module

public import GordieHowe.ProofSystem.Folding.AggregationVerified
public import GordieHowe.ProofSystem.Folding.AggregationVariablePairBudget

@[expose] public section

/-!
# Quantum random-oracle knowledge of the public-query 32-byte aggregate

This theorem applies the quantum compiler to the same protocol and actual
Merkle query schedule as the classical theorem. Its loss includes the
compressed-oracle extraction terms. The 64-byte-field estimates describe
a separate parameter setting.
-/
namespace GordieHowe.Folding.AggregationVariablePairQROM

open IOP SPBCS QROM SwitchChain WalletPairGame AggregationVariablePairProtocol
  AggregationVariablePairFormat AggregationVariablePairBudget AggregationVariablePairKnowledge
open AggregationProtocol (Roots rebase)
open scoped Classical ENNReal NNReal

variable {b m : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (P : Pair A H b m) (L : Schedule A (Odd P)) (R : Schedule H (Binary P))
  (fits : m * 256 < 2^32) {B : ℕ} (x : AggregationContext.Block B)
  (lengths : Option (Fin B → Fin (2^64))) (grant : ℕ)

noncomputable abbrev roundErrors := errLeaf (P := AggregationVariablePairModel.Stream P L R) (j := ())
  (errors P L R)

local notation "F" => config P L R fits x lengths grant
local notation "v" => verifierBudget P L R
section Application
variable {W : Type} [Inhabited W] (decode : Roots A H → W) (rel : Set (Unit × W))
  (recover : ∀ rs, (rebase P rs).Literal → ((),decode rs) ∈ rel)

local notation "E" => AggregationVariablePairCompiled.extractor P L R decode

include recover in
theorem knowledge_of_recovery {SideInfo : Type} {q : ℕ}
    (adv : (F).QROMAdversary (Claim Unit (F).model.NIProof × SideInfo) q) :
    adv.OnlineExtracts ((F).model.toQVerifier (F).queries v) NARG.QROM.compressedSim
      rel (NARG.QROM.compressedExt ((F).model.dbExtractBits E)) 0
      (knowledgeError 32 grant v (q+v) (F).model.senc.digestsPerInput (Merges.none AggregationVariablePairModel.T).nJ
        (maxError (roundErrors P L R))) := by
  obtain ⟨st,h⟩ := AggregationVariablePairCompiled.causal P L R decode rel recover (fits.trans_le (by rw [pGold_eq]; decide))
  change CausalRBRKnowledgeSound rel (AggregationVariablePairModel.model P L R).V E st (roundErrors P L R) at h
  exact (F).model.onlineExtracts_toQVerifier h (verifier_bound P L R fits x lengths grant) adv
end Application

theorem knowledge {SideInfo : Type} {q : ℕ} (adv : (F).QROMAdversary (Claim Unit (F).model.NIProof × SideInfo) q) :
    adv.OnlineExtracts ((F).model.toQVerifier (F).queries v) NARG.QROM.compressedSim
      (AggregationVerified.relation P) (NARG.QROM.compressedExt ((F).model.dbExtractBits
        (AggregationVariablePairCompiled.extractor P L R (AggregationVerified.decode A H)))) 0
      (knowledgeError 32 grant v (q+v) (F).model.senc.digestsPerInput (Merges.none AggregationVariablePairModel.T).nJ
        (maxError (roundErrors P L R))) :=
  knowledge_of_recovery P L R fits x lengths grant (AggregationVerified.decode A H)
    (AggregationVerified.relation P) (AggregationVerified.recover P) adv

end GordieHowe.Folding.AggregationVariablePairQROM
