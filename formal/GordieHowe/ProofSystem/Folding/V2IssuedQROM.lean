-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0
module

public import GordieHowe.ProofSystem.Folding.V2IssuedROM
public import GordieHowe.ProofSystem.Folding.AggregationQROM

@[expose] public section

/-! The decoded issued-wallet relation at the 32-byte aggregate's quantum
compiler loss. The two local circuit realizations and the pre-opening wallet
reductions have the same types as in the classical application. -/
namespace GordieHowe.Folding.V2IssuedQROM

open IOP SPBCS QROM SwitchChain VerifierReplay IssuedWalletProof IssuedAggregationGame
  V2SignedOpeningPair V2WalletWireNativeTranscript V2IssuedAggregation V2IssuedROM
  AggregationProtocol AggregationKnowledge AggregationROM
open scoped Classical ENNReal NNReal

variable {B b m : ℕ} (cap : ℕ) (sys : SystemMeta) (D : Reductions) (p : V2IssuedPublic.Public B)
  {OA : Oracle GoldilocksExt4} {OH : Oracle GF2_256} (lanes : VerifierReplay.Layout B b)
  (left : Part (outerA cap sys D) lanes (fun _ => ()) (V2IssuedPublic.statements p)
    (V2IssuedPublic.allow p cap sys D) OA.code.k m)
  (right : Part (outerH cap sys D) lanes (fun _ => ()) (V2IssuedPublic.statements p)
    (fun _ => True) OH.code.k m)

local notation "𝒫" => pair (OA := OA) (OH := OH) cap sys D p lanes left right

variable (L : FieldSchedule OA (Odd (pair (OA := OA) (OH := OH) cap sys D p lanes left right)))
  (R : FieldSchedule OH (Binary (pair (OA := OA) (OH := OH) cap sys D p lanes left right)))
  (fits : m*256 < 2^32) (grant : ℕ)

local notation "F" => config 𝒫 L R fits (V2IssuedPublic.header p sys fits) p.lengths grant
local notation "v" => verifierBudget 𝒫 L R

theorem knowledge {SideInfo : Type} {q : ℕ} (adv : (F).QROMAdversary (Claim Unit (F).model.NIProof × SideInfo) q) :
    adv.OnlineExtracts ((F).model.toQVerifier (F).queries v) NARG.QROM.compressedSim
      (V2IssuedPublic.payment p cap sys D) (NARG.QROM.compressedExt ((F).model.dbExtractBits
        (AggregationCompiled.extractor 𝒫 L R (decoder (OA := OA) (OH := OH) cap sys D p lanes left)))) 0
      (knowledgeError 32 grant v (q+v) (F).model.senc.digestsPerInput (Merges.none AggregationModel.T).nJ
        (maxError (AggregationQROM.roundErrors 𝒫 L R))) :=
  AggregationQROM.knowledge_of_recovery 𝒫 L R fits (V2IssuedPublic.header p sys fits) p.lengths grant
    (decoder (OA := OA) (OH := OH) cap sys D p lanes left) (V2IssuedPublic.payment p cap sys D)
    (recover cap sys D p lanes left right) adv

end GordieHowe.Folding.V2IssuedQROM
