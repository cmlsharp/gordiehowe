-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.AReduction
public import GordieHowe.ProofSystem.Folding.V2SignedFreshFront

@[expose] public section

/-! The concrete arithmetic-field reduction reads the seed, phase messages,
main transcript prefixes and arithmetic domain. Filling selected binary
columns changes none of these inputs. -/

namespace GordieHowe.Folding.SignedPaymentFreshA

open V2WalletWireSystem V2WalletWireNativeTranscript V2WalletWireBranches
open V2WalletWireSigned V2WalletWireRootSigned V2WalletWireGkrTrace
open SignedPaymentPhasePublic SignedPaymentGkrRows SignedPaymentGkrLogical
open SignedPaymentABatchInputs SignedPaymentABatchTerminal

structure SameInputs (p q : Packet 32) (statement : ByteArray)
    (sys : SystemMeta) : Prop where
  seed : p.seed = q.seed
  phase : p.messages = q.messages
  sectionA : p.domains[0]? = q.domains[0]?
  main : prefixes p statement sys = prefixes q statement sys

variable {p q : Packet 32} {statement : ByteArray} {sys : SystemMeta}
  (h : SameInputs p q statement sys)

include h

theorem rootWeights_eq :
    aRootWeights p statement sys = aRootWeights q statement sys := by
  simp only [aRootWeights, rootBefore, ite_true, joinedSuffix,
    replayBranch, h.sectionA, h.seed, h.main]

theorem phaseDraws_eq : draws p statement sys = draws q statement sys := by
  simp only [draws, drawsOn, h.main, h.seed]

theorem publicInputs_eq : publics p statement sys = publics q statement sys := by
  simp only [publics, phaseDraws_eq h, SignedPaymentPhasePublic.messages, h.phase]

theorem gkrRows_eq : aRows p statement sys = aRows q statement sys := by
  simp only [aRows, readSent, gkrChallengesFromPacket, gkrPointSpecsFromPacket,
    gkrPointSpecs, gkrPoints, ite_true, h.main, h.sectionA, h.seed]

theorem gkr_eq : aGkr p statement sys = aGkr q statement sys := by
  simp only [aGkr, gkrRows_eq h, publicInputs_eq h, rootWeights_eq h]

theorem mac_eq : SignedPaymentAMacAffine.contribution p statement sys =
    SignedPaymentAMacAffine.contribution q statement sys := by
  simp only [SignedPaymentAMacAffine.contribution, phaseDraws_eq h,
    SignedPaymentPhasePublic.messages, h.phase, rootWeights_eq h,
    SignedPaymentAMacAffine.publicPart, SignedPaymentAMacAffine.quotient]

theorem batchCapture_eq : fromPacket p statement sys = fromPacket q statement sys := by
  simp only [fromPacket, h.main, h.sectionA, h.seed]

theorem batchChallenges_eq :
    challenges p statement sys = challenges q statement sys := by
  simp only [challenges, batchCapture_eq h, h.seed]

theorem batchRows_eq : rows p statement sys = rows q statement sys := by
  simp only [rows, row, openingRow, batchChallenges_eq h, batchCapture_eq h,
    sent, h.sectionA, h.seed]

theorem batch_eq : SignedPaymentABatchDense.contribution p statement sys =
    SignedPaymentABatchDense.contribution q statement sys := by
  simp only [SignedPaymentABatchDense.contribution, batchRows_eq h, rootWeights_eq h,
    SignedPaymentABatchDense.dense, batchChallenges_eq h, batchCapture_eq h, h.seed]

theorem logical_eq : SignedPaymentAReduction.logical p statement sys =
    SignedPaymentAReduction.logical q statement sys := by
  simp only [SignedPaymentAReduction.logical, gkr_eq h, mac_eq h, batch_eq h,
    SignedPaymentASignatureAffine.contribution, SignedPaymentARangeNorm.contribution,
    rootWeights_eq h]

theorem reduction_eq (domain : ByteArray) (main : List QROM.Byte) :
    SignedPaymentAReduction.reduction sys (statement, p) domain main =
    SignedPaymentAReduction.reduction sys (statement, q) domain main := by
  simp only [SignedPaymentAReduction.reduction, h.sectionA, h.main, logical_eq h]

theorem preGamma_eq (main : List QROM.Byte) : preGamma p main .A = preGamma q main .A := by
  simp only [preGamma, preGammaSuffix, joinedSuffix, replayBranch,
    ite_true, h.sectionA, h.seed]

theorem prior_eq (rd : SPBCS.CReader GoldilocksExt2) (early : ℕ) (domain : ByteArray) :
    V2SignedOpeningPair.prior 17 sys rd .A early (SignedPaymentAReduction.reduction sys)
      (statement, p) domain =
    V2SignedOpeningPair.prior 17 sys rd .A early (SignedPaymentAReduction.reduction sys)
      (statement, q) domain := by
  simp only [V2SignedOpeningPair.prior, h.main, preGamma_eq h, reduction_eq h, h.seed]

open V2WalletWireSignedRows V2WalletWireOuterRows V2SignedFreshCompletion
open V2WalletWireHLeafPacket V2SignedFreshFront

omit h

set_option maxRecDepth 8192 in
theorem completed_inputs (seed : Fin 32 → QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert) (a : ACert) (base : HCert)
    (sealBytes : Fin 32 → QROM.Byte) (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow SPBCS.Codec.FieldBytes.gf2_128
        nativeBinaryReader flag)
    (statement : ByteArray) (sys : SystemMeta) :
    SameInputs (signedPacket seed phase a base sealBytes)
      (signedPacket seed phase a (completeSelectedH base hidden hhidden nonceBits privateRow)
        sealBytes) statement sys := by
  constructor
  · change seed = seed
    rfl
  · change phase.bytes = phase.bytes
    rfl
  · change some a.section = some a.section
    rfl
  · exact completed_prefixes seed phase a base sealBytes hidden hhidden
      nonceBits privateRow statement sys

/-- Replacing the selected H openings preserves every concrete arithmetic
target and all coefficients, including the GKR, MAC, signature, range and
batched zerocheck contributions. -/
theorem completed_reduction (seed : Fin 32 → QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert) (a : ACert) (base : HCert)
    (sealBytes : Fin 32 → QROM.Byte) (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow SPBCS.Codec.FieldBytes.gf2_128
        nativeBinaryReader flag)
    (statement domain : ByteArray) (sys : SystemMeta) (main : List QROM.Byte) :
    SignedPaymentAReduction.reduction sys
      (statement, signedPacket seed phase a base sealBytes) domain main =
    SignedPaymentAReduction.reduction sys
      (statement, signedPacket seed phase a
        (completeSelectedH base hidden hhidden nonceBits privateRow) sealBytes)
      domain main :=
  reduction_eq (completed_inputs seed phase a base sealBytes hidden hhidden
    nonceBits privateRow statement sys) domain main

end GordieHowe.Folding.SignedPaymentFreshA
