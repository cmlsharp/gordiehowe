-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.FreshAReduction
public import GordieHoweCerts.Applications.SignedPayment.HReduction

@[expose] public section

/-! A binary-domain reduction reads the physical H section up to its
nonce boundary. The two checked sections passed to the reducer may
have different bytes beyond this boundary. -/

namespace GordieHowe.Folding.SignedPaymentFreshH

open V2WalletWireSystem V2WalletWireNativeTranscript V2WalletWireBranches
open V2WalletWireSigned V2WalletWireRootSigned V2WalletWireGkrTrace
open V2SignedOpeningDisclosure V2WalletWireParseRows
open SignedPaymentGkrRows SignedPaymentGkrLogical SignedPaymentHViewInputs
open SignedPaymentHRootTargets

structure SameInputs (p q : Packet 32) (statement : ByteArray) (sys : SystemMeta)
    (xs ys : List QROM.Byte) : Prop extends SignedPaymentFreshA.SameInputs p q statement sys where
  left : p.domains[1]? = some xs
  right : q.domains[1]? = some ys
  length : xs.length = ys.length
  front : xs.take 28496 = ys.take 28496

variable {p q : Packet 32} {statement : ByteArray} {sys : SystemMeta}
  {xs ys : List QROM.Byte} (h : SameInputs p q statement sys xs ys)

include h

theorem slice_eq (offset count : ℕ) (bound : offset + count ≤ 28496) :
    checkedSlice xs offset count = checkedSlice ys offset count :=
  checkedSlice_eq_of_prefix xs ys 28496 offset count bound h.length h.front

theorem messages_eq : V2WalletWireBranches.messages .H xs =
    V2WalletWireBranches.messages .H ys :=
  branch_messages_eq_of_cut .H xs ys h.length h.front

theorem join_eq (main : List QROM.Byte) :
    joinedSuffix p main .H = joinedSuffix q main .H :=
  joinedSuffix_eq_of_reads p q main .H xs ys h.left h.right h.seed (messages_eq h)

theorem preGamma_eq (main : List QROM.Byte) :
    preGamma p main .H = preGamma q main .H :=
  preGamma_eq_of_nonce_cut p q main .H xs ys h.left h.right h.seed h.length h.front

theorem stageBefore_eq : hStageBefore p statement sys = hStageBefore q statement sys := by
  simp only [hStageBefore, h.main, join_eq h]

theorem stageWeights_eq :
    hStageWeights p statement sys = hStageWeights q statement sys := by
  simp only [hStageWeights, stageBefore_eq h, h.seed]

theorem rootBefore_eq :
    rootBefore p statement sys .H = rootBefore q statement sys .H := by
  simp [rootBefore, h.left, h.right, slice_eq h 6400 256 (by decide),
    stageBefore_eq h, h.seed]

theorem rootWeights_eq :
    hRootWeights p statement sys = hRootWeights q statement sys := by
  simp only [hRootWeights, rootBefore_eq h, h.seed]

theorem frobenius_eq :
    hFrobeniusDeltas p statement sys = hFrobeniusDeltas q statement sys := by
  simp only [hFrobeniusDeltas, hBeforeFrobenius, h.main, preGamma_eq h, h.seed]

theorem gkrRows_eq : hRows p statement sys = hRows q statement sys := by
  simp only [hRows, readSent, gkrChallengesFromPacket, gkrPointSpecsFromPacket,
    gkrPointSpecs, gkrPoints, reduceCtorEq, ite_false, h.main, h.left, h.right,
    bind, Option.bind_some, messages_eq h, h.seed]

theorem gkr_eq : hGkr p statement sys = hGkr q statement sys := by
  simp only [hGkr, gkrRows_eq h, rootWeights_eq h]

theorem gkrTarget_eq : hInputStageTarget p statement sys = hInputStageTarget q statement sys := by
  simp only [hInputStageTarget, gkrRows_eq h, SignedPaymentFreshA.publicInputs_eq h.toSameInputs,
    stageWeights_eq h, rootWeights_eq h]

theorem capture_eq : capturedFromPacket p statement sys = capturedFromPacket q statement sys := by
  simp [capturedFromPacket, h.main, h.left, h.right, messages_eq h, h.seed]

theorem inputs_eq : inputs p statement sys = inputs q statement sys := by
  simp only [inputs, capture_eq h]

theorem batchSent_eq : SignedPaymentHBatchSkip.sent p = SignedPaymentHBatchSkip.sent q := by
  simp [SignedPaymentHBatchSkip.sent, h.left, h.right, messages_eq h]

theorem terminal_eq : SignedPaymentHBatchSkip.terminalRow p statement sys =
    SignedPaymentHBatchSkip.terminalRow q statement sys := by
  simp only [SignedPaymentHBatchSkip.terminalRow, batchSent_eq h, capture_eq h,
    SignedPaymentHBatchSkip.crossPoint, h.seed]

theorem batch_eq (params : ByteArray) : SignedPaymentHBatchRows.rows params p statement sys =
    SignedPaymentHBatchRows.rows params q statement sys := by
  simp only [SignedPaymentHBatchRows.rows, terminal_eq h, SignedPaymentHBatchRows.openingRow,
    SignedPaymentHBatchBitPhase.opening, batchSent_eq h, capture_eq h,
    SignedPaymentHBatchSkip.crossPoint, h.seed, SignedPaymentHViewPublics.constant, inputs_eq h]

theorem affine_eq : SignedPaymentHAffinePacket.contribution p statement sys =
    SignedPaymentHAffinePacket.contribution q statement sys := by
  simp only [SignedPaymentHAffinePacket.contribution, stageWeights_eq h, rootWeights_eq h]

theorem readFields_eq (offset count : Nat) (bound : offset + 16 * count ≤ 28496) :
    readFields p offset count = readFields q offset count := by
  simp [readFields, h.left, h.right, slice_eq h offset (16 * count) bound]

theorem targets_eq (params : ByteArray) :
    targets params p statement sys = targets params q statement sys := by
  simp only [targets, rootTarget, gkr_eq h, gkrTarget_eq h, affine_eq h, batch_eq h,
    stageWeights_eq h, rootWeights_eq h, stageMeasurement, rootMeasurement,
    frobeniusResponse, readFields_eq h 6400 16 (by decide),
    readFields_eq h 6672 8 (by decide), readFields_eq h 6656 1 (by decide)]

theorem coefficients_eq (params : ByteArray) :
    SignedPaymentHReduction.logicalCoefficients params p statement sys =
      SignedPaymentHReduction.logicalCoefficients params q statement sys := by
  simp only [SignedPaymentHReduction.logicalCoefficients, SignedPaymentHBitStagePacket.gkrEqContribution,
    gkr_eq h, gkrRows_eq h, SignedPaymentFreshA.publicInputs_eq h.toSameInputs, affine_eq h,
    batch_eq h, stageWeights_eq h, rootWeights_eq h]

/-- Each reducer checks that its physical argument is its own parsed H
section. All eleven targets and the accumulation functions still agree. -/
theorem reduction_eq (params : ByteArray) (main : List QROM.Byte) :
    SignedPaymentHReduction.reduction params sys (statement, p) (proofOfList xs) main =
    SignedPaymentHReduction.reduction params sys (statement, q) (proofOfList ys) main := by
  have hx : (xs != xs) = false := by simp
  have hy : (ys != ys) = false := by simp
  simp only [SignedPaymentHReduction.reduction, h.left, h.right, proofOfList_bytes,
    bind, Option.bind_some, hx, hy, Bool.false_eq_true, ite_false,
    h.main, targets_eq h, coefficients_eq h, SignedPaymentHProductFromPacket.part,
    inputs_eq h, stageWeights_eq h, rootWeights_eq h, frobenius_eq h]

theorem prior_eq (params : ByteArray) (rd : SPBCS.CReader GF2_128) (early : ℕ) :
    V2SignedOpeningPair.prior 29 sys rd .H early (SignedPaymentHReduction.reduction params sys)
      (statement, p) (proofOfList xs) =
    V2SignedOpeningPair.prior 29 sys rd .H early (SignedPaymentHReduction.reduction params sys)
      (statement, q) (proofOfList ys) := by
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
    let fresh := completeSelectedH base hidden hhidden nonceBits privateRow
    SameInputs (signedPacket seed phase a base sealBytes) (signedPacket seed phase a fresh sealBytes)
      statement sys base.section fresh.section := by
  dsimp only
  constructor
  · exact SignedPaymentFreshA.completed_inputs seed phase a base sealBytes hidden hhidden
      nonceBits privateRow statement sys
  · rfl
  · rfl
  · exact (completed_h_length base hidden hhidden nonceBits privateRow).symm
  · exact (completed_h_nonce_cut base hidden hhidden nonceBits privateRow).symm

theorem completed_reduction (seed : Fin 32 → QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert) (a : ACert) (base : HCert)
    (sealBytes : Fin 32 → QROM.Byte) (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow SPBCS.Codec.FieldBytes.gf2_128
        nativeBinaryReader flag)
    (params statement : ByteArray) (sys : SystemMeta) (main : List QROM.Byte) :
    let fresh := completeSelectedH base hidden hhidden nonceBits privateRow
    SignedPaymentHReduction.reduction params sys
      (statement, signedPacket seed phase a base sealBytes) (proofOfList base.section) main =
    SignedPaymentHReduction.reduction params sys
      (statement, signedPacket seed phase a fresh sealBytes) (proofOfList fresh.section) main :=
  reduction_eq (completed_inputs seed phase a base sealBytes hidden hhidden nonceBits privateRow
    statement sys) params main

end GordieHowe.Folding.SignedPaymentFreshH
