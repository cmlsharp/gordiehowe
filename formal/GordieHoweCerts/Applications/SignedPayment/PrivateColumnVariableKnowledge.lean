-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnKnowledge
public import GordieHowe.ProofSystem.Folding.AggregationVariablePairQROM

@[expose] public section

/-! Signed private-column extraction with public per-stage query counts. -/
namespace GordieHowe.Folding.SignedPaymentPrivateColumnVariableKnowledge

open IOP SPBCS QROM SwitchChain WalletPairGame
  AggregationVariablePairProtocol AggregationVariablePairBudget
  AggregateNativeScheme
open AggregationProtocol (rebase)
open SignedPaymentPrivateColumnKnowledge
open SignedPaymentPrivateColumnContext
open scoped Classical ENNReal NNReal

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} {b m : ℕ}
  (L : Branch A b m) (R : Branch H b m)

/-- Change only the public number of sampled columns at each stage of the
actual signed-payment arithmetic branch. The source circuit and GKR input
forms are inherited from the issued branch. -/
noncomputable def arithmeticSchedule
    (q : Fin (oddSchedule L R).depth → ℕ)
    (hq : ∀ s, q s ≤ (oddSchedule L R).shapes.nodeN A.n ⟨s.val, by omega⟩) :
    Schedule A (Odd (pair L R)) where
  toFieldSchedule := oddSchedule L R
  q := q
  qBound := hq

/-- The corresponding public schedule for the issued binary branch. -/
noncomputable def binarySchedule
    (q : Fin (AggregateNativeScheme.binarySchedule L R).depth → ℕ)
    (hq : ∀ s, q s ≤ (AggregateNativeScheme.binarySchedule L R).shapes.nodeN H.n
      ⟨s.val, by omega⟩) :
    Schedule H (Binary (pair L R)) where
  toFieldSchedule := AggregateNativeScheme.binarySchedule L R
  q := q
  qBound := hq

theorem arithmeticSchedule_base
    (q : Fin (oddSchedule L R).depth → ℕ)
    (hq : ∀ s, q s ≤ (oddSchedule L R).shapes.nodeN A.n ⟨s.val, by omega⟩) :
    (arithmeticSchedule L R q hq).toFieldSchedule = oddSchedule L R := rfl

theorem binarySchedule_base
    (q : Fin (AggregateNativeScheme.binarySchedule L R).depth → ℕ)
    (hq : ∀ s, q s ≤ (AggregateNativeScheme.binarySchedule L R).shapes.nodeN H.n
      ⟨s.val, by omega⟩) :
    (binarySchedule L R q hq).toFieldSchedule =
      AggregateNativeScheme.binarySchedule L R := rfl

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} {B b m : ℕ}
  (L : Branch A b m) (R : Branch H b m)
  (lanes : Fin B → Lane R) (p : Public B)
  (cap : ℕ) (params : ByteArray)
  (VL : Schedule A (Odd (pair L R)))
  (VR : Schedule H (Binary (pair L R)))
  (fits : m * 256 < 2^32) (grant : ℕ)

local notation "sys" => SignedPaymentRelease.system
local notation "xs" => V2IssuedPublic.statements (inputs p)
local notation "P" => pair L R
local notation "rel" => V2IssuedPublic.payment (inputs p) cap sys
  (SignedPaymentRelease.reductions params)
local notation "read" => SignedPaymentPrivateColumnKnowledge.decode
  (A := A) R lanes
local notation "block" => header p sys fits
local notation "F" => AggregationVariablePairBudget.config P VL VR fits block none grant
local notation "budget" => AggregationVariablePairBudget.verifierBudget P VL VR
local notation "ext" => AggregationVariablePairCompiled.extractor P VL VR read

include lanes p cap params in
theorem knowledge_rom
    (cert : ∀ j, Checked (lanes j) cap sys params (xs j)) {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0 (F).L) (Out 32 grant)
      (Claim Unit (F).model.NIProof) q) :
    Pr[h ← (Query 32 0 0 (F).L → Out 32 grant) :
      (F).model.Accepts h (adv.output h).stmt (adv.output h).proof
        ((F).queries (adv.output h).stmt) ∧
      (adv.append ((F).model.expansion (F).queries) budget).log h (q+budget) ∉
        (F).model.extracts rel ext (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+budget) (F).model.senc.digestsPerInput
        (Merges.none AggregationVariablePairModel.T).nJ
        (AggregationVariablePairBudget.maxRound P VL VR) :=
  AggregationVariablePairBudget.knowledge P VL VR fits block none grant read rel
    (SignedPaymentPrivateColumnKnowledge.recover L R lanes p cap params cert)
    (fits.trans_le (by rw [pGold_eq]; decide)) adv

include lanes p cap params in
theorem knowledge_qrom
    (cert : ∀ j, Checked (lanes j) cap sys params (xs j))
    {SideInfo : Type} {q : ℕ}
    (adv : (F).QROMAdversary (Claim Unit (F).model.NIProof × SideInfo) q) :
    adv.OnlineExtracts ((F).model.toQVerifier (F).queries budget)
      NARG.QROM.compressedSim rel
      (NARG.QROM.compressedExt ((F).model.dbExtractBits ext)) 0
      (knowledgeError 32 grant budget (q+budget)
        (F).model.senc.digestsPerInput (Merges.none AggregationVariablePairModel.T).nJ
        (maxError (AggregationVariablePairQROM.roundErrors P VL VR))) :=
  AggregationVariablePairQROM.knowledge_of_recovery P VL VR fits block none grant
    read rel (SignedPaymentPrivateColumnKnowledge.recover L R lanes p cap params cert) adv

end GordieHowe.Folding.SignedPaymentPrivateColumnVariableKnowledge
