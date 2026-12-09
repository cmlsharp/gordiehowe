-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.Reductions
public import GordieHowe.ProofSystem.Folding.V2IssuedAggregation
public import GordieHowe.ProofSystem.Folding.IssuedAggregationKnowledge
public import GordieHowe.ProofSystem.Folding.V2IssuedROM
public import GordieHowe.ProofSystem.Folding.V2IssuedQROM

@[expose] public section

/-!
# Signed V2 ROM/QROM reduction boundary

The 96-byte system record is the native compiled signed-payment profile:
two circuit IDs in A,H order and the system digest. The H ViewMap bytes
remain an explicit public certificate input and are checked by their
SHA-256 digest inside `certifiedMap`. The theorems below instantiate the
existing fixed-tape and round-by-round extraction bounds with the concrete
A/H reductions. The outer local circuit `Part` obligations remain explicit
hypotheses; a QROM lift uses the resulting causal RBR knowledge statement.
-/

namespace GordieHowe.Folding.SignedPaymentRelease

open GordieHowe GordieHowe.QROM GordieHowe.IOP
open SPBCS QROM AggregationFormat AggregationROM
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2SignedOpeningPair
open GordieHowe.Folding.SignedPaymentReductions
open GordieHowe.Folding.SignedPaymentHProductFromPacket
open GordieHowe.Folding.IssuedWalletProof
open GordieHowe.Folding.IssuedAggregationGame
open GordieHowe.Folding.WalletPairGame
open GordieHowe.Folding.V2IssuedAggregation
open GordieHowe.Folding.VerifierReplay
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.AggregationFieldProtocol
open GordieHowe.Folding.AggregationProtocol
open GordieHowe.Folding.AggregationKnowledge
open scoped Classical ENNReal NNReal

def systemBytes : ByteArray := ByteArray.mk #[
  0x9a,0x54,0x0a,0xb4,0xd6,0x99,0x91,0x39,0x4b,0x5f,0x35,0xb3,0x33,0x00,0x36,0x19,
  0x55,0x85,0x53,0xd6,0x08,0xbe,0xe6,0x7f,0xad,0xcd,0xa4,0x80,0x06,0xf4,0x4c,0xcf,
  0x16,0x60,0xd8,0x0b,0x86,0x7a,0xaa,0x94,0xbb,0xb5,0x2e,0x5a,0x15,0x30,0xb2,0x89,
  0xed,0xa5,0xfb,0x50,0x1d,0x51,0xa2,0xd8,0x0b,0xa4,0x8c,0x3a,0x81,0xc1,0x32,0x71,
  0xd8,0x81,0x67,0x41,0xdd,0x20,0x04,0x88,0x24,0x7b,0xa3,0x00,0x28,0x3b,0x48,0xbc,
  0xc3,0x86,0xc9,0x41,0x36,0x55,0x3d,0x57,0x77,0x39,0x94,0xa8,0xf4,0xa3,0xc7,0x1d]

def system : SystemMeta :=
  (readSystemMeta systemBytes).getD ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem system_checked : readSystemMeta systemBytes = some system := by
  have h : (readSystemMeta systemBytes).isSome = true := by decide +kernel
  cases hs : readSystemMeta systemBytes with
  | none => simp [hs] at h
  | some x => simp [system, hs]

def HCertificate (params : ByteArray) : Prop :=
  (certifiedMap params).isSome = true

/-- An accepted H certificate has the fixed compiled ViewMap digest. -/
theorem HCertificate.digest (params : ByteArray) (h : HCertificate params) :
    List.ofFn (V2WalletHash.SHA256.digest
      (params.data.toList.map UInt8.toFin)) = paramsDigest := by
  simp only [HCertificate, certifiedMap] at h
  split at h
  · simp at h
  · rename_i hguard
    simpa using hguard

noncomputable def reductions (params : ByteArray) : Reductions :=
  concrete params system

theorem fixed_tape_rejection (params : ByteArray) (_hparams : HCertificate params)
    (cap : ℕ) (lanes : VerifierReplay.Layout 256 8)
    (xs : Fin 256 → ByteArray) (bytes : ProofBytes 256)
    (a : Fin 256 → (outerA cap system (reductions params)).Tape)
    (h : Fin 256 → (outerH cap system (reductions params)).Tape)
    (rej : ¬ PairedWalletReplay.accepts
      (aProgram cap system (reductions params))
      (hProgram cap system (reductions params))
      (joint system) (fun _ => ()) xs bytes) :
    (Finset.univ.filter (PairedWalletReplay.projected
      (outerA cap system (reductions params))
      (outerH cap system (reductions params))
      (PairedWalletReplay.joinSome (joint system)) lanes (by decide)
      (fun _ => ()) xs bytes a h)).card * 2^255 ≤
      8 * (Fintype.card GoldilocksExt4 ^ 8 * Fintype.card GF2_256 ^ 8) := by
  exact V2SignedOpeningPair.rejected_count cap system (reductions params)
    lanes xs bytes a h rej

variable {B b m : ℕ} {OA : Oracle GoldilocksExt4} {OH : Oracle GF2_256}
  (params : ByteArray) (cap : ℕ)
  (lanes : VerifierReplay.Layout B b) (xs : Fin B → ByteArray)
  (left : Part (outerA cap system (reductions params)) lanes (fun _ => ()) xs
    (sealedPackets cap system (reductions params) xs) OA.code.k m)
  (right : Part (outerH cap system (reductions params)) lanes (fun _ => ()) xs
    (fun _ => True) OH.code.k m)

local notation "C" => circuit (OA := OA) (OH := OH)
  (outerA cap system (reductions params))
  (outerH cap system (reductions params)) lanes (fun _ => ()) xs
  (sealedPackets cap system (reductions params) xs) left right

/-- The concrete A/H reductions feed the existing physical two-field
extraction bound. `left` and `right` are precisely the still-required
outer local circuit Parts; they are fixed before the verifier coins. -/
theorem extraction_probability (_hparams : HCertificate params)
    (s : WalletPairGame.Coins b → WalletBitEquality.Counts m)
    (L : (c : WalletPairGame.Coins b) → (C).AExec c (s c))
    (H : (c : WalletPairGame.Coins b) → SwitchHistory.Full (L c) →
      (C).HExec c (s c))
    (size : m * 256 < pGold) (δ : ℝ≥0)
    (ba : ∀ c, (L c).error ≤ δ)
    (bh : ∀ c hist, (H c hist).error ≤ δ)
    (failure : ¬∃ ps, decoded (OA := OA)
      (outerA cap system (reductions params)) lanes (fun _ => ()) xs
      (sealedPackets cap system (reductions params) xs) left = some ps ∧
      PairedWalletReplay.accepts (aProgram cap system (reductions params))
        (hProgram cap system (reductions params)) (joint system)
        (fun _ => ()) xs ps) :
    (C).verdict s L H true ≤
      (δ : ℝ≥0∞) + WalletPairGame.Pair.challengeError b m := by
  exact V2IssuedAggregation.extraction_probability cap system
    (reductions params) xs lanes left right s L H size δ ba bh failure

/-- The same concrete opening relation enters the causal round-by-round
knowledge theorem that the generic ROM/QROM transformations consume.
Its local `Part`s, oracle schedules and arithmetic bounds remain visible. -/
theorem round_by_round (_hparams : HCertificate params)
    (L : FieldSchedule OA (Odd (C)))
    (R : FieldSchedule OH (Binary (C)))
    (lb : Bounds (Odd (C)) L 256)
    (hb : Bounds (Binary (C)) R 1)
    (size : m*256 < pGold) :
    ∃ st : KnowledgeStateFunction
      (fun _ : Unit => AggregationProtocol.check (C) L R),
      RBRKnowledgeSound
        (IssuedAggregationKnowledge.relation
          (outerA cap system (reductions params))
          (outerH cap system (reductions params))
          (fun _ => ()) xs
          (sealedPackets cap system (reductions params) xs))
        (fun _ => AggregationProtocol.check (C) L R)
        (AggregationHeaderPhase.extractor (b := b) (m := m)
          (IssuedAggregationKnowledge.extract
            (outerA cap system (reductions params)) lanes (fun _ => ()) xs
            (sealedPackets cap system (reductions params) xs) left)).appendLeft
        st (AggregationKnowledge.errors (C) L R lb hb) := by
  exact IssuedAggregationKnowledge.round_by_round
    (outerA cap system (reductions params))
    (outerH cap system (reductions params)) lanes (fun _ => ()) xs
    (sealedPackets cap system (reductions params) xs)
    left right L R lb hb size

section PublicPayment

variable {B' b' m' : ℕ} (params' : ByteArray)
  (cap' : ℕ) (p : V2IssuedPublic.Public B')
  {OA' : Oracle GoldilocksExt4} {OH' : Oracle GF2_256}
  (lanes' : VerifierReplay.Layout B' b')
  (left' : Part (outerA cap' system (reductions params')) lanes' (fun _ => ())
    (V2IssuedPublic.statements p)
    (V2IssuedPublic.allow p cap' system (reductions params')) OA'.code.k m')
  (right' : Part (outerH cap' system (reductions params')) lanes' (fun _ => ())
    (V2IssuedPublic.statements p) (fun _ => True) OH'.code.k m')
  (L' : FieldSchedule OA' (Odd (V2IssuedROM.pair cap' system (reductions params')
    p lanes' left' right')))
  (R' : FieldSchedule OH' (Binary (V2IssuedROM.pair cap' system (reductions params')
    p lanes' left' right')))
  (fits' : m'*256 < 2^32) (grant' : ℕ)

/-- Classical ROM knowledge for the pinned native system and concrete A/H
reductions. The two outer `Part`s are still explicit premises. -/
theorem rom_knowledge (_hparams' : HCertificate params') {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0
      (maxInput
        (V2IssuedROM.pair cap' system (reductions params') p lanes' left' right')
        L' R' fits' (V2IssuedPublic.header p system fits') p.lengths))
      (Out 32 grant')
      (Claim Unit
        (config
          (V2IssuedROM.pair cap' system (reductions params') p lanes' left' right')
          L' R' fits' (V2IssuedPublic.header p system fits') p.lengths grant').model.NIProof) q) :
    let P := V2IssuedROM.pair cap' system (reductions params') p lanes' left' right'
    let F := config P L' R' fits' (V2IssuedPublic.header p system fits') p.lengths grant'
    let v := AggregationROM.verifierBudget P L' R'
    Pr[h ← (Query 32 0 0 F.L → Out 32 grant') :
      F.model.Accepts h (adv.output h).stmt (adv.output h).proof
        (F.queries (adv.output h).stmt) ∧
      (adv.append (F.model.expansion F.queries) v).log h (q+v) ∉
        F.model.extracts (V2IssuedPublic.payment p cap' system (reductions params'))
          (AggregationCompiled.extractor P L' R'
            (V2IssuedROM.decoder cap' system (reductions params') p lanes' left'))
          (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+v) F.model.senc.digestsPerInput
        (Merges.none AggregationModel.T).nJ (AggregationSecurity.error P L' R') :=
  V2IssuedROM.knowledge cap' system (reductions params') p lanes' left' right'
    L' R' fits' grant' adv

/-- Quantum online extraction for the same issued-wallet relation and
concrete reductions. The compressed-oracle loss is inherited verbatim. -/
theorem qrom_knowledge (_hparams' : HCertificate params') {SideInfo : Type} {q : ℕ}
    (adv : (config
      (V2IssuedROM.pair cap' system (reductions params') p lanes' left' right')
      L' R' fits' (V2IssuedPublic.header p system fits') p.lengths grant').QROMAdversary
      (Claim Unit (config
        (V2IssuedROM.pair cap' system (reductions params') p lanes' left' right')
        L' R' fits' (V2IssuedPublic.header p system fits') p.lengths grant').model.NIProof ×
        SideInfo) q) :
    let P := V2IssuedROM.pair cap' system (reductions params') p lanes' left' right'
    let F := config P L' R' fits' (V2IssuedPublic.header p system fits') p.lengths grant'
    let v := AggregationROM.verifierBudget P L' R'
    adv.OnlineExtracts (F.model.toQVerifier F.queries v) NARG.QROM.compressedSim
      (V2IssuedPublic.payment p cap' system (reductions params'))
      (NARG.QROM.compressedExt (F.model.dbExtractBits
        (AggregationCompiled.extractor P L' R'
          (V2IssuedROM.decoder cap' system (reductions params') p lanes' left')))) 0
      (knowledgeError 32 grant' v (q+v) F.model.senc.digestsPerInput
        (Merges.none AggregationModel.T).nJ
        (maxError (AggregationQROM.roundErrors P L' R'))) :=
  V2IssuedQROM.knowledge cap' system (reductions params') p lanes' left' right'
    L' R' fits' grant' adv

end PublicPayment

end GordieHowe.Folding.SignedPaymentRelease
