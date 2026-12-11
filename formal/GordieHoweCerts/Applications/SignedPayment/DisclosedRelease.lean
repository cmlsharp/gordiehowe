-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.Release
public import GordieHowe.ProofSystem.Folding.IssuedPublicReplayPart

@[expose] public section

/-!
# Signed payment aggregation with a disclosed replay record

Fix both disclosed records and their distinct table addresses before the
adversary makes oracle queries. The verifier pins each observed cell, checks
the public replay and uses the two-field protocol for the linear calls.
This instantiates both local circuits in the signed-payment extraction
theorems. The disclosed records are public verifier inputs and must be
charged to any use of this construction. The efficient private-wallet
program in the size projection uses a different circuit.
-/

namespace GordieHowe.Folding.SignedPaymentDisclosedRelease

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.QROM
open AggregationProtocol AggregationFormat AggregationROM V2SignedOpeningPair
open SwitchChain PacketReplayCircuit SignedPaymentRelease
open SwitchLink GKRClaims WalletBitEquality IssuedWalletProof
open scoped Classical ENNReal NNReal

/-- Public values at each observed cell and their distinct physical addresses. -/
structure Records (params : ByteArray) (cap b m : ℕ)
    (OA : Oracle GoldilocksExt4) (OH : Oracle GF2_256) where
  addressA : Observed (outerA cap system (reductions params)) b m ↪ GKRClaims.Coordinate OA.code.k
  addressH : Observed (outerH cap system (reductions params)) b m ↪ GKRClaims.Coordinate OH.code.k
  recordA : Observed (outerA cap system (reductions params)) b m → GoldilocksExt4
  recordH : Observed (outerH cap system (reductions params)) b m → GF2_256

variable {B b m cap : ℕ} {params : ByteArray} {OA : Oracle GoldilocksExt4} {OH : Oracle GF2_256}
  (d : Records params cap b m OA OH) (p : V2IssuedPublic.Public B) (lanes : VerifierReplay.Layout B b)

noncomputable abbrev partA := IssuedPublicReplayPart.part
  (outerA cap system (reductions params)) lanes (fun _ => ()) (V2IssuedPublic.statements p)
  (V2IssuedPublic.allow p cap system (reductions params)) d.addressA d.recordA

noncomputable abbrev partH := IssuedPublicReplayPart.part
  (outerH cap system (reductions params)) lanes (fun _ => ()) (V2IssuedPublic.statements p)
  (fun _ => True) d.addressH d.recordH

noncomputable abbrev protocol := V2IssuedROM.pair (OA := OA) (OH := OH) cap system
  (reductions params) p lanes (partA d p lanes) (partH d p lanes)

noncomputable abbrev decoder := V2IssuedROM.decoder (OA := OA) (OH := OH) cap system
  (reductions params) p lanes (partA d p lanes)

/-- Fill the physical root table at the record's injective addresses. Other
table entries are zero, so a larger root has no additional local witness. -/
noncomputable def realize {T K : Type} [Zero K] {k : ℕ}
    (address : T ↪ Coordinate k) (record : T → K) : Message K k 16 :=
  fun q lane => Function.extend address record (fun _ => 0) (q, lane)

theorem realize_address {T K : Type} [Zero K] {k : ℕ}
    (address : T ↪ Coordinate k) (record : T → K) :
    assignment (realize address record) ∘ address = record := by
  funext z
  exact address.injective.extend_apply record (fun _ => (0 : K)) z

theorem tagged_of_literal {K : Type} [Field K] {k b m : ℕ}
    (C : ProjectedQuadratics.Batch K (Coordinate k) b)
    (loc : Cell m → Coordinate k) (a : Coordinate k → K)
    (h : C.Literal a)
    (hb : (WalletBitClaims.boolean K loc).Holds a) :
    (WalletPairGame.tagged C loc).Literal a :=
  ⟨(QuadraticSystem.holds_and _ _ a).mpr ⟨h.1, hb⟩, h.2⟩

noncomputable def oddAssignment : Message GoldilocksExt4 OA.code.k 16 :=
  realize d.addressA d.recordA

noncomputable def binaryAssignment : Message GF2_256 OH.code.k 16 :=
  realize d.addressH d.recordH

/-- Publicly accepted and published packets realize both local literals at
the record's *same* injective addresses. The two assignments read identical
raw packet bits, independent of their other root-table entries. -/
theorem honest_relation (ps : ProofBytes B) (raw : WalletBitEquality.Bits m)
    (hp : packets B raw = some ps)
    (hrecordA : d.recordA = honest (outerA cap system (reductions params))
      lanes (fun _ => ()) (V2IssuedPublic.statements p) ps raw)
    (hrecordH : d.recordH = honest (outerH cap system (reductions params))
      lanes (fun _ => ()) (V2IssuedPublic.statements p) ps raw)
    (published : V2IssuedPublic.published p ps)
    (accepted : PairedWalletReplay.accepts
      (aProgram cap system (reductions params))
      (hProgram cap system (reductions params)) (joint system)
      (fun _ => ()) (V2IssuedPublic.statements p) ps) :
    ((), oddAssignment d, binaryAssignment d) ∈
      AggregationVerified.relation (protocol d p lanes) := by
  have hacc := (V2IssuedPublic.accepted p cap system (reductions params) ps).mpr
    ⟨published, accepted⟩
  have haAddress : assignment (oddAssignment d) ∘ d.addressA =
      honest (outerA cap system (reductions params)) lanes (fun _ => ())
        (V2IssuedPublic.statements p) ps raw := by
    simpa only [oddAssignment, hrecordA] using realize_address d.addressA d.recordA
  have hhAddress : assignment (binaryAssignment d) ∘ d.addressH =
      honest (outerH cap system (reductions params)) lanes (fun _ => ())
        (V2IssuedPublic.statements p) ps raw := by
    simpa only [binaryAssignment, hrecordH] using realize_address d.addressH d.recordH
  have ha := (IssuedPublicReplayPart.honest_literal_at
    (outerA cap system (reductions params)) lanes (fun _ => ())
    (V2IssuedPublic.statements p) (V2IssuedPublic.allow p cap system (reductions params))
    ps raw hp d.addressA (assignment (oddAssignment d)) haAddress).mpr
      ⟨hacc.1, fun j => (hacc.2 j).1⟩
  have hh := (IssuedPublicReplayPart.honest_literal_at
    (outerH cap system (reductions params)) lanes (fun _ => ())
    (V2IssuedPublic.statements p) (fun _ => True)
    ps raw hp d.addressH (assignment (binaryAssignment d)) hhAddress).mpr
      ⟨trivial, fun j => (hacc.2 j).2⟩
  have hab : WalletBitClaims.bits (fun z => d.addressA (.inl z)) (oddAssignment d) = raw := by
    change valueBits (outerA cap system (reductions params))
      (assignment (oddAssignment d) ∘ d.addressA) = raw
    rw [haAddress]
    exact honest_bits (outerA cap system (reductions params)) lanes (fun _ => ())
      (V2IssuedPublic.statements p) ps raw
  have hhb : WalletBitClaims.bits (fun z => d.addressH (.inl z)) (binaryAssignment d) = raw := by
    change valueBits (outerH cap system (reductions params))
      (assignment (binaryAssignment d) ∘ d.addressH) = raw
    rw [hhAddress]
    exact honest_bits (outerH cap system (reductions params)) lanes (fun _ => ())
      (V2IssuedPublic.statements p) ps raw
  have hboolA : (WalletBitClaims.boolean GoldilocksExt4
      (fun z => d.addressA (.inl z))).Holds (assignment (oddAssignment d)) := by
    intro z
    change Cell m at z
    have hz : assignment (oddAssignment d) (d.addressA (.inl z)) =
        honest (outerA cap system (reductions params)) lanes (fun _ => ())
          (V2IssuedPublic.statements p) ps raw (.inl z) := by
      simpa only [Function.comp_apply] using congrFun haAddress (.inl z)
    simp only [WalletBitClaims.boolean, map_mul, map_sub,
      MvPolynomial.eval_X, map_one]
    rw [hz]
    cases hbit : raw z.1 z.2 <;> simp [PacketReplayCircuit.honest, hbit]
  have hboolH : (WalletBitClaims.boolean GF2_256
      (fun z => d.addressH (.inl z))).Holds (assignment (binaryAssignment d)) := by
    intro z
    change Cell m at z
    have hz : assignment (binaryAssignment d) (d.addressH (.inl z)) =
        honest (outerH cap system (reductions params)) lanes (fun _ => ())
          (V2IssuedPublic.statements p) ps raw (.inl z) := by
      simpa only [Function.comp_apply] using congrFun hhAddress (.inl z)
    simp only [WalletBitClaims.boolean, map_mul, map_sub,
      MvPolynomial.eval_X, map_one]
    rw [hz]
    cases hbit : raw z.1 z.2 <;> simp [PacketReplayCircuit.honest, hbit]
  change (Odd (protocol d p lanes)).Literal (assignment (oddAssignment d)) ∧
    (Binary (protocol d p lanes)).Literal (assignment (binaryAssignment d)) ∧
    WalletBitClaims.bits (protocol d p lanes).aLoc (oddAssignment d) =
      WalletBitClaims.bits (protocol d p lanes).hLoc (binaryAssignment d)
  refine ⟨?_, ?_, ?_⟩
  · change (WalletPairGame.tagged
        (PacketReplayCircuit.batch (outerA cap system (reductions params))
          d.addressA (partA d p lanes).checks)
        (fun z => d.addressA (.inl z))).Literal (assignment (oddAssignment d))
    exact tagged_of_literal _ _ _ (by simpa only [partA, hrecordA] using ha) hboolA
  · change (WalletPairGame.tagged
        (PacketReplayCircuit.batch (outerH cap system (reductions params))
          d.addressH (partH d p lanes).checks)
        (fun z => d.addressH (.inl z))).Literal (assignment (binaryAssignment d))
    exact tagged_of_literal _ _ _ (by simpa only [partH, hrecordH] using hh) hboolH
  · change WalletBitClaims.bits (fun z => d.addressA (.inl z)) (oddAssignment d) =
      WalletBitClaims.bits (fun z => d.addressH (.inl z)) (binaryAssignment d)
    exact hab.trans hhb.symm

/-- Extraction from literal roots checks both signed wallet verifiers, the
joint seal, the public lengths and any published proof identifiers. -/
theorem recover (roots : Roots OA OH) (ok : (rebase (protocol d p lanes) roots).Literal) :
    ((), decoder d p lanes roots) ∈ V2IssuedPublic.payment p cap system (reductions params) :=
  V2IssuedROM.recover cap system (reductions params) p lanes
    (partA d p lanes) (partH d p lanes) roots ok

variable (L : FieldSchedule OA (Odd (protocol d p lanes)))
  (R : FieldSchedule OH (Binary (protocol d p lanes))) (fits : m*256 < 2^32) (grant : ℕ)

local notation "𝒫" => protocol d p lanes
local notation "cfg" => config (protocol d p lanes) L R fits (V2IssuedPublic.header p system fits) p.lengths grant

set_option maxHeartbeats 1000000

/-- The classical bound for the disclosed records and fixed statement order. -/
theorem rom_knowledge (hparams : HCertificate params) {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0
        (maxInput 𝒫 L R fits (V2IssuedPublic.header p system fits) p.lengths))
      (Out 32 grant) (Claim Unit (cfg).model.NIProof) q) :
    let F := cfg
    let v := verifierBudget 𝒫 L R
    Pr[h ← (Query 32 0 0 F.L → Out 32 grant) :
      F.model.Accepts h (adv.output h).stmt (adv.output h).proof (F.queries (adv.output h).stmt) ∧
      (adv.append (F.model.expansion F.queries) v).log h (q+v) ∉
        F.model.extracts (V2IssuedPublic.payment p cap system (reductions params))
          (AggregationCompiled.extractor 𝒫 L R (decoder d p lanes)) (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+v) F.model.senc.digestsPerInput
        (Merges.none AggregationModel.T).nJ (AggregationSecurity.error 𝒫 L R) :=
  SignedPaymentRelease.rom_knowledge params cap p lanes (partA d p lanes) (partH d p lanes)
    L R fits grant hparams adv

/-- Online extraction for the same verifier in the quantum random-oracle
model, retaining the compressed-oracle error and side information. -/
theorem qrom_knowledge (hparams : HCertificate params) {SideInfo : Type} {q : ℕ}
    (adv : (cfg).QROMAdversary (Claim Unit (cfg).model.NIProof × SideInfo) q) :
    let F := cfg
    let v := verifierBudget 𝒫 L R
    adv.OnlineExtracts (F.model.toQVerifier F.queries v) NARG.QROM.compressedSim
      (V2IssuedPublic.payment p cap system (reductions params))
      (NARG.QROM.compressedExt (F.model.dbExtractBits
        (AggregationCompiled.extractor 𝒫 L R (decoder d p lanes)))) 0
      (knowledgeError 32 grant v (q+v) F.model.senc.digestsPerInput
        (Merges.none AggregationModel.T).nJ (maxError (AggregationQROM.roundErrors 𝒫 L R))) :=
  SignedPaymentRelease.qrom_knowledge params cap p lanes (partA d p lanes) (partH d p lanes)
    L R fits grant hparams adv

end GordieHowe.Folding.SignedPaymentDisclosedRelease
