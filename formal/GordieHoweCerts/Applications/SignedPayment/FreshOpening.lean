-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.FreshHReduction
public import GordieHoweCerts.Applications.SignedPayment.Reductions
public import GordieHowe.ProofSystem.Folding.V2OpeningReplayState
public import GordieHowe.ProofSystem.Folding.V2SignedFreshReplay

@[expose] public section

/-! Native execution on the reconstructed payment proof. Both branches take
the same serialized wallet as input and use the concrete signed reductions. -/

namespace GordieHowe.Folding.SignedPaymentFreshOpening

open GordieHowe.SPBCS GordieHowe.QROM
open V2WalletWireNativeTranscript V2WalletWireSigned V2WalletWireSignedRows
open V2WalletWireOuter V2WalletWireParseRows V2SignedOpeningPair
open V2WalletWireHLeafPacket V2SignedFreshCompletion V2WalletHash
open V2ResponseReplay V2OpeningEquations

/-- Public typed wallet sections and the private rows recovered for its
selected H queries. The compiled system and the payment statement remain
parameters of the verifier. -/
structure Completion where
  seed : Fin 32 → QROM.Byte
  phase : V2WalletWirePhaseRows.PhaseCert
  a : ACert
  base : HCert
  sealBytes : Fin 32 → QROM.Byte
  hidden : ℕ
  bound : hidden ≤ 34
  nonce : Fin (512 * hidden) → Bool
  rows : (flag : Bool) → ℕ →
    V2WalletWireColumnRS.ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag

variable (c : Completion)

def Completion.fresh : HCert :=
  completeSelectedH c.base c.hidden c.bound c.nonce c.rows

abbrev Completion.packet (h : HCert) := signedPacket c.seed c.phase c.a h c.sealBytes
abbrev Completion.wire (h : HCert) := proofOfList (signedBytes c.seed c.phase c.a h c.sealBytes)

abbrev AInput := V2OpeningReplay.Input GoldilocksExt2
  (componentLayout 16 aOuter aLayout) 29 3 463 3584 32
abbrev HInput := V2OpeningReplay.Input GF2_128
  (componentLayout 16 hOuter hLayout) 53 11 619 9795 32

noncomputable abbrev loadA (cap : ℕ) (sys : SystemMeta) (statement : ByteArray)
    (h : HCert) : Option AInput :=
  V2OpeningReplay.load (extra := extra) Codec.FieldBytes.goldilocksExt2
    V2WalletWireFields.goldilocks2 aOuter aLayout CReader.goldilocksExt2
    (oracle (cap := cap))
    (prior 17 sys CReader.goldilocksExt2 .A 2 (SignedPaymentAReduction.reduction sys))
    true (by decide) (statement, c.packet h) (proofOfList c.a.section)

noncomputable abbrev loadH (cap : ℕ) (sys : SystemMeta) (params statement : ByteArray)
    (h : HCert) : Option HInput :=
  V2OpeningReplay.load (extra := extra) Codec.FieldBytes.gf2_128
    nativeBinaryReader hOuter hLayout CReader.gf2_128 (oracle (cap := cap))
    (prior 29 sys CReader.gf2_128 .H 3 (SignedPaymentHReduction.reduction params sys))
    true (by decide) (statement, c.packet h) (proofOfList h.section)

theorem loadA_eq (cap : ℕ) (sys : SystemMeta) (statement : ByteArray) :
    loadA c cap sys statement c.base = loadA c cap sys statement c.fresh := by
  have h := SignedPaymentFreshA.completed_inputs c.seed c.phase c.a c.base c.sealBytes
    c.hidden c.bound c.nonce c.rows statement sys
  have hp := SignedPaymentFreshA.prior_eq h CReader.goldilocksExt2 2 (proofOfList c.a.section)
  simp only [loadA, V2OpeningReplay.load, Completion.packet, Completion.fresh, hp]

theorem viewA (statement : ByteArray) (h : HCert) :
    PairedWalletReplay.sectionView 0 ((), statement, c.wire h) =
      some ((), (statement, c.packet h), proofOfList c.a.section) := by
  simp only [PairedWalletReplay.sectionView, Completion.wire,
    readNativeSignedProof_of_certs, bind, Option.bind_some]
  rfl

theorem viewH (statement : ByteArray) (h : HCert) :
    PairedWalletReplay.sectionView 1 ((), statement, c.wire h) =
      some ((), (statement, c.packet h), proofOfList h.section) := by
  simp only [PairedWalletReplay.sectionView, Completion.wire,
    readNativeSignedProof_of_certs, bind, Option.bind_some]
  rfl

noncomputable abbrev endA (input : Option AInput) : AState :=
  V2OpeningReplay.endState V2WalletGrids.aGrid input

noncomputable abbrev endH (input : Option HInput) : HState :=
  V2OpeningReplay.endState V2WalletGrids.hGrid input

set_option maxRecDepth 8192 in
theorem runA (cap : ℕ) (sys : SystemMeta) (params statement : ByteArray) (h : HCert) :
    (aProgram cap sys (SignedPaymentReductions.concrete params sys)).run
      ((), statement, c.wire h) (Fin.last 2) = some (endA (loadA c cap sys statement h)) := by
  unfold aProgram
  rw [PairedWalletReplay.onPacket_run, viewA, Option.map_some]
  apply congrArg some
  exact V2OpeningReplay.run_last_state (extra := extra)
    Codec.FieldBytes.goldilocksExt2 V2WalletWireFields.goldilocks2 aOuter aLayout
    V2WalletGrids.aGrid CReader.goldilocksExt2 (oracle (cap := cap))
    (prior 17 sys CReader.goldilocksExt2 .A 2 (SignedPaymentAReduction.reduction sys))
    true 49 (by decide) 1 (by decide) (statement, c.packet h) (proofOfList c.a.section)

set_option maxRecDepth 8192 in
theorem runH (cap : ℕ) (sys : SystemMeta) (params statement : ByteArray) (h : HCert) :
    (hProgram cap sys (SignedPaymentReductions.concrete params sys)).run
      ((), statement, c.wire h) (Fin.last 2) = some (endH (loadH c cap sys params statement h)) := by
  unfold hProgram
  rw [PairedWalletReplay.onPacket_run, viewH, Option.map_some]
  apply congrArg some
  exact V2OpeningReplay.run_last_state (extra := extra)
    Codec.FieldBytes.gf2_128 nativeBinaryReader hOuter hLayout
    V2WalletGrids.hGrid CReader.gf2_128 (oracle (cap := cap))
    (prior 29 sys CReader.gf2_128 .H 3 (SignedPaymentHReduction.reduction params sys))
    true 34 (by decide) 1 (by decide) (statement, c.packet h) (proofOfList h.section)

/-- Both native projected calls and the entire arithmetic-field final
state stay identical when the binary opening is reconstructed. -/
theorem completed_a_state (cap : ℕ) (sys : SystemMeta) (params statement : ByteArray) :
    let P := aProgram cap sys (SignedPaymentReductions.concrete params sys)
    P.run ((), statement, c.wire c.base) (Fin.last 2) =
      P.run ((), statement, c.wire c.fresh) (Fin.last 2) := by
  simp only [runA, loadA_eq c cap sys statement]

/-- A successful binary load on the public surrogate yields a fresh
native load with exactly the same targets, coefficients, random
challenges, query indices and sent response arrays. -/
theorem completed_h_load (cap : ℕ) (sys : SystemMeta) (params statement : ByteArray)
    (baseInput : HInput) (loaded : loadH c cap sys params statement c.base = some baseInput) :
    ∃ i, loadH c cap sys params statement c.fresh = some i ∧
      i.prior = baseInput.prior ∧ i.challenges = baseInput.challenges ∧
      i.ix = baseInput.ix ∧ i.packet.responses = baseInput.packet.responses := by
  let reduce := SignedPaymentHReduction.reduction params sys
  let reader := CReader.gf2_128
  let coins := oracle (kN := 64) (kS := 32) (cap := cap) (extra := extra + 4 * (53 + 11) * 16)
  let policy := prior 29 sys reader .H 3 reduce
  have old := V2SignedFreshReplay.load_prior_origin Codec.FieldBytes.gf2_128
    nativeBinaryReader hOuter hLayout reader coins policy true (by decide)
    (statement, c.packet c.base) (proofOfList c.base.section) baseInput loaded
  have compatible := SignedPaymentFreshH.completed_inputs c.seed c.phase c.a c.base c.sealBytes
    c.hidden c.bound c.nonce c.rows statement sys
  have current : policy (statement, c.packet c.fresh) (proofOfList c.fresh.section) =
      some baseInput.prior :=
    (SignedPaymentFreshH.prior_eq compatible params reader 3).symm.trans old
  obtain ⟨i, hi, hb, hc, hix⟩ := V2SignedFreshReplay.completed_h_load_of_prior
    (extra := extra) sys reader reduce 3 coins true (by decide) statement c.seed c.phase
    c.a c.base c.sealBytes c.hidden c.bound c.nonce c.rows baseInput loaded baseInput.prior current
  have hnew := V2SignedFreshReplay.h_load_packet_of_cert (extra := extra) c.fresh
    reader coins policy true (by decide) (statement, c.packet c.fresh) i hi
  have hbase := V2SignedFreshReplay.h_load_packet_of_cert (extra := extra) c.base
    reader coins policy true (by decide) (statement, c.packet c.base) baseInput loaded
  exact ⟨i, hi, hb, hc, hix, hnew.1.trans hbase.1.symm⟩

noncomputable abbrev endpoint (i : HInput) : Prop :=
  sumcheckAccepts (κ := 619) 34 (by decide) i.packet.responses i.challenges i.prior.target

noncomputable abbrev authentication (cap : ℕ) (i : HInput) : Bool :=
  let state := endH (some i)
  V2AuthenticatedOpening.check Codec.FieldBytes.gf2_128 nativeBinaryReader i.packet
    V2WalletGrids.hGrid i.challenges i.prior.batch
    (i.prior.accumulate (fun j => i.challenges.gammaAlpha (Fin.natAdd 53 j)))
    1 i.ix state.eExt state.hExt
    (V2EvaluationTranscript.trim (grant := 4 * (53 + 11) * 16)
      (extra := extra) (oracle (kN := hLayout.saltBytes) (cap := cap))) 1008 i.domain

variable (cap : ℕ) (sys : SystemMeta) (params statement : ByteArray)

local notation "A" => aProgram cap sys (SignedPaymentReductions.concrete params sys)
local notation "H" => hProgram cap sys (SignedPaymentReductions.concrete params sys)
local notation "pub" => (fun h : HCert => ((), statement, c.wire h))
local notation "last" => Fin.last 2

set_option maxRecDepth 8192 in
/-- The public arithmetic result, public binary sumcheck endpoint and
two-branch seal transfer to the actual reconstructed wallet. Only the
authentication of its completed columns needs a private opening argument. -/
theorem wallet_of_authentication (iBase : HInput)
    (loaded : loadH c cap sys params statement c.base = some iBase)
    (aOK : (A).finish ((A).run (pub c.base) last) = true)
    (scalarOK : endpoint iBase)
    (sealOK : joint sys (pub c.base) ((A).run (pub c.base) last) ((H).run (pub c.base) last) = true)
    (auth : ∀ i, loadH c cap sys params statement c.fresh = some i → authentication cap i = true) :
    (A).finish ((A).run (pub c.fresh) last) = true ∧ (H).finish ((H).run (pub c.fresh) last) = true ∧
      joint sys (pub c.fresh) ((A).run (pub c.fresh) last) ((H).run (pub c.fresh) last) = true := by
  obtain ⟨i, hi, hprior, hch, _, hresp⟩ :=
    completed_h_load c cap sys params statement iBase loaded
  have scalar : endpoint i := by
    simpa only [endpoint, hprior, hch, hresp] using (show endpoint iBase from scalarOK)
  refine ⟨?_, ?_, ?_⟩
  · rw [← completed_a_state c cap sys params statement]
    exact aOK
  · rw [runH, hi]
    have done := V2OpeningReplay.finish_end_of_checks (T := componentLayout 16 hOuter hLayout)
      (g := 53) (l := 11) (κ := 619) (kS := 32) Codec.FieldBytes.gf2_128 nativeBinaryReader
      V2WalletGrids.hGrid 34 (by decide) 1 1008
      (V2EvaluationTranscript.trim (grant := 4 * (53 + 11) * 16)
        (extra := extra) (oracle (kN := hLayout.saltBytes) (cap := cap))) i scalar (auth i hi)
    simpa only [hProgram, PairedWalletReplay.onPacket, V2OpeningReplay.program, endH,
      Option.map_some, Option.getD_some, show rootOffset 16 hOuter = 1008 by decide] using done
  · rw [runA, runH, loaded] at sealOK
    rw [runA, runH, hi, ← loadA_eq]
    exact V2SignedFreshFront.completed_joint_accepts c.seed c.phase c.a c.base c.sealBytes
      c.hidden c.bound c.nonce c.rows statement sys
      (endA (loadA c cap sys statement c.base)) (endH (some i)) (endH (some iBase))
      i iBase rfl rfl (congrArg (·.beforeE) hch) hresp sealOK

/-- Each public replay supplies one loaded H input, the arithmetic check,
the binary scalar endpoint and the seal. These depend on the public wallet
sections alone. -/
def publicReplay : Prop :=
  ∃ i, loadH c cap sys params statement c.base = some i ∧ endpoint i ∧
    (A).finish ((A).run (pub c.base) last) = true ∧
    joint sys (pub c.base) ((A).run (pub c.base) last) ((H).run (pub c.base) last) = true

/-- The ordered witnesses consumed by the issued-wallet relation are the
newly serialized wallets. Their construction takes only public sections
and recovered private opening data. -/
theorem accepted_block {B : ℕ} (cells : Fin B → Completion) (xs : Fin B → ByteArray)
    (replay : ∀ j, publicReplay (cells j) cap sys params (xs j))
    (auth : ∀ j i, loadH (cells j) cap sys params (xs j) (cells j).fresh = some i →
      authentication cap i = true) :
    PairedWalletReplay.accepts (A) (H) (joint sys) (fun _ => ()) xs
      (fun j => (cells j).wire (cells j).fresh) := by
  intro j
  obtain ⟨i, loaded, scalar, arithmetic, sealed⟩ := replay j
  exact wallet_of_authentication (cells j) cap sys params (xs j) i loaded arithmetic
    scalar sealed (auth j)

end GordieHowe.Folding.SignedPaymentFreshOpening
