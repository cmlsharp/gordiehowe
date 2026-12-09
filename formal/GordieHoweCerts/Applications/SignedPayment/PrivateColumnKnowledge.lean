-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnContext
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnDecode

@[expose] public section

/-! Fixed-query knowledge of ordered signed-wallet bytes for the standalone
private-column protocol. Each public lane fixes the disclosed wallet
sections, row addresses and digest claims before the extractor sees the
committed assignment. The certificate checks replay, the compressed path
and the physical circuit metadata on that public data. -/

namespace GordieHowe.Folding.SignedPaymentPrivateColumnKnowledge

open IOP SPBCS QROM SwitchChain WalletPairGame AggregationProtocol
open AggregationFormat AggregationROM AggregateNativeScheme
open V2WalletWireSignedRows V2WalletWireSigned V2WalletWireNativeTranscript
open V2SignedOpeningPair V2SignedFreshCompletion V2AuthenticatedOpening
open SignedPaymentFreshOpening SignedPaymentPrivateColumnBlock
open SignedPaymentPrivateColumnDecode SignedPaymentPrivateColumnContext
open scoped Classical ENNReal NNReal

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} {B b m : ℕ}
variable (L : Branch A b m) (R : Branch H b m)

structure Lane where
  seed : Digest 32
  phase : V2WalletWirePhaseRows.PhaseCert
  arithmetic : ACert
  binary : HCert
  sealBytes : Digest 32
  hidden : ℕ
  bound : hidden ≤ 34
  layout : SignedPaymentPrivateColumnDecode.Layout R binary hidden
  claims : Fin 34 → Digest 32
  path : List (Digest 32)

variable {R} (v : Lane R)

def Lane.raw (w : GKRClaims.Coordinate H.code.k → GF2_256) : Raw R w v.binary v.hidden :=
  ⟨v.layout, valuation w, rfl, valuation_coordinate w⟩

noncomputable abbrev Lane.wallet (w : GKRClaims.Coordinate H.code.k → GF2_256)
    (hw : Literal R w) : Wallet :=
  walletOfRaw v.seed v.phase v.arithmetic v.binary v.sealBytes v.hidden v.bound (v.raw w) hw

/-- Only the disclosed sections of this completion enter the public verifier. -/
def Lane.surrogate : Completion :=
  ⟨v.seed, v.phase, v.arithmetic, v.binary, v.sealBytes, v.hidden, v.bound, fun _ => false,
    fun flag _ => dummyRow flag⟩

theorem Lane.base_load (w : GKRClaims.Coordinate H.code.k → GF2_256)
    (hw : Literal R w) (cap : ℕ) (sys : SystemMeta) (params statement : ByteArray) :
    loadH (v.wallet w hw).completion cap sys params statement v.binary =
      loadH v.surrogate cap sys params statement v.binary := by
  simp only [loadH, Completion.packet, Wallet.completion, wallet, walletOfRaw, surrogate]

theorem Lane.base_replay (w : GKRClaims.Coordinate H.code.k → GF2_256)
    (hw : Literal R w) (cap : ℕ) (sys : SystemMeta) (params statement : ByteArray) :
    publicReplay (v.wallet w hw).completion cap sys params statement ↔
      publicReplay v.surrogate cap sys params statement := by
  unfold publicReplay
  change (∃ i, loadH (v.wallet w hw).completion cap sys params statement v.binary = some i ∧ _) ↔ _
  rw [v.base_load]
  rfl

structure Checked (cap : ℕ) (sys : SystemMeta) (params statement : ByteArray) where
  input : HInput
  loaded : loadH v.surrogate cap sys params statement v.binary = some input
  replay : publicReplay v.surrogate cap sys params statement
  capacity : 56 * 16 ≤ cap
  firstRowTags : ∀ j : Fin 34, flagAt v.binary.rows (34 + j.val) = some true
  siblings : V2AuthenticatedOpening.path (parsed v.binary) = some v.path
  opening : V2SignedPublicDigestOpening.DigestCheck (hashOracle cap)
    (9795 - (V2WalletWireOuter.componentLayout 16 hOuter hLayout).block)
    v.binary.root (positions input.ix)
    (replayDigests v.hidden v.binary cap input v.claims) v.path
  column : ∀ j : Fin 34, (hj : j.val < v.hidden) →
    PublicColumn R v.binary v.hidden v.layout input j hj (v.claims j)

variable (R) (lanes : Fin B → Lane R) (p : SignedPaymentPrivateColumnContext.Public B)
    (cap : ℕ) (params : ByteArray)

local notation "sys" => SignedPaymentRelease.system
local notation "xs" => V2IssuedPublic.statements (inputs p)
local notation "P" => pair L R

noncomputable def packets (w : GKRClaims.Coordinate H.code.k → GF2_256) (hw : Literal R w) :
    IssuedWalletProof.ProofBytes B := fun j =>
  let c := ((lanes j).wallet w hw).completion
  c.wire c.fresh

/-- Serialize the decoded binary columns in public lane order. The odd
and binary roots come from the same outer extractor. -/
noncomputable def decode (rs : Roots A H) : Option (IssuedWalletProof.ProofBytes B) :=
  let w := GKRClaims.assignment (AggregationVerified.decode A H rs).2
  if hw : Literal R w then some (packets R lanes w hw) else none

set_option maxRecDepth 8192

theorem checked_accepts (system : SystemMeta) (statements : Fin B → ByteArray)
    (checked : ∀ j, Checked (lanes j) cap system params (statements j))
    (w : GKRClaims.Coordinate H.code.k → GF2_256) (hw : Literal R w) :
    PairedWalletReplay.accepts (aProgram cap system (SignedPaymentReductions.concrete params system))
      (hProgram cap system (SignedPaymentReductions.concrete params system)) (joint system)
      (fun _ => ()) statements (packets R lanes w hw) := by
  apply SignedPaymentPrivateColumnBlock.accepted_block (fun j => (lanes j).wallet w hw)
    cap system params statements (fun j => (lanes j).claims) (fun j => (lanes j).path)
  · exact fun j => ((lanes j).base_replay w hw cap system params (statements j)).mpr (checked j).replay
  · intro j i hi
    have hs := (lanes j).base_load w hw cap system params (statements j)
    have he : i = (checked j).input :=
      Option.some.inj (hi.symm.trans (hs.trans (checked j).loaded))
    subst i
    let v := lanes j
    apply SignedPaymentPrivateColumnSource.checks_of_literal R w hw (v.wallet w hw)
    · exact ⟨(checked j).capacity, (checked j).firstRowTags, (checked j).siblings, (checked j).opening⟩
    · intro z hz
      exact columnPort R w v.seed v.phase v.arithmetic v.binary v.sealBytes v.hidden v.bound
        (v.raw w) hw (checked j).input z hz (v.claims z) ((checked j).column z hz)

local notation "rel" => V2IssuedPublic.payment (inputs p) cap sys (SignedPaymentRelease.reductions params)
local notation "read" => decode (A := A) R lanes

theorem recover
    (cert : ∀ j, Checked (lanes j) cap SignedPaymentRelease.system params
      (V2IssuedPublic.statements (SignedPaymentPrivateColumnContext.inputs p) j))
    (rs : Roots A H) (hr : (rebase P rs).Literal) :
    ((),read rs) ∈ rel := by
  let a := AggregationVerified.decode A H rs
  have ha := AggregationVerified.recover P rs hr
  let hw := V2SignedPrivateSourceEmbed.binary_literal_of_extracted_relation L R a ha
  refine ⟨packets R lanes (GKRClaims.assignment a.2) hw, ?_, ?_,
    checked_accepts R lanes cap params sys xs cert (GKRClaims.assignment a.2) hw⟩
  · simp only [decode, dite_eq_left hw, a]
  · constructor <;> intro _ h <;> cases h

variable (fits : m * 256 < 2^32) (grant : ℕ)
local notation "𝒜" => oddSchedule L R
local notation "ℋ" => binarySchedule L R
local notation "block" => header p sys fits
local notation "F" => config P 𝒜 ℋ fits block none grant
local notation "budget" => verifierBudget P 𝒜 ℋ
local notation "ext" => AggregationCompiled.extractor P 𝒜 ℋ read

theorem knowledge_rom
    (cert : ∀ j, Checked (lanes j) cap SignedPaymentRelease.system params
      (V2IssuedPublic.statements (SignedPaymentPrivateColumnContext.inputs p) j)) {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0 (F).L) (Out 32 grant) (Claim Unit (F).model.NIProof) q) :
    Pr[h ← (Query 32 0 0 (F).L → Out 32 grant) :
      (F).model.Accepts h (adv.output h).stmt (adv.output h).proof ((F).queries (adv.output h).stmt) ∧
      (adv.append ((F).model.expansion (F).queries) budget).log h (q+budget) ∉
        (F).model.extracts rel ext (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+budget) (F).model.senc.digestsPerInput
        (Merges.none AggregationModel.T).nJ (AggregationSecurity.error P 𝒜 ℋ) :=
  AggregationSecurity.knowledge P 𝒜 ℋ fits block none grant read rel
    (recover L R lanes p cap params cert) adv

theorem knowledge_qrom
    (cert : ∀ j, Checked (lanes j) cap SignedPaymentRelease.system params
      (V2IssuedPublic.statements (SignedPaymentPrivateColumnContext.inputs p) j))
    {SideInfo : Type} {q : ℕ}
    (adv : (F).QROMAdversary (Claim Unit (F).model.NIProof × SideInfo) q) :
    adv.OnlineExtracts ((F).model.toQVerifier (F).queries budget) NARG.QROM.compressedSim
      rel (NARG.QROM.compressedExt ((F).model.dbExtractBits ext)) 0
      (knowledgeError 32 grant budget (q+budget) (F).model.senc.digestsPerInput
        (Merges.none AggregationModel.T).nJ (maxError (AggregationQROM.roundErrors P 𝒜 ℋ))) :=
  AggregationQROM.knowledge_of_recovery P 𝒜 ℋ fits block none grant read rel
    (recover L R lanes p cap params cert) adv

end GordieHowe.Folding.SignedPaymentPrivateColumnKnowledge
