-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.FreshOpening
public import GordieHowe.ProofSystem.Folding.V2SignedFreshFinish
public import GordieHowe.ProofSystem.Folding.V2SignedFreshRunSubfield

@[expose] public section

/-! Ordered signed payments with selected private binary columns. The public
backend replays the wallet and verifies a compressed tree on leaf digests.
The local gates bind its selected digests to the extracted column words. -/

namespace GordieHowe.Folding.SignedPaymentPrivateColumnBlock

open GordieHowe.QROM GordieHowe.SPBCS
open V2WalletWireSignedRows V2WalletWireSigned V2WalletWireOuter
open V2SignedPrivateLeaf V2SignedPrivateOuter V2SignedFreshCompletion
open V2SignedOpeningPair V2AuthenticatedOpening V2OpeningEquations
open V2OpeningPrivateLeaf SignedPaymentFreshOpening
open V2WalletWireNativeTranscript V2SignedPublicDigestOpening

structure Wallet where
  seed : Fin 32 → QROM.Byte
  phase : V2WalletWirePhaseRows.PhaseCert
  arithmetic : ACert
  binary : HCert
  sealBytes : Fin 32 → QROM.Byte
  hidden : ℕ
  fits : hidden ≤ 34
  nonces : Fin (512 * hidden) → Bool
  payload : Fin 34 → PayloadBits
  canonical : GatedPort binary hidden payload

noncomputable def Wallet.completion (w : Wallet) : Completion :=
  ⟨w.seed, w.phase, w.arithmetic, w.binary, w.sealBytes, w.hidden,
    w.fits, w.nonces, w.canonical.canonicalPort.row⟩

def parsed (h : HCert) : V2SignedHybridAcceptance.HParsed :=
  ⟨h.responses, h.quad0, h.quad2, h.nonces, h.rows.values, h.siblings.val, some h.digest, []⟩

theorem packet_of_load (c : Completion) (cap : ℕ) (sys : SystemMeta)
    (params x : ByteArray) (h : HCert) (i : HInput)
    (loaded : loadH c cap sys params x h = some i) :
    i.packet = parsed h ∧ i.domain = V2WalletWireParseRows.proofOfList h.section := by
  obtain ⟨consumed, hp, hd⟩ := V2SignedFreshReplay.load_packet_origin
    (extra := extra) Codec.FieldBytes.gf2_128 nativeBinaryReader hOuter hLayout
    CReader.gf2_128 (V2WalletHash.oracle (cap := cap))
    (prior 29 sys CReader.gf2_128 .H 3 (SignedPaymentHReduction.reduction params sys))
    true (by decide) (x, c.packet h) _ i loaded
  obtain ⟨other, hcert⟩ := V2SignedFreshReplay.h_parseOuter_cert h
  exact ⟨congrArg Prod.snd (Option.some.inj (hp.symm.trans hcert)), hd⟩

theorem sent_length (h : HCert) : h.rows.values.length = 54 * 34 := by
  simpa [V2WalletWireOuterRows.LayoutOf, componentLayout, hOuter, hLayout]
    using V2WalletWireColumnRS.RunRows.values_length h.rows

def sent (h : HCert) : V2SignedPrivateLeaf.Sent :=
  let value (i : Fin 54) (j : Fin 34) :=
    h.rows.values.get (Fin.cast (sent_length h).symm (finProdFinEquiv (i, j)))
  ⟨value 0, fun i => value i.succ⟩

theorem sent_spec (h : HCert) : sentRows (q := 34) 53 h.rows.values = some (sent h) := by
  simp [sentRows, sent, sent_length h]

noncomputable abbrev hashOracle (cap : ℕ) :=
  V2EvaluationTranscript.trim (grant := 4 * (53 + 11) * 16) (extra := extra)
    (V2WalletHash.oracle (kN := hLayout.saltBytes) (kS := 32) (cap := cap))

def coefficients (i : HInput) :=
  i.prior.accumulate (fun z => i.challenges.gammaAlpha (Fin.natAdd 53 z))

noncomputable def replayRF (base : HCert) (i : HInput) :=
  reconstruct V2WalletGrids.hGrid base.responses i.challenges i.prior.batch
    (coefficients i) (sent base) i.ix (endH (some i)).eExt (endH (some i)).hExt

noncomputable abbrev publicRF (w : Wallet) (i : HInput) := replayRF w.binary i

noncomputable def queryPoint (i : HInput) (j : Fin 34) :=
  V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (i.ix j))

noncomputable def replayDigests (hidden : ℕ) (base : HCert) (cap : ℕ) (i : HInput)
    (claimed : Fin 34 → Digest 32) : List (Digest 32) :=
  List.ofFn fun j => if V2SignedHybridDecode.selected hidden j then claimed j else
    hashLeaf (hashOracle cap) (leaf Codec.FieldBytes.gf2_128
      ((Codec.chunks 34 64 base.nonces) j) (replayRF base i j) (sent base) j)

noncomputable abbrev publicDigests (w : Wallet) (cap : ℕ) (i : HInput) :=
  replayDigests w.hidden w.binary cap i

/-- All lengths, indices and coefficients in the public checks come from
the loaded surrogate. The two local private conditions are the affine
payload gates and the public 32-byte digest bound by the SHA circuit. -/
structure Checks (w : Wallet) (cap : ℕ) (i : HInput) (claimed : Fin 34 → Digest 32)
    (branch : List (Digest 32)) : Prop where
  capacity : 56 * 16 ≤ cap
  firstRowTags : ∀ j : Fin 34, flagAt w.binary.rows (34 + j.val) = some true
  affine : ∀ j : Fin 34, j.val < w.hidden →
    PayloadGates (publicRF w i j) (rowCoefficients i.challenges (coefficients i))
      (batchCoefficients i.prior.batch (queryPoint i j))
      (batchRow i.prior.batch.r (queryPoint i j)) (sourceWords (sent w.binary) j)
      (w.payload j) (w.canonical.cells j)
  digest : ∀ j : Fin 34, j.val < w.hidden →
    claimed j = V2WalletHash.SHA256.digest (1 :: inputBytes
      ((Codec.chunks 34 64 w.completion.fresh.nonces) j)
      (payloadValue (w.payload j) 1, payloadValue (w.payload j) 0)
      (privateEntries (sent w.binary) j (privateWords (w.payload j))) j)
  siblings : path (parsed w.binary) = some branch
  opening : DigestCheck (k := (componentLayout 16 hOuter hLayout).digestBytes)
    (kN := (componentLayout 16 hOuter hLayout).saltBytes) (hashOracle cap)
    (9795 - (componentLayout 16 hOuter hLayout).block) w.binary.root (positions i.ix)
    (publicDigests w cap i claimed) branch

private theorem same_extensions (i j : HInput) (h : i.packet.responses = j.packet.responses) :
    (endH (some i)).eExt = (endH (some j)).eExt ∧
    (endH (some i)).hExt = (endH (some j)).hExt := by
  simp only [endH, V2OpeningReplay.endState, Option.map_some, Option.getD_some, h, and_self]

theorem authenticated (w : Wallet) (cap : ℕ) (sys : SystemMeta) (params x : ByteArray)
    (base : HInput) (loaded : loadH w.completion cap sys params x w.binary = some base)
    (claimed : Fin 34 → Digest 32) (branch : List (Digest 32))
    (checked : Checks w cap base claimed branch) :
    ∀ i, loadH w.completion cap sys params x w.completion.fresh = some i →
      authentication cap i = true := by
  intro i hi
  obtain ⟨j, hj, hp, hc, hx, hr⟩ := completed_h_load w.completion cap sys params x base loaded
  have hji := Option.some.inj (hj.symm.trans hi)
  subst j
  obtain ⟨he, hh⟩ := same_extensions i base hr
  obtain ⟨packet, domain⟩ := packet_of_load w.completion cap sys params x _ i hi
  have resp : i.packet.responses = w.binary.responses := congrArg V2WalletWire.Parsed.responses packet
  have hcoef : coefficients i = coefficients base := by simp only [coefficients, hp, hc]
  have hpoint (z) : queryPoint i z = queryPoint base z := by simp only [queryPoint, hx]
  have hgates := checked.affine
  obtain ⟨firstShort, publicSubfield⟩ := V2SignedFreshRunSubfield.public_w0_discharge
    w.binary w.hidden w.payload w.canonical (sent w.binary) (sent_spec _) checked.firstRowTags
  have baseline (z : Fin 34) (_ : z.val < w.hidden) :
      publicRF w base z = reconstruct V2WalletGrids.hGrid i.packet.responses i.challenges
        i.prior.batch (coefficients i) (sent w.binary) i.ix (endH (some i)).eExt
          (endH (some i)).hExt z := by
    simp only [publicRF, replayRF, resp, hc, hp, hx, hcoef, he, hh]
  have gates (z : Fin 34) (hz : z.val < w.hidden) :
      PayloadGates (publicRF w base z) (rowCoefficients i.challenges (coefficients i))
        (batchCoefficients i.prior.batch (queryPoint i z))
        (batchRow i.prior.batch.r (queryPoint i z)) (sourceWords (sent w.binary) z)
        (w.payload z) (w.canonical.cells z) := by
    simpa only [hc, hp, hcoef, hpoint] using hgates z hz
  refine V2SignedFreshFinish.completed_h_check w.binary w.hidden w.fits w.nonces
    w.payload w.canonical i (parsed w.binary) (sent w.binary) (sent w.completion.fresh)
    (sent w.binary) (sent_spec _) (sent_spec _)
    (congrArg V2WalletWire.Parsed.columns packet) (congrArg V2WalletWire.Parsed.nonces packet)
    resp rfl rfl firstShort publicSubfield (endH (some i)).eExt (endH (some i)).hExt
    (publicRF w base) baseline gates (hashOracle cap) w.binary.root branch checked.capacity
    ?_ ?_ claimed ?_ ?_
  · rw [domain]
    exact V2SignedOpeningDisclosure.h_rootOf_cert w.completion.fresh
  · rw [packet]
    exact checked.siblings
  · intro z hz
    have hz' : z.val < w.hidden := by simpa [V2SignedHybridDecode.selected] using hz
    have pin := checked.digest z hz'
    have salt := congrArg V2WalletWire.Parsed.nonces packet
    change claimed z = hashLeaf (hashOracle cap) (leaf Codec.FieldBytes.gf2_128
      ((Codec.chunks 34 64 i.packet.nonces) z)
      (payloadValue (w.payload z) 1, payloadValue (w.payload z) 0)
      (privateEntries (sent w.binary) z (privateWords (w.payload z))) z)
    rw [salt]
    exact pin.trans (native_leaf_digest (extra := extra + 4 * (53 + 11) * 16)
      checked.capacity _ _ _ _).symm
  · have publicOpening := checked.opening
    simp only [publicDigests, replayDigests, publicRF, replayRF, parsed, coefficients, hp, hc, hx, he, hh,
      V2WalletWireOuterRows.LayoutOf, componentLayout, hLayout] at publicOpening ⊢
    exact publicOpening

theorem accepted_block {B : ℕ} (ws : Fin B → Wallet) (cap : ℕ) (sys : SystemMeta)
    (params : ByteArray) (xs : Fin B → ByteArray) (claims : Fin B → Fin 34 → Digest 32)
    (paths : Fin B → List (Digest 32))
    (publicChecks : ∀ j, publicReplay (ws j).completion cap sys params (xs j))
    (localChecks : ∀ j i, loadH (ws j).completion cap sys params (xs j) (ws j).binary = some i →
      Checks (ws j) cap i (claims j) (paths j)) :
    PairedWalletReplay.accepts (aProgram cap sys (SignedPaymentReductions.concrete params sys))
      (hProgram cap sys (SignedPaymentReductions.concrete params sys)) (joint sys)
      (fun _ => ()) xs (fun j => (ws j).completion.wire (ws j).completion.fresh) := by
  apply SignedPaymentFreshOpening.accepted_block cap sys params (fun j => (ws j).completion) xs publicChecks
  intro j
  obtain ⟨i, hi, _⟩ := publicChecks j
  exact authenticated (ws j) cap sys params (xs j) i hi (claims j) (paths j) (localChecks j i hi)

end GordieHowe.Folding.SignedPaymentPrivateColumnBlock
