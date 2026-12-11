-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnDecode
public import GordieHowe.ProofSystem.Folding.V2SignedPrivatePinFragment
public import GordieHowe.ProofSystem.Folding.V2SignedPrivateOrderedRows

@[expose] public section

/-!
# Physical source-row check for a private SHA column

The binary branch is built from a validated byte section. This module checks
SHA gate and digest-pin rows in the raw numeric-slot and 32-byte coefficient
representation, then transports those checks to the typed source rows needed
by `PublicColumn`. The SHA trace shape and the other public coefficients are
separate checks.
-/

namespace GordieHowe.Folding.SignedPaymentPrivateColumnPinReplay

open GordieHowe GordieHowe.QROM GordieHowe.SPBCS
open GordieHowe.Folding.V2SignedPrivatePinDecode
open GordieHowe.Folding.V2SignedPrivateRawBridge
open GordieHowe.Folding.V2SignedPrivateOrderedRows
open GordieHowe.Folding.V2SignedPrivateSourceEmbed
open GordieHowe.Folding.V2SignedPrivateCorners
open GordieHowe.Folding.SignedPaymentPrivateColumnDecode
open GordieHowe.Folding.SignedPaymentPrivateColumnBlock
open GordieHowe.Folding.SignedPaymentFreshOpening
open GordieHowe.Folding.V2SignedPrivateTraceCheck
open GordieHowe.Folding.V2SignedPrivateLeaf
open GordieHowe.Folding.V2OpeningEquations
open GordieHowe.Folding.V2OpeningPrivateLeaf
open GordieHowe.Folding.V2WalletWireSignedRows

variable {k e t bits : ℕ}

/-- Compare the values parsed from the public row export with the scalar
endpoint and batch values recomputed from the loaded signed H input. The
54-element comparisons use the fixed native row count and read the export's
`r_coeff`, `beta`, and source-short arrays element by element. -/
noncomputable def affineMetadataCheck (base : HCert) (i : HInput)
    (j : Fin 34) (trace : Trace) : Bool :=
  (trace.base == replayRF base i j) &&
  ((List.ofFn (fun z : Fin 54 => trace.coeff[z.val]!)) ==
    List.ofFn (fun z : Fin 54 =>
      rowCoefficients i.challenges (coefficients i) z)) &&
  ((List.ofFn (fun z : Fin 54 => trace.beta[z.val+1]!)) ==
    List.ofFn (fun z : Fin 54 =>
      batchCoefficients i.prior.batch (queryPoint i j) z)) &&
  (trace.beta[0]! == batchRow i.prior.batch.r (queryPoint i j)) &&
  ((List.ofFn (fun z : Fin 54 => trace.placeholder z)) ==
    List.ofFn (fun z : Fin 54 => sourceWords (sent base) j z))

theorem affineMetadataCheck_sound (base : HCert) (i : HInput)
    (j : Fin 34) (trace : Trace)
    (ok : affineMetadataCheck base i j trace = true) :
    trace.base = replayRF base i j ∧
    trace.coefficients = rowCoefficients i.challenges (coefficients i) ∧
    trace.betas = batchCoefficients i.prior.batch (queryPoint i j) ∧
    trace.beta[0]! = batchRow i.prior.batch.r (queryPoint i j) ∧
    trace.placeholder = sourceWords (sent base) j := by
  simp only [affineMetadataCheck, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with ⟨⟨⟨⟨hb, hc⟩, hbeta⟩, hbr⟩, hp⟩
  refine ⟨hb, ?_, ?_, hbr, ?_⟩
  · change (fun z : Fin 54 => trace.coeff[z.val]!) =
        (fun z => rowCoefficients i.challenges (coefficients i) z)
    exact List.ofFn_injective hc
  · change (fun z : Fin 54 => trace.beta[z.val+1]!) =
        (fun z => batchCoefficients i.prior.batch (queryPoint i j) z)
    exact List.ofFn_injective hbeta
  · change trace.placeholder = sourceWords (sent base) j
    exact List.ofFn_injective hp

/-- Parse the exported `GH_PRIVATE_LEAF_ROWS_V1` control text before checking
its affine arrays against the loaded H input. -/
noncomputable def parsedAffineCheck (base : HCert) (i : HInput)
    (j : Fin 34) (rowText : String) : Bool :=
  match V2SignedPrivateTraceCheck.parse rowText with
  | none => false
  | some trace => affineMetadataCheck base i j trace

theorem parsedAffineCheck_sound (base : HCert) (i : HInput)
    (j : Fin 34) (rowText : String) (trace : Trace)
    (hparse : V2SignedPrivateTraceCheck.parse rowText = some trace)
    (ok : parsedAffineCheck base i j rowText = true) :
    trace.base = replayRF base i j ∧
    trace.coefficients = rowCoefficients i.challenges (coefficients i) ∧
    trace.betas = batchCoefficients i.prior.batch (queryPoint i j) ∧
    trace.beta[0]! = batchRow i.prior.batch.r (queryPoint i j) ∧
    trace.placeholder = sourceWords (sent base) j := by
  exact affineMetadataCheck_sound base i j trace
    (by simpa only [parsedAffineCheck, hparse] using ok)

/-- The gate rows followed by the 256 public digest-pin rows, in one finite
request vector. `Fin.append` preserves the native order of both sections. -/
def shaRequests (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (claimed : Digest 32)
    (gateRow : Fin trace.gateCount → Fin e)
    (pinRow : Fin 256 → Fin e) :
    Fin (trace.gateCount + 256) → Fin e × List Corner :=
  Fin.append
    (fun i => (gateRow i,
      termCorners (AggregateNativeSHAPacket.rewire
        (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell)
        (trace.row i.val))))
    (fun i => (pinRow i,
      termCorners (AggregateNativeSHALeafBound.pinRow
        (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell
          (outputs[i.val]!))
        (AggregateNativeSHALeafBound.digestBit claimed i))))

/-- Classify the certified byte corners once into an indexed array, then
check every SHA gate and digest pin by indexed lookup. -/
def rawShaCheck (p : CertifiedSection k e t bits)
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (claimed : Digest 32)
    (gateRow : Fin trace.gateCount → Fin e)
    (pinRow : Fin 256 → Fin e) : Bool :=
  checkRows p
    (shaRequests trace outputs zeroCell firstWord nonceCell claimed gateRow pinRow)

/-- The one-pass byte-coefficient comparison supplies the structural source
fragment without re-scanning all source terms for each SHA gate. -/
def rawShaCheck_sound (p : CertifiedSection k e t bits)
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (claimed : Digest 32)
    (gateRow : Fin trace.gateCount → Fin e)
    (pinRow : Fin 256 → Fin e)
    (ok : rawShaCheck p trace outputs zeroCell firstWord nonceCell
      claimed gateRow pinRow = true) :
    SHAFragment p.program trace outputs zeroCell firstWord nonceCell claimed := by
  have hrows := (checkRows_iff p
    (shaRequests trace outputs zeroCell firstWord nonceCell
      claimed gateRow pinRow)).mp ok
  have hrow (n : Fin e) (expected : List Corner)
      (h : typedBaseRow p n = expected) :
      nonzeroRow (sourceRow p.program (p.program.sourceEquation n)) = expected := by
    have hraw := (certifiedRows_match_iff p n expected).mpr h
    rw [← certifiedRows_raw_source p n] at hraw
    exact (sourceRow_eq_of_raw_match p.program n _ hraw).trans
      (typedRow_ofTyped _ _)
  refine ⟨gateRow, pinRow, ?_, ?_⟩
  · intro i
    exact hrow (gateRow i) _ (by
      simpa only [shaRequests, Fin.append_left] using
        hrows (Fin.castAdd 256 i))
  · intro i
    exact hrow (pinRow i) _ (by
      simpa only [shaRequests, Fin.append_right] using
        hrows (Fin.natAdd trace.gateCount i))

/-- A successful byte-section certification and raw SHA row comparison
construct the physical `PublicColumn` source binding for a binary branch
built from that same section. The affine metadata comes from a parsed row
export and an elementwise check against the supplied H input. The SHA
schedule checks remain explicit. -/
def publicColumn_of_checked_raw
    {b m : ℕ} {H : SwitchChain.Oracle GF2_256}
    (data : ByteArray) (start : ℕ)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (hcert : certify? data start H.code.k e t (256*m) = some p)
    (base : HCert) (hidden : ℕ)
    (layout : Layout (p.binaryBranch sites site depth positive shapes)
      base hidden)
    (i : HInput) (j : Fin 34) (hj : j.val < hidden)
    (claimed : Digest 32)
    (shaTrace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (gateRow : Fin shaTrace.gateCount → Fin e)
    (pinRow : Fin 256 → Fin e)
    (hraw : rawShaCheck p shaTrace outputs (layout.bitPorts j hj).zeroCell
      (layout.trace j).firstWordBit
      (fun z => (layout.trace j).nonceCells[z.val]!) claimed
      gateRow pinRow = true)
    (hshape : shaTrace.shapeCheck = true)
    (hleaf : AggregateNativeSHAGenericSchedule.leafCheck shaTrace outputs = true)
    (hfinal : AggregateNativeSHAGenericSchedule.leafFinalFeedCheck = true)
    (rowText : String)
    (hparse : V2SignedPrivateTraceCheck.parse rowText = some (layout.trace j))
    (hmetadata : parsedAffineCheck base i j rowText = true) :
    { _c : PublicColumn (p.binaryBranch sites site depth positive shapes)
        base hidden layout i j hj claimed //
      p.data = data ∧ p.sourceStart = start ∧
      ∀ u : Fin t, ∃ corner : RawCorner,
        readCorner? data (start + 56*u.val) = some corner ∧
        sourceCorner
          ((p.binaryBranch sites site depth positive shapes).program.base u) =
            corner.typed } := by
  obtain ⟨hdata, hstart⟩ := certify?_sound hcert
  obtain ⟨hbase, hcoeff, hbeta, hbetaR, hplaceholder⟩ :=
    parsedAffineCheck_sound base i j rowText (layout.trace j) hparse hmetadata
  refine ⟨?_, ⟨hdata, hstart, fun u =>
    checked_branch_corner data start p hcert sites site depth
      positive shapes u⟩⟩
  exact {
    shaTrace := shaTrace
    outputs := outputs
    shaFragment := rawShaCheck_sound p shaTrace outputs
      (layout.bitPorts j hj).zeroCell (layout.trace j).firstWordBit
      (fun z => (layout.trace j).nonceCells[z.val]!) claimed gateRow pinRow hraw
    shaShape := hshape
    shaLeaf := hleaf
    shaFinal := hfinal
    baseEq := hbase
    coeffEq := hcoeff
    betaEq := hbeta
    betaREq := hbetaR
    placeholderEq := hplaceholder }

end GordieHowe.Folding.SignedPaymentPrivateColumnPinReplay
