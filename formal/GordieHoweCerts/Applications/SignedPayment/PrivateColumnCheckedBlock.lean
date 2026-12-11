-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnPinReplay
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnPublicReplay
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnLayoutReplay

@[expose] public section

/-! Ordered native wallet acceptance from one certified binary source section.
The section, branch, and layout are fixed across all lanes. Each selected
column supplies explicit raw SHA row addresses, digest-pin addresses, and
Boolean checks on its parsed public metadata. Public surrogate replay is
tested once per lane; the only private premise is the extracted binary
literal required to construct the hidden payload and nonce rows. -/

namespace GordieHowe.Folding.SignedPaymentPrivateColumnCheckedBlock

open GordieHowe.SPBCS GordieHowe.QROM
open SignedPaymentPrivateColumnPinReplay SignedPaymentPrivateColumnPublicReplay
open SignedPaymentPrivateColumnKnowledge SignedPaymentPrivateColumnBlock
open SignedPaymentPrivateColumnDecode SignedPaymentFreshOpening
open SignedPaymentPrivateColumnLayoutReplay
open V2SignedPrivatePinDecode V2SignedPrivateTraceCheck
open V2WalletWireSignedRows V2SignedOpeningPair V2WalletWireNativeTranscript

variable {H : SwitchChain.Oracle GF2_256} {b m e t B : ℕ}

/-- Public wallet sections and the finite byte-row checks for the selected
compact-leaf layout. There is no semantic `Layout` field. -/
structure PublicLaneInput (p : CertifiedSection H.code.k e t (256*m))
    (laneIndex : ℕ) (hbits : 512 ≤ 256*m) where
  seed : Digest 32
  phase : V2WalletWirePhaseRows.PhaseCert
  arithmetic : ACert
  binary : HCert
  sealBytes : Digest 32
  hidden : ℕ
  bound : hidden ≤ 34
  claims : Fin 34 → Digest 32
  path : List (Digest 32)
  texts : Fin 34 → String
  rowIndex : Fin 34 → Fin 112 → Fin e
  wordIndex : Fin 34 → Fin 56 → Fin 128 → Fin e
  parsed : ∀ j : Fin 34, j.val < hidden →
    (V2SignedPrivateTraceCheck.parse (texts j)).isSome = true
  layoutCheck : ∀ j : Fin 34, j.val < hidden →
    columnCheckAtControls laneIndex
      ⟨arithmetic.runs, arithmetic.siblings, binary.runs, binary.siblings⟩
      p binary j (traceFromText texts j) hbits
      (rowIndex j) (wordIndex j) = true
  flatGeometry : ∀ j : Fin 34, j.val < hidden →
    ((traceFromText texts j).nonceBit == 512 * (laneIndex * hidden + j.val)) &&
    ((traceFromText texts j).affineRows[0]! ==
      784502 * (laneIndex * hidden + j.val)) = true

/-- The public geometry controls are the fields of the same typed signed
packet certificates used by the surrogate replay. -/
def PublicLaneInput.controls
    (p : CertifiedSection H.code.k e t (256*m))
    (laneIndex : ℕ) (hbits : 512 ≤ 256*m)
    (entry : PublicLaneInput p laneIndex hbits) :
    V2WalletWirePublicLayout.Controls :=
  ⟨entry.arithmetic.runs, entry.arithmetic.siblings,
    entry.binary.runs, entry.binary.siblings⟩

/-- Build the actual lane from the public sections and checked source-row
layout. The physical fragment and bit ports are produced by
`layoutOfChecked`. -/
def laneOfChecked
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (laneIndex : ℕ) (hbits : 512 ≤ 256*m)
    (entry : PublicLaneInput p laneIndex hbits) :
    Lane (p.binaryBranch sites site depth positive shapes) where
  seed := entry.seed
  phase := entry.phase
  arithmetic := entry.arithmetic
  binary := entry.binary
  sealBytes := entry.sealBytes
  hidden := entry.hidden
  bound := entry.bound
  layout := (layoutOfCheckedAt laneIndex (entry.controls) p sites site depth positive shapes
    entry.binary entry.hidden hbits entry.texts entry.rowIndex entry.wordIndex
    entry.parsed entry.layoutCheck).val
  claims := entry.claims
  path := entry.path

/-- The lane's source trace is precisely the one returned by parsing its
public row text, including its native lane and nonce offsets. -/
theorem laneOfChecked_parsed
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (laneIndex : ℕ) (hbits : 512 ≤ 256*m)
    (entry : PublicLaneInput p laneIndex hbits)
    (j : Fin 34) (hj : j.val < entry.hidden) :
    V2SignedPrivateTraceCheck.parse (entry.texts j) =
      some ((laneOfChecked p sites site depth positive shapes laneIndex hbits entry).layout.trace j) :=
  (layoutOfCheckedAt laneIndex entry.controls p sites site depth positive shapes
    entry.binary entry.hidden hbits entry.texts entry.rowIndex entry.wordIndex
    entry.parsed entry.layoutCheck).property.1 j hj

/-- Parsed traces are checked against this wallet's actual lane and nonce
start, so selected columns cannot reuse the seed-41 lane-zero geometry. -/
theorem laneOfChecked_geometry
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (laneIndex : ℕ) (hbits : 512 ≤ 256*m)
    (entry : PublicLaneInput p laneIndex hbits)
    (j : Fin 34) (hj : j.val < entry.hidden) :
    let trace := (laneOfChecked p sites site depth positive shapes
      laneIndex hbits entry).layout.trace j
    trace.lane = laneIndex ∧ trace.ordinal = j.val ∧
      trace.nonceOffset = V2SignedPrivateNonce.nonceStart entry.controls + 64*j.val :=
  (layoutOfCheckedAt laneIndex entry.controls p sites site depth positive shapes
    entry.binary entry.hidden hbits entry.texts entry.rowIndex entry.wordIndex
    entry.parsed entry.layoutCheck).property.2 j hj

/-- The uniform H-leaves policy fixes the per-wallet nonce-bit and first
affine-row origins at the flat source ordinal. Both equalities come from
public comparisons on the parsed control text. -/
theorem laneOfChecked_flat_geometry
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (laneIndex : ℕ) (hbits : 512 ≤ 256*m)
    (entry : PublicLaneInput p laneIndex hbits)
    (j : Fin 34) (hj : j.val < entry.hidden) :
    let trace := (laneOfChecked p sites site depth positive shapes
      laneIndex hbits entry).layout.trace j
    trace.nonceBit = 512 * (laneIndex * entry.hidden + j.val) ∧
      trace.affineRows[0]! = 784502 * (laneIndex * entry.hidden + j.val) := by
  have hcheck := entry.flatGeometry j hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
  have hfrom := traceFromText_parsed entry.texts j (entry.parsed j hj)
  have hto := laneOfChecked_parsed p sites site depth positive shapes
    laneIndex hbits entry j hj
  have htrace : traceFromText entry.texts j =
      (laneOfChecked p sites site depth positive shapes
        laneIndex hbits entry).layout.trace j :=
    Option.some.inj (hfrom.symm.trans hto)
  dsimp only
  rw [← htrace]
  exact ⟨hcheck.1, of_decide_eq_true hcheck.2⟩

def checkedLanes
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (hbits : 512 ≤ 256*m)
    (entries : (lane : Fin B) → PublicLaneInput p lane.val hbits) :
    Fin B → Lane (p.binaryBranch sites site depth positive shapes) :=
  fun lane => laneOfChecked p sites site depth positive shapes
    lane.val hbits (entries lane)

/-- Public candidate data for one selected digest. These are the precise
inputs checked by `publicColumn_of_checked_raw`; the source section itself
is shared by the entire ordered block. -/
structure ColumnEvidence
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (v : Lane (p.binaryBranch sites site depth positive shapes))
    (i : HInput) (j : Fin 34) (hj : j.val < v.hidden) where
  shaTrace : AggregateNativeSHATrace.Trace
  outputs : Array ℕ
  gateRow : Fin shaTrace.gateCount → Fin e
  pinRow : Fin 256 → Fin e
  rawSha : rawShaCheck p shaTrace outputs
    (v.layout.bitPorts j hj).zeroCell
    (v.layout.trace j).firstWordBit
    (fun z => (v.layout.trace j).nonceCells[z.val]!) (v.claims j)
    gateRow pinRow = true
  shape : shaTrace.shapeCheck = true
  leaf : AggregateNativeSHAGenericSchedule.leafCheck shaTrace outputs = true
  final : AggregateNativeSHAGenericSchedule.leafFinalFeedCheck = true
  rowText : String
  parsed : V2SignedPrivateTraceCheck.parse rowText = some (v.layout.trace j)
  affine : parsedAffineCheck v.binary i j rowText = true

/-- For a lane built by `laneOfChecked`, the parser equality is supplied by
the layout construction. The caller supplies only the SHA candidate and its
Boolean row, shape, and affine checks. -/
structure CheckedColumnInput
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (laneIndex : ℕ) (hbits : 512 ≤ 256*m)
    (entry : PublicLaneInput p laneIndex hbits)
    (i : HInput) (j : Fin 34) (hj : j.val < entry.hidden) where
  shaTrace : AggregateNativeSHATrace.Trace
  outputs : Array ℕ
  gateRow : Fin shaTrace.gateCount → Fin e
  pinRow : Fin 256 → Fin e
  rawSha : rawShaCheck p shaTrace outputs
    ((laneOfChecked p sites site depth positive shapes laneIndex hbits entry).layout.bitPorts j hj).zeroCell
    ((laneOfChecked p sites site depth positive shapes laneIndex hbits entry).layout.trace j).firstWordBit
    (fun z => ((laneOfChecked p sites site depth positive shapes laneIndex hbits entry).layout.trace j).nonceCells[z.val]!)
    (entry.claims j) gateRow pinRow = true
  shape : shaTrace.shapeCheck = true
  leaf : AggregateNativeSHAGenericSchedule.leafCheck shaTrace outputs = true
  final : AggregateNativeSHAGenericSchedule.leafFinalFeedCheck = true
  affine : parsedAffineCheck entry.binary i j (entry.texts j) = true

def CheckedColumnInput.toColumnEvidence
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (laneIndex : ℕ) (hbits : 512 ≤ 256*m)
    (entry : PublicLaneInput p laneIndex hbits)
    (i : HInput) (j : Fin 34) (hj : j.val < entry.hidden)
    (ev : CheckedColumnInput p sites site depth positive shapes laneIndex hbits entry i j hj) :
    ColumnEvidence p sites site depth positive shapes
      (laneOfChecked p sites site depth positive shapes laneIndex hbits entry) i j hj where
  shaTrace := ev.shaTrace
  outputs := ev.outputs
  gateRow := ev.gateRow
  pinRow := ev.pinRow
  rawSha := ev.rawSha
  shape := ev.shape
  leaf := ev.leaf
  final := ev.final
  rowText := entry.texts j
  parsed := laneOfChecked_parsed p sites site depth positive shapes laneIndex hbits entry j hj
  affine := ev.affine

/-- The raw source comparison constructs a typed physical column from the
candidate. It also retains the byte-section provenance proved by the pin
checker. -/
def column_of_evidence
    (data : ByteArray) (start : ℕ)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (certified : certify? data start H.code.k e t (256*m) = some p)
    (v : Lane (p.binaryBranch sites site depth positive shapes))
    (i : HInput) (j : Fin 34) (hj : j.val < v.hidden)
    (ev : ColumnEvidence p sites site depth positive shapes v i j hj) :
    PublicColumn (p.binaryBranch sites site depth positive shapes)
      v.binary v.hidden v.layout i j hj (v.claims j) :=
  (publicColumn_of_checked_raw data start p sites site depth positive shapes certified
    v.binary v.hidden v.layout i j hj (v.claims j)
    ev.shaTrace ev.outputs ev.gateRow ev.pinRow ev.rawSha ev.shape ev.leaf ev.final
    ev.rowText ev.parsed ev.affine).val

/-- The checked lane consumed by fixed and variable knowledge theorems is
assembled directly from the public verifier and raw physical row checks. -/
noncomputable def checked_of_evidence
    (data : ByteArray) (start : ℕ)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (certified : certify? data start H.code.k e t (256*m) = some p)
    (v : Lane (p.binaryBranch sites site depth positive shapes))
    (cap : ℕ) (sys : SystemMeta) (params statement : ByteArray)
    (publicOK : verify v cap sys params statement = true)
    (columns : ∀ (i : HInput),
      loadH v.surrogate cap sys params statement v.binary = some i →
      ∀ j : Fin 34, (hj : j.val < v.hidden) →
        ColumnEvidence p sites site depth positive shapes v i j hj) :
    Checked v cap sys params statement :=
  checked_of_verify v cap sys params statement publicOK (by
    intro i loaded j hj
    exact ⟨column_of_evidence data start p sites site depth positive shapes certified
      v i j hj (columns i loaded j hj)⟩)

/-- One common certified source section yields all lane certificates for the
ROM and QROM knowledge statements. -/
noncomputable def checked_block_of_evidence
    (data : ByteArray) (start : ℕ)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (certified : certify? data start H.code.k e t (256*m) = some p)
    (lanes : Fin B → Lane (p.binaryBranch sites site depth positive shapes))
    (cap : ℕ) (sys : SystemMeta) (params : ByteArray)
    (statements : Fin B → ByteArray)
    (publicOK : ∀ lane, verify (lanes lane) cap sys params (statements lane) = true)
    (columns : ∀ lane (i : HInput),
      loadH (lanes lane).surrogate cap sys params (statements lane)
        (lanes lane).binary = some i →
      ∀ j : Fin 34, (hj : j.val < (lanes lane).hidden) →
        ColumnEvidence p sites site depth positive shapes (lanes lane) i j hj) :
    ∀ lane, Checked (lanes lane) cap sys params (statements lane) :=
  fun lane => checked_of_evidence data start p sites site depth positive shapes certified
    (lanes lane) cap sys params (statements lane) (publicOK lane) (columns lane)

/-- One byte-certified native binary program and its physical selected-column
checks suffice for the whole ordered signed-wallet block. No `Checked` or
`PublicColumn` witness is a premise. -/
theorem accepts_checked_block
    (data : ByteArray) (start : ℕ)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (certified : certify? data start H.code.k e t (256*m) = some p)
    (lanes : Fin B → Lane (p.binaryBranch sites site depth positive shapes))
    (cap : ℕ) (sys : SystemMeta) (params : ByteArray)
    (statements : Fin B → ByteArray)
    (publicOK : ∀ lane, verify (lanes lane) cap sys params (statements lane) = true)
    (columns : ∀ lane (i : HInput),
      loadH (lanes lane).surrogate cap sys params (statements lane)
        (lanes lane).binary = some i →
      ∀ j : Fin 34, (hj : j.val < (lanes lane).hidden) →
        ColumnEvidence p sites site depth positive shapes (lanes lane) i j hj)
    (w : GKRClaims.Coordinate H.code.k → GF2_256)
    (literal : AggregateNativeScheme.Literal
      (p.binaryBranch sites site depth positive shapes) w) :
    PairedWalletReplay.accepts
      (aProgram cap sys (SignedPaymentReductions.concrete params sys))
      (hProgram cap sys (SignedPaymentReductions.concrete params sys))
      (joint sys) (fun _ => ()) statements
      (SignedPaymentPrivateColumnKnowledge.packets
        (p.binaryBranch sites site depth positive shapes) lanes w literal) := by
  exact SignedPaymentPrivateColumnKnowledge.checked_accepts
    (p.binaryBranch sites site depth positive shapes) lanes cap params sys statements
    (checked_block_of_evidence data start p sites site depth positive shapes certified
      lanes cap sys params statements publicOK columns) w literal

/-- The security certificate produced by the fully public layout and raw
column checks. Its output is directly accepted by the fixed and variable
ROM/QROM knowledge theorems. -/
noncomputable def checked_block_from_checked_layout
    (data : ByteArray) (start : ℕ)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (certified : certify? data start H.code.k e t (256*m) = some p)
    (hbits : 512 ≤ 256*m)
    (entries : (lane : Fin B) → PublicLaneInput p lane.val hbits)
    (cap : ℕ) (sys : SystemMeta) (params : ByteArray)
    (statements : Fin B → ByteArray)
    (publicOK : ∀ lane,
      verify (checkedLanes p sites site depth positive shapes hbits entries lane)
        cap sys params (statements lane) = true)
    (columns : ∀ lane (i : HInput),
      loadH (checkedLanes p sites site depth positive shapes hbits entries lane).surrogate
        cap sys params (statements lane)
        (checkedLanes p sites site depth positive shapes hbits entries lane).binary = some i →
      ∀ j : Fin 34,
        (hj : j.val < (entries lane).hidden) →
        CheckedColumnInput p sites site depth positive shapes lane.val hbits
          (entries lane) i j hj)
    : ∀ lane, Checked
      (checkedLanes p sites site depth positive shapes hbits entries lane)
      cap sys params (statements lane) := by
  apply checked_block_of_evidence data start p sites site depth positive shapes certified
    (checkedLanes p sites site depth positive shapes hbits entries)
    cap sys params statements publicOK
  intro lane i loaded j hj
  change j.val < (entries lane).hidden at hj
  exact (columns lane i loaded j hj).toColumnEvidence
    p sites site depth positive shapes lane.val hbits (entries lane) i j hj

/-- The public lane records build their own parsed, byte-checked layouts.
Callers supply only source bytes, finite public checks, and the extracted
binary literal; no semantic `Layout` value appears in this interface. -/
theorem accepts_from_checked_layout
    (data : ByteArray) (start : ℕ)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (certified : certify? data start H.code.k e t (256*m) = some p)
    (hbits : 512 ≤ 256*m)
    (entries : (lane : Fin B) → PublicLaneInput p lane.val hbits)
    (cap : ℕ) (sys : SystemMeta) (params : ByteArray)
    (statements : Fin B → ByteArray)
    (publicOK : ∀ lane,
      verify (checkedLanes p sites site depth positive shapes hbits entries lane)
        cap sys params (statements lane) = true)
    (columns : ∀ lane (i : HInput),
      loadH (checkedLanes p sites site depth positive shapes hbits entries lane).surrogate
        cap sys params (statements lane)
        (checkedLanes p sites site depth positive shapes hbits entries lane).binary = some i →
      ∀ j : Fin 34,
        (hj : j.val < (entries lane).hidden) →
        CheckedColumnInput p sites site depth positive shapes lane.val hbits
          (entries lane) i j hj)
    (w : GKRClaims.Coordinate H.code.k → GF2_256)
    (literal : AggregateNativeScheme.Literal
      (p.binaryBranch sites site depth positive shapes) w) :
    PairedWalletReplay.accepts
      (aProgram cap sys (SignedPaymentReductions.concrete params sys))
      (hProgram cap sys (SignedPaymentReductions.concrete params sys))
      (joint sys) (fun _ => ()) statements
      (SignedPaymentPrivateColumnKnowledge.packets
        (p.binaryBranch sites site depth positive shapes)
        (checkedLanes p sites site depth positive shapes hbits entries) w literal) := by
  exact SignedPaymentPrivateColumnKnowledge.checked_accepts
    (p.binaryBranch sites site depth positive shapes)
    (checkedLanes p sites site depth positive shapes hbits entries)
    cap params sys statements
    (checked_block_from_checked_layout data start p sites site depth positive shapes
      certified hbits entries cap sys params statements publicOK columns) w literal

end GordieHowe.Folding.SignedPaymentPrivateColumnCheckedBlock
