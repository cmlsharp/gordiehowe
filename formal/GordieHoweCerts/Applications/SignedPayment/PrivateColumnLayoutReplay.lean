-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnPinReplay

@[expose] public section

/-!
# Parsed compact-leaf layout from indexed source rows

Each selected row-control text is parsed by the native trace parser. One
`checkRows` pass classifies the byte-derived source corners, then verifies
112 compact rows and 56 × 128 Boolean word-bit rows by array lookup. Public
row flags, native nonce slots, and row indices are checked separately.
-/

namespace GordieHowe.Folding.SignedPaymentPrivateColumnLayoutReplay

open GordieHowe GordieHowe.QROM GordieHowe.SPBCS
open GordieHowe.Folding.V2SignedPrivatePinDecode
open GordieHowe.Folding.V2SignedPrivateSourceEmbed
open GordieHowe.Folding.V2SignedPrivateTraceCheck
open GordieHowe.Folding.V2SignedPrivateCorners
open GordieHowe.Folding.V2SignedPrivateOrderedRows
open GordieHowe.Folding.SignedPaymentPrivateColumnDecode
open GordieHowe.Folding.V2SignedFreshCompletion
open GordieHowe.Folding.V2SignedPrivateNonce
open GordieHowe.Folding.V2WalletWirePublicLayout
open GordieHowe.Folding.V2WalletWireSignedRows

variable {k e t bits : ℕ}

/-- Both finite families of source equations are checked from one set of
buckets. Row indices are finite candidates whose numeric values are checked
against the parsed trace. -/
def requests (trace : Trace) (rowIndex : Fin 112 → Fin e)
    (wordIndex : Fin 56 → Fin 128 → Fin e) :
    Fin (112 + 56 * 128) → Fin e × List Corner :=
  Fin.append
    (fun u => (rowIndex u, (trace.rows[u.val]!).2))
    (fun z =>
      let pair := finProdFinEquiv.symm z
      (wordIndex pair.1 pair.2,
        [⟨trace.slotsShape.wordBit pair.1 pair.2,
            trace.slotsShape.wordBit pair.1 pair.2, 1⟩,
         ⟨trace.slotsShape.wordBit pair.1 pair.2, 0, 1⟩]))

/-- All source-row work uses the one-pass indexed checker. The other tests
compare finite public indices and flags with the parsed row-control values. -/
def nativeNonceIndex (trace : Trace) (hbits : 512 ≤ bits)
    (z : Fin 512) : Fin bits :=
  ⟨(trace.nonceBit + z.val) % bits, Nat.mod_lt _ (by omega)⟩

/-- The lane and ordinal are checked against the selected public position;
the native bit index is checked at the trace's actual nonce-bit base. -/
def columnCheckAt (lane : ℕ) (p : CertifiedSection k e t bits)
    (base : HCert) (j : Fin 34) (trace : Trace)
    (hbits : 512 ≤ bits)
    (rowIndex : Fin 112 → Fin e)
    (wordIndex : Fin 56 → Fin 128 → Fin e) : Bool :=
  trace.matches &&
  decide (trace.lane = lane ∧ trace.ordinal = j.val) &&
  decide (∀ u : Fin 112, (rowIndex u).val = (trace.rows[u.val]!).1) &&
  decide (∀ i : Fin 56, ∀ b : Fin 128,
    (wordIndex i b).val = trace.wordRows[i.val]! + 1 + b.val) &&
  decide (∀ z : Fin 512,
    (nativeNonceIndex trace hbits z).val = trace.nonceCells[z.val]! ∧
    p.bitSlot (nativeNonceIndex trace hbits z) = trace.nonceCells[z.val]!) &&
  decide (∀ i : Fin 54,
    flagAt base.rows (finProdFinEquiv (i, j)).val =
      some (trace.sources[i.val]!.short)) &&
  checkRows p (requests trace rowIndex wordIndex)

/-- Compatibility entry point for a single first lane. Multi-lane callers
use `columnCheckAt` with their actual lane number. -/
def columnCheck (p : CertifiedSection k e t bits)
    (base : HCert) (j : Fin 34) (trace : Trace)
    (hbits : 512 ≤ bits)
    (rowIndex : Fin 112 → Fin e)
    (wordIndex : Fin 56 → Fin 128 → Fin e) : Bool :=
  columnCheckAt 0 p base j trace hbits rowIndex wordIndex

/-- The packet-derived controls determine the physical private nonce byte
offset for this ordinal. The relative source-row check above binds its lane,
ordinal, and nonce-bit address independently. -/
def columnCheckAtControls (lane : ℕ) (controls : Controls)
    (p : CertifiedSection k e t bits)
    (base : HCert) (j : Fin 34) (trace : Trace)
    (hbits : 512 ≤ bits)
    (rowIndex : Fin 112 → Fin e)
    (wordIndex : Fin 56 → Fin 128 → Fin e) : Bool :=
  columnCheckAt lane p base j trace hbits rowIndex wordIndex &&
    decide (trace.nonceOffset = nonceStart controls + 64*j.val)

/-- A passing finite check constructs the semantic fragments required by
`Layout`, with no separate source-row certificate. -/
def columnCheckAt_sound (lane : ℕ) (p : CertifiedSection k e t bits)
    (base : HCert) (j : Fin 34) (trace : Trace)
    (hbits : 512 ≤ bits)
    (rowIndex : Fin 112 → Fin e)
    (wordIndex : Fin 56 → Fin 128 → Fin e)
    (ok : columnCheckAt lane p base j trace hbits rowIndex wordIndex = true) :
    { _ports : BitPorts p.program trace //
      Fragment p.program trace ∧ trace.matches = true ∧
      trace.lane = lane ∧ trace.ordinal = j.val ∧
      (∀ i : Fin 54,
        flagAt base.rows (finProdFinEquiv (i, j)).val =
          some (trace.sources[i.val]!.short)) } := by
  simp only [columnCheckAt, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨hmatch, ⟨hlane, hordinal⟩⟩, hrowId⟩,
    hwordId⟩, hnonce⟩, hflags⟩, hrows⟩
  have hsource := (checkRows_iff p (requests trace rowIndex wordIndex)).mp hrows
  have hrow (n : Fin e) (expected : List Corner)
      (h : typedBaseRow p n = expected) :
      nonzeroRow (sourceRow p.program (p.program.sourceEquation n)) = expected := by
    rw [certifiedRows_typed_source p n, certifiedRows_typed_base p n]
    exact h
  have hfragment : Fragment p.program trace := by
    refine ⟨?_, ?_⟩
    · intro u
      have hu := (rowIndex u).isLt
      rw [hrowId u] at hu
      exact hu
    · intro u
      have hu := hsource (Fin.castAdd (56 * 128) u)
      simp only [requests, Fin.append_left] at hu
      have hid : rowIndex u = ⟨(trace.rows[u.val]!).1, by
          have hlt := (rowIndex u).isLt
          rw [hrowId u] at hlt
          exact hlt⟩ := Fin.ext (hrowId u)
      simpa only [hid] using hrow (rowIndex u) _ hu
  have hports : BitPorts p.program trace := by
    refine {
      zeroCell := p.zeroSlot
      zeroSlot := p.zeroPad_from_bytes
      nonceIndex := nativeNonceIndex trace hbits
      nonceIndexVal := ?_
      nonceSlot := ?_
      wordBitRow := wordIndex
      wordBitRowId := hwordId
      wordBitCorners := ?_ }
    · intro z
      exact (hnonce z).1
    · intro z
      rw [p.bitCell_from_bytes]
      exact congrArg (1 + ·) (hnonce z).2
    · intro i b
      have hz := hsource (Fin.natAdd 112 (finProdFinEquiv (i, b)))
      simp only [requests, Fin.append_right, finProdFinEquiv.symm_apply_apply] at hz
      exact hrow (wordIndex i b) _ hz
  exact ⟨hports, ⟨hfragment, hmatch, hlane, hordinal, hflags⟩⟩

def columnCheck_sound (p : CertifiedSection k e t bits)
    (base : HCert) (j : Fin 34) (trace : Trace)
    (hbits : 512 ≤ bits)
    (rowIndex : Fin 112 → Fin e)
    (wordIndex : Fin 56 → Fin 128 → Fin e)
    (ok : columnCheck p base j trace hbits rowIndex wordIndex = true) :
    { _ports : BitPorts p.program trace //
      Fragment p.program trace ∧ trace.matches = true ∧
      (∀ i : Fin 54,
        flagAt base.rows (finProdFinEquiv (i, j)).val =
          some (trace.sources[i.val]!.short)) } := by
  let fact := columnCheckAt_sound 0 p base j trace hbits rowIndex wordIndex ok
  exact ⟨fact.val, ⟨fact.property.1, fact.property.2.1,
    fact.property.2.2.2.2⟩⟩

/-- An inert trace for unselected ordinals; selected ordinals are required to
parse successfully and are never read through this default. -/
def emptyTrace : Trace where
  lane := 0
  ordinal := 0
  nonceOffset := 0
  nonceBit := 0
  firstWordBit := 0
  slots := #[]
  nonceCells := #[]
  base := (0, 0)
  coeff := #[]
  beta := #[]
  sources := #[]
  affineRows := #[]
  wordRows := #[]
  canonicalRows := #[]
  rows := #[]

def traceFromText (texts : Fin 34 → String) (j : Fin 34) : Trace :=
  (V2SignedPrivateTraceCheck.parse (texts j)).getD emptyTrace

theorem traceFromText_parsed (texts : Fin 34 → String) (j : Fin 34)
    (hparse : (V2SignedPrivateTraceCheck.parse (texts j)).isSome = true) :
    V2SignedPrivateTraceCheck.parse (texts j) = some (traceFromText texts j) := by
  cases h : V2SignedPrivateTraceCheck.parse (texts j) with
  | none => simp [h] at hparse
  | some trace => simp [traceFromText, h]

/-- The actual selected-column layout is computed from the parsed row text.
All field source fragments and bit ports come from finite indexed checks. -/
def layoutOfChecked
    {b m : ℕ} {H : SwitchChain.Oracle GF2_256}
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (base : HCert) (hidden : ℕ) (hbits : 512 ≤ 256*m)
    (texts : Fin 34 → String)
    (rowIndex : Fin 34 → Fin 112 → Fin e)
    (wordIndex : Fin 34 → Fin 56 → Fin 128 → Fin e)
    (hparse : ∀ j : Fin 34, j.val < hidden →
      (V2SignedPrivateTraceCheck.parse (texts j)).isSome = true)
    (hcheck : ∀ j : Fin 34, j.val < hidden →
      columnCheck p base j (traceFromText texts j) hbits
        (rowIndex j) (wordIndex j) = true) :
    { D : Layout (p.binaryBranch sites site depth positive shapes) base hidden //
      ∀ j : Fin 34, j.val < hidden →
        V2SignedPrivateTraceCheck.parse (texts j) = some (D.trace j) } := by
  let tr := traceFromText texts
  let facts (j : Fin 34) (hj : j.val < hidden) :=
    columnCheck_sound p base j (tr j) hbits
      (rowIndex j) (wordIndex j) (hcheck j hj)
  refine ⟨{
    trace := tr
    fragment := fun j hj => (facts j hj).property.1
    bitPorts := fun j hj => (facts j hj).val
    rowMatch := fun j hj => (facts j hj).property.2.1
    sourceFlag := fun i j hj => (facts j hj).property.2.2 i }, ?_⟩
  intro j hj
  exact traceFromText_parsed texts j (hparse j hj)

/-- Multi-lane constructor: the trace's exported lane and ordinal must match
the selected public lane and native column ordinal. -/
def layoutOfCheckedAt
    {b m : ℕ} {H : SwitchChain.Oracle GF2_256}
    (lane : ℕ) (controls : Controls)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : SwitchFlatSchedule.ShapeChain GF2_256 H.code.k depth)
    (base : HCert) (hidden : ℕ) (hbits : 512 ≤ 256*m)
    (texts : Fin 34 → String)
    (rowIndex : Fin 34 → Fin 112 → Fin e)
    (wordIndex : Fin 34 → Fin 56 → Fin 128 → Fin e)
    (hparse : ∀ j : Fin 34, j.val < hidden →
      (V2SignedPrivateTraceCheck.parse (texts j)).isSome = true)
    (hcheck : ∀ j : Fin 34, j.val < hidden →
      columnCheckAtControls lane controls p base j (traceFromText texts j) hbits
        (rowIndex j) (wordIndex j) = true) :
    { D : Layout (p.binaryBranch sites site depth positive shapes) base hidden //
      (∀ j : Fin 34, j.val < hidden →
        V2SignedPrivateTraceCheck.parse (texts j) = some (D.trace j)) ∧
      (∀ j : Fin 34, j.val < hidden →
        (D.trace j).lane = lane ∧ (D.trace j).ordinal = j.val ∧
        (D.trace j).nonceOffset = nonceStart controls + 64*j.val) } := by
  let tr := traceFromText texts
  let checked (j : Fin 34) (hj : j.val < hidden) :
      columnCheckAt lane p base j (tr j) hbits
        (rowIndex j) (wordIndex j) = true ∧
      (tr j).nonceOffset = nonceStart controls + 64*j.val := by
    simpa only [columnCheckAtControls, Bool.and_eq_true,
      decide_eq_true_eq] using hcheck j hj
  let facts (j : Fin 34) (hj : j.val < hidden) :=
    columnCheckAt_sound lane p base j (tr j) hbits
      (rowIndex j) (wordIndex j) (checked j hj).1
  refine ⟨{
    trace := tr
    fragment := fun j hj => (facts j hj).property.1
    bitPorts := fun j hj => (facts j hj).val
    rowMatch := fun j hj => (facts j hj).property.2.1
    sourceFlag := fun i j hj => (facts j hj).property.2.2.2.2 i },
    ⟨?_, ?_⟩⟩
  · intro j hj
    exact traceFromText_parsed texts j (hparse j hj)
  · intro j hj
    exact ⟨(facts j hj).property.2.2.1,
      (facts j hj).property.2.2.2.1,
      (checked j hj).2⟩

end GordieHowe.Folding.SignedPaymentPrivateColumnLayoutReplay
