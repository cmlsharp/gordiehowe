-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeScheme
public import GordieHowe.ProofSystem.Folding.V2SignedPrivateTraceCheck
public import GordieHowe.ProofSystem.Folding.V2SignedPrivateCompleted

@[expose] public section

/-!
# The compact H row fragment inside an extracted aggregation assignment

The native program's source row is represented by its entire ordered corner
vector, including all other program rows. A fragment certificate checks the
112 chosen row numbers and compares their nonzero corners to the compact
leaf trace. No wallet acceptance predicate appears in this adapter.
-/

namespace GordieHowe.Folding.V2SignedPrivateSourceEmbed

open GordieHowe GordieHowe.Folding.AggregateNativeRows
open GordieHowe.Folding.V2SignedPrivateCorners
open GordieHowe.Folding.V2SignedPrivateTraceCheck
open GordieHowe.Folding.V2SignedPrivateOuter

def numericSlot {k : ℕ} : Option (GKRClaims.Coordinate k) → ℕ
  | none => 0
  | some (q, lane) => 1 + 16 * q.val + lane.val

def sourceCorner {k e : ℕ}
    (c : SourceCorner GF2_256 k e) : Corner :=
  ⟨numericSlot c.left, numericSlot c.right, c.coefficient⟩

/-- Exact ordered source corners of one native equation, with zero-weight
placeholders for all other rows. Filtering them preserves row evaluation. -/
def sourceRow {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (n : Fin P.equations) : List Corner :=
  List.ofFn fun i : Fin P.terms =>
    if (P.entry i).equation = n then sourceCorner (P.entry i)
    else ⟨0, 0, 0⟩

theorem numericSlot_value {k : ℕ} (w : GKRClaims.Coordinate k → GF2_256)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin k, ∀ lane : Fin 16,
      v (1 + 16 * q.val + lane.val) = w (q, lane))
    (x : Option (GKRClaims.Coordinate k)) :
    v (numericSlot x) = x.elim 1 w := by
  cases x with
  | none => exact hone
  | some x =>
      rcases x with ⟨q, lane⟩
      exact hcoord q lane

theorem sourceRow_eval {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits)
    (w : GKRClaims.Coordinate k → GF2_256)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin k, ∀ lane : Fin 16,
      v (1 + 16 * q.val + lane.val) = w (q, lane))
    (n : Fin P.equations) :
    rowEval v (sourceRow P n) = P.literal w n := by
  simp only [rowEval, sourceRow, List.map_ofFn, List.sum_ofFn,
    Program.literal]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (P.entry i).equation = n
  · simp [hi, sourceCorner, Corner.eval,
      numericSlot_value w v hone hcoord]
    ring
  · simp [hi, Corner.eval]

/-- A finite structural embedding of the 112 local rows in the full native
program. The `corners` field is decidable for an exported `Program.base` and
the fixed row trace; it checks all source terms, not just their evaluations. -/
structure Fragment {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (t : Trace) where
  rowBound : ∀ i : Fin 112, (t.rows[i.val]!).1 < e
  corners : ∀ i : Fin 112,
    nonzeroRow (sourceRow P
      (P.sourceEquation ⟨(t.rows[i.val]!).1, rowBound i⟩)) =
      (t.rows[i.val]!).2

/-- Executable, finite comparison of every selected source row's complete
ordered corner list. A certificate can therefore be checked without storing
an additional semantic row-evaluation witness. -/
def fragmentCheck {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (t : Trace) : Bool :=
  decide (∀ i : Fin 112,
    if h : (t.rows[i.val]!).1 < e then
      nonzeroRow (sourceRow P
        (P.sourceEquation ⟨(t.rows[i.val]!).1, h⟩)) =
        (t.rows[i.val]!).2
    else False)

theorem fragmentCheck_sound {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (t : Trace)
    (hcheck : fragmentCheck P t = true) : Fragment P t := by
  have h : ∀ i : Fin 112,
      (if hb : (t.rows[i.val]!).1 < e then
        nonzeroRow (sourceRow P
          (P.sourceEquation ⟨(t.rows[i.val]!).1, hb⟩)) =
          (t.rows[i.val]!).2
      else False) := by
    simpa only [fragmentCheck, decide_eq_true_eq] using hcheck
  have hb : ∀ i : Fin 112, (t.rows[i.val]!).1 < e := by
    intro i
    have hi := h i
    by_cases hbound : (t.rows[i.val]!).1 < e
    · exact hbound
    · simp [hbound] at hi
  refine ⟨hb, ?_⟩
  intro i
  have hi := h i
  simpa only [dif_pos (hb i)] using hi

/-- The extracted binary assignment's literal source equations imply all
compact H affine, word-binding and canonicality gates once its public row
fragment and physical slot routing are checked. -/
theorem gates_of_extracted_source {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits)
    (t : Trace) (fragment : Fragment P t)
    (w : GKRClaims.Coordinate k → GF2_256)
    (hliteral : ∀ n : Fin e, P.literal w (P.sourceEquation n) = 0)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin k, ∀ lane : Fin 16,
      v (1 + 16 * q.val + lane.val) = w (q, lane))
    (payload : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (hslots : Interprets t.slotsShape v payload cells inverse)
    (hmatch : t.matches = true) :
    PayloadGates t.base t.coefficients t.betas (t.beta[0]!)
      t.placeholder payload cells ∧
    CanonicalGates (fun i => t.sources[i.val]!.short)
      payload cells inverse := by
  apply t.matched_rows_sound v payload cells inverse hslots hmatch
  intro i
  let n : Fin e := ⟨(t.rows[i.val]!).1, fragment.rowBound i⟩
  have hrow : rowEval v (t.rows[i.val]!).2 =
      P.literal w (P.sourceEquation n) := by
    rw [← fragment.corners i, nonzeroRow_eval]
    exact sourceRow_eval P w v hone hcoord (P.sourceEquation n)
  exact hrow.trans (hliteral n)

/-- The same projection starts directly from the fixed quadratic system
fact carried by an extracted aggregation assignment. -/
theorem gates_of_system_holds {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits)
    (t : Trace) (fragment : Fragment P t)
    (w : GKRClaims.Coordinate k → GF2_256)
    (hholds : P.system.Holds w)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin k, ∀ lane : Fin 16,
      v (1 + 16 * q.val + lane.val) = w (q, lane))
    (payload : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (hslots : Interprets t.slotsShape v payload cells inverse)
    (hmatch : t.matches = true) :
    PayloadGates t.base t.coefficients t.betas (t.beta[0]!)
      t.placeholder payload cells ∧
    CanonicalGates (fun i => t.sources[i.val]!.short)
      payload cells inverse := by
  exact gates_of_extracted_source P t fragment w
    ((P.system_holds_iff w).mp hholds).1 v hone hcoord payload cells inverse
    hslots hmatch

/-- `AggregateNativeScheme.Literal` is the per-field fact in the actual
two-field extraction relation. Its first component supplies all 112 row
zeros after the structural fragment certificate is checked. -/
theorem gates_of_branch_literal {O : SwitchChain.Oracle GF2_256}
    {b m : ℕ} (R : AggregateNativeScheme.Branch O b m)
    (t : Trace) (fragment : Fragment R.program t)
    (w : GKRClaims.Coordinate O.code.k → GF2_256)
    (hliteral : AggregateNativeScheme.Literal R w)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin O.code.k, ∀ lane : Fin 16,
      v (1 + 16 * q.val + lane.val) = w (q, lane))
    (payload : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (hslots : Interprets t.slotsShape v payload cells inverse)
    (hmatch : t.matches = true) :
    PayloadGates t.base t.coefficients t.betas (t.beta[0]!)
      t.placeholder payload cells ∧
    CanonicalGates (fun i => t.sources[i.val]!.short)
      payload cells inverse := by
  exact gates_of_extracted_source R.program t fragment w hliteral.1
    v hone hcoord payload cells inverse hslots hmatch

/-- The native SHA emitter has unit-weight corners. This translation keeps
their order and physical one-based slot addresses. -/
def termCorners (row : AggregateNativeSHATrace.Row) : List Corner :=
  row.map fun p => ⟨p.1, p.2, 1⟩

theorem termCorners_eval (v : ℕ → GF2_256)
    (row : AggregateNativeSHATrace.Row) :
    rowEval v (termCorners row) = AggregateNativeSHAEmitter.termSum v row := by
  simp [rowEval, termCorners, AggregateNativeSHAEmitter.termSum,
    Corner.eval, List.map_map,
    Function.comp_def]
  rfl

/-- Structural source-row embedding for every reindexed SHA gate and every
public digest pin. The row-number maps are the only indexing data needed
from the full exported binary program. -/
structure SHAFragment {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits)
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (claimed : Fin 32 → GordieHowe.QROM.Byte) where
  gateRow : Fin trace.gateCount → Fin e
  pinRow : Fin 256 → Fin e
  gates : ∀ i : Fin trace.gateCount,
    nonzeroRow (sourceRow P (P.sourceEquation (gateRow i))) =
      termCorners (AggregateNativeSHAPacket.rewire
        (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell)
        (trace.row i.val))
  pins : ∀ i : Fin 256,
    nonzeroRow (sourceRow P (P.sourceEquation (pinRow i))) =
      termCorners (AggregateNativeSHALeafBound.pinRow
        (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell
          (outputs[i.val]!))
        (AggregateNativeSHALeafBound.digestBit claimed i))

def shaFragmentCheck {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits)
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (claimed : Fin 32 → GordieHowe.QROM.Byte)
    (gateRow : Fin trace.gateCount → Fin e)
    (pinRow : Fin 256 → Fin e) : Bool :=
  decide
    ((∀ i : Fin trace.gateCount,
      nonzeroRow (sourceRow P (P.sourceEquation (gateRow i))) =
        termCorners (AggregateNativeSHAPacket.rewire
          (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell)
          (trace.row i.val))) ∧
     (∀ i : Fin 256,
      nonzeroRow (sourceRow P (P.sourceEquation (pinRow i))) =
        termCorners (AggregateNativeSHALeafBound.pinRow
          (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell
            (outputs[i.val]!))
          (AggregateNativeSHALeafBound.digestBit claimed i))))

def shaFragmentOfCheck {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits)
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (claimed : Fin 32 → GordieHowe.QROM.Byte)
    (gateRow : Fin trace.gateCount → Fin e)
    (pinRow : Fin 256 → Fin e)
    (hcheck : shaFragmentCheck P trace outputs zeroCell firstWord nonceCell
      claimed gateRow pinRow = true) :
    SHAFragment P trace outputs zeroCell firstWord nonceCell claimed := by
  have h := hcheck
  simp only [shaFragmentCheck, decide_eq_true_eq] at h
  exact ⟨gateRow, pinRow, h.1, h.2⟩

/-- An extracted literal assignment supplies every quadratic SHA gate and
public digest pin equation in the exact physical source program. -/
theorem sha_rows_of_extracted_source {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits)
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (claimed : Fin 32 → GordieHowe.QROM.Byte)
    (fragment : SHAFragment P trace outputs zeroCell firstWord nonceCell claimed)
    (w : GKRClaims.Coordinate k → GF2_256)
    (hliteral : ∀ n : Fin e, P.literal w (P.sourceEquation n) = 0)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin k, ∀ lane : Fin 16,
      v (1 + 16 * q.val + lane.val) = w (q, lane)) :
    (∀ i : Fin trace.gateCount, AggregateNativeSHAEmitter.termSum v
      (AggregateNativeSHAPacket.rewire
        (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell)
        (trace.row i.val)) = 0) ∧
    (∀ i : Fin 256, AggregateNativeSHAEmitter.termSum v
      (AggregateNativeSHALeafBound.pinRow
        (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell
          (outputs[i.val]!))
        (AggregateNativeSHALeafBound.digestBit claimed i)) = 0) := by
  constructor
  · intro i
    rw [← termCorners_eval, ← fragment.gates i, nonzeroRow_eval,
      sourceRow_eval P w v hone hcoord]
    exact hliteral (fragment.gateRow i)
  · intro i
    rw [← termCorners_eval, ← fragment.pins i, nonzeroRow_eval,
      sourceRow_eval P w v hone hcoord]
    exact hliteral (fragment.pinRow i)

/-- Exact source-program addresses of the zero cell, the 512 selected nonce
bits, and the 7,168 word-bit equations. The latter are the native two-term
Boolean rows emitted immediately after each word-binding row. -/
structure BitPorts {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (t : Trace) where
  zeroCell : ℕ
  zeroSlot : numericSlot (some P.zeroPad) = 1 + zeroCell
  nonceIndex : Fin 512 → Fin bits
  nonceIndexVal : ∀ z, (nonceIndex z).val = t.nonceCells[z.val]!
  nonceSlot : ∀ z, numericSlot (some (P.bitCell (nonceIndex z))) =
    1 + t.nonceCells[z.val]!
  wordBitRow : Fin 56 → Fin 128 → Fin e
  wordBitRowId : ∀ i b, (wordBitRow i b).val = t.wordRows[i.val]! + 1 + b.val
  wordBitCorners : ∀ i b,
    nonzeroRow (sourceRow P (P.sourceEquation (wordBitRow i b))) =
      [⟨t.slotsShape.wordBit i b, t.slotsShape.wordBit i b, 1⟩,
       ⟨t.slotsShape.wordBit i b, 0, 1⟩]

def bitPortsCheck {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (t : Trace)
    (zeroCell : ℕ) (nonceIndex : Fin 512 → Fin bits)
    (wordBitRow : Fin 56 → Fin 128 → Fin e) : Bool :=
  decide
    (numericSlot (some P.zeroPad) = 1 + zeroCell ∧
     (∀ z, (nonceIndex z).val = t.nonceCells[z.val]!) ∧
     (∀ z, numericSlot (some (P.bitCell (nonceIndex z))) =
       1 + t.nonceCells[z.val]!) ∧
     (∀ i b, (wordBitRow i b).val = t.wordRows[i.val]! + 1 + b.val) ∧
     (∀ i b, nonzeroRow (sourceRow P (P.sourceEquation (wordBitRow i b))) =
       [⟨t.slotsShape.wordBit i b, t.slotsShape.wordBit i b, 1⟩,
        ⟨t.slotsShape.wordBit i b, 0, 1⟩]))

def bitPortsOfCheck {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (t : Trace)
    (zeroCell : ℕ) (nonceIndex : Fin 512 → Fin bits)
    (wordBitRow : Fin 56 → Fin 128 → Fin e)
    (hcheck : bitPortsCheck P t zeroCell nonceIndex wordBitRow = true) :
    BitPorts P t := by
  have h := hcheck
  simp only [bitPortsCheck, decide_eq_true_eq] at h
  exact ⟨zeroCell, h.1, nonceIndex, h.2.1, h.2.2.1,
    wordBitRow, h.2.2.2.1, h.2.2.2.2⟩

/-- Literal source bit equations and the exact emitted word-bit row fragment
force every physical nonce/word input cell to be Boolean. -/
theorem bits_of_extracted_source {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (t : Trace)
    (ports : BitPorts P t)
    (w : GKRClaims.Coordinate k → GF2_256)
    (hsource : ∀ n : Fin e, P.literal w (P.sourceEquation n) = 0)
    (hpad : w P.zeroPad = 0)
    (hbits : ∀ z : Fin bits,
      w (P.bitCell z) * (w (P.bitCell z) - 1) = 0)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin k, ∀ lane : Fin 16,
      v (1 + 16 * q.val + lane.val) = w (q, lane)) :
    v (1 + ports.zeroCell) = 0 ∧
      (∀ z : Fin 512,
        v (1 + t.nonceCells[z.val]!) =
          booleanValue (readBoolean (v (1 + t.nonceCells[z.val]!)))) ∧
      (∀ i : Fin 56, ∀ b : Fin 128,
        v (t.slotsShape.wordBit i b) =
          booleanValue (readBoolean (v (t.slotsShape.wordBit i b)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hz := numericSlot_value w v hone hcoord (some P.zeroPad)
    rw [ports.zeroSlot] at hz
    exact hz.trans hpad
  · intro z
    have hz := numericSlot_value w v hone hcoord
      (some (P.bitCell (ports.nonceIndex z)))
    rw [ports.nonceSlot] at hz
    change v (1 + t.nonceCells[z.val]!) = w (P.bitCell (ports.nonceIndex z)) at hz
    have hb := hbits (ports.nonceIndex z)
    rw [← hz] at hb
    exact boolean_gate_sound _ hb
  · intro i b
    have hrow : rowEval v (sourceRow P
        (P.sourceEquation (ports.wordBitRow i b))) = 0 :=
      (sourceRow_eval P w v hone hcoord _).trans
        (hsource (ports.wordBitRow i b))
    rw [← nonzeroRow_eval, ports.wordBitCorners i b] at hrow
    have hgate : v (t.slotsShape.wordBit i b) *
        (v (t.slotsShape.wordBit i b) - 1) = 0 := by
      simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Corner.eval, hone, mul_one] at hrow
      calc
        v (t.slotsShape.wordBit i b) *
            (v (t.slotsShape.wordBit i b) - 1) =
          v (t.slotsShape.wordBit i b) * v (t.slotsShape.wordBit i b) +
            v (t.slotsShape.wordBit i b) := by
              rw [sub_eq_add_neg, CharTwo.neg_eq]
              ring
        _ = 0 := by simpa using hrow
    exact boolean_gate_sound _ hgate

def extractedPayload (t : Trace) (v : ℕ → GF2_256) : PayloadBits :=
  fun i b => readBoolean (v (t.slotsShape.wordBit i b))

def extractedCells (t : Trace) (v : ℕ → GF2_256) : PayloadCells :=
  fun i => v (t.slotsShape.wordCell i)

def extractedInverse (t : Trace) (v : ℕ → GF2_256) :
    Fin 54 → GF2_256 :=
  fun i => v (t.slotsShape.inverseCell i)

def extractedSalt (t : Trace) (v : ℕ → GF2_256) :
    Fin 64 → GordieHowe.QROM.Byte :=
  fun k => WalletBlockReader.packByte fun b : Fin 8 =>
    readBoolean (v (1 + t.nonceCells[8 * k.val + b.val]!))

/-- The nonce bytes of a freshly completed, strictly parsed H packet are
exactly those read from the selected physical binary assignment cells. -/
theorem selected_salt_eq
    (t : Trace) (v : ℕ → GF2_256)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (base : Fin (34 * 64) → GordieHowe.QROM.Byte)
    (nonceBits : Fin (512 * hidden) → Bool)
    (h : Fin (34 * 64) → GordieHowe.QROM.Byte)
    (hnonce : h = V2SignedPrivateNonce.nonceVector hidden hhidden base nonceBits)
    (j : Fin 34) (hj : j.val < hidden)
    (hbits : ∀ z : Fin 512,
      nonceBits ⟨512 * j.val + z.val, by omega⟩ =
        readBoolean (v (1 + t.nonceCells[z.val]!))) :
    (GordieHowe.SPBCS.Codec.chunks 34 64 h) j = extractedSalt t v := by
  funext k
  apply Fin.ext
  have hbyte : (BitVec.ofFin (w := 8)
      ((GordieHowe.SPBCS.Codec.chunks 34 64 h) j k)) =
      BitVec.ofFin (w := 8) (extractedSalt t v k) := by
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    let bb : Fin 8 := ⟨b, hb⟩
    have hselected := V2SignedPrivateNonce.nonceVector_selected_bit
      hidden hhidden base nonceBits j hj k bb
    have hp := WalletBlockReader.read_packByte
      (fun b : Fin 8 => readBoolean
        (v (1 + t.nonceCells[8 * k.val + b.val]!))) bb
    have hz : 512 * j.val + 8 * k.val + bb.val =
        512 * j.val + (8 * k.val + bb.val) := by omega
    have hwithin : 8 * k.val + bb.val < 512 := by
      have := k.isLt; have := bb.isLt; omega
    have hread := hbits ⟨8 * k.val + bb.val, hwithin⟩
    change (BitVec.ofFin (w := 8)
      ((GordieHowe.SPBCS.Codec.chunks 34 64 h) j k)).getLsbD bb.val =
      (BitVec.ofFin (w := 8) (extractedSalt t v k)).getLsbD bb.val
    rw [hnonce]
    have hchunk :
        (GordieHowe.SPBCS.Codec.chunks 34 64
          (V2SignedPrivateNonce.nonceVector hidden hhidden base nonceBits)) j k =
        V2SignedPrivateNonce.nonceVector hidden hhidden base nonceBits
          ⟨64 * j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩ := by
      change V2SignedPrivateNonce.nonceVector hidden hhidden base nonceBits
        (finProdFinEquiv (j, k)) = _
      congr 1
      apply Fin.ext
      change k.val + 64 * j.val = 64 * j.val + k.val
      omega
    rw [hchunk]
    rw [hselected]
    have hidx :
        (⟨512 * j.val + (8 * k.val + bb.val), by
          have := hj; have := k.isLt; have := bb.isLt; omega⟩ :
          Fin (512 * hidden)) =
        ⟨512 * j.val + 8 * k.val + bb.val, by
          have := hj; have := k.isLt; have := bb.isLt; omega⟩ :=
      Fin.ext (by simp only [Fin.val_mk]; omega)
    rw [hidx] at hread
    rw [hread]
    simpa only [extractedSalt] using hp.symm
  exact congrArg Fin.val (congrArg BitVec.toFin hbyte)

/-- The extracted assignment itself determines every selected local bit
port, the 64-byte nonce, and the typed word-slot interpretation. -/
theorem extracted_ports_of_source {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (t : Trace)
    (ports : BitPorts P t)
    (w : GKRClaims.Coordinate k → GF2_256)
    (hsource : ∀ n : Fin e, P.literal w (P.sourceEquation n) = 0)
    (hpad : w P.zeroPad = 0)
    (hbits : ∀ z : Fin bits,
      w (P.bitCell z) * (w (P.bitCell z) - 1) = 0)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin k, ∀ lane : Fin 16,
      v (1 + 16 * q.val + lane.val) = w (q, lane)) :
    v (1 + ports.zeroCell) = 0 ∧
      Interprets t.slotsShape v (extractedPayload t v)
        (extractedCells t v) (extractedInverse t v) ∧
      (∀ z : Fin 512, v (1 + t.nonceCells[z.val]!) =
        AggregateNativeSHAGates.bit
          ((BitVec.ofNat 8
            (extractedSalt t v ⟨z.val / 8, by omega⟩).val).getLsbD
              (z.val % 8))) ∧
      (∀ (i : Fin 56) (b : Fin 128),
        v (t.slotsShape.wordBit i b) =
          AggregateNativeSHAGates.bit (extractedPayload t v i b)) := by
  obtain ⟨hzero, hnonce, hword⟩ :=
    bits_of_extracted_source P t ports w hsource hpad hbits v hone hcoord
  refine ⟨hzero, ?_, ?_, ?_⟩
  · exact ⟨hone, (fun _ => rfl), (fun i b => hword i b), (fun _ => rfl)⟩
  · intro z
    have hp := WalletBlockReader.read_packByte
      (fun b : Fin 8 => readBoolean
        (v (1 + t.nonceCells[8 * (z.val / 8) + b.val]!)))
      ⟨z.val % 8, Nat.mod_lt _ (by decide)⟩
    have hz : 8 * (z.val / 8) + z.val % 8 = z.val := by omega
    have hp' : (BitVec.ofNat 8
        (extractedSalt t v ⟨z.val / 8, by omega⟩).val).getLsbD
          (z.val % 8) = readBoolean (v (1 + t.nonceCells[z.val]!)) := by
      simpa only [BitVec.ofNat_finVal, extractedSalt, hz] using hp
    rw [hp']
    simpa only [AggregateNativeSHAGates.bit, booleanValue]
      using hnonce z
  · intro i b
    exact hword i b

/-- The full selected-leaf SHA digest follows from the extracted program's
literal equations, its finite public row embedding, and the parsed-column
input equality. The SHA message and output pins are physical source rows. -/
theorem digest_of_extracted_source {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits)
    (t : Trace) (ports : BitPorts P t)
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (claimed : Fin 32 → GordieHowe.QROM.Byte)
    (fragment : SHAFragment P trace outputs ports.zeroCell t.firstWordBit
      (fun z => t.nonceCells[z.val]!) claimed)
    (htrace : trace.shapeCheck = true)
    (hshape : AggregateNativeSHAGenericSchedule.leafCheck trace outputs = true)
    (hfinal : AggregateNativeSHAGenericSchedule.leafFinalFeedCheck = true)
    (w : GKRClaims.Coordinate k → GF2_256)
    (hsource : ∀ n : Fin e, P.literal w (P.sourceEquation n) = 0)
    (hpad : w P.zeroPad = 0)
    (hbits : ∀ z : Fin bits,
      w (P.bitCell z) * (w (P.bitCell z) - 1) = 0)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin k, ∀ lane : Fin 16,
      v (1 + 16 * q.val + lane.val) = w (q, lane))
    (placeholder actual : V2SignedPrivateLeaf.Sent) (j : Fin 34)
    (rf : GF2_128 × GF2_128)
    (hinput : V2SignedPrivateLeaf.inputBytes (extractedSalt t v)
      (payloadValue (extractedPayload t v) 1,
        payloadValue (extractedPayload t v) 0)
      (V2OpeningPrivateLeaf.privateEntries placeholder j
        (privateWords (extractedPayload t v))) j =
      V2SignedPrivateLeaf.inputBytes (extractedSalt t v) rf actual j) :
    claimed = V2WalletHash.SHA256.digest
      (1 :: V2SignedPrivateLeaf.inputBytes (extractedSalt t v) rf actual j) := by
  obtain ⟨hzero, _, hnonce, hwords⟩ :=
    extracted_ports_of_source P t ports w hsource hpad hbits v hone hcoord
  obtain ⟨hgates, hpins⟩ := sha_rows_of_extracted_source P trace outputs
    ports.zeroCell t.firstWordBit (fun z => t.nonceCells[z.val]!) claimed
    fragment w hsource v hone hcoord
  exact V2SignedPrivateCompleted.bound_digest_native_input trace outputs
    htrace hshape hfinal ports.zeroCell t.firstWordBit
    (fun z => t.nonceCells[z.val]!) v hone hzero
    (extractedSalt t v) (extractedPayload t v) claimed placeholder actual j rf
    hinput hnonce (by simpa [Trace.slotsShape] using hwords) hgates hpins

/-- One actual binary branch literal from two-field extraction determines
both the compact local arithmetic and the publicly pinned native SHA leaf
digest. All source embeddings are structural corner-list certificates. -/
theorem selected_leaf_of_branch_literal
    {O : SwitchChain.Oracle GF2_256} {b m : ℕ}
    (R : AggregateNativeScheme.Branch O b m)
    (t : Trace) (fragment : Fragment R.program t)
    (ports : BitPorts R.program t)
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (claimed : Fin 32 → GordieHowe.QROM.Byte)
    (shaFragment : SHAFragment R.program trace outputs ports.zeroCell
      t.firstWordBit (fun z => t.nonceCells[z.val]!) claimed)
    (htrace : trace.shapeCheck = true)
    (hshape : AggregateNativeSHAGenericSchedule.leafCheck trace outputs = true)
    (hfinal : AggregateNativeSHAGenericSchedule.leafFinalFeedCheck = true)
    (w : GKRClaims.Coordinate O.code.k → GF2_256)
    (hliteral : AggregateNativeScheme.Literal R w)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin O.code.k, ∀ lane : Fin 16,
      v (1 + 16 * q.val + lane.val) = w (q, lane))
    (hmatch : t.matches = true)
    (placeholder actual : V2SignedPrivateLeaf.Sent) (j : Fin 34)
    (rf : GF2_128 × GF2_128)
    (hinput : V2SignedPrivateLeaf.inputBytes (extractedSalt t v)
      (payloadValue (extractedPayload t v) 1,
        payloadValue (extractedPayload t v) 0)
      (V2OpeningPrivateLeaf.privateEntries placeholder j
        (privateWords (extractedPayload t v))) j =
      V2SignedPrivateLeaf.inputBytes (extractedSalt t v) rf actual j) :
    (PayloadGates t.base t.coefficients t.betas (t.beta[0]!)
      t.placeholder (extractedPayload t v) (extractedCells t v) ∧
      CanonicalGates (fun i => t.sources[i.val]!.short)
        (extractedPayload t v) (extractedCells t v) (extractedInverse t v)) ∧
    claimed = V2WalletHash.SHA256.digest
      (1 :: V2SignedPrivateLeaf.inputBytes (extractedSalt t v) rf actual j) := by
  obtain ⟨_, hslots, _, _⟩ := extracted_ports_of_source R.program t ports
    w hliteral.1 hliteral.2.1 hliteral.2.2.1 v hone hcoord
  refine ⟨gates_of_branch_literal R t fragment w hliteral v hone hcoord
    (extractedPayload t v) (extractedCells t v) (extractedInverse t v)
    hslots hmatch, ?_⟩
  exact digest_of_extracted_source R.program t ports trace outputs claimed
    shaFragment htrace hshape hfinal w hliteral.1 hliteral.2.1
    hliteral.2.2.1 v hone hcoord placeholder actual j rf hinput

/-- The `AggregationVerified.knowledge` extractor's relation contains the
binary source literal used above, for the same decoded committed assignment. -/
theorem binary_literal_of_extracted_relation
    {A : SwitchChain.Oracle GoldilocksExt4}
    {H : SwitchChain.Oracle GF2_256} {b m : ℕ}
    (L : AggregateNativeScheme.Branch A b m)
    (R : AggregateNativeScheme.Branch H b m)
    (w : AggregationVerified.Assignments A H)
    (hrel : ((), w) ∈ AggregationVerified.relation
      (AggregateNativeScheme.pair L R)) :
    AggregateNativeScheme.Literal R (GKRClaims.assignment w.2) :=
  ((AggregateNativeScheme.extracted_iff L R w).mp hrel).2.1

end GordieHowe.Folding.V2SignedPrivateSourceEmbed
