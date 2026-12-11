-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivateCorners

@[expose] public section

/-!
# Differential checker for the native compact H leaf corner export

This module kernel checks the trace parser and its accepted-row projection.
The module-mode `GF2_256` definitions require native compiled dependencies,
so `lean --run` cannot execute its `main` directly. The runnable fixture
differential is `analysis/aggregation/check_signed_private_leaf_rows.py`.
The source-shaped row semantics are proved in `V2SignedPrivateCorners`.
-/

namespace GordieHowe.Folding.V2SignedPrivateTraceCheck

open GordieHowe GordieHowe.Folding.V2SignedPrivateCorners
open GordieHowe.Folding.V2SignedPrivateOuter
open GordieHowe.Folding.V2OpeningPrivateLeaf

instance : Inhabited GF2_128 := ⟨0⟩

def fields (s : String) : List String :=
  (s.splitOn " ").filter (· != "")

def hexDigit (c : Char) : Option ℕ :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else none

def hexBytes : List Char → Option (List ℕ)
  | [] => some []
  | a :: b :: rest => do
      let hi ← hexDigit a
      let lo ← hexDigit b
      return (16 * hi + lo) :: (← hexBytes rest)
  | _ => none

def littleNat (bytes : List ℕ) : ℕ :=
  bytes.reverse.foldl (fun acc b => 256 * acc + b) 0

def field128 (s : String) : Option GF2_128 := do
  let bs ← hexBytes s.toList
  guard (bs.length == 16)
  return BitVec.ofNat 128 (littleNat bs)

def field256 (s : String) : Option GF2_256 := do
  let bs ← hexBytes s.toList
  guard (bs.length == 32)
  return gf2_256OfNat (littleNat bs)

def natFields (xs : List String) : Option (List ℕ) := xs.mapM String.toNat?
def innerFields (xs : List String) : Option (List GF2_128) := xs.mapM field128

structure Source where
  offset : ℕ
  short : Bool
  value : ℕ
  inverse : ℕ
  deriving Inhabited, Repr

def sourceLine (i : ℕ) (line : String) : Option Source := do
  match fields line with
  | ["S", index, offset, short, value, inverse] =>
      let index ← index.toNat?
      guard (index == i)
      let offset ← offset.toNat?
      let short ← short.toNat?
      guard (short ≤ 1)
      let value ← value.toNat?
      let inverse ← inverse.toNat?
      return ⟨offset, short == 1, value, inverse⟩
  | _ => none

def corners : ℕ → List String → Option (List Corner)
  | 0, [] => some []
  | n + 1, left :: right :: coeff :: rest => do
      let left ← left.toNat?
      let right ← right.toNat?
      let coeff ← field256 coeff
      return ⟨left, right, coeff⟩ :: (← corners n rest)
  | _, _ => none

def rowLine (line : String) : Option (ℕ × List Corner) := do
  match fields line with
  | "R" :: row :: count :: rest =>
      let row ← row.toNat?
      let count ← count.toNat?
      return (row, ← corners count rest)
  | _ => none

structure Trace where
  lane : ℕ
  ordinal : ℕ
  nonceOffset : ℕ
  nonceBit : ℕ
  firstWordBit : ℕ
  slots : Array ℕ
  nonceCells : Array ℕ
  base : GF2_128 × GF2_128
  coeff : Array GF2_128
  beta : Array GF2_128
  sources : Array Source
  affineRows : Array ℕ
  wordRows : Array ℕ
  canonicalRows : Array ℕ
  rows : Array (ℕ × List Corner)

def lineAt (lines : Array String) (i : ℕ) : Option (List String) :=
  (lines[i]?).map fields

def tagged (tag : String) (lines : Array String) (i : ℕ) : Option (List String) := do
  match ← lineAt lines i with
  | head :: rest =>
      guard (head == tag)
      return rest
  | _ => none

def parse (s : String) : Option Trace := do
  let lines := ((s.splitOn "\n").filter (· != "")).toArray
  guard (lines.size == 176)
  guard ((lines[0]!).trimAscii.toString == "GH_PRIVATE_LEAF_ROWS_V1")
  let leaf ← natFields (← tagged "leaf" lines 1)
  guard (leaf.length == 5)
  let slots ← natFields (← tagged "slots" lines 2)
  let nonceCells ← natFields (← tagged "nonce_cells" lines 3)
  let base ← innerFields (← tagged "base" lines 4)
  let coeff ← innerFields (← tagged "r_coeff" lines 5)
  let beta ← innerFields (← tagged "beta" lines 6)
  let sources ← (List.range 54).mapM fun i =>
    sourceLine i (lines[7+i]!)
  let affineRows ← natFields (← tagged "affine_rows" lines 61)
  let wordRows ← natFields (← tagged "word_rows" lines 62)
  let canonicalRows ← natFields (← tagged "canonical_rows" lines 63)
  let rows ← ((List.range 112).map fun i => lines[64+i]!).mapM rowLine
  guard (slots.length == 56 && nonceCells.length == 512 &&
    base.length == 2 && coeff.length == 54 && beta.length == 55 &&
    affineRows.length == 2 && wordRows.length == 56 &&
    canonicalRows.length == 54)
  return {
    lane := leaf[0]!, ordinal := leaf[1]!, nonceOffset := leaf[2]!,
    nonceBit := leaf[3]!, firstWordBit := leaf[4]!,
    slots := slots.toArray, nonceCells := nonceCells.toArray,
    base := (base[0]!, base[1]!),
    coeff := coeff.toArray, beta := beta.toArray,
    sources := sources.toArray, affineRows := affineRows.toArray,
    wordRows := wordRows.toArray, canonicalRows := canonicalRows.toArray,
    rows := rows.toArray }

def Trace.slotsShape (t : Trace) : Slots where
  nonceBit z := 1 + t.nonceCells[z.val]!
  wordCell i := t.slots[i.val]!
  wordBit i b := 1 + t.firstWordBit + 128 * i.val + b.val
  inverseCell i := 1 + t.sources[i.val]!.inverse

def Trace.placeholder (t : Trace) : Fin 54 → GF2_128 :=
  fun i => if t.sources[i.val]!.short then 0 else gf2_128Root

def Trace.coefficients (t : Trace) : Fin 54 → GF2_128 :=
  fun i => t.coeff[i.val]!

def Trace.betas (t : Trace) : Fin 54 → GF2_128 :=
  fun i => t.beta[i.val + 1]!

def Trace.expected (t : Trace) (i : Fin 112) : ℕ × List Corner :=
  let s := t.slotsShape
  if i.val = 0 then
    (t.affineRows[0]!, nonzeroRow (rRowExec s t.base t.coefficients t.placeholder))
  else if i.val = 1 then
    (t.affineRows[1]!, nonzeroRow
      (fRowExec s t.base t.betas t.placeholder t.beta[0]!))
  else if h : i.val < 58 then
    let j : Fin 56 := ⟨i.val - 2, by omega⟩
    (t.wordRows[j.val]!, wordRow s j)
  else
    let j : Fin 54 := ⟨i.val - 58, by have := i.isLt; omega⟩
    (t.canonicalRows[j.val]!, frobeniusRow s j t.sources[j.val]!.short)

def Trace.shape (t : Trace) : Bool :=
  decide ((∀ z : Fin 512, t.nonceCells[z.val]! = t.nonceBit + z.val) ∧
    (∀ i : Fin 54, t.slots[i.val+2]! = 1 + t.sources[i.val]!.value) ∧
    t.affineRows[1]! = t.affineRows[0]! + 1 ∧
    (∀ i : Fin 56,
      t.wordRows[i.val]! = t.affineRows[0]! + 2 + 129 * i.val) ∧
    (∀ i : Fin 54,
      t.canonicalRows[i.val]! = t.affineRows[0]! + 784448 + i.val))

/-- The saved seed-41 first-leaf fixture has stronger absolute geometry.
Fresh lanes use `shape` and bind the lane, ordinal, packet offset, and bit
start through their public controls and certified program section. -/
def Trace.fixtureShape (t : Trace) : Bool :=
  decide (t.lane = 0 ∧ t.ordinal = 0 ∧ t.nonceOffset = 87608 ∧
    t.nonceBit = 0 ∧ t.firstWordBit = 622 ∧
    t.affineRows[0]! = 0) && t.shape

def Trace.matches (t : Trace) : Bool :=
  t.shape && decide (∀ i : Fin 112, t.rows[i.val]! = t.expected i)

theorem Trace.matches_sound (t : Trace) (h : t.matches = true) :
    t.shape = true ∧ ∀ i : Fin 112, t.rows[i.val]! = t.expected i := by
  simpa [Trace.matches] using h

/-- Validated corner identities and zero row evaluations imply the typed
local leaf payload and full/short canonicality gates. -/
theorem Trace.matched_rows_sound (t : Trace)
    (v : ℕ → GF2_256)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (hinterp : Interprets t.slotsShape v bits cells inverse)
    (hmatch : t.matches = true)
    (hrows : ∀ i : Fin 112, rowEval v (t.rows[i.val]!).2 = 0) :
    PayloadGates t.base t.coefficients t.betas (t.beta[0]!)
      t.placeholder bits cells ∧
    CanonicalGates (fun i => t.sources[i.val]!.short) bits cells inverse := by
  have hsource (i : Fin 112) : rowEval v (t.expected i).2 = 0 := by
    rw [← (t.matches_sound hmatch).2 i]
    exact hrows i
  apply cornerRows_sound t.slotsShape v bits cells inverse hinterp t.base
    t.coefficients t.betas (t.beta[0]!) t.placeholder
    (fun i => t.sources[i.val]!.short)
  · intro i
    have h := hsource ⟨i.val + 2, by omega⟩
    simpa [Trace.expected, show i.val + 2 ≠ 0 by omega,
      show i.val + 2 ≠ 1 by omega,
      show i.val + 2 < 58 by have := i.isLt; omega] using h
  · simpa [Trace.expected, rRowExec_eq] using hsource ⟨0, by decide⟩
  · simpa [Trace.expected, fRowExec_eq] using hsource ⟨1, by decide⟩
  · intro i
    have h := hsource ⟨i.val + 58, by omega⟩
    simpa [Trace.expected, show i.val + 58 ≠ 0 by omega,
      show i.val + 58 ≠ 1 by omega,
      show ¬ i.val + 58 < 58 by omega] using h

def Trace.mutateFirst (t : Trace) : Trace :=
  let altered := match (t.rows[0]!).2 with
    | [] => []
    | c :: cs => { c with coefficient := c.coefficient + 1 } :: cs
  { t with rows := t.rows.set! 0 (0, altered) }

end GordieHowe.Folding.V2SignedPrivateTraceCheck
