-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAEmitter

@[expose] public section

/-!
# Certificate for emitted native SHA corner rows

The trace contains the *actual* corners after the C++ emitter has removed
zero products, folded squares, and cancelled duplicate products. `shapeCheck`
checks the emitted output corner and every dependency directly from those
rows. No equivalence between an assumed normalized row and the emitted row is
needed for the forward gate-stream theorem.
-/

namespace GordieHowe.Folding.AggregateNativeSHATrace

open AggregateNativeSHAEmitter
open AggregateNativeSHAGates

abbrev Row := List (ℕ × ℕ)

structure Trace where
  base : ℕ
  gateCount : ℕ
  rows : Array Row
  values : Array Bool
  left : String := ""
  right : String := ""
  top : String := ""
  deriving Repr

def Trace.row (t : Trace) (i : ℕ) : Row := t.rows[i]?.getD []

def Trace.gate (t : Trace) (i : Fin t.gateCount) : Row :=
  (t.row i.val).dropLast

def Trace.shapeCheck (t : Trace) : Bool :=
  decide (t.gateCount ≤ t.rows.size ∧
    ∀ i : Fin t.gateCount,
      t.row i.val = t.gate i ++ [(t.base + i.val, 0)] ∧
      ∀ p ∈ t.gate i,
        p.1 < t.base + i.val ∧ p.2 < t.base + i.val)

theorem Trace.shapeCheck_sound (t : Trace) (h : t.shapeCheck = true) :
    t.gateCount ≤ t.rows.size ∧
      ∀ i : Fin t.gateCount,
        t.row i.val = t.gate i ++ [(t.base + i.val, 0)] ∧
        ∀ p ∈ t.gate i,
          p.1 < t.base + i.val ∧ p.2 < t.base + i.val := by
  simpa [Trace.shapeCheck] using h

def Trace.value (t : Trace) (j : ℕ) : Bool := t.values[j]?.getD false

def Trace.rowBool (t : Trace) (r : Row) : Bool :=
  gateBool t.value r

def Trace.witnessCheck (t : Trace) : Bool :=
  decide (t.base + t.gateCount ≤ t.values.size) &&
    t.value 0 && !t.value 1 &&
    t.rows.all (fun r => !t.rowBool r)

def parseNumber (tag : String) : List String → Option ℕ
  | [found, n] => if found == tag then n.toNat? else none
  | _ => none

def parseText (tag : String) : List String → Option String
  | [found, s] => if found == tag then some s else none
  | _ => none

def parseBits (s : String) : Option (List Bool) :=
  s.toList.mapM fun c =>
    if c == '0' then some false else if c == '1' then some true else none

def parsePairs : ℕ → List String → Option Row
  | 0, [] => some []
  | n + 1, x :: y :: rest => do
      let x ← x.toNat?
      let y ← y.toNat?
      return (x,y) :: (← parsePairs n rest)
  | _, _ => none

def parseRow (expected : ℕ) : List String → Option Row
  | "R" :: e :: n :: rest => do
      let e ← e.toNat?
      guard (e == expected)
      let n ← n.toNat?
      parsePairs n rest
  | _ => none

def parseRows (rowCount : ℕ) (lines : List String) : Option (Array Row) := do
  guard (lines.length == rowCount)
  lines.toArray.foldlM (init := #[]) fun rows line => do
    let row ← parseRow rows.size (line.splitOn " ")
    return rows.push row

def parseTrace (contents : String) : Option Trace := do
  let lines := (contents.splitOn "\n").filter (· != "")
  match lines with
  | marker :: baseLine :: gatesLine :: rowsLine :: leftLine :: rightLine ::
      topLine :: valuesLine :: rowLines =>
    guard (marker == "GH_NATIVE_SHA_V1")
    let base ← parseNumber "base" (baseLine.splitOn " ")
    let gateCount ← parseNumber "gates" (gatesLine.splitOn " ")
    let rowCount ← parseNumber "rows" (rowsLine.splitOn " ")
    let left ← parseText "left" (leftLine.splitOn " ")
    let right ← parseText "right" (rightLine.splitOn " ")
    let top ← parseText "top" (topLine.splitOn " ")
    let bits ← parseText "values" (valuesLine.splitOn " ")
    let values ← parseBits bits
    let rows ← parseRows rowCount rowLines
    let values := values.toArray
    return { base, gateCount, rows, values, left, right, top }
  | _ => none

/-- Exact public test vector and the 256 sibling input bits. The native
parent program uses the leaf as literal constants and allocates precisely
these sibling bits as external wires numbered 2 through 257. -/
def Trace.fixtureCheck (t : Trace) : Bool :=
  decide (t.base = 258 ∧
    t.left = "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f" ∧
    t.right = "fffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0" ∧
    t.top = "202cac138c7406ef708283c32db3b45608cda08163394bff3887f9effe7aae74" ∧
    t.value 0 = true ∧ t.value 1 = false ∧
    ∀ i : Fin 256, t.value (i.val + 2) = Nat.testBit (255 - i.val / 8) (i.val % 8))

def expectedDigestBytes : Array ℕ :=
  #[32, 44, 172, 19, 140, 116, 6, 239,
    112, 130, 131, 195, 45, 179, 180, 86,
    8, 205, 160, 129, 99, 57, 75, 255,
    56, 135, 249, 239, 254, 122, 174, 116]

def hexNibble (c : Char) : Option ℕ :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

def hexBytes : List Char → Option (List ℕ)
  | [] => some []
  | a :: b :: rest => do
      let hi ← hexNibble a
      let lo ← hexNibble b
      return (16 * hi + lo) :: (← hexBytes rest)
  | _ => none

theorem expectedDigestBytes_from_hex :
    hexBytes "202cac138c7406ef708283c32db3b45608cda08163394bff3887f9effe7aae74".toList =
      some expectedDigestBytes.toList := by
  decide

theorem Trace.fixture_top_bytes (t : Trace) (h : t.fixtureCheck = true) :
    hexBytes t.top.toList = some expectedDigestBytes.toList := by
  simp only [Trace.fixtureCheck, decide_eq_true_eq] at h
  rw [h.2.2.2.1]
  exact expectedDigestBytes_from_hex

def expectedDigestBit (i : Fin 256) : Bool :=
  Nat.testBit (expectedDigestBytes[i.val / 8]?.getD 0) (i.val % 8)

def Trace.digestWire (t : Trace) (i : Fin 256) : ℕ :=
  ((t.row (t.gateCount + i.val)).head?.getD (0,0)).1

def expectedAssertion (i : Fin 256) (wire : ℕ) : Row :=
  if expectedDigestBit i then [(wire,0),(0,0)] else [(wire,0)]

/-- The last 256 emitted rows occur in digest-bit order. Each assertion is
the literal native `assert_equal` corner row for its fixed top digest bit. -/
def Trace.terminalCheck (t : Trace) : Bool :=
  decide (t.rows.size = t.gateCount + 256 ∧
    ∀ i : Fin 256,
      1 < t.digestWire i ∧
      t.digestWire i < t.base + t.gateCount ∧
      t.row (t.gateCount + i.val) = expectedAssertion i (t.digestWire i))

theorem Trace.terminalCheck_sound (t : Trace) (h : t.terminalCheck = true) :
    t.rows.size = t.gateCount + 256 ∧
    ∀ i : Fin 256,
      1 < t.digestWire i ∧
      t.digestWire i < t.base + t.gateCount ∧
      t.row (t.gateCount + i.val) = expectedAssertion i (t.digestWire i) := by
  simpa [Trace.terminalCheck] using h

/-- Every satisfying field assignment has the pinned digest at the 256
terminal native assertion sites. The claim uses the concrete emitted
assertion corners and the public-one slot. -/
theorem Trace.terminal_digest_of_rows (t : Trace)
    (hterminal : t.terminalCheck = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hrows : ∀ k < t.rows.size, termSum v (t.row k) = 0)
    (i : Fin 256) :
    v (t.digestWire i) = AggregateNativeSHAGates.bit (expectedDigestBit i) := by
  have ht := t.terminalCheck_sound hterminal
  have hi : t.gateCount + i.val < t.rows.size := by
    rw [ht.1]
    omega
  have hr := hrows (t.gateCount + i.val) hi
  rw [(ht.2 i).2.2] at hr
  cases hb : expectedDigestBit i with
  | false =>
      simpa [expectedAssertion, hb, termSum, termValue,
        hone, AggregateNativeSHAGates.bit] using hr
  | true =>
      have heq : v (t.digestWire i) + 1 = 0 := by
        simpa [expectedAssertion, hb, termSum, termValue, hone] using hr
      have : v (t.digestWire i) = 1 :=
        add_right_cancel (heq.trans (CharTwo.add_self_eq_zero (1 : GF2_256)).symm)
      simpa [hb, AggregateNativeSHAGates.bit] using this

def Trace.check (t : Trace) : Bool :=
  t.shapeCheck && t.witnessCheck && t.fixtureCheck && t.terminalCheck

def checkText (contents : String) : Option Trace :=
  match parseTrace contents with
  | none => none
  | some trace => if trace.check then some trace else none

theorem checkText_sound (contents : String) (t : Trace)
    (h : checkText contents = some t) : t.check = true := by
  unfold checkText at h
  split at h
  · contradiction
  · rename_i trace hparse
    by_cases hc : trace.check = true
    · simp [hc] at h
      subst t
      exact hc
    · simp [hc] at h

theorem Trace.check_shape (t : Trace) (h : t.check = true) :
    t.shapeCheck = true := by
  have hh : ((t.shapeCheck = true ∧ t.witnessCheck = true) ∧
      t.fixtureCheck = true) ∧ t.terminalCheck = true := by
    simpa [Trace.check] using h
  exact hh.1.1.1

theorem Trace.check_fixture (t : Trace) (h : t.check = true) :
    t.fixtureCheck = true := by
  have hh : ((t.shapeCheck = true ∧ t.witnessCheck = true) ∧
      t.fixtureCheck = true) ∧ t.terminalCheck = true := by
    simpa [Trace.check] using h
  exact hh.1.2

theorem Trace.check_witness (t : Trace) (h : t.check = true) :
    t.witnessCheck = true := by
  have hh : ((t.shapeCheck = true ∧ t.witnessCheck = true) ∧
      t.fixtureCheck = true) ∧ t.terminalCheck = true := by
    simpa [Trace.check] using h
  exact hh.1.1.2

theorem Trace.check_terminal (t : Trace) (h : t.check = true) :
    t.terminalCheck = true := by
  have hh : ((t.shapeCheck = true ∧ t.witnessCheck = true) ∧
      t.fixtureCheck = true) ∧ t.terminalCheck = true := by
    simpa [Trace.check] using h
  exact hh.2

/-- The checked Boolean witness satisfies every raw native source row over
GF2_256, including the terminal digest assertions. -/
theorem Trace.witness_rows (t : Trace) (h : t.witnessCheck = true)
    (k : ℕ) (hk : k < t.rows.size) :
    termSum (fun j => bit (t.value j)) t.rows[k] = 0 := by
  have hall : t.rows.all (fun r => !t.rowBool r) = true := by
    have hh : ((t.base + t.gateCount ≤ t.values.size ∧
        t.value 0 = true) ∧ t.value 1 = false) ∧
        t.rows.all (fun r => !t.rowBool r) = true := by
      simpa [Trace.witnessCheck] using h
    exact hh.2
  have hz : t.rowBool t.rows[k] = false := by
    have := Array.all_eq_true.mp hall k hk
    simpa using this
  rw [← gateBool_correct]
  simp [Trace.rowBool] at hz
  simp [hz, bit]

theorem Trace.checked_gate_rows (t : Trace) (h : t.check = true)
    (i : Fin t.gateCount) :
    termSum (fun j => bit (t.value j)) (t.row i.val) = 0 := by
  have hshape := t.shapeCheck_sound (t.check_shape h)
  have hi : i.val < t.rows.size := lt_of_lt_of_le i.isLt hshape.1
  simpa [Trace.row, Array.getElem?_eq_getElem hi] using
    (t.witness_rows (t.check_witness h) i.val hi)

/-- A trace row has exactly the same characteristic-two corner sum as the
native GKR equation. The public-one slot evaluates to one. -/
theorem Trace.gate_row_of_raw (t : Trace)
    (hshape : t.shapeCheck = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hraw : ∀ i : Fin t.gateCount, termSum v (t.row i.val) = 0)
    (i : Fin t.gateCount) :
    termSum v (t.gate i) + v (t.base + i.val) = 0 := by
  have hrow := (t.shapeCheck_sound hshape).2 i |>.1
  have h := hraw i
  rw [hrow] at h
  simpa [termSum, termValue, hone] using h

/-- The actual emitted rows, checked for append-only shape, force every
new native wire to be Boolean under any assignment satisfying those rows. -/
theorem Trace.all_outputs_boolean (t : Trace)
    (hshape : t.shapeCheck = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hraw : ∀ i : Fin t.gateCount, termSum v (t.row i.val) = 0) :
    ∀ j < t.base + t.gateCount, v j = 0 ∨ v j = 1 := by
  apply sequential_outputs_boolean t.base t.gateCount v t.gate hbase
  · intro i p hp
    exact ((t.shapeCheck_sound hshape).2 i).2 p hp
  · exact t.gate_row_of_raw hshape v hone hraw

/-- Each native output is the Boolean XOR of the products in its own
emitted row. The proof reads the raw corner list, including all cancellations
already performed by the actual allocator. -/
theorem Trace.output_value (t : Trace)
    (hshape : t.shapeCheck = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hraw : ∀ i : Fin t.gateCount, termSum v (t.row i.val) = 0)
    (i : Fin t.gateCount) :
    v (t.base + i.val) = bit (gateBool (extractedBits v) (t.gate i)) := by
  apply sequential_outputs_value t.base t.gateCount v t.gate hbase
  · intro k p hp
    exact ((t.shapeCheck_sound hshape).2 k).2 p hp
  · exact t.gate_row_of_raw hshape v hone hraw

/-- Any two field assignments satisfying the same emitted gate rows and
agreeing on the input wires agree on every allocated gate wire. This uses
only the corner addresses and coefficients checked from the trace. -/
theorem Trace.unique_wire_values (t : Trace)
    (hshape : t.shapeCheck = true)
    (v w : ℕ → GF2_256) (hvone : v 0 = 1) (hwone : w 0 = 1)
    (hbase : ∀ j < t.base, v j = w j)
    (hvrows : ∀ i : Fin t.gateCount, termSum v (t.row i.val) = 0)
    (hwrows : ∀ i : Fin t.gateCount, termSum w (t.row i.val) = 0) :
    ∀ j < t.base + t.gateCount, v j = w j := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hsmall : j < t.base
    · exact hbase j hsmall
    let i : Fin t.gateCount := ⟨j - t.base, by omega⟩
    have haddr : t.base + i.val = j := by dsimp [i]; omega
    have hsum : termSum v (t.gate i) = termSum w (t.gate i) := by
      unfold termSum
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      have hd := ((t.shapeCheck_sound hshape).2 i).2 p hp
      simp [termValue, ih p.1 (by omega) (by omega),
        ih p.2 (by omega) (by omega)]
    have hvr := t.gate_row_of_raw hshape v hvone hvrows i
    have hwr := t.gate_row_of_raw hshape w hwone hwrows i
    rw [hsum, haddr] at hvr
    rw [haddr] at hwr
    exact add_left_cancel (hvr.trans hwr.symm)

/-- A checked trace pins every wire of any satisfying field assignment to
the Boolean values recorded by the native witness, once the external input
wires have been bound to that witness. -/
theorem Trace.checked_unique (t : Trace) (h : t.check = true)
    (v : ℕ → GF2_256) (hvone : v 0 = 1)
    (hbase : ∀ j < t.base, v j = bit (t.value j))
    (hvrows : ∀ i : Fin t.gateCount, termSum v (t.row i.val) = 0) :
    ∀ j < t.base + t.gateCount, v j = bit (t.value j) := by
  have hone : bit (t.value 0) = 1 := by
    have ht := t.check_fixture h
    simp only [Trace.fixtureCheck, decide_eq_true_eq] at ht
    simp [ht.2.2.2.2.1, bit]
  exact t.unique_wire_values (t.check_shape h) v
    (fun j => bit (t.value j)) hvone hone hbase hvrows
    (t.checked_gate_rows h)

theorem Trace.checked_gate_value (t : Trace) (h : t.check = true)
    (i : Fin t.gateCount) :
    bit (t.value (t.base + i.val)) =
      bit (gateBool t.value (t.gate i)) := by
  have hv : ∀ j < t.base, bit (t.value j) = 0 ∨
      bit (t.value j) = 1 := by
    intro j hj
    cases t.value j <;> simp [bit]
  have hone : bit (t.value 0) = 1 := by
    have hh : t.value 0 = true := by
      have ht : t.fixtureCheck = true := t.check_fixture h
      simp only [Trace.fixtureCheck, decide_eq_true_eq] at ht
      exact ht.2.2.2.2.1
    simp [hh, bit]
  have ho := t.output_value (t.check_shape h) (fun j => bit (t.value j))
    hone hv (t.checked_gate_rows h) i
  have heq : extractedBits (fun j => bit (t.value j)) = t.value := by
    funext j
    cases hj : t.value j <;> simp [extractedBits, bit, hj]
  simpa [heq] using ho

end GordieHowe.Folding.AggregateNativeSHATrace
