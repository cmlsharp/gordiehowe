-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericSchedule

@[expose] public section

/-! Parsing and source-byte checks for the native 16-block signed H leaf
fixture. Every gate row is then compared with the independent generic
`compressFromWords` replay. -/

namespace GordieHowe.Folding.AggregateNativeSHALeafTrace

open AggregateNativeSHATrace AggregateNativeSHAGenericSchedule

structure LeafTrace where
  trace : Trace
  nonce : String
  column : String
  top : String
  digestWires : Array ℕ

def parseWires : List String → Option (Array ℕ)
  | "wires" :: xs => do
    guard (xs.length == 256)
    return (← xs.mapM String.toNat?).toArray
  | _ => none

def parse (contents : String) : Option LeafTrace := do
  let lines := (contents.splitOn "\n").filter (· != "")
  match lines with
  | marker :: baseLine :: gatesLine :: rowsLine :: nonceLine :: columnLine ::
      topLine :: valuesLine :: wiresLine :: rowLines =>
    guard (marker == "GH_NATIVE_SHA_LEAF_V1")
    let base ← parseNumber "base" (baseLine.splitOn " ")
    let gateCount ← parseNumber "gates" (gatesLine.splitOn " ")
    let rowCount ← parseNumber "rows" (rowsLine.splitOn " ")
    let nonce ← parseText "nonce" (nonceLine.splitOn " ")
    let column ← parseText "column" (columnLine.splitOn " ")
    let top ← parseText "top" (topLine.splitOn " ")
    let bits ← parseText "values" (valuesLine.splitOn " ")
    let values ← parseBits bits
    let digestWires ← parseWires (wiresLine.splitOn " ")
    let rows ← parseRows rowCount rowLines
    let tr : Trace := ⟨base, gateCount, rows, values.toArray, "", "", top⟩
    return ⟨tr, nonce, column, top, digestWires⟩
  | _ => none

def parseBitsFast (s : String) : Option (Array Bool) :=
  s.toUTF8.data.foldlM (init := #[]) fun out c =>
    if c == 48 then some (out.push false)
    else if c == 49 then some (out.push true)
    else none

def readLine (h : IO.FS.Handle) : IO String := do
  return (← h.getLine).trimAscii.toString

/-- Streaming parser for million-row fixtures; it avoids a list of all
lines and checks the declared equation index as each row arrives. -/
def parseFile (path : System.FilePath) : IO (Option LeafTrace) := do
  let h ← IO.FS.Handle.mk path .read
  let marker ← readLine h
  if marker != "GH_NATIVE_SHA_LEAF_V1" then return none
  let some base := parseNumber "base" ((← readLine h).splitOn " ")
    | return none
  let some gateCount := parseNumber "gates" ((← readLine h).splitOn " ")
    | return none
  let some rowCount := parseNumber "rows" ((← readLine h).splitOn " ")
    | return none
  let some nonce := parseText "nonce" ((← readLine h).splitOn " ")
    | return none
  let some column := parseText "column" ((← readLine h).splitOn " ")
    | return none
  let some top := parseText "top" ((← readLine h).splitOn " ")
    | return none
  let some bits := parseText "values" ((← readLine h).splitOn " ")
    | return none
  let some values := parseBitsFast bits | return none
  let some digestWires := parseWires ((← readLine h).splitOn " ")
    | return none
  let mut rows : Array Row := #[]
  for _ in [0:rowCount] do
    let some row := parseRow rows.size ((← readLine h).splitOn " ")
      | return none
    rows := rows.push row
  if (← readLine h) != "" then return none
  let tr : Trace := ⟨base, gateCount, rows, values, "", "", top⟩
  return some ⟨tr, nonce, column, top, digestWires⟩

def sourceCheck (x : LeafTrace) : Bool :=
  match hexBytes x.nonce.toList, hexBytes x.column.toList,
      hexBytes x.top.toList with
  | some nonce, some column, some top =>
    let msg := 1 :: nonce ++ column
    decide (nonce.length = 64 ∧ column.length = 896 ∧
      top.length = 32 ∧ x.trace.base = 7682 ∧
      x.trace.values.size = x.trace.base + x.trace.gateCount ∧
      x.digestWires.size = 256 ∧
      (∀ i : Fin 7680,
        x.trace.value (i.val+2) =
          Nat.testBit ((nonce ++ column)[i.val/8]?.getD 0) (i.val%8)) ∧
      (∀ i : Fin 256,
        1 < x.digestWires[i.val]! ∧
        x.digestWires[i.val]! < x.trace.base + x.trace.gateCount ∧
        x.trace.value (x.digestWires[i.val]!) =
          Nat.testBit (top[i.val/8]?.getD 0) (i.val%8)) ∧
      (∀ i : Fin 32,
        (GordieHowe.Folding.V2WalletHash.SHA256.digest
          (msg.map (Fin.ofNat 256)) i).val = top[i.val]?.getD 0))
  | _, _, _ => false

def check (x : LeafTrace) : Bool :=
  x.trace.shapeCheck && x.trace.witnessCheck && sourceCheck x &&
    AggregateNativeSHAGenericSchedule.leafCheck x.trace x.digestWires

/-- Replacing the 256 output addresses with wire zero always fails the
physical digest-wire range check, regardless of the fixture payload. -/
theorem zero_output_wires_rejected (x : LeafTrace) :
    sourceCheck {x with digestWires := Array.replicate 256 0} = false := by
  unfold sourceCheck
  cases hn : hexBytes x.nonce.toList <;>
    cases hc : hexBytes x.column.toList <;>
    cases ht : hexBytes x.top.toList <;>
    simp only [hn, hc, ht]
  simp only [decide_eq_false_iff_not]
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, hout, _⟩
  have hzero := (hout (0 : Fin 256)).1
  simp at hzero

theorem check_zero_output_wires_rejected (x : LeafTrace) :
    check {x with digestWires := Array.replicate 256 0} = false := by
  simp [check, zero_output_wires_rejected]

theorem zero_first_output_wire_rejected (x : LeafTrace) :
    sourceCheck {x with digestWires := x.digestWires.set! 0 0} = false := by
  unfold sourceCheck
  cases hn : hexBytes x.nonce.toList <;>
    cases hc : hexBytes x.column.toList <;>
    cases ht : hexBytes x.top.toList <;>
    simp only [hn, hc, ht]
  simp only [decide_eq_false_iff_not]
  intro h
  rcases h with ⟨_, _, _, _, _, hsize, _, hout, _⟩
  have hzero := (hout (0 : Fin 256)).1
  have hlen : x.digestWires.size = 256 := by simpa using hsize
  have hvalue : (x.digestWires.set! 0 0)[0]! = 0 := by
    simp [Array.getElem!_eq_getD, hlen]
  have hzero' : 1 < (x.digestWires.set! 0 0)[0]! := by simpa using hzero
  rw [hvalue] at hzero'
  omega

theorem check_zero_first_output_wire_rejected (x : LeafTrace) :
    check {x with digestWires := x.digestWires.set! 0 0} = false := by
  have h := zero_first_output_wire_rejected x
  unfold check
  rw [h]
  simp

end GordieHowe.Folding.AggregateNativeSHALeafTrace
