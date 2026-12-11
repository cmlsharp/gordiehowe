-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import Lean

/-! Stream-check the native /1 pin preimage against the signed H leaf rows.
Run with `lake env lean --run analysis/aggregation/check_signed_private_program.lean
  PROGRAM PRIVATE_ROWS SHA_ROWS`. This checker uses only raw integers and bytes;
the typed implication of ordered raw row equality is in
`V2SignedPrivateSourceEmbed`. -/

namespace SignedPrivateProgramCheck

def fail (s : String) : IO α := throw <| IO.userError s

def fields (s : String) : Array String :=
  (s.trimAscii.toString.splitOn " ").filter (· != "") |>.toArray

def number (s : String) : IO Nat :=
  match s.toNat? with
  | some n => pure n
  | none => fail s!"invalid integer: {s}"

def atNumber (xs : Array String) (i : Nat) : IO Nat :=
  match xs[i]? with
  | some s => number s
  | none => fail s!"missing integer at column {i}"

def byteOfHex (a b : Char) : Option UInt8 := do
  let nibble (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  return UInt8.ofNat (16 * (← nibble a) + (← nibble b))

def hexBytes (s : String) : IO (Array UInt8) := do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then fail "odd hex length"
  let mut out := #[]
  for i in [0:cs.size / 2] do
    match byteOfHex cs[2*i]! cs[2*i+1]! with
    | some b => out := out.push b
    | none => fail "invalid hex byte"
  return out

structure Corner where
  left : Nat
  right : Nat
  coefficient : Array UInt8
  deriving Inhabited

def one : Array UInt8 := #[1] ++ Array.replicate 31 0
def oneCorner (l r : Nat) : Corner := ⟨l, r, one⟩

def rowLine (line : String) : IO (Nat × Array Corner) := do
  let xs := fields line
  if xs[0]? != some "R" then fail "expected R line"
  let n ← atNumber xs 1
  let count ← atNumber xs 2
  if xs.size != 3 + 3*count then fail s!"row {n}: token count"
  let mut out := #[]
  for i in [0:count] do
    let l ← atNumber xs (3+3*i)
    let r ← atNumber xs (4+3*i)
    let c ← hexBytes xs[5+3*i]!
    if c.size != 32 then fail s!"row {n}: coefficient width"
    out := out.push ⟨l,r,c⟩
  return (n,out)

def traceRows (path : System.FilePath) : IO (Std.HashMap Nat (Array Corner) × Nat) := do
  let lines := (← IO.FS.readFile path).splitOn "\n" |>.filter (· != "")
  if lines.length != 176 || lines.head? != some "GH_PRIVATE_LEAF_ROWS_V1" then
    fail "private row fixture header or length"
  let mut out : Std.HashMap Nat (Array Corner) := {}
  let mut shortCount := 0
  for i in [0:54] do
    let xs := fields lines[7+i]!
    if xs.size != 6 || xs[0]? != some "S" || (← atNumber xs 1) != i then
      fail s!"source geometry line {i}"
    let short ← atNumber xs 3
    if short > 1 then fail s!"source {i}: short flag"
    shortCount := shortCount + short
  for line in lines.drop 64 do
    let (n, row) ← rowLine line
    if out.contains n then fail s!"duplicate private row {n}"
    out := out.insert n row
  if out.size != 112 then fail "private fixture row count"
  return (out,shortCount)

def u64 (data : ByteArray) (p : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [0:8] do
    n := n * 256 + data[p+7-i]!.toNat
  return n

def u32 (data : ByteArray) (p : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [0:4] do
    n := n * 256 + data[p+3-i]!.toNat
  return n

def publicDigest (packet : ByteArray) (shortCount : Nat) (isVariable : Bool) : IO (Array UInt8) := do
  if packet.size < 48 then fail "short public packet"
  let policy := (packet[7]! &&& 0xbf).toNat
  if packet.extract 0 7 != "GHSWAGG".toUTF8 ||
      (if isVariable then !(policy ≥ 25 && policy ≤ 29) else policy != 2) then
    fail "wrong public packet policy"
  if u32 packet 8 != 1 || u32 packet 12 != 1 ||
      u32 packet 16 != 4096 || u32 packet 20 != 126828 then
    fail "wrong public packet geometry"
  let metadata := u32 packet 24
  let omitted := 64 + 2*shortCount + 16*(54-shortCount)
  let offset := 28 + metadata + 126828 - omitted
  if offset + 36 > packet.size then fail "short public digest packet"
  let proofBytes := u32 packet (offset+32)
  if offset+36+proofBytes != packet.size then fail "wrong public digest offset"
  return (packet.extract offset (offset+32)).data

structure Reader where
  data : ByteArray
  pos : Nat := 0

def Reader.take64 (r : Reader) : IO (Nat × Reader) := do
  if r.pos + 8 > r.data.size then fail "short program header"
  return (u64 r.data r.pos, {r with pos := r.pos+8})

def Reader.skipField (r : Reader) (byteWidth : Nat) : IO Reader := do
  let (schedule, first) ← r.take64
  if schedule != 2 then fail "wrong A schedule count"
  let mut r := first
  for (k,n) in #[(33,512),(3,32)] do
    let (gotK, next) ← r.take64
    let (gotN, next) ← next.take64
    if gotK != k || gotN != n then fail "wrong A schedule"
    r := next
  let (equations, next) ← r.take64
  let (corners, next) ← next.take64
  let endPos := next.pos + corners * (24+byteWidth)
  if endPos > next.data.size then fail "short field corner section"
  r := {next with pos := endPos}
  let (zeroPad, next) ← r.take64
  let (bitCount, next) ← next.take64
  if zeroPad != 512 || bitCount != 512 ||
      next.pos + 8*bitCount > next.data.size then fail "A bit-cell layout"
  for i in [0:512] do
    if u64 next.data (next.pos+8*i) != i then fail s!"A bit cell {i}"
  r := {next with pos := next.pos + 8*bitCount}
  let (maps, next) ← r.take64
  if maps != 0 then fail "expected no map rows in leaf-only program"
  if equations != 0 || corners != 0 then fail "unexpected A equations"
  return next

def checkedHeader (data : ByteArray) : IO (Reader × Nat × Nat × Bool) := do
  let radius := "GH-aggregate-radius-queries/1".toUTF8
  let isVariable := data.size ≥ radius.size && data.extract 0 radius.size == radius
  let marker := "GH-aggregate-quadratics/1".toUTF8
  let start := if isVariable then radius.size else 0
  if data.size < start+marker.size ||
      data.extract start (start+marker.size) != marker then
    fail "not a leaf-only /1 pin preimage"
  let mut r : Reader := ⟨data,start+marker.size⟩
  let (budget,next) ← r.take64
  let (q,next) ← next.take64
  if budget != 65536 || q != 178 then fail "wrong signed program budget or q"
  r := next
  r ← r.skipField 16
  let (schedule,next) ← r.take64
  if schedule != 3 then fail "wrong H schedule count"
  r := next
  for (k,n) in #[(49048,524288),(3066,32768),(192,2048)] do
    let (gotK,next) ← r.take64
    let (gotN,next) ← next.take64
    if gotK != k || gotN != n then fail "wrong H schedule"
    r := next
  let (equations,next) ← r.take64
  let (corners,next) ← next.take64
  if equations != 784502 || corners != 3051918 then fail "wrong H source dimensions"
  return (next,equations,corners,isVariable)

def checkRow (data : ByteArray) (cursor endPos row : Nat)
    (expected : Array Corner) (mutate : Bool) : IO Nat := do
  let mut p := cursor
  for i in [0:expected.size] do
    if p + 56 > endPos then fail s!"row {row}: missing corner {i}"
    let c := expected[i]!
    if u64 data p != row || u64 data (p+8) != c.left ||
        u64 data (p+16) != c.right then
      fail s!"row {row}: corner {i} address mismatch"
    for j in [0:32] do
      let b := if mutate && row == 0 && i == 0 && j == 0 then
        UInt8.ofNat ((c.coefficient[j]!.toNat + 1) % 256)
        else c.coefficient[j]!
      if data[p+24+j]! != b then
        fail s!"row {row}: corner {i} coefficient byte {j} mismatch"
    p := p + 56
  if p < endPos && u64 data p ≤ row then
    fail s!"row {row}: extra or out-of-order corner"
  return p

def shaSlot (wire : Nat) : Nat :=
  if wire == 0 then 0 else if wire == 1 then 513
  else if wire < 514 then wire - 1
  else 1 + 622 + (wire - 514)

def shaRow (line : String) (i : Nat) : IO (Array Corner) := do
  let xs := fields line
  if xs[0]? != some "R" || (← atNumber xs 1) != i then
    fail s!"SHA row {i}: header"
  let count ← atNumber xs 2
  if xs.size != 3+2*count then fail s!"SHA row {i}: token count"
  let mut out := #[]
  for j in [0:count] do
    out := out.push (oneCorner (shaSlot (← atNumber xs (3+2*j)))
      (shaSlot (← atNumber xs (4+2*j))))
  return out

def mainCheck (program privateRows shaRows packetPath : System.FilePath) (mutate : Bool) : IO Unit := do
  let (fixture,shortCount) ← traceRows privateRows
  let data ← IO.FS.readBinFile program
  let (r, equations, corners, isVariable) ← checkedHeader data
  let claimed ← publicDigest (← IO.FS.readBinFile packetPath) shortCount isVariable
  let sha ← IO.FS.Handle.mk shaRows IO.FS.Mode.read
  if (← sha.getLine).trimAscii.toString != "GH_NATIVE_SHA_LEAF_V1" then fail "SHA marker"
  for expected in #["base 7682", "gates 776966", "rows 776966"] do
    if (← sha.getLine).trimAscii.toString != expected then fail s!"SHA header: {expected}"
  let _ ← sha.getLine -- nonce
  let _ ← sha.getLine -- column
  let topLine := fields (← sha.getLine)
  if topLine.size != 2 || topLine[0]! != "top" then fail "SHA top digest"
  let top ← hexBytes topLine[1]!
  if top.size != 32 then fail "SHA digest width"
  let _ ← sha.getLine -- values
  let wireLine := fields (← sha.getLine)
  if wireLine.size != 257 || wireLine[0]! != "wires" then fail "SHA output wires"
  let mut wires := #[]
  for i in [0:256] do wires := wires.push (← atNumber wireLine (i+1))
  let cornerEnd := r.pos + 56*corners
  if cornerEnd > data.size then fail "short H corner stream"
  let mut cursor := r.pos
  for row in [0:equations] do
    let expected ←
      if row == 0 || row == 1 || row ≥ 784448 ||
          (row ≥ 2 && row < 7226 && (row-2) % 129 == 0) then
        match fixture[row]? with
        | some cs => pure cs
        | none => fail s!"missing private fixture row {row}"
      else if row < 7226 then
        let i := (row-3) / 129
        let b := (row-3) % 129
        if i ≥ 56 || b ≥ 128 then fail s!"bad bitness row {row}"
        let slot := 1 + 622 + 128*i+b
        pure #[oneCorner slot slot, oneCorner slot 0]
      else if row < 784192 then
        shaRow (← sha.getLine) (row-7226)
      else if row < 784448 then
        let i := row-784192
        let slot := shaSlot wires[i]!
        let bit := (claimed[i/8]!.toNat / 2^(i%8)) % 2
        pure <| if bit == 1 then #[oneCorner slot 0, oneCorner 0 0]
          else #[oneCorner slot 0]
      else fail "unreachable row"
    cursor ← checkRow data cursor cornerEnd row expected mutate
  if cursor != cornerEnd then fail "unused H corner records"
  if !(← sha.getLine).isEmpty then fail "extra SHA row"
  let (zeroPad,next) ← ({data := data, pos := cornerEnd} : Reader).take64
  let (bitCount,next) ← next.take64
  if zeroPad != 512 || bitCount != 512 then fail "H zero/bit layout"
  let mut tail := next
  for i in [0:512] do
    let (cell,next) ← tail.take64
    if cell != i then fail s!"H nonce bit cell {i}"
    tail := next
  let (maps,next) ← tail.take64
  if maps != 0 || next.pos != data.size then fail "H maps or trailing bytes"
  IO.println s!"checked {equations} H equations, {corners} ordered corners, 776966 SHA rows, 256 digest pins"

end SignedPrivateProgramCheck

def main (args : List String) : IO Unit := do
  match args with
  | [program, privateRows, shaRows, packet] =>
      SignedPrivateProgramCheck.mainCheck program privateRows shaRows packet false
  | [program, privateRows, shaRows, packet, "--mutate-first-coeff"] =>
      SignedPrivateProgramCheck.mainCheck program privateRows shaRows packet true
  | _ => throw (IO.userError
      "usage: lean --run check_signed_private_program.lean PROGRAM PRIVATE_ROWS SHA_ROWS PACKET [--mutate-first-coeff]")
