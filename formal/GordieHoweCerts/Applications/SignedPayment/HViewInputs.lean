-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HViewMap
public import GordieHowe.ProofSystem.Folding.SignedPaymentHBitPhase
public import GordieHowe.Foundations.Fields.GF2_128Skip

@[expose] public section

/-!
# Packet-derived H view-map inputs

The H batch first closes an 18-coordinate row point, then writes the skip
message and draws its skip challenge. Each of its 18 round writes closes one
row challenge. The three terminal fields are followed by one close that
draws the operand-combination point. The bit-phase label and four round
writes then close the four bit coordinates. `inputs` follows these events
on the original packet and checks the complete branch transcript.
-/

namespace GordieHowe.Folding.SignedPaymentHViewInputs

open GordieHowe
open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireBranches
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2WalletHash
open GordieHowe.Folding.SignedPaymentHViewMap

local instance : Inhabited GF2_128 := ⟨0⟩

structure Captured where
  prior : List Byte
  rest : List Byte
  closes : Nat
  closePrefixes : Array (List Byte)
  skip : Option GF2_128
  s : Array GF2_128
  u : Array GF2_128
  rho : Array GF2_128

def draw (seed : Fin 32 → Byte) (prior : List Byte) (n : Nat) : Option (Array GF2_128) := do
  let raw := List.ofFn (fsXof (m := 16 * n) (SHA256.digest prior) seed)
  let (x, rest) ← (rawFieldArray Codec.FieldBytes.gf2_128 n).parse raw
  if !rest.isEmpty then none else
    some ((List.ofFn x).toArray)

def capture (seed : Fin 32 → Byte) : List V2WalletWireBranches.Event → Captured → Option Captured
  | [], state => some state
  | .closePoint :: tail, state => do
      let mut state := state
      if state.closes = 1 then
        let values ← draw seed state.prior 1
        state := { state with skip := values[0]? }
      else if 2 ≤ state.closes && state.closes < 20 then
        let values ← draw seed state.prior 1
        state := { state with s := state.s.push (← values[0]?) }
      else if state.closes = 21 then
        state := { state with u := ← draw seed state.prior 3 }
      else if 22 ≤ state.closes && state.closes < 26 then
        let values ← draw seed state.prior 1
        state := { state with rho := state.rho.push (← values[0]?) }
      capture seed tail { state with
        prior := state.prior ++ closePoint seed state.prior,
        closes := state.closes + 1,
        closePrefixes := state.closePrefixes.push state.prior }
  | .field :: tail, state => do
      let (v, rest) ← takeFin 16 state.rest
      capture seed tail { state with prior := state.prior ++ (tagFieldElem :: List.ofFn v), rest }
  | .array n :: tail, state => do
      let (v, rest) ← takeFin (16 * n) state.rest
      capture seed tail { state with
        prior := state.prior ++ (tagArray :: le64 n ++ List.ofFn v), rest }
  | .fieldZero :: tail, state =>
      capture seed tail { state with prior := state.prior ++ [tagFieldElem] ++ List.replicate 16 0 }
  | .zeroBytes n :: tail, state =>
      capture seed tail { state with prior := state.prior ++ bstrWrite (List.replicate n 0) }
  | .label name :: tail, state =>
      capture seed tail { state with prior := state.prior ++ bstrWrite (ascii name) }

/-- The native skip table uses the GF(2^8) embedding of the first sixteen
byte indices, and Lagrange interpolation at the drawn skip point. -/
def skipBasis (r : GF2_128) : Array GF2_128 := Id.run do
  let points := (List.range 16).toArray.map gf2_128SkipEmbed
  if let some i := points.toList.idxOf? r then
    return (List.range 16).toArray.map fun j => if i = j then 1 else 0
  let mut out := #[]
  for i in [:16] do
    let mut num : GF2_128 := 1
    let mut den : GF2_128 := 1
    for j in [:16] do
      if i != j then
        num := num * (r - points[j]!)
        den := den * (points[i]! - points[j]!)
    out := out.push (num / den)
  return out

structure Inputs where
  lb : Array GF2_128
  s : Array GF2_128
  u : Array GF2_128
  eq : Array GF2_128

/-- The complete ordered list of H batch point prefixes, tied to the
physical batch messages and checked against the branch replay. -/
def capturedFromPacket (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option Captured := do
  let ps ← prefixes packet statement system
  let main ← ps.getLast?
  let domain ← packet.domains[1]?
  let (batch, _) ← messages .H domain
  let start := nestedPrefix main .H 0
  let result ← capture packet.seed hBatchEvents
    ⟨start, batch, 0, #[], none, #[], #[], #[]⟩
  let (expected, rest) ← replay packet.seed hBatchEvents start batch
  if result.prior != expected || result.rest != rest || !rest.isEmpty then none else
  if result.closes != 26 || result.closePrefixes.size != 26 ||
      result.s.size != 18 || result.u.size != 3 || result.rho.size != 4 then none else
  pure result

/-- All four inputs to `HViewMap.probe` from one checked packet. The
terminal map order is identity for this signed chi relation, as confirmed
by the source `ViewBitOperands::map_order` and the native trace. -/
def inputs (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option Inputs := do
  let result ← capturedFromPacket packet statement system
  let r ← result.skip
  let eq := (List.range 16).toArray.map (eqAt result.rho)
  pure ⟨skipBasis r, result.s, result.u, eq⟩

/-- The packet-derived coefficient of the H map word `q`. The static map
must be parsed from its source-exported certificate. -/
def wordWeight (m : Map) (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (q : Nat) : Option GF2_128 := do
  let x ← inputs packet statement system
  probe m x.lb x.s x.u x.eq q

end GordieHowe.Folding.SignedPaymentHViewInputs
