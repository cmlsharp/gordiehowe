-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HViewInputs
public import GordieHoweCerts.Applications.SignedPayment.GkrRows

@[expose] public section

/-!
# First H batch reduction row

`MaskedFieldSkip::rows_of` with `selector_free` and `linear` emits one
terminal row. The fixed signed H batch has width 16, degree two, 18 rounds,
three operands and one quadratic part. Its 64 pads occupy logical L cells
1..64. This module computes the terminal row directly from the original
packet, the source skip-domain points, and the native branch challenges.
-/

namespace GordieHowe.Folding.SignedPaymentHBatchSkip

open GordieHowe
open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireBranches
open GordieHowe.Folding.V2WalletHash
open GordieHowe.Folding.SignedPaymentHViewInputs
open GordieHowe.Folding.SignedPaymentGkrRows

local instance : Inhabited GF2_128 := ⟨0⟩

structure Row where
  rhs : GF2_128
  terms : List (Fin 325780 × GF2_128)

/-- The native binary skip domain has `D(w−1)+1 = 31` distinct
GF(2^8)-embedded points. The first 16 are instance coordinates; points
16..30 multiply the fifteen sent skip values. -/
def fullSkipBasis (r : GF2_128) : Array GF2_128 := Id.run do
  let points := (List.range 31).toArray.map gf2_128SkipEmbed
  if let some i := points.toList.idxOf? r then
    return (List.range 31).toArray.map fun j => if i = j then 1 else 0
  let mut out := #[]
  for i in [:31] do
    let mut num : GF2_128 := 1
    let mut den : GF2_128 := 1
    for j in [:31] do
      if i != j then
        num := num * (r - points[j]!)
        den := den * (points[i]! - points[j]!)
    out := out.push (num / den)
  return out

def sent (packet : Packet 32) : Option (Fin 63 → GF2_128) := do
  let domain ← packet.domains[1]?
  let (batch, _) ← messages .H domain
  let (xs, rest) ← (rawFieldArray Codec.FieldBytes.gf2_128 63).parse batch
  if rest.isEmpty then some xs else none

/-- The source's `nonzero_challenge` rejects zero inside one open point.
The checked plan budgets 206,880 stream bytes for this point. -/
noncomputable def crossPoint (packet : Packet 32) (before : List Byte) :
    Option GF2_128 := do
  let stream := fsXof (m := 206880) (SHA256.digest before) packet.seed
  let x ← (hNonzero.R 206880).sampleOf stream
  pure x.val

/-- The coefficient list is exactly `MaskedFieldSkip::row(ctx,last)`:
15 skip pads, 36 round pads, the product pad and the top pad. -/
noncomputable def terminalRow (packet : Packet 32) (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) : Option Row := do
  let cap ← capturedFromPacket packet statement system
  let m ← sent packet
  let first ← cap.closePrefixes[0]?
  let point ← draw packet.seed first 18
  if point.size != 18 then none else
  let beforeCross ← cap.closePrefixes[20]?
  let crossR ← crossPoint packet beforeCross
  let skipR ← cap.skip
  let l := fullSkipBasis skipR
  if l.size != 31 then none else
  let skipKnown := ((List.range 15).map fun j =>
    l[16+j]! * m (Fin.ofNat 63 j)).sum
  let roundScale (i d : Nat) : GF2_128 :=
    (cap.s[i]!) ^ (d+1) - point[i]!
  let roundKnown := ((List.range 18).flatMap fun i =>
    (List.range 2).map fun d =>
      roundScale i d * m (Fin.ofNat 63 (15 + 2*i + d))).sum
  let terminal : Fin 3 → GF2_128 := fun j =>
    m ⟨52 + j.val, by have := j.isLt; omega⟩
  let q := terminal 0 * terminal 1 + terminal 2
  let rhs := skipKnown + roundKnown + q - crossR * m ⟨51, by decide⟩
  let skipTerms := (List.range 15).map fun j =>
    (Fin.ofNat 325780 (1+j), l[16+j]!)
  let roundTerms := (List.range 18).flatMap fun i =>
    (List.range 2).map fun d =>
      (Fin.ofNat 325780 (16+2*i+d), roundScale i d)
  pure ⟨rhs, skipTerms ++ roundTerms ++
    [(⟨55, by decide⟩, crossR), (⟨56, by decide⟩, crossR ^ 2)]⟩

theorem first_row_term_count : 15 + 18 * 2 + 2 = 53 := by decide

end GordieHowe.Folding.SignedPaymentHBatchSkip
