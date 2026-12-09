-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.ABatchInputs

@[expose] public section

/-!
# Signed A Boolean terminal zerocheck row

`MaskedFieldSkip::rows_of` emits this row for the 8,704 Boolean checks.
The skip table has four instance points and three sent skip values. The
terminal relation is `x²−x`; native `row` negates the known expression
and leaves its pad terms on the left. The thirty pads are the first thirty
root-owned logical A cells.
-/

namespace GordieHowe.Folding.SignedPaymentABatchTerminal

open GordieHowe
open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireBranches
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.SignedPaymentABatchInputs

local instance : Inhabited GoldilocksExt2 := ⟨0⟩

structure Row where
  rhs : GoldilocksExt2
  terms : List (Fin 24621 × GoldilocksExt2)

def skipBasis (r : GoldilocksExt2) : Array GoldilocksExt2 := Id.run do
  let points : Array GoldilocksExt2 :=
    (List.range 7).toArray.map fun (i : Nat) => (i : GoldilocksExt2)
  if let some i := points.toList.idxOf? r then
    return (List.range 7).toArray.map fun j => if i = j then 1 else 0
  let mut out := #[]
  for i in [:7] do
    let mut num : GoldilocksExt2 := 1
    let mut den : GoldilocksExt2 := 1
    for j in [:7] do
      if i != j then
        num := num * (r - points[j]!)
        den := den * (points[i]! - points[j]!)
    out := out.push (num / den)
  return out

def sent (packet : Packet 32) : Option (Fin 29 → GoldilocksExt2) := do
  let domain ← packet.domains[0]?
  let (batch, _) ← messages .A domain
  let (m, rest) ← (rawFieldArray Codec.FieldBytes.goldilocksExt2 29).parse batch
  if rest.isEmpty then some m else none

noncomputable def row (packet : Packet 32) (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) : Option Row := do
  let (rho, skip, rounds, cross) ← challenges packet statement system
  let m ← sent packet
  let basis := skipBasis skip
  if basis.size != 7 then none else
  let skipKnown := ((List.range 3).map fun j =>
    basis[4+j]! * m (Fin.ofNat 29 j)).sum
  let scale (i d : Nat) : GoldilocksExt2 :=
    (rounds[i]!) ^ (d+1) - rho[i]!
  let roundKnown := ((List.range 12).flatMap fun i =>
    (List.range 2).map fun d =>
      scale i d * m (Fin.ofNat 29 (3+2*i+d))).sum
  let terminal := m ⟨28, by decide⟩
  let rhs := terminal * terminal - terminal -
    cross * m ⟨27, by decide⟩ - skipKnown - roundKnown
  let skipTerms := (List.range 3).map fun j =>
    (Fin.ofNat 24621 j, -basis[4+j]!)
  let roundTerms := (List.range 12).flatMap fun i =>
    (List.range 2).map fun d =>
      (Fin.ofNat 24621 (3+2*i+d), -scale i d)
  pure ⟨rhs, skipTerms ++ roundTerms ++
    [(⟨28, by decide⟩, cross), (⟨29, by decide⟩, cross * cross)]⟩

/-- The Boolean operand map has no public constant and one word per
instance. `opening_row` places `u · cross` on operand pad 27 and `u · m`
on the right. Its dense coefficient form over the 8,704 A child cells is
computed separately from the source operand map. -/
noncomputable def openingRow (packet : Packet 32) (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) : Option Row := do
  let captured ← fromPacket packet statement system
  let before ← captured.closePrefixes[15]?
  let u ← draw packet.seed before 1
  let m ← sent packet
  let (_, _, _, cross) ← challenges packet statement system
  let scalar ← u[0]?
  pure ⟨scalar * m ⟨28, by decide⟩,
    [(⟨27, by decide⟩, scalar * cross)]⟩

noncomputable def rows (packet : Packet 32) (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) :
    Option (Row × Row) := do
  let first ← row packet statement system
  let second ← openingRow packet statement system
  pure (first, second)

theorem terminal_term_count : 3 + 12 * 2 + 2 = 29 := by decide

end GordieHowe.Folding.SignedPaymentABatchTerminal
