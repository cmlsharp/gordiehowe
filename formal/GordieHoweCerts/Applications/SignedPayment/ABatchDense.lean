-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.ABatchTerminal
public import GordieHoweCerts.Applications.SignedPayment.ARangeNorm

@[expose] public section

/-!
# Signed A batch opening coefficients

The native `AffineOperandMap::columns` for the single Boolean relation has
8,704 instances and one operand. Its only term at instance `t` has word
`t`, coefficient one, and zero constant. `word_at[t] = 424 + t`. Hence the
opening form at that logical cell is `u · eq(s,t/4) · L_(t%4)(r)`. The
terminal and opening rows have root slots 2193 and 2194 respectively.
-/

namespace GordieHowe.Folding.SignedPaymentABatchDense

open GordieHowe
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireRoot
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.SignedPaymentABatchInputs
open GordieHowe.Folding.SignedPaymentABatchTerminal

local instance : Inhabited GoldilocksExt2 := ⟨0⟩

def eqAt (point : Array GoldilocksExt2) (index : Nat) : GoldilocksExt2 := Id.run do
  let mut out : GoldilocksExt2 := 1
  for j in [:point.size] do
    let x := point[j]!
    out := out * (if Nat.testBit index j then x else 1 - x)
  return out

def rowOf (r : SignedPaymentABatchTerminal.Row) :
    V2WalletWireRoot.Row GoldilocksExt2 24621 where
  rhs := r.rhs
  terms := r.terms

/-- The opening evaluates instance coordinates on the first four skip
points. The terminal zerocheck instead evaluates the seven-point basis. -/
def instanceBasis (r : GoldilocksExt2) : Array GoldilocksExt2 := Id.run do
  let points : Array GoldilocksExt2 :=
    (List.range 4).toArray.map fun (i : Nat) => (i : GoldilocksExt2)
  if let some i := points.toList.idxOf? r then
    return (List.range 4).toArray.map fun j => if i = j then 1 else 0
  let mut out := #[]
  for i in [:4] do
    let mut num : GoldilocksExt2 := 1
    let mut den : GoldilocksExt2 := 1
    for j in [:4] do
      if i != j then
        num := num * (r - points[j]!)
        den := den * (points[i]! - points[j]!)
    out := out.push (num / den)
  return out

/-- The dense native opening form, indexed by logical A coordinates. -/
noncomputable def dense (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option (Fin 24621 → GoldilocksExt2) := do
  let (_, skip, rounds, _) ← challenges packet statement system
  let captured ← fromPacket packet statement system
  let before ← captured.closePrefixes[15]?
  let u ← draw packet.seed before 1
  let scalar ← u[0]?
  let basis := instanceBasis skip
  if basis.size != 4 || rounds.size != 12 then none else
  pure fun i =>
    if h : 424 ≤ i.val ∧ i.val < 9128 then
      scalar * eqAt rounds ((i.val - 424) / 4) * basis[(i.val - 424) % 4]!
    else 0

/-- Both batch RHS values and the sparse pad terms use the physical
packet. The opening's dense part is added at the same root weight. -/
noncomputable def contribution (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) :
    Option (GoldilocksExt2 × (Fin 24621 → GoldilocksExt2)) := do
  let (terminal, opening) ← rows packet statement system
  let root ← aRootWeights packet statement system
  let sparse ← combine [rowOf terminal, rowOf opening]
    [root ⟨2193, by decide⟩, root ⟨2194, by decide⟩]
  let form ← dense packet statement system
  pure (sparse.1, fun i => sparse.2 i + root ⟨2194, by decide⟩ * form i)

theorem identity_word_range : 424 + 8704 = 9128 := by decide

end GordieHowe.Folding.SignedPaymentABatchDense
