-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.GkrLogical

@[expose] public section

/-!
# Signed A range top affine family

The final 1,024 affine rows in `CompiledDomain::describe` are
`range.norm.z.top`. Their two `norm.z.offset` public terms have scales
`1` and `−1` and cancel. The remaining constant is the generated fixed
top bound 261,986. Each row has exactly four committed cell terms.
-/

namespace GordieHowe.Folding.SignedPaymentARangeNorm

open GordieHowe
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireRoot
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.SignedPaymentGkrLogical

def row (t : Fin 1024) : V2WalletWireRoot.Row GoldilocksExt2 24621 where
  rhs := -(261986 : GoldilocksExt2)
  terms :=
    [(⟨12328 + t.val, by have := t.isLt; omega⟩, -1),
     (⟨13352 + t.val, by have := t.isLt; omega⟩, -(645 : GoldilocksExt2)),
     (⟨14376 + t.val, by have := t.isLt; omega⟩, -1),
     (⟨15400 + t.val, by have := t.isLt; omega⟩, -(645 : GoldilocksExt2))]

/-- A has 17 direct GKR rows, then 128 MAC rows and 1,024 signature
rows before this family. All 2,195 root weights are transcript-derived. -/
noncomputable def contribution (packet : Packet 32)
    (statement : ByteArray)
    (system : SystemMeta) :
    Option (GoldilocksExt2 × (Fin 24621 → GoldilocksExt2)) := do
  let root ← aRootWeights packet statement system
  let weights : Fin 1024 → GoldilocksExt2 := fun t =>
    root ⟨1169 + t.val, by have := t.isLt; omega⟩
  combine (List.ofFn row) (List.ofFn weights)

theorem root_order : 17 + 128 + 1024 = 1169 ∧ 1169 + 1024 = 2193 := by
  decide

theorem row_positions (t : Fin 1024) :
    (row t).terms.length = 4 ∧
    ((row t).terms.map (·.1.val)) =
      [12328 + t.val, 13352 + t.val,
       14376 + t.val, 15400 + t.val] := by
  simp [row]

end GordieHowe.Folding.SignedPaymentARangeNorm
