-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SignedPaymentPhasePublic
public import GordieHoweCerts.Applications.SignedPayment.GkrInput
public import GordieHowe.ProofSystem.Folding.V2WalletWireRootSigned

@[expose] public section

/-!
# The signed V2 GKR rows in the root's logical combination

This is the exact first 17 A rows and first 15 H rows that reach
`TreeRows::root` directly. H's terminal input row is the first row touched
by its bit stage and must be combined with that stage's weight and
measurements. `AffineForm` is a zero equation, so its right-hand side is
negative the constant. The root weights come from the physical proof's
main/fork transcript; A's input-row public constants come from the same
packet and statement by `PhasePublic`.
-/

namespace GordieHowe.Folding.SignedPaymentGkrLogical

open GordieHowe GordieHowe.Folding.V2WalletWireRoot
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireGkrCircuit
open GordieHowe.Folding.SignedPaymentGkrRows
open GordieHowe.Folding.SignedPaymentGkrInput
open GordieHowe.Folding.SignedPaymentPhasePublic

def rowOf {K : Type} [Field K] {L : ℕ}
    (r : AffineForm K (Fin L)) : V2WalletWireRoot.Row K L where
  rhs := -r.const
  terms := r.terms.map fun (k, i) => (i, k)

/-- A's first 16 layer equations and one terminal input equation,
combined with the first 17 of its 2,195 root challenges. -/
noncomputable def aGkr (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option
      (GoldilocksExt2 × (Fin 24621 → GoldilocksExt2)) := do
  let rows ← aRows packet statement system
  let pub ← publics packet statement system
  let input ← aInputRow pub.1 rows.2
  let weights ← aRootWeights packet statement system
  if hDepth : aSource.circuit.depth = 16 then
    if hPads : aSource.shPads = 390 then
      let pad : Fin aSource.shPads → Fin 24621 :=
        fun i => ⟨30 + i.val, by have := i.isLt; omega⟩
      let layers : List (V2WalletWireRoot.Row GoldilocksExt2 24621) :=
        List.ofFn fun i : Fin 16 =>
          rowOf ((rows.1 (Fin.cast hDepth.symm i)).rename pad)
      combine (layers ++ [rowOf input])
        ((List.ofFn weights).take 17)
    else none
  else none

/-- H's first 15 layer equations, combined with the first 15 of its 368
root challenges. Its terminal input equation enters the bit stage. -/
noncomputable def hGkr (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option
      (GF2_128 × (Fin 325780 → GF2_128)) := do
  let rows ← hRows packet statement system
  let weights ← hRootWeights packet statement system
  if hDepth : hSource.circuit.depth = 15 then
    if hPads : hSource.shPads = 350 then
      let pad : Fin hSource.shPads → Fin 325780 :=
        fun i => ⟨65 + i.val, by have := i.isLt; omega⟩
      let layers : List (V2WalletWireRoot.Row GF2_128 325780) :=
        List.ofFn fun i : Fin 15 =>
          rowOf ((rows.1 (Fin.cast hDepth.symm i)).rename pad)
      combine layers ((List.ofFn weights).take 15)
    else none
  else none

/-- The H terminal GKR input row is the stage's first touching row. The
stage puts its weighted RHS in its remainder row at root slot 15; the root
then applies its own weight. Its bit-region coefficients continue through
the sixteen stage measurement rows and are accounted for separately. -/
noncomputable def hInputStageTarget (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta) : Option GF2_128 := do
  let rows ← hRows packet statement system
  let pub ← publics packet statement system
  let input ← hInputRow pub.2 rows.2
  let stage ← hStageWeights packet statement system
  let root ← hRootWeights packet statement system
  pure (root ⟨15, by decide⟩ * stage ⟨0, by decide⟩ * (-input.const))

end GordieHowe.Folding.SignedPaymentGkrLogical
