-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.GkrRows
public import GordieHowe.ProofSystem.Folding.V2WalletWireRootSigned

@[expose] public section

/-!
# Signed V2 GKR layer contribution to the root combination

`TreeRows::add_sparse` places the single-hand layer rows first. Their pads
are root-owned coordinates, and the exported plan fixes their committed
positions. The bit packing stage of H reads later input/extra rows, leaving
these first fifteen layer rows at the start of the root order.

The returned pair is this contribution to the root target and committed
coefficient vector. Later input, affine, batch, and stage rows still add to
the full root combination.
-/

namespace GordieHowe.Folding.SignedPaymentGkrRootPrefix

open GordieHowe.QROM
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.SignedPaymentGkrRows
open GordieHowe.Folding.V2WalletWireGkrCircuit

variable {K : Type} [Field K]

/-- Weighted affine GKR rows on root-owned pads. The size guard excludes
wraparound and makes every pad index a real committed coordinate. -/
def direct (padStart nw : ℕ) {depth pads : ℕ}
    (rows : Fin depth → GordieHowe.AffineForm K (Fin pads))
    (weights : List K) : Option (K × (Fin nw → K)) :=
  if padStart + pads ≤ nw && depth ≤ weights.length then
    let paired := (List.ofFn rows).zip (weights.take depth)
    some (((paired.map fun (r, w) => -(w * r.const)).sum),
      fun j => ((paired.map fun (r, w) =>
        w * ((r.terms.filter fun (_, i) => padStart + i.val = j.val).map
          Prod.fst).sum).sum))
  else none

theorem direct_guard (padStart nw : ℕ) {depth pads : ℕ}
    (rows : Fin depth → GordieHowe.AffineForm K (Fin pads))
    (weights : List K) (out : K × (Fin nw → K))
    (h : direct padStart nw rows weights = some out) :
    padStart + pads ≤ nw ∧ depth ≤ weights.length := by
  by_cases hspan : padStart + pads ≤ nw
  · by_cases hlen : depth ≤ weights.length
    · exact ⟨hspan, hlen⟩
    · simp [direct, hspan, hlen] at h
  · simp [direct, hspan] at h

/-- A's first sixteen root rows are its single-hand GKR layer rows. -/
noncomputable def aPrefix (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option
      (GoldilocksExt2 × (Fin 12982 → GoldilocksExt2)) := do
  if aSource.circuit.depth != 16 || aSource.shPads != 390 then none else
  let rows ← aRows packet statement system
  let alpha ← aRootWeights packet statement system
  direct 12592 12982 rows.1 (List.ofFn alpha)

/-- H's first fifteen root rows are its single-hand GKR layer rows; the
later bit-stage reduction does not move root-owned pad rows. -/
noncomputable def hPrefix (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option
      (GF2_128 × (Fin 32200 → GF2_128)) := do
  if hSource.circuit.depth != 15 || hSource.shPads != 350 then none else
  let rows ← hRows packet statement system
  let alpha ← hRootWeights packet statement system
  direct 31712 32200 rows.1 (List.ofFn alpha)

end GordieHowe.Folding.SignedPaymentGkrRootPrefix
