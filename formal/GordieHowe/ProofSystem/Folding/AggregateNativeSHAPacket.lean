-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHATrace

@[expose] public section

/-!
# SHA corners reading the original wallet packet

`SignedWalletControlBlock::bind_path` copies each native SHA equation,
substituting the physical packet slots for sibling inputs and consecutive
fresh slots for intermediate wires. The following equalities apply to the
whole row, including the result corner, for every field assignment.
-/

namespace GordieHowe.Folding.AggregateNativeSHAPacket

open AggregateNativeSHAEmitter AggregateNativeSHATrace AggregateNativeSHAGates

def rewire (slot : ℕ → ℕ) (row : Row) : Row :=
  row.map fun p => (slot p.1, slot p.2)

theorem eval_rewire (v : ℕ → GF2_256) (slot : ℕ → ℕ) (row : Row) :
    termSum v (rewire slot row) = termSum (v ∘ slot) row := by
  simp only [rewire, termSum, List.map_map]
  rfl

/-- This address is relative to the beginning of the complete framed tape.
The public-one slot comes before its first committed bit. -/
def siblingSlot (walletStart firstSibling slot bit : ℕ) : ℕ :=
  1 + 8 * (walletStart + firstSibling + 32 * slot) + bit

theorem sibling_offset (domainEnd count slot : ℕ)
    (fits : 32 * count ≤ domainEnd) (within : slot < count) :
    domainEnd - 32 * (count - slot) = domainEnd - 32 * count + 32 * slot := by
  omega

theorem siblingSlot_read (v : ℕ → GF2_256) (packet : ℕ → BitVec 8)
    (walletStart firstSibling slot : ℕ) (i : Fin 256)
    (physical : ∀ (off : ℕ) (b : Fin 8),
      v (1 + 8 * (walletStart + off) + b.val) = bit ((packet off).getLsbD b.val)) :
    v (siblingSlot walletStart firstSibling slot i.val) =
      bit ((packet (firstSibling + 32 * slot + i.val / 8)).getLsbD (i.val % 8)) := by
  let b : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have h := physical (firstSibling + 32 * slot + i.val / 8) b
  have he : siblingSlot walletStart firstSibling slot i.val =
      1 + 8 * (walletStart + (firstSibling + 32 * slot + i.val / 8)) + b.val := by
    dsimp [siblingSlot, b]
    omega
  exact he ▸ h

/-- A one-edge source program allocates its public one and zero at
0 and 1, its 256 sibling inputs next, then all SHA intermediate wires. -/
def parentSlot (walletStart firstSibling slot zeroCell firstAdvice wire : ℕ) : ℕ :=
  if wire = 0 then 0
  else if wire = 1 then 1 + zeroCell
  else if wire < 258 then siblingSlot walletStart firstSibling slot (wire - 2)
  else 1 + firstAdvice + (wire - 258)

theorem parentSlot_input (walletStart firstSibling slot zeroCell firstAdvice : ℕ) (i : Fin 256) :
    parentSlot walletStart firstSibling slot zeroCell firstAdvice (i.val + 2) =
      siblingSlot walletStart firstSibling slot i.val := by
  have h : i.val + 2 < 258 := by omega
  simp [parentSlot, h]

/-- A full set of satisfied, rewired gate rows determines every source
gate output on any Boolean sibling, regardless of the other packet bytes. -/
theorem gate_outputs (t : Trace) (hs : t.shapeCheck = true) (hb : t.base = 258)
    (v : ℕ → GF2_256) (walletStart firstSibling slot zeroCell firstAdvice : ℕ)
    (one : v 0 = 1) (zero : v (1 + zeroCell) = 0)
    (sibling : ∀ i : Fin 256, v (siblingSlot walletStart firstSibling slot i.val) = 0 ∨
      v (siblingSlot walletStart firstSibling slot i.val) = 1)
    (rows : ∀ i : Fin t.gateCount, termSum v (rewire
      (parentSlot walletStart firstSibling slot zeroCell firstAdvice) (t.row i.val)) = 0)
    (i : Fin t.gateCount) :
    let σ := parentSlot walletStart firstSibling slot zeroCell firstAdvice
    v (σ (t.base + i.val)) = bit (gateBool (extractedBits (v ∘ σ)) (t.gate i)) := by
  let σ := parentSlot walletStart firstSibling slot zeroCell firstAdvice
  apply t.output_value hs (v ∘ σ)
  · simpa [σ, parentSlot] using one
  · intro j hj
    change v (σ j) = 0 ∨ v (σ j) = 1
    by_cases h0 : j = 0
    · simp [σ, parentSlot, h0, one]
    by_cases h1 : j = 1
    · simp [σ, parentSlot, h1, zero]
    let k : Fin 256 := ⟨j - 2, by omega⟩
    simpa [σ, parentSlot, h0, h1, show j < 258 by omega, k] using sibling k
  · intro n
    exact (eval_rewire v σ (t.row n.val)) ▸ rows n

end GordieHowe.Folding.AggregateNativeSHAPacket
