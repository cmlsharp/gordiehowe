-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

@[expose] public section

/-!
# The forms of a domain proof's protocols

The axes on which a domain's proof chooses a protocol's form, with no dependency, so that the
protocol libraries and the realized program read the same types: the terminal of a covered batch
(`BatchTerminal`), the form of GKR (`GkrForm`), the commitment form of the packing stages
(`StageCommitment`), the kind of the opening test (`OpeningKind`) and whether the argument is
sealed (`SealForm`). No form type has a default value: each constructor selects a protocol.

A batch of degree `D` fits a terminal (`BatchTerminal.Fits`) when the terminal takes that degree.
-/

namespace GordieHowe.RealizedProgram

/-- **How a batch's zerocheck point is drawn**: the point `ρ ∈ K^n` in one verifier move, or one
coordinate per verifier move (`BatchedZerocheck.Linear.pointSpec`). -/
inductive BatchPoint where
  /-- The point in one verifier move. -/
  | oneMessage
  /-- One coordinate per verifier move, the first coordinate first. -/
  | coordinates
  deriving DecidableEq, Repr

/-- **The terminal of a covered batch**: the masked skip's product terminal
(`BatchedZerocheck.AffineBatch.ip`) or the linear terminal
(`BatchedZerocheck.AffineBatch.ipLin`) with its zerocheck point drawn in the form `point`. -/
inductive BatchTerminal where
  /-- The product terminal. -/
  | products
  /-- The linear terminal, with nonzero terminal challenges, its zerocheck point in the form
  `point`. -/
  | linear (point : BatchPoint)
  deriving DecidableEq, Repr

/-- **The terminal is the linear terminal**, its zerocheck point in either form. -/
def BatchTerminal.IsLinear (t : BatchTerminal) : Prop := ∃ pt, t = .linear pt

/-- **The linear terminal is the terminal other than the product terminal.** -/
theorem BatchTerminal.isLinear_iff_ne_products {t : BatchTerminal} :
    t.IsLinear ↔ t ≠ .products := by
  cases t with
  | products => exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h => absurd rfl h⟩
  | linear pt => exact ⟨fun _ h => (nomatch h), fun _ => ⟨pt, rfl⟩⟩

/-- **The linear terminal is not the product terminal.** -/
theorem BatchTerminal.IsLinear.ne_products {t : BatchTerminal} (h : t.IsLinear) :
    t ≠ .products :=
  BatchTerminal.isLinear_iff_ne_products.mp h

/-- **The numerator a batch at the terminal `t` adds to the covered batches charged together**
(`BatchTerminal.share`): its phase error's numerator `n` at the product terminal, none at the
linear terminal. -/
def BatchTerminal.num : BatchTerminal → Nat → Nat
  | .products, n => n
  | .linear _, _ => 0

/-- **The GKR form of a domain's circuits**: the two-hand masked GKR
(`GKR.LayeredCircuit.maskedReduction`) or the single-hand GKR
(`GKR.LayeredCircuit.maskedReductionSH`). -/
inductive GkrForm where
  /-- The two-hand masked GKR. -/
  | twoHand
  /-- The single-hand GKR, with nonzero terminal challenges. -/
  | singleHand
  deriving DecidableEq, Repr

/-- **A bound on the moves of a circuit's GKR at the form**, at most `2^W` wires per layer and at
most `L` layers: `1 + ((2 + 4 W) L + 1)` at the two-hand form, `(2 W + 4) L + 1` at the
single-hand form (`GKR.LayeredCircuit.ShapeAtMost.movesAt_le`). -/
def GkrForm.movesWithin (W L : Nat) : GkrForm → Nat
  | .twoHand => 1 + ((2 + 4 * W) * L + 1)
  | .singleHand => (2 * W + 4) * L + 1

/-- **A bound on the field elements a circuit's GKR weights point draws at the form**, at most
`2^W` gates per layer and one assertion term per gate: none at the two-hand form, `2 · 2^W` at the
single-hand form, the written outputs and the first layer's assertion terms
(`ShapeAtMost.weightsAt_le`). -/
def GkrForm.weightsWithin (W : Nat) : GkrForm → Nat
  | .twoHand => 0
  | .singleHand => 2 * 2 ^ W

/-- **A bound on the pads of a circuit's GKR at the form**, at most `2^W` wires per layer and at
most `L` layers: `L (4 W + 3)` at the two-hand form, `L (2 W + 4)` at the single-hand form
(`GKR.LayeredCircuit.ShapeAtMost.card_padIdx_le`, `GKR.LayeredCircuit.ShapeAtMost.shPads_le`). -/
def GkrForm.padsWithin (W L : Nat) : GkrForm → Nat
  | .twoHand => L * (4 * W + 3)
  | .singleHand => L * (2 * W + 4)

/-- **A bound on the largest stream grant of a circuit's GKR at the form**, at most `2^W` gates
per layer, one assertion term per gate and field elements of `fb` bytes: none at the two-hand form,
the weights point's `4 (2 · 2^W + 1) fb` at the single-hand form
(`GKR.LayeredCircuit.ShapeAtMost.grantAt_le`, `GKR.SingleHand.weightsGrant`). -/
def GkrForm.grantWithin (W fb : Nat) : GkrForm → Nat
  | .twoHand => 0
  | .singleHand => 4 * (2 * 2 ^ W + 1) * fb

/-- **The commitment form of a domain's packing stages**: the stages' product cells committed
with the rows, or no product cell, with the Frobenius response checking the squaring relations. -/
inductive StageCommitment where
  /-- Product cells committed with the rows. -/
  | products
  /-- No product cell. -/
  | productFree
  deriving Repr, DecidableEq

/-- **Whether a domain has the Frobenius response**: under the product-free commitment in
characteristic `2`, at a domain whose packing has its squaring-chain stage (`chain`; `commitFreeB`
admits at most one, over `GF(2)`). A product-free domain without a squaring-chain stage has no
squaring relation to check and no response. -/
def frobB : StageCommitment → Nat → Bool → Bool
  | .products, _, _ => false
  | .productFree, p, chain => p == 2 && chain

/-- **The kind of a domain's opening test.** -/
inductive OpeningKind where
  /-- Ligero with the prefix-row test. -/
  | ligero
  /-- The evaluation test. -/
  | eval
  deriving Repr, DecidableEq

/-- **Whether the argument is sealed.** -/
inductive SealForm where
  /-- No seal. -/
  | unsealed
  /-- The proof carries a seal over the domains' joins. -/
  | sealed
  deriving Repr, DecidableEq

/-- **The seal's rounds**: the seal leaf's one round besides the composite's when sealed
(`SealedFacts.rounds_lt`). -/
def SealForm.rounds : SealForm → Nat
  | .unsealed => 0
  | .sealed => 1

/-- **The seal's verifier queries** at `m` Merkle trees: one final query per tree and the seal
round's two when sealed (`SealedFacts.kq_ge_sealed`). -/
def SealForm.queries (m : Nat) : SealForm → Nat
  | .unsealed => 0
  | .sealed => m + 2

/-- **The seal's verifier queries cover two per seal round.** -/
theorem SealForm.two_mul_rounds_le_queries (m : Nat) (s : SealForm) :
    2 * s.rounds ≤ s.queries m := by
  cases s <;> simp [SealForm.rounds, SealForm.queries]

/-- **A batch of degree `D` fits the terminal `t`**: every degree the product terminal, every
degree at least two the linear terminal at either point form. -/
inductive BatchTerminal.Fits : BatchTerminal → Nat → Prop
  /-- Every degree fits the product terminal. -/
  | products {D : Nat} : Fits .products D
  /-- A degree at least two fits the linear terminal. -/
  | linear {D : Nat} {pt : BatchPoint} (degree : 2 ≤ D) : Fits (.linear pt) D

/-- **Whether a batch of degree `D` fits the terminal `t`** (`BatchTerminal.Fits`). -/
def BatchTerminal.fitsB : BatchTerminal → Nat → Bool
  | .products, _ => true
  | .linear _, D => Nat.ble 2 D

theorem BatchTerminal.fitsB_iff {t : BatchTerminal} {D : Nat} : t.fitsB D = true ↔ t.Fits D := by
  cases t with
  | products => exact ⟨fun _ => .products, fun _ => rfl⟩
  | linear _ =>
    refine ⟨fun h => .linear (Nat.le_of_ble_eq_true h), fun h => ?_⟩
    cases h with
    | linear h => exact Nat.ble_eq_true_of_le h

/-- A degree that fits the linear terminal is at least two. -/
theorem BatchTerminal.Fits.degree {D : Nat} {pt : BatchPoint}
    (h : BatchTerminal.Fits (.linear pt) D) : 2 ≤ D := by
  cases h with
  | linear h => exact h

end GordieHowe.RealizedProgram
