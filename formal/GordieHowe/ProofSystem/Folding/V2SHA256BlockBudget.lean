-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256ActiveTrace

@[expose] public section

/-! Explicit one-compressor-per-block wire layout and exact cost formula. -/

namespace GordieHowe.Folding.V2SHA256BlockBudget

open GordieHowe.QROM V2SHA256GateCore V2SHA256WordGates
open V2SHA256RoundGates V2SHA256AdvanceGates V2SHA256FlatCompress
open scoped Classical

abbrev Source := (Fin 8 × Fin 32) ⊕ (Fin 16 × Fin 32)

def stateWords : Words Source :=
  ⟨fun j => .input (.inl (0, j)), fun j => .input (.inl (1, j)),
   fun j => .input (.inl (2, j)), fun j => .input (.inl (3, j)),
   fun j => .input (.inl (4, j)), fun j => .input (.inl (5, j)),
   fun j => .input (.inl (6, j)), fun j => .input (.inl (7, j))⟩

def blockWords : Window Source := fun i j => .input (.inr (i, j))

def outputGate (i : Fin 8) (j : Fin 32) : Gate Source :=
  outWord (compressWords stateWords blockWords) i j

noncomputable irreducible_def roots : Finset (Gate Source) :=
  Finset.univ.image (fun z : Fin 8 × Fin 32 => outputGate z.1 z.2)

noncomputable def localCircuit (K : Type) [Field K] :
    QuadraticSystem K (Option (V2FiniteGateDAG.Cell roots)) :=
  V2FiniteGateDAG.circuit (K := K) roots

abbrev BlockCell (C : ℕ) :=
  Fin (V2SHA256ActivePad.closeBlocks C) ×
    Option (V2FiniteGateDAG.Cell roots)

/-- Each physical block gets exactly one copy of the same finite compressor.
No equation or cell is indexed by a pair of transcript close points. -/
noncomputable def blockSystem (K : Type) [Field K] (C : ℕ) :
    QuadraticSystem K (BlockCell C) where
  Eq := Fin (V2SHA256ActivePad.closeBlocks C) × (localCircuit K).Eq
  polynomial z := MvPolynomial.rename (fun x => (z.1, x))
    ((localCircuit K).polynomial z.2)
  degree z := (MvPolynomial.totalDegree_rename_le _ _).trans
    ((localCircuit K).degree z.2)

theorem blockSystem_holds {K : Type} [Field K] (C : ℕ)
    (a : BlockCell C → K) :
    (blockSystem K C).Holds a ↔
      ∀ b : Fin (V2SHA256ActivePad.closeBlocks C),
        (localCircuit K).Holds (fun z => a (b, z)) := by
  simp [QuadraticSystem.Holds, blockSystem, MvPolynomial.eval_rename,
    Function.comp_def]

/-- Exact allocated cell count for the explicit block-indexed layout.
The compressor's finite gate DAG is shared as one template. -/
theorem blockCell_count (C : ℕ) :
    Fintype.card (BlockCell C) =
      V2SHA256ActivePad.closeBlocks C *
        ((V2FiniteGateDAG.allocated roots).card + 1) := by
  simp [BlockCell, V2FiniteGateDAG.finite_cell_count]

theorem blockEquation_count (K : Type) [Field K] (C : ℕ) :
    Fintype.card (blockSystem K C).Eq =
      V2SHA256ActivePad.closeBlocks C *
        (V2FiniteGateDAG.equationCells roots).card := by
  change Fintype.card
      (Fin (V2SHA256ActivePad.closeBlocks C) × (localCircuit K).Eq) = _
  rw [Fintype.card_prod, Fintype.card_fin]
  exact congrArg (V2SHA256ActivePad.closeBlocks C * ·)
    (V2FiniteGateDAG.finite_equation_count (K := K) roots)

theorem capacity_64KiB_blocks :
    V2SHA256ActivePad.closeBlocks (64 * 1024) = 1025 := by decide

end GordieHowe.Folding.V2SHA256BlockBudget
