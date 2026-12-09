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
  simp [BlockCell]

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

noncomputable def startCell (C : ℕ)
    (b : Fin (V2SHA256ActivePad.closeBlocks C))
    (w : Fin 8) (j : Fin 32) : BlockCell C :=
  (b, V2FiniteGateDAG.embed roots (.input (.inl (w, j))))

noncomputable def endCell (C : ℕ)
    (b : Fin (V2SHA256ActivePad.closeBlocks C))
    (w : Fin 8) (j : Fin 32) : BlockCell C :=
  (b, V2FiniteGateDAG.embed roots (outputGate w j))

/-- The next compressor reads the previous one's constrained 256-bit SHA
state. The first compressor reads the public SHA IV. -/
noncomputable def stateLinks (K : Type) [Field K] (C : ℕ) :
    QuadraticSystem K (BlockCell C) where
  Eq := Fin (V2SHA256ActivePad.closeBlocks C) × Fin 8 × Fin 32
  polynomial z :=
    if h : z.1.val = 0 then
      MvPolynomial.X (startCell C z.1 z.2.1 z.2.2) -
        MvPolynomial.C (boolVal
          ((V2SHA256RoundGates.stateWord V2WalletHash.SHA256.iv z.2.1).toBitVec.getLsbD
            z.2.2.val))
    else
      MvPolynomial.X (startCell C z.1 z.2.1 z.2.2) -
        MvPolynomial.X (endCell C
          ⟨z.1.val - 1, by have := z.1.isLt; omega⟩ z.2.1 z.2.2)
  degree z := by
    dsimp
    split_ifs <;> exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- This is a connected, block-indexed SHA circuit. A common complete
prefix is emitted once; close-point branches can read its state cells. -/
noncomputable def chainSystem (K : Type) [Field K] (C : ℕ) :
    QuadraticSystem K (BlockCell C) :=
  (blockSystem K C).and (stateLinks K C)

theorem chainSystem_parts {K : Type} [Field K] (C : ℕ)
    (a : BlockCell C → K) (h : (chainSystem K C).Holds a) :
    (∀ b : Fin (V2SHA256ActivePad.closeBlocks C),
      (localCircuit K).Holds (fun z => a (b, z))) ∧
    (stateLinks K C).Holds a := by
  have hs := (QuadraticSystem.holds_and (blockSystem K C)
    (stateLinks K C) a).mp h
  exact ⟨(blockSystem_holds C a).mp hs.1, hs.2⟩

/-- Each emitted compressor really receives the IV or the immediately
preceding compressor's output; the state wire cannot be chosen separately. -/
theorem linked_state {K : Type} [Field K] (C : ℕ)
    (a : BlockCell C → K) (h : (stateLinks K C).Holds a)
    (b : Fin (V2SHA256ActivePad.closeBlocks C))
    (w : Fin 8) (j : Fin 32) :
    a (startCell C b w j) =
      if hb : b.val = 0 then
        boolVal ((V2SHA256RoundGates.stateWord V2WalletHash.SHA256.iv w).toBitVec.getLsbD
          j.val)
      else a (endCell C ⟨b.val - 1, by have := b.isLt; omega⟩ w j) := by
  change ∀ z : Fin (V2SHA256ActivePad.closeBlocks C) × Fin 8 × Fin 32,
    MvPolynomial.eval a ((stateLinks K C).polynomial z) = 0 at h
  have heq := h (b, w, j)
  by_cases hb : b.val = 0
  · simp only [stateLinks, dite_eq_left hb, MvPolynomial.eval_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C] at heq
    simpa only [dite_eq_left hb] using sub_eq_zero.mp heq
  · simp only [stateLinks, dite_eq_right hb, MvPolynomial.eval_sub,
      MvPolynomial.eval_X] at heq
    simpa only [dite_eq_right hb] using sub_eq_zero.mp heq

theorem chainEquation_count (K : Type) [Field K] (C : ℕ) :
    Fintype.card (chainSystem K C).Eq =
      V2SHA256ActivePad.closeBlocks C *
        ((V2FiniteGateDAG.equationCells roots).card + 256) := by
  change Fintype.card
      ((blockSystem K C).Eq ⊕
        (Fin (V2SHA256ActivePad.closeBlocks C) × Fin 8 × Fin 32)) = _
  rw [Fintype.card_sum, blockEquation_count]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem signed_gkr_capacity_blocks :
    V2SHA256ActivePad.closeBlocks 314397 = 4913 ∧
    V2SHA256ActivePad.closeBlocks 107634 = 1682 := by decide

theorem signed_a_gkr_chain_equations (K : Type) [Field K] :
    Fintype.card (chainSystem K 314397).Eq =
      4913 * ((V2FiniteGateDAG.equationCells roots).card + 256) := by
  rw [chainEquation_count, signed_gkr_capacity_blocks.1]

end GordieHowe.Folding.V2SHA256BlockBudget
