-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256GateCore

@[expose] public section

/-! A finite variable type and honest/sound quadratic interpretation for
Boolean gate DAGs with any finite input type and any finite output root set. -/

namespace GordieHowe.Folding.V2FiniteGateDAG

open V2SHA256GateCore
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

noncomputable def equationCells (roots : Finset (Gate ι)) : Finset (Gate ι) :=
  roots.biUnion Gate.subterms

noncomputable def inputCells : Finset (Gate ι) :=
  Finset.univ.image Gate.input

noncomputable def allocated (roots : Finset (Gate ι)) : Finset (Gate ι) :=
  equationCells roots ∪ inputCells (ι := ι)

abbrev Cell (roots : Finset (Gate ι)) := {g : Gate ι // g ∈ allocated roots}

noncomputable instance (roots : Finset (Gate ι)) : Fintype (Cell roots) := inferInstance

noncomputable def embed (roots : Finset (Gate ι)) (g : Gate ι) : Option (Cell roots) :=
  if h : g ∈ allocated roots then some ⟨g, h⟩ else none

noncomputable def circuit (roots : Finset (Gate ι)) :
    QuadraticSystem K (Option (Cell roots)) :=
  (systemMany (K := K) roots).rename (embed roots)

noncomputable def honest (roots : Finset (Gate ι)) (bits : ι → Bool) :
    Option (Cell roots) → K
  | none => 0
  | some g => V2SHA256GateCore.honest bits g.1

theorem input_mem (roots : Finset (Gate ι)) (i : ι) :
    Gate.input i ∈ allocated roots := by
  simp only [allocated, Finset.mem_union, inputCells]
  exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem subterm_mem (roots : Finset (Gate ι)) (g e : Gate ι)
    (hg : g ∈ equationCells roots) (he : e ∈ g.subterms) :
    e ∈ allocated roots := by
  apply Finset.mem_union_left
  obtain ⟨r, hr, hgr⟩ := Finset.mem_biUnion.mp hg
  exact Finset.mem_biUnion.mpr
    ⟨r, hr, Gate.mem_subterms_trans r g e hgr he⟩

theorem honest_embed (roots : Finset (Gate ι)) (bits : ι → Bool)
    (g : Gate ι) (hg : g ∈ allocated roots) :
    honest (K := K) roots bits (embed roots g) =
      V2SHA256GateCore.honest bits g := by
  simp [honest, embed, hg]

theorem inputBits_honest (roots : Finset (Gate ι)) (bits : ι → Bool) :
    V2SHA256GateCore.inputBits (honest (K := K) roots bits ∘ embed roots) = bits := by
  funext i
  rw [V2SHA256GateCore.inputBits, Function.comp_apply,
    honest_embed roots bits (.input i) (input_mem roots i)]
  cases h : bits i <;> simp [V2SHA256GateCore.honest,
    Gate.eval, boolVal, h]

theorem honest_holds (roots : Finset (Gate ι)) (bits : ι → Bool) :
    (circuit (K := K) roots).Holds (honest roots bits) := by
  apply (QuadraticSystem.holds_rename
    (systemMany (K := K) roots) (embed roots) (honest roots bits)).mpr
  intro ⟨g, hg⟩
  change MvPolynomial.eval (honest roots bits ∘ embed roots)
    (g.equation (K := K)) = 0
  rw [Gate.equation_eval_congr g
    (honest roots bits ∘ embed roots) (V2SHA256GateCore.honest bits) (by
      intro e he
      exact honest_embed roots bits e (subterm_mem roots g e hg he))]
  exact V2SHA256GateCore.honest_holds_many (K := K) roots bits ⟨g, hg⟩

theorem sound (roots : Finset (Gate ι))
    (a : Option (Cell roots) → K) (h : (circuit (K := K) roots).Holds a)
    (r : Gate ι) (hr : r ∈ roots) :
    a (embed roots r) =
      boolVal (r.eval (inputBits (a ∘ embed roots))) := by
  have h' : (systemMany (K := K) roots).Holds (a ∘ embed roots) :=
    (QuadraticSystem.holds_rename (systemMany (K := K) roots) (embed roots) a).mp h
  exact V2SHA256GateCore.sound_many roots (a ∘ embed roots) h' r hr

theorem finite_cell_count (roots : Finset (Gate ι)) :
    Fintype.card (Option (Cell roots)) = (allocated roots).card + 1 := by
  simp [Cell]

theorem finite_equation_count (roots : Finset (Gate ι)) :
    Fintype.card (circuit (K := K) roots).Eq = (equationCells roots).card := by
  exact Fintype.card_coe (equationCells roots)

end GordieHowe.Folding.V2FiniteGateDAG
