-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Logic.Equiv.Finset

@[expose] public section

/-!
# Encoding-preserving equivalences keep the encoding order

An equivalence of encodable finite types that preserves every encoding (`encode (f a) = encode a`)
maps the elements sorted by encoding to those of the target (`Encodable.sortedUniv_map`), so every
element keeps its position in the encoding order (`Encodable.fintypeEquivFin_map`). A layout that
places elements by their encoding order (`Encodable.fintypeEquivFin`) is therefore the same layout
after such an equivalence.
-/

namespace Encodable

variable {α β : Type*} [Fintype α] [Encodable α] [Fintype β] [Encodable β]

omit [Fintype α] [Encodable α] [Fintype β] [Encodable β] in
theorem idxOf_map_of_injective [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (a : α) :
    ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, hf.eq_iff,
      idxOf_map_of_injective hf a l]

/-- **An encoding-preserving equivalence maps the sorted elements to the sorted elements.** -/
theorem sortedUniv_map (f : α ≃ β) (hf : ∀ a, encode (f a) = encode a) :
    (sortedUniv α).map f = sortedUniv β := by
  classical
  refine List.Perm.eq_of_pairwise (le := Encodable.encode' β ⁻¹'o (· ≤ ·))
    (fun a b _ _ h₁ h₂ => encode_injective (le_antisymm h₁ h₂)) ?_ (Finset.pairwise_sort _ _) ?_
  · have hs : (sortedUniv α).Pairwise (Encodable.encode' α ⁻¹'o (· ≤ ·)) :=
      Finset.pairwise_sort _ _
    rw [List.pairwise_map]
    refine hs.imp fun {a a'} h => ?_
    show encode (f a) ≤ encode (f a')
    rw [hf, hf]
    exact h
  · rw [List.perm_ext_iff_of_nodup ((sortedUniv_nodup α).map f.injective) (sortedUniv_nodup β)]
    intro b
    simp only [List.mem_map, mem_sortedUniv, true_and, iff_true]
    exact ⟨f.symm b, f.apply_symm_apply b⟩

theorem fintypeEquivFin_val (a : α) :
    (fintypeEquivFin a).val =
      @List.idxOf α (@instBEqOfDecidableEq α (decidableEqOfEncodable α)) a (sortedUniv α) := by
  unfold fintypeEquivFin
  simp only [Equiv.trans_apply, Equiv.cast_apply]
  rw [← Fin.cast_eq_cast (length_sortedUniv α)]
  rfl

/-- **An encoding-preserving equivalence keeps every element's position** in the encoding order
(`fintypeEquivFin`). -/
theorem fintypeEquivFin_map (f : α ≃ β) (hf : ∀ a, encode (f a) = encode a) (a : α) :
    (fintypeEquivFin (f a)).val = (fintypeEquivFin a).val := by
  let _ := decidableEqOfEncodable α
  let _ := decidableEqOfEncodable β
  rw [fintypeEquivFin_val, fintypeEquivFin_val, ← sortedUniv_map f hf,
    idxOf_map_of_injective f.injective]

end Encodable
