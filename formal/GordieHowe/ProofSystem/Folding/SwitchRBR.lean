-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchProximity
public import GordieHowe.ProofSystem.Folding.ConstrainedSwitch

@[expose] public section

/-!
# A two-challenge code-switch schedule

The parent matrix is fixed before the fold challenge. The prover may choose
its child polynomial after seeing that challenge, but before the independent
column subset is drawn. The first charge below covers *any* nearby child,
even one selected after the challenge. The second charge covers an arbitrary
fixed child at a far challenge. Authentication of the parent columns and
binding of the child commitment are separate obligations of a concrete
compiler.
-/

namespace GordieHowe.Folding.SwitchRBR

open Finset RSCode Polynomial
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {N : ℕ}

private theorem card_filter_product {α β : Type} [Fintype α] [Fintype β]
    (P : α × β → Prop) :
    ((univ : Finset (α × β)).filter P).card =
      ∑ x : α, ((univ : Finset β).filter fun y => P (x, y)).card := by
  classical
  calc
    _ = ∑ z : α × β, if P z then 1 else 0 := by
      simpa using (Finset.sum_boole P (univ : Finset (α × β))).symm
    _ = ∑ x : α, ∑ y : β, if P (x, y) then 1 else 0 := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simpa using (Finset.sum_boole (fun y : β => P (x, y)) (univ : Finset β))

/-- Accepted challenge/query pairs for a child selected in response to the
fold challenge. The query subset is sampled after that child is fixed. -/
noncomputable def acceptingPairs (C : RSCode K N) (U : Matrix K 16 N)
    (child : (Fin 4 → K) → K[X]) (q : ℕ) : Finset ((Fin 4 → K) × Finset (Fin N)) :=
  univ.filter fun rq => rq.2 ∈ (univ : Finset (Fin N)).powersetCard q ∧
    ConstrainedSwitch.queriesPass C U rq.1 (child rq.1) rq.2

/-- The exact fiber count keeps the child dependent on the fold challenge,
while the column subset remains independent of that child. -/
theorem acceptingPairs_card (C : RSCode K N) (U : Matrix K 16 N)
    (child : (Fin 4 → K) → K[X]) (q : ℕ) :
    (acceptingPairs C U child q).card =
      ∑ r : Fin 4 → K,
        (N - errorCount C (ConstrainedSwitch.received U r) (child r)).choose q := by
  classical
  change ((univ : Finset ((Fin 4 → K) × Finset (Fin N))).filter
    (fun rq => rq.2 ∈ (univ : Finset (Fin N)).powersetCard q ∧
      ConstrainedSwitch.queriesPass C U rq.1 (child rq.1) rq.2)).card = _
  have hf := card_filter_product (fun rq : (Fin 4 → K) × Finset (Fin N) =>
    rq.2 ∈ (univ : Finset (Fin N)).powersetCard q ∧
      ConstrainedSwitch.queriesPass C U rq.1 (child rq.1) rq.2)
  calc
    _ = ∑ r : Fin 4 → K, ((univ : Finset (Finset (Fin N))).filter fun Q =>
      Q ∈ (univ : Finset (Fin N)).powersetCard q ∧
        ConstrainedSwitch.queriesPass C U r (child r) Q).card := by
          convert hf using 1 <;> simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      have heq : ((univ : Finset (Finset (Fin N))).filter fun Q =>
          Q ∈ (univ : Finset (Fin N)).powersetCard q ∧
            ConstrainedSwitch.queriesPass C U r (child r) Q) =
          ((univ : Finset (Fin N)).powersetCard q).filter
            (ConstrainedSwitch.queriesPass C U r (child r)) := by
        ext Q
        simp
      rw [heq]
      exact ConstrainedSwitch.accepting_queries_card C U r (child r) q

/-- The far-parent first challenge and the fixed-child column query have
separate bad-event charges, even when the prover chooses the child after
seeing the first challenge. The bound counts ordered pairs of a four-field
challenge and a distinct `q`-column subset. -/
theorem acceptingPairs_card_le_of_far (C : RSCode K N) (U : Matrix K 16 N)
    (child : (Fin 4 → K) → K[X]) (q : ℕ)
    (hfar : ¬ ∃ fs, Nearby C U fs) (hdegree : ∀ r, (child r).natDegree < C.k) :
    (acceptingPairs C U child q).card ≤
      15 * N * Fintype.card K ^ 3 * N.choose q +
        Fintype.card K ^ 4 * (N - C.e - 1).choose q := by
  classical
  let Good : Finset (Fin 4 → K) := univ.filter fun r => ∃ p : K[X],
    p.natDegree < C.k ∧ errorCount C (ConstrainedSwitch.received U r) p ≤ C.e
  have hgood : Good.card ≤ 15 * N * Fintype.card K ^ 3 :=
    SwitchProximity.sixteen_row_far_count C U hfar
  rw [acceptingPairs_card]
  calc
    _ ≤ ∑ r : Fin 4 → K,
      (if r ∈ Good then N.choose q else (N - C.e - 1).choose q) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases hr : r ∈ Good
        · simp only [hr, ↓reduceIte]
          exact Nat.choose_le_choose q (Nat.sub_le _ _)
        · simp only [hr, ↓reduceIte]
          have hfarChild : C.e < errorCount C (ConstrainedSwitch.received U r) (child r) := by
            by_contra h
            have hn : errorCount C (ConstrainedSwitch.received U r) (child r) ≤ C.e := by omega
            exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨child r, hdegree r, hn⟩⟩)
          exact Nat.choose_le_choose q (by omega)
    _ ≤ _ := by
      calc
        _ ≤ ∑ r : Fin 4 → K,
          ((if r ∈ Good then N.choose q else 0) + (N - C.e - 1).choose q) := by
            apply Finset.sum_le_sum
            intro r _
            split_ifs <;> omega
        _ = Good.card * N.choose q + Fintype.card K ^ 4 * (N - C.e - 1).choose q := by
          simp [Finset.sum_add_distrib]
        _ ≤ _ := by gcongr

end GordieHowe.Folding.SwitchRBR
