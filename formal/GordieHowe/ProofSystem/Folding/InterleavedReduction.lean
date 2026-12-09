-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.ReedSolomon.InterleavedProximity
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Interleaved row folding at the quarter-distance radius

This is an interactive, one-switch statement. The parent rows are fixed before the
uniform row weights; the degree-bounded child codeword is fixed after the weights but
before the distinct parent-column queries. The result applies to sixteen rows by setting
`R = 16`. It does not assert list decoding, OOD consistency, Merkle binding, recursive
constraint transport, or Fiat--Shamir security.

The AHIV22 interleaved proximity theorem requires `4 * e < n - k + 1`. At rate 1/8
this permits a disagreement fraction below about 0.219, not 0.4.
-/

namespace GordieHowe.Folding.InterleavedReduction

open Finset GordieHowe.InterleavedProximity
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {R n : ℕ} (η : Fin n → F) (k e : ℕ)


/-- One independent vector of weights, represented as the sole AHIV repetition. -/
abbrev Weights (F : Type*) (R : ℕ) := Fin 1 → Fin R → F

/-- The single folded received word. -/
def folded (U : Fin R → Fin n → F) (r : Weights F R) : Fin n → F :=
  combo (r 0) U

/-- The exceptional weights produce an `e`-nearby codeword. -/
def Good (U : Fin R → Fin n → F) (r : Weights F R) : Prop :=
  Close (rsCode η k) e (fun _ : Fin 1 => folded U r)

/-- Distinct column sets accepted by a child selected after the weights. -/
noncomputable def acceptingQueries (U : Fin R → Fin n → F)
    (child : Weights F R → Fin n → F) (r : Weights F R) (q : ℕ) :
    Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard q |>.filter
    (fun Q => ∀ j ∈ Q, folded U r j = child r j)

/-- Jointly bad parent rows have at most an `(e+1)/|F|` exceptional-weight
fraction. This is unconditional for any finite row count, including sixteen. -/
theorem good_weights_card_mul_le (U : Fin R → Fin n → F)
    (hη : Function.Injective η) (hradius : 4 * e < n - k + 1)
    (hbad : ¬ Close (rsCode η k) e U) :
    (univ.filter (Good η k e U)).card * Fintype.card F ≤
      (e + 1) * Fintype.card (Fin R → F) := by
  classical
  change (univ.filter (fun r : Weights F R =>
    Close (rsCode η k) e (fun _ : Fin 1 => combo (r 0) U))).card *
      Fintype.card F ≤ (e + 1) * Fintype.card (Fin R → F)
  have h := card_close_mul_le (hC := rsCode_isMinDist hη k) hradius hbad
    (σ := 1) (fun _ => (0 : Fin n → F))
  simp only [pow_one, add_zero] at h
  have hsets : (univ.filter (fun r : Weights F R =>
      Close (rsCode η k) e (fun h : Fin 1 => combo (r h) U))) =
      univ.filter (fun r : Weights F R =>
        Close (rsCode η k) e (fun _ : Fin 1 => combo (r 0) U)) := by
    ext r
    have heq : (fun h : Fin 1 => combo (r h) U) =
        (fun _ : Fin 1 => combo (r 0) U) := by
      funext i
      rw [Subsingleton.elim i 0]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]
  rw [hsets] at h
  exact h

omit [Fintype F] in
/-- Outside the exceptional weights, any fixed codeword differs from the fold
in more than `e` parent columns. -/
theorem discrepancies_gt (U : Fin R → Fin n → F)
    (child : Weights F R → Fin n → F)
    (hchild : ∀ r, child r ∈ rsCode η k) (r : Weights F R)
    (hnot : ¬ Good η k e U r) :
    e < (univ.filter fun j : Fin n => folded U r j ≠ child r j).card := by
  classical
  by_contra h
  apply hnot
  refine ⟨fun _ : Fin 1 => child r, fun _ => hchild r, ?_⟩
  have hle : (univ.filter fun j : Fin n => folded U r j ≠ child r j).card ≤ e := by omega
  have hcols : colErrors (fun _ : Fin 1 => folded U r)
      (fun _ : Fin 1 => child r) =
      (univ.filter fun j : Fin n => folded U r j ≠ child r j) := by
    ext j
    simp [colErrors]
  rw [hcols]
  exact hle

omit [Fintype F] in
/-- Conditional query soundness with uniformly sampled distinct columns. -/
theorem accepting_queries_card_le_of_not_good (U : Fin R → Fin n → F)
    (child : Weights F R → Fin n → F)
    (hchild : ∀ r, child r ∈ rsCode η k) (r : Weights F R)
    (hnot : ¬ Good η k e U r) (q : ℕ) :
    (acceptingQueries U child r q).card ≤ (n - e - 1).choose q := by
  classical
  let B : Finset (Fin n) := univ.filter fun j => folded U r j ≠ child r j
  have hbad : e < B.card := discrepancies_gt η k e U child hchild r hnot
  have hsets : acceptingQueries U child r q = (univ \ B).powersetCard q := by
    ext Q
    simp only [acceptingQueries, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hcard⟩, hQ⟩
      refine ⟨?_, hcard⟩
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hbj
      exact (Finset.mem_filter.mp hbj).2 (hQ j hj)
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨Finset.subset_univ _, hcard⟩, ?_⟩
      intro j hj
      have hnotj := (Finset.mem_sdiff.mp (hsub hj)).2
      by_contra hne
      exact hnotj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  rw [hsets, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Nat.choose_le_choose q
  omega

/-- Accepted weight-query pairs. The first term is the exceptional weight
budget; the second is the q-subset miss budget. -/
theorem total_accepting_pairs_mul_le (U : Fin R → Fin n → F)
    (child : Weights F R → Fin n → F)
    (hchild : ∀ r, child r ∈ rsCode η k)
    (hη : Function.Injective η) (hradius : 4 * e < n - k + 1)
    (hbad : ¬ Close (rsCode η k) e U) (q : ℕ) :
    (∑ r : Weights F R, (acceptingQueries U child r q).card) *
      Fintype.card F ≤
    ((e + 1) * n.choose q +
      Fintype.card F * (n - e - 1).choose q) *
      Fintype.card (Weights F R) := by
  classical
  let A : Finset (Weights F R) := univ.filter (Good η k e U)
  let big := n.choose q
  let small := (n - e - 1).choose q
  have hsum : (∑ r : Weights F R,
      (acceptingQueries U child r q).card) ≤
      A.card * big + Fintype.card (Weights F R) * small := by
    calc
      _ ≤ ∑ r : Weights F R, (small + if r ∈ A then big else 0) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases hr : r ∈ A
        · have hfull : (acceptingQueries U child r q).card ≤ big := by
            exact (Finset.card_filter_le _ _).trans (by simp [big])
          simp only [hr, ↓reduceIte]
          omega
        · have hsmall := accepting_queries_card_le_of_not_good η k e U child hchild r
              (by simpa [A] using hr) q
          simpa only [hr, ↓reduceIte, add_zero] using hsmall
      _ = A.card * big + Fintype.card (Weights F R) * small := by
        rw [Finset.sum_add_distrib, Finset.sum_ite]
        simp [A, big, small, Nat.add_comm]
  have hA := good_weights_card_mul_le η k e U hη hradius hbad
  change A.card * Fintype.card F ≤ (e + 1) * Fintype.card (Fin R → F) at hA
  have hcard : Fintype.card (Weights F R) = Fintype.card (Fin R → F) := by
    simp [Weights]
  calc
    _ ≤ (A.card * big + Fintype.card (Weights F R) * small) *
        Fintype.card F := Nat.mul_le_mul_right _ hsum
    _ = A.card * Fintype.card F * big +
        Fintype.card F * small * Fintype.card (Weights F R) := by ring
    _ ≤ (e + 1) * Fintype.card (Weights F R) * big +
        Fintype.card F * small * Fintype.card (Weights F R) := by
      rw [← hcard] at hA
      exact Nat.add_le_add_right (Nat.mul_le_mul_right big hA) _
    _ = ((e + 1) * big + Fintype.card F * small) *
        Fintype.card (Weights F R) := by ring

end GordieHowe.Folding.InterleavedReduction
