-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.FoldedCodeLine

@[expose] public section

/-!
# Counted proximity for successive multilinear row folds

The challenge is a tuple of independent field elements, one per binary row
coordinate. The resulting `2^b` row coefficients are *not* independent.
The exact-agreement line certificate is applied after every prefix, to the
remaining vector of rows. For `b = 4` this costs `8 + 4 + 2 + 1 = 15`
scalar line certificates. Candidates may depend on the entire sampled point.

This counts the chance of a far parent folding to a nearby codeword. It does
not authenticate the parent, constrain the child, or supply a Fiat--Shamir
or OOD/recursive-composition theorem.
-/

namespace GordieHowe.Folding.FoldedCodeMLE

open Finset GordieHowe.Folding.FoldedCodeLine
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {N : ℕ}
  (C : RSCode F N)

/-- Binary row indices, ordered by the sequence of affine folds. -/
def Bits : ℕ → Type
  | 0 => PUnit
  | b + 1 => Bool × Bits b

instance bitsFintype (b : ℕ) : Fintype (Bits b) := by
  induction b with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ b ih =>
      letI := ih
      exact inferInstanceAs (Fintype (Bool × Bits b))

theorem card_bits (b : ℕ) : Fintype.card (Bits b) = 2 ^ b := by
  induction b with
  | zero => exact Fintype.card_punit
  | succ b ih =>
      change Fintype.card (Bool × Bits b) = 2 ^ (b + 1)
      rw [Fintype.card_prod, ih]
      simp [pow_succ, mul_comm]

/-- Field challenges in the same nested order as the row bits. -/
def Challenges (F : Type) : ℕ → Type
  | 0 => PUnit
  | b + 1 => F × Challenges F b

instance challengesFintype (b : ℕ) : Fintype (Challenges F b) := by
  induction b with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ b ih =>
      letI := ih
      exact inferInstanceAs (Fintype (F × Challenges F b))

omit [Field F] in
theorem card_challenges (b : ℕ) :
    Fintype.card (Challenges F b) = Fintype.card F ^ b := by
  induction b with
  | zero => exact Fintype.card_punit
  | succ b ih =>
      change Fintype.card (F × Challenges F b) = Fintype.card F ^ (b + 1)
      rw [Fintype.card_prod, ih]
      simp [pow_succ, mul_comm]

/-- Fold the first binary coordinate with its MLE weights. -/
def foldHead {b : ℕ} (T : Bits (b + 1) → Fin N → F)
    (t : F) : Bits b → Fin N → F :=
  fun lane j => (1 - t) * T (false, lane) j + t * T (true, lane) j

/-- The received word produced by all MLE coordinates. -/
def foldAll : (b : ℕ) → (Bits b → Fin N → F) →
    Challenges F b → Fin N → F
  | 0, T, _ => T PUnit.unit
  | b + 1, T, γ => foldAll b (foldHead T γ.1) γ.2

/-- The challenge set for which the final word has any `A`-column RS explanation. -/
noncomputable def goodChallenges (A b : ℕ) (T : Bits b → Fin N → F) :
    Finset (Challenges F b) :=
  univ.filter fun γ => HasAgreement C (A := A)
    (fun _ : PUnit => foldAll b T γ)

/-- A finite product filter is the sum of its fibers. -/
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

/-- Count the bad multilinear challenge tuples recursively. A line
certificate with `B` scalar exceptions gives the sum of the `2^b - 1`
remaining-row counts, each multiplied by the possible suffixes. -/
def exceptionBudget (B fieldSize : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => 2 ^ b * B * fieldSize ^ b + fieldSize * exceptionBudget B fieldSize b

theorem good_challenges_card_le (A B : ℕ)
    (hline : RSCode.LineCertificate C A (B : ℝ))
    (b : ℕ) (T : Bits b → Fin N → F)
    (hfar : ¬ HasAgreement C (A := A) T) :
    (goodChallenges (C := C) A b T).card ≤ exceptionBudget B (Fintype.card F) b := by
  classical
  induction b with
  | zero =>
      have hT : (fun _ : PUnit => T PUnit.unit) = T := by
        funext i
        cases i
        rfl
      have hnone : goodChallenges (C := C) A 0 T = ∅ := by
        ext γ
        constructor
        · intro hmem
          have hgood := (Finset.mem_filter.mp hmem).2
          have hcontra : HasAgreement C (A := A) T := by
            have hgood' : HasAgreement C (A := A)
                (fun _ : PUnit => T PUnit.unit) := by
              simpa [foldAll] using hgood
            rw [hT] at hgood'
            exact hgood'
          exact False.elim (hfar hcontra)
        · intro hmem
          simp at hmem
      simp [hnone, exceptionBudget]
  | succ b ih =>
      let H : Finset F := univ.filter fun t =>
        HasAgreement C (A := A) (foldHead T t)
      have hH : H.card ≤ 2 ^ b * B := by
        have h := far_pair_count C (A := A) (B := B) hline
          (fun bit lane j => T (bit, lane) j)
          (by simpa [Bits] using hfar)
        change (univ.filter fun t : F =>
          HasAgreement C (A := A) (foldHead T t)).card ≤
            Fintype.card (Bits b) * B at h
        simpa only [card_bits] using h
      have hcount : (goodChallenges (C := C) A (b + 1) T).card =
          ∑ t : F, (goodChallenges (C := C) A b (foldHead T t)).card := by
        have h := card_filter_product (fun γ : F × Challenges F b =>
          HasAgreement C (A := A)
            (fun _ : PUnit => foldAll b (foldHead T γ.1) γ.2))
        change (goodChallenges (C := C) A (b + 1) T).card =
          ∑ t : F, (goodChallenges (C := C) A b (foldHead T t)).card at h
        exact h
      rw [hcount]
      have hpoint : ∀ t : F,
          (goodChallenges (C := C) A b (foldHead T t)).card ≤
          exceptionBudget B (Fintype.card F) b +
            (if t ∈ H then Fintype.card F ^ b else 0) := by
        intro t
        by_cases ht : t ∈ H
        · have hfull : (goodChallenges (C := C) A b (foldHead T t)).card ≤
              Fintype.card F ^ b := by
            exact (Finset.card_le_univ _).trans_eq (card_challenges b)
          simp only [ht, ↓reduceIte]
          omega
        · have hfar' : ¬ HasAgreement C (A := A) (foldHead T t) := by
            simpa [H] using ht
          simpa only [ht, ↓reduceIte, add_zero] using ih (foldHead T t) hfar'
      calc
        _ ≤ ∑ t : F, (exceptionBudget B (Fintype.card F) b +
            (if t ∈ H then Fintype.card F ^ b else 0)) := by
          apply Finset.sum_le_sum
          intro t _
          exact hpoint t
        _ = Fintype.card F * exceptionBudget B (Fintype.card F) b +
            H.card * Fintype.card F ^ b := by
          rw [Finset.sum_add_distrib, Finset.sum_ite]
          simp [H]
        _ ≤ Fintype.card F * exceptionBudget B (Fintype.card F) b +
            (2 ^ b * B) * Fintype.card F ^ b := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hH) _
        _ = exceptionBudget B (Fintype.card F) (b + 1) := by
          simp [exceptionBudget, Nat.add_comm]

/-- Sixteen rows and four actual MLE challenges: at most `15 * B * |F|³`
of the `|F|⁴` challenge tuples make a far table close to the code. -/
theorem sixteen_row_good_count (A B : ℕ)
    (hline : RSCode.LineCertificate C A (B : ℝ))
    (T : Bits 4 → Fin N → F)
    (hfar : ¬ HasAgreement C (A := A) T) :
    (goodChallenges (C := C) A 4 T).card ≤
      15 * B * Fintype.card F ^ 3 := by
  have h := good_challenges_card_le C A B hline 4 T hfar
  calc
    _ ≤ exceptionBudget B (Fintype.card F) 4 := h
    _ = 15 * B * Fintype.card F ^ 3 := by
      simp only [exceptionBudget, pow_zero, pow_succ]
      ring

/-- The actual four-coordinate, sixteen-row fold at the code's pinned
unique-decoding radius. No list-radius assumption is needed: the local
Reed--Solomon line certificate supplies `B = N`. -/
theorem sixteen_row_unique_count (T : Bits 4 → Fin N → F)
    (hfar : ¬ HasAgreement C (A := N - C.e) T) :
    (goodChallenges (C := C) (N - C.e) 4 T).card ≤
      15 * N * Fintype.card F ^ 3 := by
  have hA : N ≤ (N - C.e) + C.e := by have := C.radius; omega
  exact sixteen_row_good_count C (N - C.e) N
    (RSCode.lineCertificate_uniqueDecoding C hA) T hfar

end GordieHowe.Folding.FoldedCodeMLE
