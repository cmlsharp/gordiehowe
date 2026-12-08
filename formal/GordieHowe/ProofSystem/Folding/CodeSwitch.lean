-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.ReedSolomon.MatrixCombination
public import GordieHowe.Foundations.ReedSolomon.PolynomialAgreementList
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Disclosed-child row code switch

The child is disclosed and reassembled before parent columns are queried. `parentEval j`
evaluates that reassembled message at the *parent* domain point `j`; a child-domain symbol
at the same numerical index would not be an equivalent check. The split is a linear
equivalence, so this file applies to any pinned row shape.

The discrepancy set below belongs to fixed parent rows, fixed weights, and a fixed child.
Its counting statement is conditional on its actual size. No proximity claim that a bad
switch must have many discrepant columns is made here.
-/

namespace GordieHowe.Folding.CodeSwitch

open Finset
open scoped BigOperators Classical

variable {F M C : Type*} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup C] [Module F C] {R N : ℕ}

/-- The message folded from fixed parent rows. -/
def foldedMessage (rows : Fin R → M) (weights : Fin R → F) : M :=
  ∑ r, weights r • rows r

/-- The authenticated parent column, linearly combined with the same weights. -/
def parentColumn (parentEval : Fin N → M →ₗ[F] F)
    (rows : Fin R → M) (weights : Fin R → F) (j : Fin N) : F :=
  ∑ r, weights r * parentEval j (rows r)

/-- The equality tested at a parent column after disclosing and reassembling the child. -/
def CheckAt (parentEval : Fin N → M →ₗ[F] F) (split : M ≃ₗ[F] C)
    (rows : Fin R → M) (weights : Fin R → F) (child : C) (j : Fin N) : Prop :=
  parentEval j (split.symm child) = parentColumn parentEval rows weights j

/-- Parent-domain evaluation commutes with the row combination. -/
theorem parentEval_folded (parentEval : Fin N → M →ₗ[F] F)
    (rows : Fin R → M) (weights : Fin R → F) (j : Fin N) :
    parentEval j (foldedMessage rows weights) = parentColumn parentEval rows weights j := by
  simp [foldedMessage, parentColumn, map_sum, map_smul]

/-- An honestly split child passes every parent-domain column check. -/
theorem honest_check (parentEval : Fin N → M →ₗ[F] F) (split : M ≃ₗ[F] C)
    (rows : Fin R → M) (weights : Fin R → F) (j : Fin N) :
    CheckAt parentEval split rows weights (split (foldedMessage rows weights)) j := by
  simpa [CheckAt] using parentEval_folded parentEval rows weights j

/-- Discrepancies of a fixed disclosed child from the authenticated weighted parent rows. -/
noncomputable def badColumns (parentEval : Fin N → M →ₗ[F] F) (split : M ≃ₗ[F] C)
    (rows : Fin R → M) (weights : Fin R → F) (child : C) : Finset (Fin N) :=
  univ.filter fun j => ¬ CheckAt parentEval split rows weights child j

@[simp] theorem mem_badColumns (parentEval : Fin N → M →ₗ[F] F) (split : M ≃ₗ[F] C)
    (rows : Fin R → M) (weights : Fin R → F) (child : C) (j : Fin N) :
    j ∈ badColumns parentEval split rows weights child ↔
      ¬ CheckAt parentEval split rows weights child j := by
  simp [badColumns]

/-- A query set accepts exactly when it avoids all fixed discrepancies. -/
def Accepts (parentEval : Fin N → M →ₗ[F] F) (split : M ≃ₗ[F] C)
    (rows : Fin R → M) (weights : Fin R → F) (child : C)
    (queries : Finset (Fin N)) : Prop :=
  ∀ j ∈ queries, CheckAt parentEval split rows weights child j

theorem accepts_iff_disjoint (parentEval : Fin N → M →ₗ[F] F) (split : M ≃ₗ[F] C)
    (rows : Fin R → M) (weights : Fin R → F) (child : C)
    (queries : Finset (Fin N)) :
    Accepts parentEval split rows weights child queries ↔
      Disjoint queries (badColumns parentEval split rows weights child) := by
  simp [Accepts, Finset.disjoint_left, mem_badColumns]

/-- Querying any discrepant column rejects the fixed child. -/
theorem rejects_of_query_bad (parentEval : Fin N → M →ₗ[F] F) (split : M ≃ₗ[F] C)
    (rows : Fin R → M) (weights : Fin R → F) (child : C)
    (queries : Finset (Fin N)) (j : Fin N)
    (hj : j ∈ queries) (hbad : j ∈ badColumns parentEval split rows weights child) :
    ¬ Accepts parentEval split rows weights child queries := by
  intro h
  exact (mem_badColumns parentEval split rows weights child j).mp hbad (h j hj)

/-- The full-column check is exact for the stated parent-domain evaluations. -/
theorem accepts_all_iff (parentEval : Fin N → M →ₗ[F] F) (split : M ≃ₗ[F] C)
    (rows : Fin R → M) (weights : Fin R → F) (child : C) :
    Accepts parentEval split rows weights child univ ↔
      ∀ j, parentEval j (split.symm child) = parentColumn parentEval rows weights j := by
  simp [Accepts, CheckAt]

/-- If the parent evaluation family separates messages, the full-column test determines
the disclosed child exactly. For Reed–Solomon evaluation, this requires a suitable degree
bound and enough distinct parent-domain points. -/
theorem child_eq_honest_of_accepts_all
    (parentEval : Fin N → M →ₗ[F] F) (split : M ≃ₗ[F] C)
    (rows : Fin R → M) (weights : Fin R → F) (child : C)
    (hsep : Function.Injective (fun m : M => fun j => parentEval j m))
    (haccept : Accepts parentEval split rows weights child univ) :
    child = split (foldedMessage rows weights) := by
  have heval : (fun j => parentEval j (split.symm child)) =
      (fun j => parentEval j (foldedMessage rows weights)) := by
    funext j
    exact ((accepts_all_iff parentEval split rows weights child).mp haccept j).trans
      (parentEval_folded parentEval rows weights j).symm
  have hm := hsep heval
  calc
    child = split (split.symm child) := (split.apply_symm_apply child).symm
    _ = split (foldedMessage rows weights) := congrArg split hm

/-- Distinct size-`q` query sets that accept are precisely the `q`-subsets of the
complement of the discrepancy set. This is an exact finite counting reduction. -/
theorem accepting_query_sets (parentEval : Fin N → M →ₗ[F] F) (split : M ≃ₗ[F] C)
    (rows : Fin R → M) (weights : Fin R → F) (child : C) (q : ℕ) :
    ((univ : Finset (Fin N)).powersetCard q).filter
      (Accepts parentEval split rows weights child) =
      (univ \ badColumns parentEval split rows weights child).powersetCard q := by
  ext queries
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, haccept⟩
    refine ⟨?_, hcard⟩
    intro j hj
    simp only [mem_sdiff, mem_univ, true_and]
    intro hbad
    exact rejects_of_query_bad parentEval split rows weights child queries j hj hbad haccept
  · rintro ⟨hsub, hcard⟩
    refine ⟨⟨Finset.subset_univ _, hcard⟩, ?_⟩
    intro j hj
    have hjgood := hsub hj
    simp only [mem_sdiff, mem_univ, true_and] at hjgood
    by_contra hbad
    exact hjgood ((mem_badColumns parentEval split rows weights child j).mpr hbad)

/-- Exact number of accepting distinct `q`-column query sets, conditional on the fixed
discrepancy count. The corresponding miss fraction is this count divided by `N.choose q`
when `q ≤ N`. -/
theorem accepting_query_sets_card (parentEval : Fin N → M →ₗ[F] F)
    (split : M ≃ₗ[F] C) (rows : Fin R → M) (weights : Fin R → F)
    (child : C) (q : ℕ) :
    (((univ : Finset (Fin N)).powersetCard q).filter
      (Accepts parentEval split rows weights child)).card =
      (N - (badColumns parentEval split rows weights child).card).choose q := by
  rw [accepting_query_sets, card_powersetCard]
  rw [card_sdiff_of_subset (subset_univ _)]
  simp

end GordieHowe.Folding.CodeSwitch

namespace GordieHowe.Folding.CodeSwitch

open Finset Polynomial
open scoped Classical

variable {F : Type} [Field F] {N : ℕ}

/-- Evaluation of a polynomial message at a pinned parent Reed–Solomon point. -/
def rsParentEval (code : RSCode F N) (j : Fin N) : F[X] →ₗ[F] F where
  toFun p := p.eval (code.D j)
  map_add' p q := by simp
  map_smul' a p := by simp

@[simp] theorem rsParentEval_apply (code : RSCode F N) (j : Fin N) (p : F[X]) :
    rsParentEval code j p = p.eval (code.D j) := rfl

/-- A different degree-`< k` child polynomial agrees with a nearby parent codeword in
at most `k-1+e` received columns, where `e` bounds the *actual* corrupted columns.
No proximity extraction is inferred from this hypothesis. -/
theorem rs_received_agreements_le (code : RSCode F N) (u : Fin N → F)
    {parent child : F[X]} (hparent : parent.natDegree < code.k)
    (hchild : child.natDegree < code.k) (hne : parent ≠ child)
    {e : ℕ} (herrors : (univ.filter fun j : Fin N => u j ≠ parent.eval (code.D j)).card ≤ e) :
    (PolynomialAgreementList.agreements code.D u child).card ≤ code.k - 1 + e := by
  let A := PolynomialAgreementList.agreements code.D u child
  let P := PolynomialAgreementList.agreements code.D u parent
  have hinter : (A ∩ P).card ≤ code.k - 1 := by
    apply PolynomialAgreementList.agreement_inter_le code.D code.D_injective u
      (Nat.le_sub_one_of_lt hchild) (Nat.le_sub_one_of_lt hparent)
    exact hne.symm
  have hdiff : (A \ P).card ≤ e := by
    apply (Finset.card_le_card ?_).trans herrors
    intro j hj
    have hjP : j ∉ P := (Finset.mem_sdiff.mp hj).2
    simp only [P, PolynomialAgreementList.agreements, Finset.mem_filter,
      Finset.mem_univ, true_and] at hjP
    simpa using (Ne.symm hjP)
  have hsplit := Finset.card_sdiff_add_card_inter A P
  change A.card ≤ code.k - 1 + e
  omega

/-- For authenticated parent rows that are genuine polynomial evaluations, the generic
switch discrepancies are exactly the complement of the child's RS agreement set. -/
theorem rs_badColumns_eq (code : RSCode F N) {R : ℕ}
    (rows : Fin R → F[X]) (weights : Fin R → F) (child : F[X]) :
    badColumns (rsParentEval code) (LinearEquiv.refl F (F[X])) rows weights child =
      univ \ PolynomialAgreementList.agreements code.D
        (fun j => (foldedMessage rows weights).eval (code.D j)) child := by
  ext j
  rw [mem_badColumns]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
    PolynomialAgreementList.agreements, Finset.mem_filter]
  simp only [CheckAt]
  rw [← parentEval_folded (rsParentEval code) rows weights j]
  simp [rsParentEval]

/-- Exact query-set count for a disclosed RS child and genuine weighted parent rows. -/
theorem rs_accepting_query_sets_card (code : RSCode F N) {R : ℕ}
    (rows : Fin R → F[X]) (weights : Fin R → F) (child : F[X]) (q : ℕ) :
    (((univ : Finset (Fin N)).powersetCard q).filter
      (Accepts (rsParentEval code) (LinearEquiv.refl F (F[X])) rows weights child)).card =
      (PolynomialAgreementList.agreements code.D
        (fun j => (foldedMessage rows weights).eval (code.D j)) child).card.choose q := by
  rw [accepting_query_sets_card, rs_badColumns_eq,
    Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hcard : (PolynomialAgreementList.agreements code.D
      (fun j => (foldedMessage rows weights).eval (code.D j)) child).card ≤ N := by
    exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  simp only [Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- For two distinct degree-`< k` polynomials, at most `choose (k-1,q)` of all distinct
`q`-column query sets accept the wrong child. The parent domain is the pinned `code.D`. -/
theorem rs_wrong_child_accepting_sets_le (code : RSCode F N) {R : ℕ}
    (rows : Fin R → F[X]) (weights : Fin R → F) (child : F[X]) (q : ℕ)
    (hparent : (foldedMessage rows weights).natDegree < code.k)
    (hchild : child.natDegree < code.k)
    (hne : foldedMessage rows weights ≠ child) :
    (((univ : Finset (Fin N)).powersetCard q).filter
      (Accepts (rsParentEval code) (LinearEquiv.refl F (F[X])) rows weights child)).card ≤
      (code.k - 1).choose q := by
  rw [rs_accepting_query_sets_card]
  apply Nat.choose_le_choose q
  apply rs_received_agreements_le code _ hparent hchild hne (e := 0)
  simp

/-- With at most `e` corrupted received columns, at most `choose (k-1+e,q)`
distinct query sets pass the child-versus-received-column test. -/
theorem rs_received_accepting_sets_le (code : RSCode F N) (u : Fin N → F)
    {parent child : F[X]} (hparent : parent.natDegree < code.k)
    (hchild : child.natDegree < code.k) (hne : parent ≠ child)
    {e : ℕ} (herrors : (univ.filter fun j : Fin N => u j ≠ parent.eval (code.D j)).card ≤ e)
    (q : ℕ) :
    (((univ : Finset (Fin N)).powersetCard q).filter
      (fun Q => ∀ j ∈ Q, child.eval (code.D j) = u j)).card ≤
      (code.k - 1 + e).choose q := by
  have hsets : ((univ : Finset (Fin N)).powersetCard q).filter
      (fun Q => ∀ j ∈ Q, child.eval (code.D j) = u j) =
      (PolynomialAgreementList.agreements code.D u child).powersetCard q := by
    ext Q
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨-, hcard⟩, hQ⟩
      refine ⟨?_, hcard⟩
      intro j hj
      simp [PolynomialAgreementList.agreements, hQ j hj]
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨Finset.subset_univ _, hcard⟩, ?_⟩
      intro j hj
      exact (Finset.mem_filter.mp (hsub hj)).2
  rw [hsets, Finset.card_powersetCard]
  exact Nat.choose_le_choose q
    (rs_received_agreements_le code u hparent hchild hne herrors)

end GordieHowe.Folding.CodeSwitch
