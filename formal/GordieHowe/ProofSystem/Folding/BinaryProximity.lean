-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.CodeSwitch
public import GordieHowe.Foundations.ReedSolomon.CorrelatedLine

@[expose] public section

/-!
# Two-row proximity on an affine folding line

This is the unique-decoding, two-row BCIKS20 consequence available through
`RSCode.CorrelatedLine.correlatedAgreement`. The parent rows and challenge are fixed
before the disclosed child and distinct column queries. The bound only counts challenges
whose folded word is close to *some* degree-bounded codeword; it makes no list-decoding,
OOD, or recursive correlated-agreement assertion.
-/

namespace GordieHowe.Folding.BinaryProximity

open Finset Polynomial
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {N : ℕ}

/-- The affine interpolation of the two received parent rows. -/
def line (row₀ row₁ : Fin N → F) (t : F) (j : Fin N) : F :=
  row₀ j + t * (row₁ j - row₀ j)

/-- A challenge is exceptional when its folded received word is within `C.e`
columns of a degree-`< C.k` Reed–Solomon word. -/
noncomputable def goodChallenges (code : RSCode F N) (row₀ row₁ : Fin N → F) : Finset F :=
  univ.filter fun t => ∃ p : F[X], p.natDegree < code.k ∧
    (univ.filter fun j : Fin N => line row₀ row₁ t j ≠ p.eval (code.D j)).card ≤ code.e

omit [Fintype F] in
/-- A common nearby pair for the affine coordinates `(row₀,row₁-row₀)` induces
a common nearby pair for the original rows. -/
theorem jointNearby_rows_of_difference (code : RSCode F N)
    (row₀ row₁ : Fin N → F)
    (h : RSCode.CorrelatedLine.JointNearby code row₀ (fun j => row₁ j - row₀ j)) :
    RSCode.CorrelatedLine.JointNearby code row₀ row₁ := by
  obtain ⟨p, q, hp, hq, hclose⟩ := h.witness
  refine ⟨p, p + q, hp, ?_, ?_⟩
  · exact (Polynomial.natDegree_add_le p q).trans_lt (max_lt hp hq)
  · apply (Finset.card_le_card ?_).trans hclose
    intro j hj
    have hbad := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h0 : row₀ j = p.eval (code.D j)
    · right
      intro hdiff
      have hrow1 : row₁ j = (p + q).eval (code.D j) := by
        rw [Polynomial.eval_add]
        calc
          row₁ j = row₀ j + (row₁ j - row₀ j) := by ring
          _ = p.eval (code.D j) + q.eval (code.D j) := by rw [hdiff, h0]
      rcases hbad with hb0 | hb1
      · exact hb0 h0
      · exact hb1 hrow1
    · exact Or.inl h0

/-- Without a common nearby two-row RS explanation, at most `N` challenge
values have any nearby folded degree-bounded codeword. -/
theorem goodChallenges_card_le (code : RSCode F N) (row₀ row₁ : Fin N → F)
    (hno : ¬ RSCode.CorrelatedLine.JointNearby code row₀ row₁) :
    (goodChallenges code row₀ row₁).card ≤ N := by
  by_contra h
  have hlarge : N < (goodChallenges code row₀ row₁).card := by omega
  apply hno
  apply jointNearby_rows_of_difference code row₀ row₁
  apply RSCode.CorrelatedLine.correlatedAgreement code row₀
    (fun j => row₁ j - row₀ j)
  change N < (Finset.univ.filter fun z : F => ∃ p : F[X],
    p.natDegree < code.k ∧
      (Finset.univ.filter fun j : Fin N =>
        row₀ j + z * (row₁ j - row₀ j) ≠ p.eval (code.D j)).card ≤ code.e).card at hlarge
  exact hlarge

/-- Distinct `q`-column query sets accepting a disclosed child for one fixed challenge. -/
noncomputable def acceptingQueries (code : RSCode F N) (row₀ row₁ : Fin N → F)
    (child : F → F[X]) (t : F) (q : ℕ) : Finset (Finset (Fin N)) :=
  ((univ : Finset (Fin N)).powersetCard q).filter fun Q =>
    ∀ j ∈ Q, line row₀ row₁ t j = (child t).eval (code.D j)

/-- Outside the at-most-`N` exceptional challenge set, the fixed disclosed child
disagrees in at least `C.e+1` columns, so at most `choose(N-e-1,q)` distinct query
sets accept. The child may depend on `t`, but is fixed before the query set. -/
theorem acceptingQueries_card_le_of_not_good (code : RSCode F N)
    (row₀ row₁ : Fin N → F) (child : F → F[X])
    (hdegree : ∀ t, (child t).natDegree < code.k)
    (t : F) (hnotgood : t ∉ goodChallenges code row₀ row₁) (q : ℕ) :
    (acceptingQueries code row₀ row₁ child t q).card ≤
      (N - code.e - 1).choose q := by
  let B : Finset (Fin N) := univ.filter fun j =>
    line row₀ row₁ t j ≠ (child t).eval (code.D j)
  have hbad : code.e < B.card := by
    by_contra h
    have hle : B.card ≤ code.e := by omega
    apply hnotgood
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨child t, hdegree t, hle⟩⟩
  have hsets : acceptingQueries code row₀ row₁ child t q =
      (univ \ B).powersetCard q := by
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
      have hnot := (Finset.mem_sdiff.mp (hsub hj)).2
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  rw [hsets, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply Nat.choose_le_choose q
  omega

/-- Counting both the uniform field challenge and the distinct `q`-column query set:
the total number of accepting pairs is at most `N` full query spaces plus one
`choose(N-e-1,q)` query budget for each field element. Dividing by
`|F| * choose(N,q)` gives the stated `N/|F| + choose(N-e-1,q)/choose(N,q)` bound
whenever the denominator is nonzero. -/
theorem total_accepting_pairs_le (code : RSCode F N)
    (row₀ row₁ : Fin N → F) (child : F → F[X])
    (hdegree : ∀ t, (child t).natDegree < code.k)
    (hno : ¬ RSCode.CorrelatedLine.JointNearby code row₀ row₁) (q : ℕ) :
    (∑ t : F, (acceptingQueries code row₀ row₁ child t q).card) ≤
      N * N.choose q + Fintype.card F * (N - code.e - 1).choose q := by
  let A := goodChallenges code row₀ row₁
  let big := N.choose q
  let small := (N - code.e - 1).choose q
  have hA : A.card ≤ N := goodChallenges_card_le code row₀ row₁ hno
  have hsum : (∑ t : F, (acceptingQueries code row₀ row₁ child t q).card) ≤
      (∑ t : F, (small + (if t ∈ A then big else 0))) := by
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : t ∈ A
    · have hfull : (acceptingQueries code row₀ row₁ child t q).card ≤ big := by
        exact (Finset.card_filter_le _ _).trans (by simp [big])
      simp only [ht, ↓reduceIte]
      omega
    · have hsmall := acceptingQueries_card_le_of_not_good code row₀ row₁ child
        hdegree t ht q
      simp only [ht, ↓reduceIte, add_zero]
      exact hsmall
  have hsum_eq : (∑ t : F, (small + (if t ∈ A then big else 0))) =
      Fintype.card F * small + A.card * big := by
    simp [Finset.sum_add_distrib, A, big, small]
  calc
    _ ≤ Fintype.card F * small + A.card * big := hsum.trans_eq hsum_eq
    _ ≤ Fintype.card F * small + N * big :=
      Nat.add_le_add_left (Nat.mul_le_mul_right big hA) _
    _ = N * N.choose q + Fintype.card F * (N - code.e - 1).choose q := by
      simp [big, small, Nat.add_comm]

/-- The corresponding joint false-accept fraction for a uniform field challenge and
uniform distinct `q`-subset of parent columns (`q ≤ N`). -/
theorem total_accepting_fraction_le (code : RSCode F N)
    (row₀ row₁ : Fin N → F) (child : F → F[X])
    (hdegree : ∀ t, (child t).natDegree < code.k)
    (hno : ¬ RSCode.CorrelatedLine.JointNearby code row₀ row₁)
    (q : ℕ) (hq : q ≤ N) :
    ((∑ t : F, (acceptingQueries code row₀ row₁ child t q).card : ℚ) /
      ((Fintype.card F : ℚ) * (N.choose q : ℚ))) ≤
      (N : ℚ) / Fintype.card F +
        ((N - code.e - 1).choose q : ℚ) / N.choose q := by
  have hn : (0 : ℚ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hm : (0 : ℚ) < N.choose q := by
    exact_mod_cast Nat.choose_pos hq
  have hcount := total_accepting_pairs_le code row₀ row₁ child hdegree hno q
  have hcountQ : (∑ t : F, (acceptingQueries code row₀ row₁ child t q).card : ℚ) ≤
      (N : ℚ) * N.choose q + Fintype.card F * (N - code.e - 1).choose q := by
    exact_mod_cast hcount
  calc
    _ ≤ ((N : ℚ) * N.choose q +
        Fintype.card F * (N - code.e - 1).choose q) /
        ((Fintype.card F : ℚ) * N.choose q) :=
      div_le_div_of_nonneg_right hcountQ (mul_pos hn hm).le
    _ = (N : ℚ) / Fintype.card F +
        ((N - code.e - 1).choose q : ℚ) / N.choose q := by
      field_simp

end GordieHowe.Folding.BinaryProximity
