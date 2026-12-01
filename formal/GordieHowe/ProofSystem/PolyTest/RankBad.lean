-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.Bridge

@[expose] public section

/-!
# Rank-bad challenges are few

Rank-bad batching challenges (`PolyTest.RankBad`) are at most a `C(N, k+2s+1) / |F|^(s+1)`
fraction (`card_rankBad_mul_le`), and outside them every consistent set of at least `k + 2s + 1`
columns has shift codimension at most `s` (`shiftCodim_le_of_not_rankBad`).
-/

namespace GordieHowe.PolyTest

open Polynomial
open Bridge

variable {F : Type} [Field F] {N M : ℕ}

/-- **Rank-bad challenges are few**: at most `C(N, k + 2s + 1)` in every `|F| ^ (s + 1)` of the
challenges. -/
theorem card_rankBad_mul_le [Fintype F] (C : RSCode F N) (s : ℕ) (W : RSCode.Matrix F M N)
    (g : Fin N → F) [DecidablePred (RankBad C s W g)] (hN : C.k + s ≤ N) :
    (Finset.univ.filter fun B => RankBad C s W g B).card * Fintype.card F ^ (s + 1) ≤
      N.choose (C.k + 2 * s + 1) * Fintype.card F ^ (M * (s + 1)) := by
  classical
  have hb := RecursivePolygero.Local.ReducedSystems.badChallenges_card (toCode C s hN) W g
  have hcard : Nat.card (RecursivePolygero.Local.Challenge F M s) =
      Fintype.card F ^ (M * (s + 1)) := by
    rw [← Nat.card_congr (coeffEquiv M s).toEquiv, Nat.card_eq_fintype_card]
    simp [← pow_mul, Nat.mul_comm]
  have hle : (Finset.univ.filter fun B => RankBad C s W g B).card ≤
      (RecursivePolygero.Local.ReducedSystems.badChallenges (toCode C s hN) W g).card :=
    Finset.card_le_card_of_injOn (coeffEquiv M s)
      (fun B hB => (coeffEquiv_mem_badChallenges C s hN W g B).mpr (Finset.mem_filter.mp hB).2)
      (coeffEquiv M s).injective.injOn
  rw [hcard, Nat.card_eq_fintype_card] at hb
  rw [show C.k + 2 * s + 1 = C.k + s + s + 1 by omega]
  exact (Nat.mul_le_mul_right _ hle).trans hb

/-- **Outside the rank-bad challenges the shift codimension is low** on every consistent set of
at least `k + 2s + 1` columns. -/
theorem shiftCodim_le_of_not_rankBad [Fintype F] [DecidableEq F] (C : RSCode F N) (s : ℕ)
    (W : RSCode.Matrix F M N)
    (g : Fin N → F) (hN : C.k + s ≤ N) {B : Fin M → Fin (s + 1) → F} (hB : ¬ RankBad C s W g B)
    {G : Finset (Fin N)} (hG : C.k + 2 * s + 1 ≤ G.card) (hc : Consistent C s W g G B) :
    shiftCodim C s W G ≤ s := by
  obtain ⟨p, hp⟩ := (consistent_iff_exists_joint C s hN W g G B).mp hc
  obtain ⟨p', hp'⟩ := (RecursivePolygero.Local.PolynomialClosure.exists_joint_iff
    (toCode C s hN) W g G (coeffEquiv M s B)).mpr ⟨p, hp⟩
  rw [shiftCodim_eq C s hN]
  exact RecursivePolygero.Local.ReducedSystems.low_defect_of_not_bad _ W g _
    (fun h => hB ((coeffEquiv_mem_badChallenges C s hN W g B).mp h)) G (by omega) p' hp'

end GordieHowe.PolyTest
