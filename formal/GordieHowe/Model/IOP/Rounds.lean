-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.OneMove
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Rounds that fold tables low bit first

Shared by the protocols built on `rounds`: the entry pairs `2i`, `2i + 1` of `Fin (2 ^ (k + 1))`
(`evenIdx`, `oddIdx`), which split every sum (`sum_pairs`), the fold of the low bit at a
challenge in the monomial basis (`foldLow`, `t[2i] + z t[2i+1]`) and its iteration over all
challenges (`foldAll`), the round challenges of a transcript of `rounds`, round `0` first
(`roundsChallenges`), and the nonempty challenge types of `rounds` (`rounds_challengeNonempty`).
-/

namespace GordieHowe.IOP

variable {F : Type}

/-- **The even entry** `2i` of `Fin (2 ^ (k + 1))`. -/
def evenIdx {k : ℕ} (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 * i.val, by have := i.isLt; rw [pow_succ]; omega⟩

/-- **The odd entry** `2i + 1` of `Fin (2 ^ (k + 1))`. -/
def oddIdx {k : ℕ} (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 * i.val + 1, by have := i.isLt; rw [pow_succ]; omega⟩

/-- **Every entry of `Fin (2 ^ (k + 1))` is the even or the odd entry of a pair.** -/
theorem evenIdx_or_oddIdx {k : ℕ} (i : Fin (2 ^ (k + 1))) :
    ∃ j : Fin (2 ^ k), i = evenIdx j ∨ i = oddIdx j := by
  have hi : (i : ℕ) < 2 ^ k * 2 := by
    rw [← pow_succ]
    exact i.isLt
  refine ⟨⟨i.val / 2, by omega⟩, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · exact Or.inl (Fin.ext (by simp only [evenIdx]; omega))
  · exact Or.inr (Fin.ext (by simp only [oddIdx]; omega))

/-- A sum over the first `2n` naturals is the sum over the pairs `2i`, `2i + 1`. -/
theorem sum_range_pairs {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), g m = ∑ i ∈ Finset.range n, (g (2 * i) + g (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- **A sum over `Fin (2 ^ (k + 1))` is the sum over the pairs** `2i`, `2i + 1`. -/
theorem sum_pairs {M : Type} [AddCommMonoid M] {k : ℕ} (f : Fin (2 ^ (k + 1)) → M) :
    ∑ m, f m = ∑ i : Fin (2 ^ k), (f (evenIdx i) + f (oddIdx i)) := by
  classical
  let g : ℕ → M := fun m => if h : m < 2 ^ (k + 1) then f ⟨m, h⟩ else 0
  have hg : ∀ m : Fin (2 ^ (k + 1)), g m.val = f m := fun m => by simp [g, m.isLt]
  have h1 : ∑ m, f m = ∑ m ∈ Finset.range (2 * 2 ^ k), g m := by
    rw [← pow_succ', ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ => (hg m).symm
  rw [h1, sum_range_pairs, ← Fin.sum_univ_eq_sum_range (fun i => g (2 * i) + g (2 * i + 1))]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (hg (evenIdx i)) (hg (oddIdx i))

/-- A sum over `Fin (2 ^ 0)` is its one term. -/
theorem sum_pow_zero' {M : Type} [AddCommMonoid M] (f : Fin (2 ^ 0) → M) :
    ∑ m, f m = f ⟨0, Nat.two_pow_pos 0⟩ :=
  Fintype.sum_eq_single _ fun m hm =>
    absurd (Fin.ext (by have h : m.val < 1 := m.isLt.trans_eq (by norm_num)
                        show m.val = 0; omega)) hm

/-- **The round challenges**, round `0` first. -/
def roundsChallenges : (k : ℕ) → (rounds F k).Transcript (Fin.last (roundLength k)) → Fin k → F
  | 0, _ => Fin.elim0
  | k + 1, tr => Fin.cons (oneValue tr.right.left) (roundsChallenges k tr.right.right)

section Field

variable [Field F]

/-- **The fold of the low bit** at `z`: entry `i` is `t[2i] + z t[2i+1]`. -/
def foldLow {k : ℕ} (z : F) (t : Fin (2 ^ (k + 1)) → F) : Fin (2 ^ k) → F :=
  fun i => t (evenIdx i) + z * t (oddIdx i)

/-- **A table folded at all its challenges**, low bit first. -/
def foldAll : (k : ℕ) → (Fin k → F) → (Fin (2 ^ k) → F) → F
  | 0, _, t => t ⟨0, Nat.two_pow_pos 0⟩
  | k + 1, z, t => foldAll k (Fin.tail z) (foldLow (z 0) t)

/-- The challenge types of the sumcheck phase are nonempty. -/
instance rounds_challengeNonempty : (k : ℕ) →
    ∀ i : (rounds F k).ChallengeIdx, Nonempty ((rounds F k).Challenge i)
  | 0 => empty_nonempty
  | k + 1 =>
    haveI : Nonempty F := ⟨0⟩
    haveI := rounds_challengeNonempty k
    inferInstanceAs (∀ i : (one .P_to_V (F × F) ++ (one .V_to_P F ++ rounds F k)).ChallengeIdx,
      Nonempty ((one .P_to_V (F × F) ++ (one .V_to_P F ++ rounds F k)).Challenge i))

/-- The default challenges of the sumcheck phase: `0` in every round. -/
instance rounds_challengeInhabited : (k : ℕ) →
    ∀ i : (rounds F k).ChallengeIdx, Inhabited ((rounds F k).Challenge i)
  | 0 => empty_inhabited
  | k + 1 =>
    letI := rounds_challengeInhabited k
    inferInstanceAs (∀ i : (one .P_to_V (F × F) ++ (one .V_to_P F ++ rounds F k)).ChallengeIdx,
      Inhabited ((one .P_to_V (F × F) ++ (one .V_to_P F ++ rounds F k)).Challenge i))

end Field

end GordieHowe.IOP
