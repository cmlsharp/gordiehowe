-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Errata.Basic

@[expose] public section

/-!
# Arithmetic for the signed 256-wallet V2 switch scenario

The dimensions below are the modeled binary and odd stream geometries,
reproduced by analysis/aggregation/switch_parameters.py. The arithmetic
budgets the ideal-oracle decider only. Hash binding, the frontend IOP,
Fiat--Shamir extraction and actual runtime require separate charges.
-/

namespace GordieHowe.Folding.SwitchBudget

def binaryDomains : List ℕ := [2^31, 2^27, 2^23, 2^19, 2^15, 2^11, 2^7]
def oddDomains : List ℕ := [2^29, 2^25, 2^21, 2^17, 2^13, 2^9]
def domains := binaryDomains ++ oddDomains

theorem geometry :
    domains.length = 13 ∧ 15 * domains.sum = 42949672320 ∧
    2 * (858993459 + 1) + 156449568 ≤ (2:ℕ)^31 ∧
    858993459 = 2 * ((2:ℕ)^31) / 5 := by decide

/-- The lower bound from the largest stage exceeds the old per-round target. -/
theorem narrow_target_fails :
    (1:ℚ) / 2^123 < (858993459+1:ℚ) / 2^128 := by norm_num

/-- At radius floor(2n/5), sampling all columns for short domains or
178 distinct columns otherwise costs at most (3/5)^178 for any n>0. -/
theorem query_charge (n : ℕ) (hn : 0 < n) :
    ((n - 2*n/5 - 1).choose (min n 178) : ℚ) / n.choose (min n 178) ≤
      (3/5 : ℚ)^178 := by
  by_cases h : n ≤ 178
  · rw [min_eq_left h, Nat.choose_eq_zero_of_lt (by omega : n - 2*n/5 - 1 < n)]
    norm_num
  · have hm : min n 178 = 178 := min_eq_right (by omega)
    rw [hm]
    let a := n - 2*n/5 - 1
    have hN : 0 < (n : ℚ) := by exact_mod_cast hn
    have ha : 5*a ≤ 3*n := by dsimp [a]; omega
    have hfrac : (a : ℚ) / n ≤ 3/5 := by
      apply (div_le_div_iff₀ hN (by norm_num)).mpr
      exact_mod_cast (by simpa [Nat.mul_comm] using ha : a*5 ≤ 3*n)
    exact (Errata.choose_div_choose_le_pow (a := a) (b := a) (n := n)
      (by dsimp [a]; omega) le_rfl 178).trans (pow_le_pow_left₀ (by positivity) hfrac _)

/-- Sum of the 13 stages' batch, four quadratic sumcheck, four correlated
fold and distinct-query charges. A cardinality of 2^255 is a conservative
lower bound for either proposed 32-byte field (binary or Goldilocks^4). -/
theorem wide_outer_decider_budget :
    ((42949672320 + 13 * (1 + 4 * 2) : ℚ) / 2^255 + 13 * (3/5 : ℚ)^178) <
      (1:ℚ) / 2^127 := by norm_num

end GordieHowe.Folding.SwitchBudget
