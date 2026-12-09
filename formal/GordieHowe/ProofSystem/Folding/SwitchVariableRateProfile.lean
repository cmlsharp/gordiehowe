-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableQuery

@[expose] public section

/-!
# Exact public stage certificates for the signed 256-wallet rate sweep

These are the twelve stages per candidate rate produced by
`analysis/aggregation/switch_parameters.py --profile v2 --hash-layout bit-dag
--public-run-layout --public-zero-runs --rate-sweep`, with 4096 terminal cells.
Each tuple is `(n,k,e,q)`. Kernel `decide` evaluates a proved equivalent
descending-product inequality, not a floating-point approximation.
-/

namespace GordieHowe.Folding.SwitchVariableRateProfile

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open SwitchVariableQuery
open scoped NNReal

abbrev Shape := ℕ × ℕ × ℕ × ℕ

def Valid (s : Shape) : Prop := NativeRateCertificate s.1 s.2.1 s.2.2.1 s.2.2.2

private theorem valid_of_falling {n k e q : ℕ}
    (hshape : 0 < k ∧ k ≤ n / 2 ∧ 2 ≤ n - k ∧ e = (n - k) / 2 - 1)
    (hq : q ≤ n)
    (hf : 5 ^ 178 * (n - e - 1).descFactorial q ≤
      3 ^ 178 * n.descFactorial q) : NativeRateCertificate n k e q :=
  ⟨hshape.1, hshape.2.1, hshape.2.2.1, hshape.2.2.2,
    rate_certificate_of_descFactorial hq hf⟩

def rate2 : List Shape := [
  (34359738368, 15898637504, 9230550431, 291),
  (2147483648, 993664844, 576909401, 291),
  (134217728, 62104053, 36056836, 291),
  (8388608, 3881504, 2253551, 291),
  (524288, 242594, 140846, 291),
  (32768, 15163, 8801, 290),
  (2048, 948, 549, 268),
  (268435456, 73942560, 97246447, 203),
  (16777216, 4621410, 6077902, 203),
  (1048576, 288839, 379867, 203),
  (65536, 18053, 23740, 202),
  (4096, 1129, 1482, 197)]

def rate8 : List Shape := [
  (137438953472, 15898637504, 60770157983, 156),
  (8589934592, 993664844, 3798134873, 156),
  (536870912, 62104053, 237383428, 156),
  (33554432, 3881504, 14836463, 156),
  (2097152, 242594, 927278, 156),
  (131072, 15163, 57953, 156),
  (8192, 948, 3621, 154),
  (1073741824, 73942560, 499899631, 146),
  (67108864, 4621410, 31243726, 146),
  (4194304, 288839, 1952731, 146),
  (262144, 18053, 122044, 146),
  (16384, 1129, 7626, 145)]

def rate16 : List Shape := [
  (274877906944, 15898637504, 129489634719, 143),
  (17179869184, 993664844, 8093102169, 143),
  (1073741824, 62104053, 505818884, 143),
  (67108864, 3881504, 31613679, 143),
  (4194304, 242594, 1975854, 143),
  (262144, 15163, 123489, 143),
  (16384, 948, 7717, 142),
  (2147483648, 73942560, 1036770543, 138),
  (134217728, 4621410, 64798158, 138),
  (8388608, 288839, 4049883, 138),
  (524288, 18053, 253116, 138),
  (32768, 1129, 15818, 138)]

theorem rate2_length : rate2.length = 12 := by decide
theorem rate8_length : rate8.length = 12 := by decide
theorem rate16_length : rate16.length = 12 := by decide

theorem rate2_valid : ∀ s ∈ rate2, Valid s := by
  intro s hs
  simp only [rate2, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold Valid; apply valid_of_falling <;> decide

theorem rate8_valid : ∀ s ∈ rate8, Valid s := by
  intro s hs
  simp only [rate8, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold Valid; apply valid_of_falling <;> decide

theorem rate16_valid : ∀ s ∈ rate16, Valid s := by
  intro s hs
  simp only [rate16, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold Valid; apply valid_of_falling <;> decide

noncomputable def queryCharge (l : List Shape) : ℝ≥0 :=
  (l.map fun s => SwitchVariableQuery.queryError s.1 s.2.2.1 s.2.2.2).sum

theorem query_charge_le (l : List Shape) (h : ∀ s ∈ l, Valid s) :
    queryCharge l ≤ l.length * (3 / 5 : ℝ≥0) ^ 178 := by
  induction l with
  | nil => simp [queryCharge]
  | cons s rest ih =>
      have hs : Valid s := h s (by simp)
      have hr : ∀ x ∈ rest, Valid x := by
        intro x hx
        exact h x (by simp [hx])
      have hq : SwitchVariableQuery.queryError s.1 s.2.2.1 s.2.2.2 ≤
          (3 / 5 : ℝ≥0) ^ 178 :=
        native_certificate_ratio hs
      have hrest := ih hr
      unfold queryCharge at *
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      calc
        _ ≤ (3 / 5 : ℝ≥0) ^ 178 + rest.length * (3 / 5 : ℝ≥0) ^ 178 :=
          add_le_add hq hrest
        _ = (rest.length + 1) * (3 / 5 : ℝ≥0) ^ 178 := by
          ring

theorem rate2_query_charge : queryCharge rate2 ≤ (12 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 178 := by
  simpa [rate2_length] using query_charge_le rate2 rate2_valid

theorem rate8_query_charge : queryCharge rate8 ≤ (12 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 178 := by
  simpa [rate8_length] using query_charge_le rate8 rate8_valid

theorem rate16_query_charge : queryCharge rate16 ≤ (12 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 178 := by
  simpa [rate16_length] using query_charge_le rate16 rate16_valid

def domainSum (l : List Shape) : ℕ := (l.map Prod.fst).sum

theorem rate2_domain_sum : domainSum rate2 = 36936718336 := by decide
theorem rate8_domain_sum : domainSum rate8 = 147746873344 := by decide
theorem rate16_domain_sum : domainSum rate16 = 295493746688 := by decide

/-- The worst of these three public schedules, charged for all four scalar
folds and the nine other field exceptions per stage at a conservative
2^255 field cardinality. This is the ideal-oracle decider ledger, before
Merkle extraction, ROM, or QROM compiler losses. -/
theorem candidate_ideal_decider_budget :
    ((15 * 295493746688 + 9 * 12 : ℚ) / 2 ^ 255 +
      12 * (3 / 5 : ℚ) ^ 178) < (1 : ℚ) / 2 ^ 127 := by
  norm_num

end GordieHowe.Folding.SwitchVariableRateProfile
