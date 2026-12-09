-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchInteraction
public import GordieHowe.ProofSystem.Folding.SwitchQuerySampler

@[expose] public section

/-!
# Public variable-rate distinct queries

The public query count may vary by stage. The query reader remains the
Fisher--Yates draw with its ordering erased. The integer certificate is the
exact cross-product checked by the native rate selector, including the case
where the numerator binomial coefficient is zero.
-/

namespace GordieHowe.Folding.SwitchVariableQuery

open Finset SwitchChain SwitchInteraction AdaptiveSwitch IOP
open scoped Classical NNReal ENNReal

variable {K : Type} [Field K] [Fintype K]

/-- A public, exact integer certificate for the target miss probability. -/
def RateCertificate (n e q : ℕ) : Prop :=
  q ≤ n ∧ 5 ^ 178 * (n - e - 1).choose q ≤ 3 ^ 178 * n.choose q

/-- The native selector's radius and public shape conditions. Its loop
checks the cross-product in `RateCertificate` with `e = (n-k)/2-1`. -/
def NativeRateCertificate (n k e q : ℕ) : Prop :=
  0 < k ∧ k ≤ n / 2 ∧ 2 ≤ n - k ∧
    e = (n - k) / 2 - 1 ∧ RateCertificate n e q

/-- Cancel the common positive `q!` factor in the exact native
cross-product. The descending factorial needs only `q` computational steps,
even when the public domain has hundreds of billions of columns. -/
theorem rate_certificate_of_descFactorial {n e q : ℕ} (hq : q ≤ n)
    (hf : 5 ^ 178 * (n - e - 1).descFactorial q ≤
      3 ^ 178 * n.descFactorial q) : RateCertificate n e q := by
  refine ⟨hq, ?_⟩
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at hf
  have hp : 0 < q.factorial := Nat.factorial_pos q
  have hf' : q.factorial * (5 ^ 178 * (n - e - 1).choose q) ≤
      q.factorial * (3 ^ 178 * n.choose q) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hf
  exact Nat.le_of_mul_le_mul_left hf' hp

/-- The ordered-injection reader erases the order and has precisely the
specified fixed-cardinality challenge type. -/
noncomputable def reader (n q : ℕ) (hq : q ≤ n) :=
  SwitchQuerySampler.subsetReader n q hq

theorem reader_load (n q : ℕ) (hq : q ≤ n) :
    (reader n q hq).load = ⟨q * 1, SPBCS.Rejection.byteLen n⟩ := rfl

theorem reader_uniform (n q : ℕ) (hq : q ≤ n) (t : ℕ) :
    @SPBCS.Reader.Uniform (SwitchQuerySampler.SubsetOf n q)
      (Classical.decEq _) ((reader n q hq).R t) :=
  (reader n q hq).uniform t

theorem reader_fixed (n : ℕ) :
    reader n (min 178 n) (min_le_right _ _) = SwitchQuerySampler.reader n := rfl

/-- The `AggregatePoint.subset(n,q)` loop performs the same forward
Fisher--Yates draw and sorts the resulting addresses. At the byte-reader
level this is the ordered injection with its order erased. -/
theorem reader_run (n q t : ℕ) (hq : q ≤ n) (bs : List GordieHowe.QROM.Byte) :
    ((reader n q hq).R t).run bs =
      (((SPBCS.CReader.choose n q hq).R t).run bs).map
        (fun p => (SwitchQuerySampler.positions p.1, p.2)) := by
  simp only [reader, SwitchQuerySampler.subsetReader, SwitchQuerySampler.forget,
    SPBCS.CReader.map, SPBCS.Reader.run_map, Option.map_map]
  rfl

theorem query_card (n q : ℕ) :
    Fintype.card (SwitchQuerySampler.SubsetOf n q) = n.choose q := by
  classical
  rw [Fintype.card_subtype]
  have hset :
      (univ.filter fun Q : Finset (Fin n) => Q.card = q) =
      (univ : Finset (Fin n)).powersetCard q := by
    ext Q
    simp [Finset.mem_powersetCard]
  rw [hset, Finset.card_powersetCard]
  simp

omit [Fintype K] in
theorem query_error_count {state : State K} (S : Step state) (q : ℕ) :
    (univ.filter fun Q : SwitchQuerySampler.SubsetOf state.O.n q =>
      ({S with queries := Q.val} : Step state).QueryError).card ≤
      (state.O.n - state.O.code.e - 1).choose q := by
  classical
  have h := S.query_error_count q
  apply le_trans ?_ h
  apply Finset.card_le_card_of_injOn
    (fun Q : SwitchQuerySampler.SubsetOf state.O.n q => Q.val)
  · intro Q hQ
    apply Finset.mem_filter.mpr
    constructor
    · simp [Finset.mem_powersetCard, Q.property]
    · exact (Finset.mem_filter.mp hQ).2
  · intro Q _ R _ heq
    exact Subtype.ext heq

omit [Fintype K] in
theorem query_error_probability {state : State K} (S : Step state)
    (q : ℕ) [Nonempty (SwitchQuerySampler.SubsetOf state.O.n q)] :
    Pr[Q ← SwitchQuerySampler.SubsetOf state.O.n q :
      ({S with queries := Q.val} : Step state).QueryError] ≤
      ((state.O.n - state.O.code.e - 1).choose q : ℝ≥0) /
        state.O.n.choose q := by
  classical
  rw [probUniform_eq_card_div, query_card]
  gcongr
  exact_mod_cast query_error_count S q

/-- The exact integer cross-product implies the same rational target used
by the fixed 178-query budget. -/
theorem certificate_ratio {n e q : ℕ} (hc : RateCertificate n e q) :
    ((n - e - 1).choose q : ℝ≥0) / n.choose q ≤ (3 / 5 : ℝ≥0) ^ 178 := by
  obtain ⟨hq, hcross⟩ := hc
  have hden : (0 : ℝ≥0) < n.choose q := by
    exact_mod_cast Nat.choose_pos hq
  rw [div_pow]
  apply (div_le_div_iff₀ hden (by norm_num : (0 : ℝ≥0) < 5 ^ 178)).mpr
  have hcast : (5 ^ 178 : ℝ≥0) * (n - e - 1).choose q ≤
      3 ^ 178 * n.choose q := by exact_mod_cast hcross
  simpa only [mul_comm] using hcast

theorem native_certificate_ratio {n k e q : ℕ}
    (hc : NativeRateCertificate n k e q) :
    (((n - e - 1).choose q : ℝ≥0) / n.choose q) ≤
      (3 / 5 : ℝ≥0) ^ 178 :=
  certificate_ratio hc.2.2.2.2

theorem certified_query_nonempty {n e q : ℕ} (hc : RateCertificate n e q) :
    Nonempty (SwitchQuerySampler.SubsetOf n q) := by
  classical
  apply Fintype.card_pos_iff.mp
  rw [query_card]
  exact Nat.choose_pos hc.1

omit [Fintype K] in
theorem certified_query_error_probability {state : State K} (S : Step state)
    {q : ℕ} [Nonempty (SwitchQuerySampler.SubsetOf state.O.n q)]
    (hc : RateCertificate state.O.n state.O.code.e q) :
    Pr[Q ← SwitchQuerySampler.SubsetOf state.O.n q :
      ({S with queries := Q.val} : Step state).QueryError] ≤
      (3 / 5 : ℝ≥0) ^ 178 := by
  have hd : ((state.O.n.choose q : ℕ) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hc.1).ne'
  have h := ENNReal.coe_le_coe.mpr (certificate_ratio hc)
  rw [ENNReal.coe_div hd, ENNReal.coe_pow] at h
  exact (query_error_probability S q).trans h

/-- All five draws before the parent query are identical to the fixed
protocol. Only the final exact-size subset type varies with public `q`. -/
abbrev Coins (state : State K) (q : ℕ) :=
  (Weights state × Point K) × SwitchQuerySampler.SubsetOf state.O.n q

def stepQ {state : State K} (A : Strategy state) {q : ℕ}
    (c : Coins state q) : Step state := A.step c.1.1 c.1.2 c.2.val

omit [Fintype K] in
theorem coins_fixed (state : State K) :
    Coins state (min 178 state.O.n) = SwitchInteraction.Coins state := rfl

omit [Fintype K] in
theorem step_fixed {state : State K} (A : Strategy state)
    (c : Coins state (min 178 state.O.n)) :
    stepQ A c = SwitchInteraction.step A c := rfl

noncomputable def queryError (n e q : ℕ) : ℝ≥0 :=
  ((n - e - 1).choose q : ℝ≥0) / n.choose q

noncomputable def error (state : State K) (q : ℕ) : ℝ≥0 :=
  queryError state.O.n state.O.code.e q +
    ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K) +
      1 / Fintype.card K)

/-- Full adaptive one-stage bad-event probability for a public variable
query count. The child oracle is fixed after the four scalar challenges and
before the final subset draw, as required by `Strategy`. -/
theorem bad_probability {state : State K} (A : Strategy state) (q : ℕ)
    [Nonempty (SwitchQuerySampler.SubsetOf state.O.n q)] :
    Pr[c ← Coins state q : (stepQ A c).Bad] ≤ error state q := by
  classical
  let pre (p : Weights state × Point K) : Prop :=
    let S := A.step p.1 p.2 ∅
    S.BatchError ∨ S.SumcheckError ∨ S.FoldError
  have hpre : Pr[p ← (Weights state × Point K) : pre p] ≤
      ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K) +
        1 / Fintype.card K : ℝ≥0) := by
    refine (probUniform_prod_le_add pre (fun w => (A.step w 0 ∅).BatchError)
      (c := ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K : ℝ≥0) : ℝ≥0∞)) ?_).trans ?_
    · intro w hw
      exact (GordieHowe.QROM.probUniform_mono (fun r h => Or.resolve_left h hw)).trans
        (probUniform_or_le_add (sumcheck_probability A w) (fold_probability A w))
    · simpa only [ENNReal.coe_add] using
        add_le_add_right (batch_probability A)
          ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K : ℝ≥0) : ℝ≥0∞)
  refine (probUniform_prod_le_add (fun c : Coins state q => (stepQ A c).Bad) pre
    (c := (queryError state.O.n state.O.code.e q : ℝ≥0∞)) ?_).trans ?_
  · intro p hp
    have hd : ((state.O.n.choose q : ℕ) : ℝ≥0) ≠ 0 := by
      have hcard : 0 < state.O.n.choose q := by
        rw [← query_card]
        exact Fintype.card_pos
      exact_mod_cast hcard.ne'
    rw [queryError, ENNReal.coe_div hd]
    refine (GordieHowe.QROM.probUniform_mono
      (E' := fun Q : SwitchQuerySampler.SubsetOf state.O.n q =>
        ({A.step p.1 p.2 ∅ with queries := Q.val} : Step state).QueryError) ?_).trans ?_
    swap
    · simpa only [ENNReal.coe_natCast] using
        query_error_probability (A.step p.1 p.2 ∅) q
    intro Q h
    rcases h with h | h | h | h
    · exact (hp (Or.inl h)).elim
    · exact (hp (Or.inr (Or.inl h))).elim
    · exact (hp (Or.inr (Or.inr h))).elim
    · exact h
  · simpa only [error, ENNReal.coe_add] using
      add_le_add_right hpre (queryError state.O.n state.O.code.e q : ℝ≥0∞)

theorem certified_bad_probability {state : State K} (A : Strategy state)
    {q : ℕ} [Nonempty (SwitchQuerySampler.SubsetOf state.O.n q)]
    (hc : RateCertificate state.O.n state.O.code.e q) :
    Pr[c ← Coins state q : (stepQ A c).Bad] ≤
      (((3 / 5 : ℝ≥0) ^ 178 +
        ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K) +
          1 / Fintype.card K)) : ℝ≥0) := by
  have hnum : error state q ≤
      (3 / 5 : ℝ≥0) ^ 178 +
        ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K) +
          1 / Fintype.card K) := by
    unfold error queryError
    exact add_le_add_left (certificate_ratio hc) _
  exact (bad_probability A q).trans (ENNReal.coe_le_coe.mpr hnum)

/-- The arbitrary-q game charges every accepted child of a false parent.
This uses the same recursive backward step as the fixed-profile chain; its
only new probability argument is the exact-size subset draw above. -/
theorem certified_false_parent_acceptance {state : State K} (A : Strategy state)
    {q : ℕ} [Nonempty (SwitchQuerySampler.SubsetOf state.O.n q)]
    (hc : RateCertificate state.O.n state.O.code.e q)
    (hfalse : ¬ state.Valid) :
    Pr[c ← Coins state q : (stepQ A c).out.Valid] ≤
      (((3 / 5 : ℝ≥0) ^ 178 +
        ((8 / Fintype.card K + (15 * state.O.n) / Fintype.card K) +
          1 / Fintype.card K)) : ℝ≥0) := by
  exact (GordieHowe.QROM.probUniform_mono
    (fun c h => ((stepQ A c).backwards h).resolve_left hfalse)).trans
      (certified_bad_probability A hc)

/-- A public family of independently certified stage shapes has the same
query-only union charge as the fixed profile. This is an arithmetic charge;
the causal whole-chain ROM compiler still uses the fixed challenge type. -/
theorem sum_query_charge {d : ℕ} (n e q : Fin d → ℕ)
    (hc : ∀ i, RateCertificate (n i) (e i) (q i)) :
    (∑ i : Fin d, queryError (n i) (e i) (q i)) ≤
      d * (3 / 5 : ℝ≥0) ^ 178 := by
  unfold queryError
  calc
    (∑ i : Fin d, ((n i - e i - 1).choose (q i) : ℝ≥0) / (n i).choose (q i)) ≤
        ∑ _i : Fin d, (3 / 5 : ℝ≥0) ^ 178 := by
          apply Finset.sum_le_sum
          intro i _
          exact certificate_ratio (hc i)
    _ = d * (3 / 5 : ℝ≥0) ^ 178 := by simp [Finset.sum_const]

end GordieHowe.Folding.SwitchVariableQuery
