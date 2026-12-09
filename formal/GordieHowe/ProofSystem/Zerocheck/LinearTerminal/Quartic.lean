-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Terminal
public import GordieHowe.ProofSystem.Zerocheck.Coefficient
public import GordieHowe.ProofSystem.FieldProof.NonzeroChallenge

@[expose] public section

/-!
# The degree-four masked linear terminal

The coefficient computation is the `MaskedFieldSkip::middle` recurrence in
`field_skip.h`: each monomial's product of four or fewer operand lines is
expanded in increasing powers of the terminal challenge. The prover writes
three independently masked middle coefficients, then receives a nonzero
challenge and opens `m = x + r p`.
-/

namespace GordieHowe.BatchedZerocheck.Quartic

open Polynomial Sumcheck Sumcheck.FieldSkip
open GordieHowe.BatchedZerocheck.Linear
open GordieHowe.Sumcheck.Coefficient
open scoped NNReal

variable {K : Type} [Field K] {k : ℕ}

/-- The true polynomial `T ↦ Q(x + T p)` for a degree-four monomial relation. -/
noncomputable def alongPoly (R : MonoRelation K k 4) (x p : Fin k → K) : K[X] :=
  ∑ i, C (R.coeff i) *
    ∏ j : Fin (R.deg i), (C (x (R.ops i j)) + C (p (R.ops i j)) * X)

/-- The exact coefficient accumulated by the C++ `middle` loop. -/
def coefficient (R : MonoRelation K k 4) (x p : Fin k → K) (d : ℕ) : K :=
  ∑ i, R.coeff i * lineProdCoeff (R.deg i)
    (fun j => x (R.ops i j)) (fun j => p (R.ops i j)) d

theorem alongPoly_eval (R : MonoRelation K k 4) (x p : Fin k → K) (r : K) :
    (alongPoly R x p).eval r = R.eval (x + r • p) := by
  simp [alongPoly, MonoRelation.eval, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (R.coeff i * ·)
  simp only [eval_prod, eval_add, eval_mul, eval_C, eval_X]
  apply Finset.prod_congr rfl
  intro j _
  ring

theorem alongPoly_coeff (R : MonoRelation K k 4) (x p : Fin k → K) (d : ℕ) :
    (alongPoly R x p).coeff d = coefficient R x p d := by
  classical
  have hs (s : Finset (Fin R.nm)) :
      (∑ i ∈ s, C (R.coeff i) *
        ∏ j : Fin (R.deg i), (C (x (R.ops i j)) + C (p (R.ops i j)) * X)).coeff d =
      ∑ i ∈ s, (C (R.coeff i) *
        ∏ j : Fin (R.deg i), (C (x (R.ops i j)) + C (p (R.ops i j)) * X)).coeff d := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih, coeff_add]
  rw [alongPoly, coefficient, hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul, lineProdCoeff_eq]

theorem alongPoly_natDegree_le (R : MonoRelation K k 4) (x p : Fin k → K) :
    (alongPoly R x p).natDegree ≤ 4 := by
  unfold alongPoly
  apply natDegree_sum_le_of_forall_le
  intro i _
  calc
    (C (R.coeff i) *
      ∏ j : Fin (R.deg i),
        (C (x (R.ops i j)) + C (p (R.ops i j)) * X)).natDegree ≤
      (∏ j : Fin (R.deg i),
        (C (x (R.ops i j)) + C (p (R.ops i j)) * X)).natDegree :=
      natDegree_C_mul_le _ _
    _ ≤ ∑ j : Fin (R.deg i),
        (C (x (R.ops i j)) + C (p (R.ops i j)) * X).natDegree := by
      exact natDegree_prod_le (Finset.univ : Finset (Fin (R.deg i)))
        (fun j => C (x (R.ops i j)) + C (p (R.ops i j)) * X)
    _ ≤ ∑ _j : Fin (R.deg i), (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
    _ = R.deg i := by simp
    _ ≤ 4 := R.deg_le i

theorem coefficient_zero (R : MonoRelation K k 4) (x p : Fin k → K) :
    coefficient R x p 0 = R.eval x := by
  rw [← alongPoly_coeff]
  rw [coeff_zero_eq_eval_zero, alongPoly_eval]
  simp

theorem lineProdCoeff_four (d : ℕ) (hd : d ≤ 4) (a b : Fin d → K) :
    lineProdCoeff d a b 4 = if d = 4 then ∏ i, b i else 0 := by
  interval_cases d <;>
    simp [lineProdCoeff, Fin.prod_univ_four]; ring

theorem coefficient_four (R : MonoRelation K k 4) (x p : Fin k → K) :
    coefficient R x p 4 =
      ∑ i, if R.deg i = 4 then R.coeff i * ∏ j, p (R.ops i j) else 0 := by
  unfold coefficient
  apply Finset.sum_congr rfl
  intro i _
  rw [lineProdCoeff_four (R.deg i) (R.deg_le i)]
  split_ifs <;> simp

/-- The native `top(p)` loop: only degree-four monomials contribute. -/
def top (R : MonoRelation K k 4) (p : Fin k → K) : K :=
  ∑ i, if R.deg i = 4 then R.coeff i * ∏ j, p (R.ops i j) else 0

theorem coefficient_four_eq_top (R : MonoRelation K k 4) (x p : Fin k → K) :
    coefficient R x p 4 = top R p := coefficient_four R x p

/-- The exact quartic identity whose coefficients the C++ `middle` loop
computes. The fourth coefficient is the phase-zero top pad product. -/
theorem expansion (R : MonoRelation K k 4) (x p : Fin k → K) (r : K) :
    R.eval (x + r • p) = R.eval x +
      r * coefficient R x p 1 + r^2 * coefficient R x p 2 +
      r^3 * coefficient R x p 3 + r^4 * coefficient R x p 4 := by
  have hpoly := roundPoly_coeffs (d := 4) (alongPoly_natDegree_le R x p)
  have heval := congrArg (fun q : K[X] => q.eval r) hpoly
  rw [eval_roundPoly, alongPoly_eval] at heval
  rw [Fin.sum_univ_five] at heval
  simp only [Coefficient.coeffs, alongPoly_coeff] at heval
  norm_num at heval
  rw [coefficient_zero] at heval
  linear_combination -heval

/-- Three independently masked middle coefficients, exactly
`proof.cross[j] = C_{j+1} - pads[product+j]`. -/
def maskedMiddle (R : MonoRelation K k 4) (x p : Fin k → K)
    (b : Fin 3 → K) : Fin 3 → K :=
  fun j => coefficient R x p (j.val+1) - b j

theorem maskedMiddle_open (R : MonoRelation K k 4) (x p : Fin k → K)
    (b : Fin 3 → K) (j : Fin 3) :
    maskedMiddle R x p b j + b j = coefficient R x p (j.val+1) := by
  simp [maskedMiddle]

/-- The exact selector-free terminal right-hand side of `linear_row` at
degree four. `prefix = 1` in the V2 branch. -/
def terminalRhs (R : MonoRelation K k 4) (x p : Fin k → K)
    (d b : Fin 3 → K) (top r : K) : K :=
  R.eval (x + r • p) -
    ∑ j : Fin 3, r^(j.val+1) * (d j + b j) - r^4 * top

def TermAt (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top r : K) : Prop :=
  claim = terminalRhs R x p d b top r

/-- The post-operand-message state: the terminal row uses the transmitted
`m`, and the opening row binds `m - r p` to the actual operands. -/
def TermMsg (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top r : K) (m : Fin k → K) : Prop :=
  claim = R.eval m - ∑ j : Fin 3, r^(j.val+1) * (d j + b j) - r^4 * top ∧
  ∀ j, m j - r * p j = x j

theorem termMsg_termAt (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top r : K) (m : Fin k → K)
    (h : TermMsg R claim x p d b top r m) :
    TermAt R claim x p d b top r := by
  have hm : m = x + r • p := funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h.2 j
  rw [TermAt, terminalRhs, ← hm]
  exact h.1

theorem honest_termAt (R : MonoRelation K k 4) (x p : Fin k → K)
    (b : Fin 3 → K) (r : K) :
    TermAt R (R.eval x) x p (maskedMiddle R x p b) b
      (coefficient R x p 4) r := by
  unfold TermAt terminalRhs
  rw [expansion]
  rw [Fin.sum_univ_three]
  simp only [maskedMiddle]
  norm_num
  ring

theorem honest_termMsg (R : MonoRelation K k 4) (x p : Fin k → K)
    (b : Fin 3 → K) (r : K) :
    TermMsg R (R.eval x) x p (maskedMiddle R x p b) b
      (coefficient R x p 4) r (x + r • p) := by
  refine ⟨?_, ?_⟩
  · have h := honest_termAt R x p b r
    exact h
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The public polynomial fixed before the nonzero terminal challenge. -/
noncomputable def sentPoly (claim : K) (d b : Fin 3 → K) (top : K) : K[X] :=
  C claim + (∑ j : Fin 3, C (d j + b j) * X^(j.val+1)) + C top * X^4

theorem sentPoly_eval (claim : K) (d b : Fin 3 → K) (top r : K) :
    (sentPoly claim d b top).eval r =
      claim + ∑ j : Fin 3, r^(j.val+1) * (d j + b j) + r^4 * top := by
  simp only [sentPoly, eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  simp only [Fin.sum_univ_three]
  ring

theorem sentPoly_natDegree_le (claim : K) (d b : Fin 3 → K) (top : K) :
    (sentPoly claim d b top).natDegree ≤ 4 := by
  unfold sentPoly
  rw [Fin.sum_univ_three]
  compute_degree

/-- A false initial claim makes this polynomial nonzero at zero, regardless
of all three middle masks and the claimed top cell. -/
noncomputable def errorPoly (R : MonoRelation K k 4) (claim : K)
    (x p : Fin k → K) (d b : Fin 3 → K) (top : K) : K[X] :=
  alongPoly R x p - sentPoly claim d b top

theorem errorPoly_natDegree_le (R : MonoRelation K k 4) (claim : K)
    (x p : Fin k → K) (d b : Fin 3 → K) (top : K) :
    (errorPoly R claim x p d b top).natDegree ≤ 4 := by
  exact (natDegree_sub_le _ _).trans
    (max_le (alongPoly_natDegree_le R x p)
      (sentPoly_natDegree_le claim d b top))

theorem errorPoly_eval_zero (R : MonoRelation K k 4) (claim : K)
    (x p : Fin k → K) (d b : Fin 3 → K) (top : K) :
    (errorPoly R claim x p d b top).eval 0 = R.eval x - claim := by
  rw [errorPoly, eval_sub, alongPoly_eval, sentPoly_eval]
  simp

theorem errorPoly_ne_zero (R : MonoRelation K k 4) (claim : K)
    (x p : Fin k → K) (d b : Fin 3 → K) (top : K)
    (hfalse : claim ≠ R.eval x) : errorPoly R claim x p d b top ≠ 0 := by
  intro h
  have hz := congrArg (fun q : K[X] => q.eval 0) h
  rw [errorPoly_eval_zero] at hz
  simp only [eval_zero] at hz
  exact hfalse (sub_eq_zero.mp hz).symm

theorem termAt_errorRoot (R : MonoRelation K k 4) (claim : K)
    (x p : Fin k → K) (d b : Fin 3 → K) (top r : K)
    (h : TermAt R claim x p d b top r) :
    (errorPoly R claim x p d b top).eval r = 0 := by
  rw [errorPoly, eval_sub, alongPoly_eval, sentPoly_eval]
  unfold TermAt terminalRhs at h
  linear_combination -h

/-- The native sampler rejects exhaustion and accepts only a nonzero `r`.
The algebraic bad event also records that guard. -/
def Bad (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top r : K) : Prop :=
  claim ≠ R.eval x ∧ r ≠ 0 ∧ TermAt R claim x p d b top r

/-- At most four accepted nonzero challenges can support a false claim,
even if every opened middle coefficient and the top cell is adversarial. -/
theorem card_bad_le {Ch : Type} [Fintype Ch] (embed : Ch ↪ K)
    (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top : K)
    [DecidablePred fun z : Ch => Bad R claim x p d b top (embed z)] :
    (Finset.univ.filter fun z : Ch => Bad R claim x p d b top (embed z)).card ≤ 4 := by
  classical
  let q := errorPoly R claim x p d b top
  let A := Finset.univ.filter fun z : Ch => Bad R claim x p d b top (embed z)
  by_cases hc : claim = R.eval x
  · have hA : A = ∅ := Finset.filter_eq_empty_iff.mpr fun z _ hz => hz.1 hc
    change A.card ≤ 4
    simp [hA]
  · have hq : q ≠ 0 := errorPoly_ne_zero R claim x p d b top hc
    have hsub : A.map embed ⊆ q.roots.toFinset := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      rw [Multiset.mem_toFinset, mem_roots hq, IsRoot]
      exact termAt_errorRoot R claim x p d b top (embed z)
        (Finset.mem_filter.mp hz).2.2.2
    calc
      A.card = (A.map embed).card := (Finset.card_map embed).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := card_roots' q
      _ ≤ 4 := errorPoly_natDegree_le R claim x p d b top

open scoped NNReal in
theorem bad_fraction_le {Ch : Type} [Fintype Ch] (embed : Ch ↪ K)
    (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top : K)
    [DecidablePred fun z : Ch => Bad R claim x p d b top (embed z)] :
    (((Finset.univ.filter fun z : Ch => Bad R claim x p d b top (embed z)).card : ℝ≥0) /
      Fintype.card Ch) ≤ (4 / Fintype.card Ch : ℝ≥0) := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_bad_le embed R claim x p d b top)
    (by positivity)

theorem card_bad_nonzero_le [Fintype K] [DecidableEq K]
    (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top : K)
    [DecidablePred fun z : FieldProof.NonzeroCh K =>
      Bad R claim x p d b top (FieldProof.nonzeroEmb K z)] :
    (Finset.univ.filter fun z : FieldProof.NonzeroCh K =>
      Bad R claim x p d b top (FieldProof.nonzeroEmb K z)).card ≤ 4 :=
  card_bad_le (FieldProof.nonzeroEmb K) R claim x p d b top

/-- With a uniform successful rejection sample from `K \ {0}`, the terminal
row's bad fraction is at most `4 / (|K| - 1)`. The statement uses the
sampler's actual nonzero challenge type, not a whole-field surrogate. -/
theorem bad_fraction_nonzero_le [Fintype K] [DecidableEq K]
    (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top : K)
    [DecidablePred fun z : FieldProof.NonzeroCh K =>
      Bad R claim x p d b top (FieldProof.nonzeroEmb K z)] :
    (((Finset.univ.filter fun z : FieldProof.NonzeroCh K =>
      Bad R claim x p d b top (FieldProof.nonzeroEmb K z)).card : ℝ≥0) /
      (Fintype.card (FieldProof.NonzeroCh K) : ℝ≥0)) ≤
      (4 / (Fintype.card (FieldProof.NonzeroCh K) : ℝ≥0) : ℝ≥0) :=
  bad_fraction_le (FieldProof.nonzeroEmb K) R claim x p d b top

theorem bad_fraction_field_card_le [Fintype K] [DecidableEq K]
    (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top : K)
    [DecidablePred fun z : FieldProof.NonzeroCh K =>
      Bad R claim x p d b top (FieldProof.nonzeroEmb K z)] :
    (((Finset.univ.filter fun z : FieldProof.NonzeroCh K =>
      Bad R claim x p d b top (FieldProof.nonzeroEmb K z)).card : ℝ≥0) /
      (Fintype.card K - 1 : ℕ)) ≤
      (4 / (Fintype.card K - 1 : ℕ) : ℝ≥0) := by
  simpa only [FieldProof.card_nonzeroCh K] using
    bad_fraction_nonzero_le R claim x p d b top

theorem bad_cases (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top r : K) (hr : r ≠ 0)
    (h : TermAt R claim x p d b top r) :
    claim = R.eval x ∨ Bad R claim x p d b top r := by
  by_cases hc : claim = R.eval x
  · exact Or.inl hc
  · exact Or.inr ⟨hc, hr, h⟩

/-- The V2 opening row after the verifier draws `u`. The row's pad scale is
the same terminal challenge `r` as in the native `opening_row`. -/
def OpenOut (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top r : K) (m u : Fin k → K) : Prop :=
  claim = R.eval m - ∑ j : Fin 3, r^(j.val+1) * (d j + b j) - r^4 * top ∧
  ∑ j, u j * (m j - r * p j) = ∑ j, u j * x j

theorem openOut_cases (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (d b : Fin 3 → K) (top r : K) (m u : Fin k → K)
    (h : OpenOut R claim x p d b top r m u) :
    TermMsg R claim x p d b top r m ∨
      Linear.OpenBad (fun j => m j - r*p j - x j) u := by
  by_cases hv : ∃ j, m j - r*p j - x j ≠ 0
  · refine Or.inr ⟨hv, ?_⟩
    show ∑ j, u j * (m j - r*p j - x j) = 0
    rw [show (∑ j, u j * (m j - r*p j - x j)) =
        (∑ j, u j * (m j - r*p j)) - ∑ j, u j * x j by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring, h.2, sub_self]
  · push Not at hv
    exact Or.inl ⟨h.1, fun j => sub_eq_zero.mp (hv j)⟩

theorem honest_openOut (R : MonoRelation K k 4) (x p : Fin k → K)
    (b : Fin 3 → K) (r : K) (u : Fin k → K) :
    OpenOut R (R.eval x) x p (maskedMiddle R x p b) b
      (coefficient R x p 4) r (x+r•p) u := by
  constructor
  · exact (honest_termMsg R x p b r).1
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    ext j
    ring

/-- Completeness with the actual native `top(p)` loop, rather than an
independent fourth-coefficient input. -/
theorem honest_openOut_top (R : MonoRelation K k 4) (x p : Fin k → K)
    (b : Fin 3 → K) (r : K) (u : Fin k → K) :
    OpenOut R (R.eval x) x p (maskedMiddle R x p b) b
      (top R p) r (x+r•p) u := by
  rw [← coefficient_four_eq_top R x p]
  exact honest_openOut R x p b r u

theorem openOut_sound_or_bad (R : MonoRelation K k 4) (claim : K)
    (x p : Fin k → K) (d b : Fin 3 → K) (top r : K)
    (m u : Fin k → K) (hr : r ≠ 0)
    (h : OpenOut R claim x p d b top r m u) :
    claim = R.eval x ∨ Bad R claim x p d b top r ∨
      Linear.OpenBad (fun j => m j - r*p j - x j) u := by
  rcases openOut_cases R claim x p d b top r m u h with hm | hu
  · rcases bad_cases R claim x p d b top r hr
      (termMsg_termAt R claim x p d b top r m hm) with hgood | hbad
    · exact Or.inl hgood
    · exact Or.inr (Or.inl hbad)
  · exact Or.inr (Or.inr hu)

/-- The actual V2 quartic terminal suffix after the previous round messages:
one array of three masked middle coefficients, a sampled nonzero challenge,
one array of `k` masked terminal operands, then the `k` opening weights.
An exhausted nonzero sampler has no value of this type and is rejected. -/
structure TerminalTranscript (K : Type) [Field K] (k : ℕ) where
  middle : Fin 3 → K
  challenge : FieldProof.NonzeroCh K
  terminal : Fin k → K
  opening : Fin k → K

def TerminalTranscript.Accepts (R : MonoRelation K k 4) (claim : K)
    (x p : Fin k → K) (b : Fin 3 → K) (top : K)
    (tr : TerminalTranscript K k) : Prop :=
  OpenOut R claim x p tr.middle b top tr.challenge.val tr.terminal tr.opening

theorem TerminalTranscript.accepts_sound_or_bad
    (R : MonoRelation K k 4) (claim : K) (x p : Fin k → K)
    (b : Fin 3 → K) (top : K) (tr : TerminalTranscript K k)
    (h : tr.Accepts R claim x p b top) :
    claim = R.eval x ∨
      Bad R claim x p tr.middle b top tr.challenge.val ∨
      Linear.OpenBad
        (fun j => tr.terminal j - tr.challenge.val*p j - x j) tr.opening := by
  exact openOut_sound_or_bad R claim x p tr.middle b top
    tr.challenge.val tr.terminal tr.opening
    (FieldProof.nonzeroEmb_ne_zero K tr.challenge) h

/-- Conditional on a fixed nonzero `r`, the fields sent by the honest prover:
three masked middle coefficients and `k` masked terminal operands. -/
def maskedTranscript (R : MonoRelation K k 4) (x : Fin k → K) (r : K)
    (pads : (Fin k → K) × (Fin 3 → K)) :
    (Fin 3 → K) × (Fin k → K) :=
  (maskedMiddle R x pads.1 pads.2, x + r • pads.1)

def recoverPads (R : MonoRelation K k 4) (x : Fin k → K) (r : K)
    (sent : (Fin 3 → K) × (Fin k → K)) :
    (Fin k → K) × (Fin 3 → K) :=
  let pads : Fin k → K := fun j => r⁻¹ * (sent.2 j - x j)
  (pads, fun j => coefficient R x pads (j.val+1) - sent.1 j)

theorem recover_maskedTranscript (R : MonoRelation K k 4)
    (x : Fin k → K) (r : K) (hr : r ≠ 0)
    (pads : (Fin k → K) × (Fin 3 → K)) :
    recoverPads R x r (maskedTranscript R x r pads) = pads := by
  obtain ⟨p,b⟩ := pads
  have hp : (fun j : Fin k => r⁻¹ * ((x + r • p) j - x j)) = p := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  apply Prod.ext
  · exact hp
  · simp only [recoverPads, maskedTranscript, hp, maskedMiddle]
    funext j
    ring

theorem maskedTranscript_recover (R : MonoRelation K k 4)
    (x : Fin k → K) (r : K) (hr : r ≠ 0)
    (sent : (Fin 3 → K) × (Fin k → K)) :
    maskedTranscript R x r (recoverPads R x r sent) = sent := by
  obtain ⟨d,m⟩ := sent
  let p : Fin k → K := fun j => r⁻¹ * (m j - x j)
  have hm : x + r • p = m := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p]
    field_simp
    ring
  apply Prod.ext
  · funext j
    simp [maskedTranscript, recoverPads, maskedMiddle]
  · exact hm

/-- The algebraic HVZK coupling: for each nonzero terminal challenge,
independent uniform operand and coefficient pads map bijectively to the
observable `(d₁,d₂,d₃,m)` fields. The commitment-hiding step and the
challenge's transcript distribution are separate protocol obligations. -/
def maskedTranscriptEquiv (R : MonoRelation K k 4)
    (x : Fin k → K) (r : K) (hr : r ≠ 0) :
    ((Fin k → K) × (Fin 3 → K)) ≃ ((Fin 3 → K) × (Fin k → K)) where
  toFun := maskedTranscript R x r
  invFun := recoverPads R x r
  left_inv := recover_maskedTranscript R x r hr
  right_inv := maskedTranscript_recover R x r hr

/-- Couple the pads for any two operand assignments through the exact same
sent middle-coefficient vector and terminal operand vector. -/
def maskingCoupling (R : MonoRelation K k 4)
    (x x' : Fin k → K) (r : K) (hr : r ≠ 0) :
    ((Fin k → K) × (Fin 3 → K)) ≃ ((Fin k → K) × (Fin 3 → K)) :=
  (maskedTranscriptEquiv R x r hr).trans
    (maskedTranscriptEquiv R x' r hr).symm

theorem maskingCoupling_sent (R : MonoRelation K k 4)
    (x x' : Fin k → K) (r : K) (hr : r ≠ 0)
    (pads : (Fin k → K) × (Fin 3 → K)) :
    maskedTranscript R x' r (maskingCoupling R x x' r hr pads) =
      maskedTranscript R x r pads := by
  change maskedTranscript R x' r
    (recoverPads R x' r (maskedTranscript R x r pads)) = _
  exact maskedTranscript_recover R x' r hr _

end GordieHowe.BatchedZerocheck.Quartic
