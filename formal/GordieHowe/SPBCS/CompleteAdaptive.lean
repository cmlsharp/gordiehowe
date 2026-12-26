-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Complete
public import GordieHowe.Headline
public import GordieHowe.SPBCS.Salt
public import GordieHowe.Model.ROM.AdaptiveCompleteness
public import GordieHowe.SPBCS.Extraction.CompletenessAdaptive
public import GordieHowe.Model.QROM.QueryBits
public import GordieHowe.Model.QROM.SaltedZKProofQuery

@[expose] public section

/-!
# Adaptive completeness of the spBCS compiler

Completeness in the form of Unruh 2017 (ePrint 2017/398), Definition 5, p. 14 (the statement and
witness chosen by an adversary after querying the oracle, then proved by the honest prover with a
fresh Fiat–Shamir salt), for the spBCS compiler (`GordieHowe/SPBCS/Basic.lean`), paper
`thm:bcs-complete` (2):

- every query of the honest prover carries its salt (`querySalt_strategy`), and its writes read
  only `leaf` and `node` queries, which carry none (`honestWrite_replaceSlice`). So when the
  inputs of salt `σ` are answered by a fresh uniform function `F` and all other inputs by an
  arbitrary oracle `g`, the honest answers are those of the prover with the fixed writes of `g`
  against `F` (`answersW_replaceSlice`);
- the counting of the fixed-statement bound for a general write function
  (`prob_not_accepts_prove_le`'s `prob_sample_none_or_chOfW_mem_le`) then gives the **fresh-slice
  bound** `completenessError ε` at every `g` (`prob_not_accepts_prove_replaceSlice_le`), for the
  verifier with grinding and the completeness error `ε` at the search law;
- `sum_inv_card_mul_le_completenessError` averages such bounds over coins;
- `GordieHowe/SPBCS/CompleteNARG.lean` averages it over uniform coins and Merkle salts of the
  honest prover, and the generic theorems of `GordieHowe/Model/ROM/AdaptiveCompleteness.lean` and
  `GordieHowe/Model/QROM/AdaptiveCompleteness.lean` turn that into adaptive completeness with the
  extra term `t / 2^(8kS)` in the ROM (`GordieHowe.SPBCS.complete_rom`) and `2t / 2^(4kS)` in the
  QROM (`GordieHowe.SPBCS.complete_qrom`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open GordieHowe.QROM (replaceSlice)
open scoped ENNReal NNReal

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

section

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {ρ : GrindRoles n}
  {X : Type} (M : SPBCS Mg (withGrindingP P ρ) X k kN kS L e)

variable {M} (G : Internal.GrindSearch M)

/-! ### Fresh slices -/

section FreshSlice

variable [∀ j i, Nonempty ((P j).Challenge i)] (prv : CausalProver (withGrindingP P ρ) t X) (x : X)
  (σ : FiatShamirSalt kS)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Every query of a prover carries its Fiat–Shamir salt**: a chain input or a final input
encodes well-formed content with the salt, and a stream point carries it. -/
theorem querySalt_strategy (wrOf : (Query k kN kS L → Out k e) → M.WriteFn) (j : ℕ)
    (ws : List (Out k e)) (h : Query k kN kS L → Out k e) :
    M.querySalt (strategy G prv x σ wrOf j ws h) = some σ := by
  unfold strategy
  split
  · rename_i u _
    cases u with
    | key p r _ =>
      exact M.querySalt_transcript_encode (wf_roundContent G prv x σ (wrOf h) ws _ p r)
    | xof => rfl
    | fin s => exact M.querySalt_transcript_encode (wf_finalContent G prv x σ (wrOf h) ws s)
  · rfl

variable (E : (j : ι) → (M.comp j).Encoder) (ν : M.Pos → MerkleSalt kN)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The honest writes on a fresh slice are those of the oracle off the slice**: the writes read
only `leaf` and `node` queries, which carry no salt. -/
theorem honestWrite_replaceSlice (g F : Query k kN kS L → Out k e) :
    SPBCS.honestWrite (M := M) E ν (replaceSlice M.querySalt σ g F) =
      SPBCS.honestWrite E ν g :=
  SPBCS.honestWrite_congr_oracle E ν fun a ha => by
    simp [replaceSlice, M.querySalt_of_not_isChainQuery ha]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The honest answers on a fresh slice**: against `g` with the slice of `σ` answered by `F`,
the honest prover's answers are those of the prover with the fixed writes of `g` against `F`. -/
theorem answersW_replaceSlice (g F : Query k kN kS L → Out k e) :
    answersW G prv x σ (SPBCS.honestWrite (M := M) E ν)
        (replaceSlice M.querySalt σ g F) =
      answersW G prv x σ (fun _ => SPBCS.honestWrite E ν g) F := by
  unfold answersW
  rw [ansList_congr_fun _ _
    (q' := strategy G prv x σ fun _ => SPBCS.honestWrite E ν g)
    (fun i l => by simp only [strategy, honestWrite_replaceSlice]) _]
  exact ansList_congr_oracle _ _ (Dom := fun a => M.querySalt a = some σ)
    (fun i _ l => querySalt_strategy G prv x σ _ i l _) (fun _ _ => rfl)
    (fun a ha => by simp [replaceSlice, ha])

variable {V : X → FullTr P t → Bool} (Q : M.IOPQueries (withGrindingV V ρ) x)

open Classical in
/-- **The fresh-slice bound of the spBCS compiler**: for every oracle `g`, when the inputs
of the salt `σ` are answered by a fresh uniform function `F` and all other inputs by `g`, the
honest proof of the causal prover `prv`, with any Merkle salts `ν`, is rejected with probability at
most `completenessError ε` over `F`, when the verifier with grinding rejects the run of `prv` with
probability at most `ε` at the search law (`hε`). The fixed-statement bound
(`prob_not_accepts_prove_le`) with the oracle off the slice fixed. -/
theorem prob_not_accepts_prove_replaceSlice_le (g : Query k kN kS L → Out k e) {ε : ℝ≥0∞}
    (hε : (searchLaw ρ t).toOuterMeasure {ch | withGrindingV V ρ x (prv.run x ch) ≠ true} ≤ ε) :
    Pr[F ← (Query k kN kS L → Out k e) : ¬ M.Accepts (replaceSlice M.querySalt σ g F) x
        (Internal.prove G prv x σ E ν (replaceSlice M.querySalt σ g F) Q) Q] ≤
      M.completenessError ε := by
  refine le_trans (QROM.probUniform_mono fun F hv => ?_)
    (prob_sample_none_or_chOfW_mem_le G prv x σ (fun _ => SPBCS.honestWrite E ν g)
      (writeLaws_const (honestWrite_writesNonce G E ν g))
      (fun ch => withGrindingV V ρ x (prv.run x ch) ≠ true) hε)
  have hans : answers G prv x σ E ν (replaceSlice M.querySalt σ g F) =
      answersW G prv x σ (fun _ => SPBCS.honestWrite E ν g) F :=
    answersW_replaceSlice G prv x σ E ν g F
  right
  by_contra hc
  push Not at hc
  obtain ⟨hs, hV⟩ := hc
  refine hv (accepts_prove G prv x σ E ν _ Q (fun c => ?_) ?_)
  · rw [hans]
    exact Option.isSome_iff_ne_none.2 (hs c)
  · rw [verdict_searchRun, honestCh, hans]
    exact hV

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The completeness error splits into the error at the search law and the compiler's
terms.** -/
theorem completenessError_eq_add (ε : ℝ≥0∞) :
    M.completenessError ε = ε + (M.overrun + M.keyCollisionBound + M.searchFailure) := by
  rw [completenessError, add_assoc, add_assoc, add_assoc]

/-- **Averaging completeness errors over coins**: when at every coin `r` a bound `f r` follows
from the error `ε' r` of the event `bad r` at the search law (`hf`), and `bad` has error `ε` over
uniform coins and the search law (`hε`), the average of `f` is at most `completenessError ε`. -/
theorem sum_inv_card_mul_le_completenessError {R : Type} [Fintype R] [Nonempty R]
    (bad : R → Chs (withGrindingP P ρ) t → Prop) (f : R → ℝ≥0∞) {ε : ℝ≥0∞}
    (hf : ∀ r, f r ≤ M.completenessError ((searchLaw ρ t).toOuterMeasure {ch | bad r ch}))
    (hε : ((PMF.uniformOfFintype R).bind fun r => (searchLaw ρ t).map (r, ·)).toOuterMeasure
      {u | bad u.1 u.2} ≤ ε) :
    ∑ r, (Fintype.card R : ℝ≥0∞)⁻¹ * f r ≤ M.completenessError ε := by
  set c := M.overrun + M.keyCollisionBound + M.searchFailure
  have hr : ∀ r, f r ≤ (searchLaw ρ t).toOuterMeasure {ch | bad r ch} + c := fun r => by
    rw [← completenessError_eq_add]
    exact hf r
  refine (ROM.sum_inv_card_mul_le_add hr).trans ?_
  rw [completenessError_eq_add]
  gcongr
  refine le_trans (le_of_eq ?_) hε
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [PMF.uniformOfFintype_apply, PMF.toOuterMeasure_map_apply]
  rfl

open Classical in
/-- **Completeness of the spBCS compiler for a fixed statement, at uniform coins** (paper
`thm:bcs-complete`(2) for a fixed statement, the case `t = 0`): if the composite verifier rejects
the run of the causal prover `prv r` with probability at most `ε` over uniform coins `r` and
uniform challenges (`hε`), then over uniform coins and a uniform oracle the compiled verifier
rejects the honest proof of `prv r` with grinding, with any Merkle salts `ν` and Fiat–Shamir salt
`σ`, with probability at most `completenessError ε` (at the search law the verifier with grinding
rejects no more often, `CausalProver.coins_searchLaw_reject_le`).

The proof device that the headline `prob_not_accepts_prove_coins_le` at a grinding instantiates. -/
theorem Internal.prob_not_accepts_prove_coins_le {R : Type} [Fintype R] [Nonempty R]
    (prv : R → CausalProver P t X) {ε : ℝ≥0∞}
    (hε : Pr[q ← R × Chs P t : V x ((prv q.1).run x q.2) ≠ true] ≤ ε) :
    Pr[q ← R × (Query k kN kS L → Out k e) :
        ¬ M.Accepts q.2 x (Internal.prove G ((prv q.1).withGrinding ρ) x σ E ν q.2 Q) Q] ≤
      M.completenessError ε := by
  rw [ROM.probUniform_prod_eq_sum]
  exact sum_inv_card_mul_le_completenessError
    (fun r ch => withGrindingV V ρ x (((prv r).withGrinding ρ).run x ch) ≠ true) _
    (fun r => prob_not_accepts_prove_searchLaw_le G ((prv r).withGrinding ρ) x σ E ν Q le_rfl)
    ((CausalProver.coins_searchLaw_reject_le prv V ρ x).trans hε)

end FreshSlice

end

section GrindingCompleteness

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  {M : SPBCS Mg P X k kN kS L e} {ρ : GrindRoles n} (S : M.Grinding ρ)

open Classical in
/-- **Completeness of the spBCS compiler for a fixed statement, at uniform coins** (paper
`thm:bcs-complete`(2) for a fixed statement, the case `t = 0`): if the composite verifier rejects
the run of the causal prover `prv r` with probability at most `ε` over uniform coins `r` and
uniform challenges (`hε`), then over uniform coins and a uniform oracle the query phase with
grinding rejects the compiled proof `S.prove` of `prv r`, the compiled grinding prover of
`S.model = M.withGrinding ρ S` (ethSTARK v1.2 §6.3; ArkLib PR #1807, `withGrinding`), with any
Merkle salts `ν` and Fiat–Shamir salt `σ`, with probability at most `S.completenessError ε`. -/
@[headline]
theorem prob_not_accepts_prove_coins_le (x : X) (σ : FiatShamirSalt kS)
    (E : (j : ι) → (M.comp j).Encoder) (ν : M.Pos → MerkleSalt kN) {V : X → FullTr P t → Bool}
    (Q : M.IOPQueries V x) {R : Type} [Fintype R] [Nonempty R] (prv : R → CausalProver P t X)
    {ε : ℝ≥0∞} (hε : Pr[q ← R × Chs P t : V x ((prv q.1).run x q.2) ≠ true] ≤ ε) :
    Pr[q ← R × (Query k kN kS L → Out k e) :
        ¬ S.model.Accepts q.2 x (S.prove (prv q.1) x σ E ν q.2 Q) (Q.withGrinding ρ S)] ≤
      S.completenessError ε :=
  Internal.prob_not_accepts_prove_coins_le (M.grindSearch ρ S) x σ
    (M.encodersWithGrinding ρ S E) (ν ∘ Pos.dropGrinding) (Q.withGrinding ρ S) prv hε

end GrindingCompleteness

end GordieHowe.SPBCS
