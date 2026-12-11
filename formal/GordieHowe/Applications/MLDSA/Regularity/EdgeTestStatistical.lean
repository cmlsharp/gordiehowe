-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA.Regularity.EdgeTestRealKeys
public import GordieHowe.Applications.MLDSA.Regularity.T0Law
public import GordieHowe.Headline

@[expose] public section

/-!
# The edge test against real keys without MLWE

The tests of result 3 (`analysis/nowhereman/README.md`, "Result 3") that pay an MLWE advantage,
`B_g` (`oracleStandinTest`), `B_x` (`observationTest`) and `B_typ` (`atypicalTest`), read the
MLWE instance `(Â, t)` only through `t`. With `Â` uniform and independent of the secret, `t` is
then exactly uniform unless `s₁` has a zero slot, so their MLWE advantages are statistical.

* `matAct_surjective_of_zeroSlots_eq_empty`, `expect_mul_add_eq_of_zeroSlots_eq_empty`: if no slot
  `j` (root `r_j` of `X^256 + 1`) has `ŝ₁,b(j) = 0` for every component `b`
  (`zeroSlots s₁ = ∅`), then `Â ↦ Â s₁` is an additive surjection onto `R_q^k`
  (`exists_sum_mul_eq`), so for `Â` uniform `t = Â s₁ + s₂` is uniform.
* `zeroSlotProb S`: the probability under the secret law `S` that `s₁` has a zero slot.
* `abs_mlweRealMean_sub_mlweUniformMean_le_zeroSlotProb`, `mlweAdvantage_le_zeroSlotProb`: a
  `[0, 1]`-valued test that ignores `Â` has MLWE advantage at most `zeroSlotProb S`.
* `mlweHard_observationTests`: the class of the fixed-observation tests `B_x` is MLWE-hard
  (`Lattice.MLWEHard`) at `zeroSlotProb S`.
* `edgeTest_real_sub_simulator_ge_mldsa44_statistical`, `_mldsa65_statistical`,
  `_mldsa87_statistical`: result 3's composed bound with every MLWE advantage replaced by
  `zeroSlotProb S`. At ML-DSA-65 and ML-DSA-87 the secret law `S` is any law on `η`-bounded
  secrets (the ExpandS law of a uniform seed, `deviceSecretLaw_bounded`, or a uniform box secret,
  `oracleSecretLaw_bounded`); at ML-DSA-44 it is `oracleSecretLaw`, as in `sum_expect_tvDist_standin_le_mldsa44`.

**What is not formalized.** The size of `zeroSlotProb S`. Under the union bound over the 256
slots it is at most `256 · P^ℓ`, with `P` the largest probability over slots that one secret
polynomial vanishes at the slot; for a uniform box secret a computation outside Lean (the Fourier
expansion of `P`) gives `P = 1/q` up to terms below `2^-480`. Lean does not prove a bound on `P`.
-/

open Finset
open scoped BigOperators ENNReal

namespace GordieHowe.MLDSA.Regularity

open _root_.MLDSA _root_.MLDSA.Concrete GordieHowe.MLDSA
open LatticeCrypto TransformOps

attribute [local instance] concreteNTTRingOps

/-! ### A uniform matrix makes `t` uniform -/

section Uniform

variable {k l : ℕ}

/-- **`A ↦ A s₁` is onto when `s₁` has no zero slot**: every row of `A s₁` ranges over all of
`R_q` (`exists_sum_mul_eq` with no slot to vanish on), so the coefficient map `matAct s₁` is
surjective. -/
theorem matAct_surjective_of_zeroSlots_eq_empty (y : Fin l → Rq) (hy : zeroSlots y = ∅) :
    Function.Surjective (matAct (k := k) y) := by
  intro u
  have hrow : ∀ i : Fin k, ∃ a : Fin l → Rq, ∑ b, a b * y b = polyOf fun c => u (i, c) :=
    fun i => exists_sum_mul_eq y _ (by simp [hy])
  choose M hM using hrow
  refine ⟨M, funext fun ic => ?_⟩
  change getHom ic.2 (∑ b, M ic.1 b * y b) = u ic
  rw [hM]
  exact polyOf_get _ _

/-- **With no zero slot the key is uniform**: if `s₁` has no zero slot, then for `Â` uniform on
`T_q^{k×ℓ}` the key `t = Â s₁ + s₂` is uniform on `R_q^k`: `𝔼_Â g(Â s₁ + s₂) = 𝔼_t g(t)` for
every `g`. -/
theorem expect_mul_add_eq_of_zeroSlots_eq_empty (s : RqVec l × RqVec k)
    (hs : zeroSlots (fun b => s.1.get b) = ∅) (g : RqVec k → ℝ) :
    𝔼 A : TqMatrix k l, g (A * s.1 + s.2) = 𝔼 t : RqVec k, g t := by
  haveI := concreteNTTRingLaws
  set y : Fin l → Rq := fun b => s.1.get b with hy
  set e := rqVecCoeffEquiv k
  set g' : (Fin k × Fin ringDegree → Coeff) → ℝ := fun u => g (e.symm u) with hg'
  have hpt : ∀ A : TqMatrix k l,
      g (A * s.1 + s.2) = g' (matAct (k := k) y (matOfHat A) + rqVecCoeffs s.2) := by
    intro A
    simp only [hg']
    congr 1
    apply e.injective
    rw [Equiv.apply_symm_apply]
    funext ic
    change rqVecCoeffs (A * s.1 + s.2) ic = _
    have h1 := congrFun (rqVecCoeffs_mul_eq_matAct A s.1) ic
    rw [rqVecCoeffs_apply] at h1
    rw [rqVecCoeffs_apply, rqVec_add_get_get, h1]
    rfl
  simp_rw [hpt]
  rw [Fintype.expect_bijective matOfHat matOfHat_bijective
      (fun A => g' (matAct (k := k) y (matOfHat A) + rqVecCoeffs s.2))
      (fun M => g' (matAct (k := k) y M + rqVecCoeffs s.2)) (fun _ => rfl),
    GordieHowe.expect_comp_of_surjective (fun a b => map_add (matAct (k := k) y) a b)
      (matAct_surjective_of_zeroSlots_eq_empty y hs) (fun u => g' (u + rqVecCoeffs s.2)),
    Fintype.expect_equiv (Equiv.addRight (rqVecCoeffs s.2)) (fun u => g' (u + rqVecCoeffs s.2)) g'
      (fun _ => rfl)]
  exact (Fintype.expect_equiv e (fun t => g t) g' fun t => by
    simp only [hg', Equiv.symm_apply_apply]).symm

/-- **The zero-slot probability** of a secret law `S`: `Pr_{(s₁, s₂) ← S}[Z(s₁) ≠ ∅]`, the
probability that some slot of `s₁` vanishes in every component (`zeroSlots`). -/
def zeroSlotProb (S : PMF (RqVec l × RqVec k)) : ℝ :=
  ∑ s, (S s).toReal * if (zeroSlots fun b => s.1.get b).Nonempty then 1 else 0

/-- An average of `[0, 1]`-valued terms is in `[0, 1]`. -/
theorem expect_mem_Icc {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ)
    (hg : ∀ a, g a ∈ Set.Icc (0 : ℝ) 1) : 𝔼 a, g a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.expect_nonneg fun a _ => (hg a).1,
    (Finset.expect_le_expect fun a _ => (hg a).2).trans_eq (Finset.expect_const univ_nonempty 1)⟩

/-- **A test that reads only `t` pays only the zero-slot probability**: for a `[0, 1]`-valued test
`f(Â, t) = g(t)`, the real and uniform MLWE means differ by at most `zeroSlotProb S`. -/
theorem abs_mlweRealMean_sub_mlweUniformMean_le_zeroSlotProb (S : PMF (RqVec l × RqVec k))
    (f : TqMatrix k l → RqVec k → ℝ) (g : RqVec k → ℝ) (hf : ∀ A t, f A t = g t)
    (hg : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1) :
    |mlweRealMean S f - mlweUniformMean f| ≤ zeroSlotProb S := by
  have hreal : mlweRealMean S f = ∑ s, (S s).toReal * 𝔼 A : TqMatrix k l, g (A * s.1 + s.2) := by
    simp only [mlweRealMean, Lattice.mlweRealMean, hf,
      expect_eq_sum_uniformOfFintype (α := TqMatrix k l),
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun A _ => by ring
  have hunif : mlweUniformMean f = 𝔼 t : RqVec k, g t := by
    have : f = fun _ t => g t := funext fun A => funext fun t => hf A t
    rw [this, mlweUniformMean_of_vector, expect_eq_sum_uniformOfFintype]
  have hdiff : mlweRealMean S f - mlweUniformMean f =
      ∑ s, (S s).toReal * (𝔼 A : TqMatrix k l, g (A * s.1 + s.2) - 𝔼 t : RqVec k, g t) := by
    rw [hreal, hunif]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hdiff, zeroSlotProb]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  split_ifs with h
  · have ha := expect_mem_Icc (fun A : TqMatrix k l => g (A * s.1 + s.2)) fun A => hg _
    have hb := expect_mem_Icc g hg
    exact abs_sub_le_iff.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [expect_mul_add_eq_of_zeroSlots_eq_empty s h, sub_self, abs_zero]

/-- **The MLWE advantage of a test that reads only `t`** is at most `zeroSlotProb S`. -/
theorem mlweAdvantage_le_zeroSlotProb (S : PMF (RqVec l × RqVec k))
    (f : TqMatrix k l → RqVec k → ℝ) (g : RqVec k → ℝ) (hf : ∀ A t, f A t = g t)
    (hg : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1) : mlweAdvantage S f ≤ zeroSlotProb S := by
  rw [mlweAdvantage, Lattice.mlweAdvantage, abs_sub_comm]
  exact abs_mlweRealMean_sub_mlweUniformMean_le_zeroSlotProb S f g hf hg

end Uniform

/-! ### The tests of result 3 -/

section Tests

variable (p : Params) [NeZero (bucketCount p)] [Nonempty (MaskBox p)]

omit [NeZero (bucketCount p)] [Nonempty (MaskBox p)] in
/-- `B_x` has MLWE advantage at most `zeroSlotProb S`. -/
theorem mlweAdvantage_observationTest_le (S : PMF (RqVec p.l × RqVec p.k))
    (G : ChallengeOracle p) (x : BucketVec p × CommitHashBytes p) :
    mlweAdvantage S (observationTest p (oraclePrims G) x) ≤ zeroSlotProb S :=
  mlweAdvantage_le_zeroSlotProb S _ (observationTest p (oraclePrims G) x 0)
    (fun _ _ => rfl) fun t => observationTest_mem_Icc p (oraclePrims G) x 0 t

omit [NeZero (bucketCount p)] [Nonempty (MaskBox p)] in
/-- **The fixed-observation tests are MLWE-hard at `zeroSlotProb S`**: the class of the tests `B_x`
(`observationTest`, for every oracle `G`) satisfies `Lattice.MLWEHard` at `zeroSlotProb S`. -/
theorem mlweHard_observationTests (S : PMF (RqVec p.l × RqVec p.k)) :
    Lattice.MLWEHard S
      {f | ∃ (G : ChallengeOracle p) (x : BucketVec p × CommitHashBytes p),
        f = observationTest p (oraclePrims G) x}
      (zeroSlotProb S) := by
  rintro f ⟨G, x, rfl⟩ -
  exact mlweAdvantage_observationTest_le p S G x

omit [NeZero (bucketCount p)] [Nonempty (MaskBox p)] in
/-- `B_typ` has MLWE advantage at most `zeroSlotProb S`. -/
theorem mlweAdvantage_atypicalTest_le (S : PMF (RqVec p.l × RqVec p.k))
    (atyp : RqVec p.k → Prop) [DecidablePred atyp] :
    mlweAdvantage S (atypicalTest p atyp) ≤ zeroSlotProb S :=
  mlweAdvantage_le_zeroSlotProb S _ (atypicalTest p atyp 0)
    (fun _ _ => rfl) fun t => atypicalTest_mem_Icc p atyp 0 t

omit [Nonempty (MaskBox p)] in
/-- `B_g` has MLWE advantage at most `zeroSlotProb S`. -/
theorem mlweAdvantage_oracleStandinTest_le (hp : p.isApproved) (S : PMF (RqVec p.l × RqVec p.k)) :
    mlweAdvantage S (oracleStandinTest p) ≤ zeroSlotProb S := by
  have := challengeBall_nonempty (tau_le_ringDegree hp)
  exact mlweAdvantage_le_zeroSlotProb S _ (oracleStandinTest p 0) (fun _ _ => rfl) fun t =>
    expect_mem_Icc (fun G : ChallengeOracle p => standinTest p (oraclePrims G) (standinCommitLaw G) 0 t)
      fun G => standinTest_mem_Icc p (oraclePrims G) _ 0 t

end Tests

/-! ### Result 3 without MLWE -/

section Instances

/-- **Result 3 at ML-DSA-65 without MLWE.** In the game where `SampleInBall` and `ExpandA` are
random oracles and the device secret has a law `S` on `η`-bounded secrets (the ExpandS law of a
uniform seed, `deviceSecretLaw`, is one), for every joint law `R` of the oracle `G` and the
simulated `(w₁, c̃)` that does not depend on the device key,
`Pr_real[g = 1] - Pr_R[g = 1] ≥ oracleEdgeHybridAdv - Pr[E]/(2·8193²) - 3·zeroSlotProb S -
(2^-60 + 2^-56)`.

What is assumed: `oracleEdgeHybridAdv` is measured outside Lean (`edge_test.cc`), and nothing
about its size is proved here; nor is the size of `zeroSlotProb S`. The efficiency of the tests is
not formalized. -/
theorem edgeTest_real_sub_simulator_ge_mldsa65_statistical (S : PMF (RqVec mldsa65.l × RqVec mldsa65.k))
    (hS : ∀ s, S s ≠ 0 → polyVecBounded s.1 mldsa65.eta ∧ polyVecBounded s.2 mldsa65.eta)
    (R : PMF (ChallengeOracle mldsa65 × (BucketVec mldsa65 × CommitHashBytes mldsa65))) :
    oracleEdgeHybridAdv mldsa65 - edgeEventProb mldsa65 / (2 * 8193 ^ 2) - 3 * zeroSlotProb S -
        (1 / 2 ^ 60 + 1 / 2 ^ 56) ≤
      realKeyEdgeAcceptProb S realPresentationLaw - simulatorEdgeAcceptProb S R := by
  have hp : mldsa65.isApproved := Or.inr (Or.inl rfl)
  have h := oracleEdgeHybridAdv_sub_le_realKeyEdgeAdvantage mldsa65 hp S
    (mlweHard_observationTests mldsa65 S) (fun G x => ⟨G, x, rfl⟩)
    (sum_expect_tvDist_standin_le_mldsa65 S hS secretKeyOfPair (fun _ => rfl) (fun _ => rfl)
      realPresentationLaw isRealCommitLaw_realPresentationLaw standinCommitLaw
      isStandinCommitLaw_standinCommitLaw) R
  have h1 := mlweAdvantage_oracleStandinTest_le mldsa65 hp S
  have h2 := mlweAdvantage_atypicalTest_le mldsa65 S (Atypical (9 / 20 * (1536 * 4096 ^ 2)))
  linarith

/-- **Result 3 at ML-DSA-87 without MLWE**: as `edgeTest_real_sub_simulator_ge_mldsa65_statistical`,
with the stand-in error `2^-100 + 2^-100`.

What is assumed: `oracleEdgeHybridAdv` is measured outside Lean (`edge_test.cc`), and nothing
about its size is proved here; nor is the size of `zeroSlotProb S`. The efficiency of the tests is
not formalized. -/
theorem edgeTest_real_sub_simulator_ge_mldsa87_statistical (S : PMF (RqVec mldsa87.l × RqVec mldsa87.k))
    (hS : ∀ s, S s ≠ 0 → polyVecBounded s.1 mldsa87.eta ∧ polyVecBounded s.2 mldsa87.eta)
    (R : PMF (ChallengeOracle mldsa87 × (BucketVec mldsa87 × CommitHashBytes mldsa87))) :
    oracleEdgeHybridAdv mldsa87 - edgeEventProb mldsa87 / (2 * 8193 ^ 2) - 3 * zeroSlotProb S -
        (1 / 2 ^ 100 + 1 / 2 ^ 100) ≤
      realKeyEdgeAcceptProb S realPresentationLaw - simulatorEdgeAcceptProb S R := by
  have hp : mldsa87.isApproved := Or.inr (Or.inr rfl)
  have h := oracleEdgeHybridAdv_sub_le_realKeyEdgeAdvantage mldsa87 hp S
    (mlweHard_observationTests mldsa87 S) (fun G x => ⟨G, x, rfl⟩)
    (sum_expect_tvDist_standin_le_mldsa87 S hS secretKeyOfPair (fun _ => rfl) (fun _ => rfl)
      realPresentationLaw isRealCommitLaw_realPresentationLaw standinCommitLaw
      isStandinCommitLaw_standinCommitLaw) R
  have h1 := mlweAdvantage_oracleStandinTest_le mldsa87 hp S
  have h2 := mlweAdvantage_atypicalTest_le mldsa87 S (Atypical (1 / 2 * (2048 * 4096 ^ 2)))
  linarith

/-- **Result 3 at ML-DSA-44 without MLWE**: in the game where `ExpandS` is a random oracle as well
(`oracleSecretLaw`), with stand-in error `2^-95` and the MLWE advantages of `B_g` and `B_x`
replaced by `zeroSlotProb`.

What is assumed: `oracleEdgeHybridAdv` is measured outside Lean (`edge_test.cc`), and nothing
about its size is proved here; nor is the size of `zeroSlotProb (oracleSecretLaw _)`. The
efficiency of the tests is not formalized. -/
theorem edgeTest_real_sub_simulator_ge_mldsa44_statistical
    (R : PMF (ChallengeOracle _root_.MLDSA.mldsa44 ×
      (BucketVec _root_.MLDSA.mldsa44 × CommitHashBytes _root_.MLDSA.mldsa44))) :
    oracleEdgeHybridAdv _root_.MLDSA.mldsa44 - edgeEventProb _root_.MLDSA.mldsa44 / (2 * 8193 ^ 2) -
        2 * zeroSlotProb (oracleSecretLaw _root_.MLDSA.mldsa44) - 1 / 2 ^ 95 ≤
      realKeyEdgeAcceptProb (oracleSecretLaw _root_.MLDSA.mldsa44) realPresentationLaw -
        simulatorEdgeAcceptProb (oracleSecretLaw _root_.MLDSA.mldsa44) R := by
  have h := edgeTest_real_sub_simulator_ge_mldsa44
    (mlweHard_observationTests _root_.MLDSA.mldsa44 _) (fun G x => ⟨G, x, rfl⟩) R
  have h1 := mlweAdvantage_oracleStandinTest_le _root_.MLDSA.mldsa44 isApproved_mldsa44
    (oracleSecretLaw _root_.MLDSA.mldsa44)
  linarith

end Instances

/-! ### The refutation's headline theorems

The generic refutation (`oracleEdgeHybridAdv_sub_le_realKeyEdgeAdvantage`) and the stand-in's
challenge advantage (`challengeAdvantage_standin_eq`) are tagged here, so that the statement
closure and the axiom audit of `scripts/check.sh` cover them. The per-parameter-set copies and the
generic probability lemmas are not tagged. -/

attribute [headline] challengeAdvantage_standin_eq oracleEdgeHybridAdv_sub_le_realKeyEdgeAdvantage

end GordieHowe.MLDSA.Regularity
