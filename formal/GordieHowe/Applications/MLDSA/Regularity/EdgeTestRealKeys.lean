-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA.Regularity.StandinError44
public import GordieHowe.Applications.MLDSA.Signing.EdgeTest

@[expose] public section

/-!
# The edge test against real keys and the real signer

This file composes the three ingredients of result 3 (`analysis/nowhereman/README.md`,
"Result 3") into one bound at ML-DSA-44, ML-DSA-65 and ML-DSA-87.

**The game.** `SampleInBall` is a random oracle `G : CommitHashBytes → B_τ` (`ChallengeOracle`,
`oraclePrims G`), and `ExpandA` is a random oracle, so `Â` is uniform and independent of the
secret. The secret `(s₁, s₂)` has a law `S`; at ML-DSA-65 and ML-DSA-87 it is the ExpandS law of a
uniform key-generation seed (`deviceSecretLaw`, FIPS 204 Algorithm 6), and at ML-DSA-44 the law of
a uniform box secret, with `ExpandS` a random oracle as well (`oracleSecretLaw`). The key is `t = Â s₁ + s₂`, and
the adversary sees `t₁`. A real presentation `(w₁, c̃)` follows the law of the idealized FIPS 204
signer (`realPresentationLaw`, the accepted pair of `acceptedCommitLawOf`; at the concrete
primitives this is `acceptedCommitLaw`, `acceptedCommitLaw_eq_acceptedCommitLawOf`). A simulated
presentation and the oracle `G` follow a joint law `R` that does not depend on the key
(`simulatorEdgeAcceptProb`): a simulator may program `SampleInBall`. A uniform `G` with a
presentation `x ← Q G` is the case `R = oracleThen Q`. `realKeyEdgeAcceptProb` is the
probability that the edge test outputs `1` on real presentations, averaged over `(s₁, s₂) ← S`,
`Â` and a uniform `G`. `ExpandA` is not programmed: `Â` is uniform in both worlds.

**Random-oracle conventions.** The adversary here receives `t₁` from the game and makes no
random-oracle query that depends on the device secret. Result 3 carries over to the paper's game
Unlink-1 (ePrint 2026/2472, Fig. 3) only under a convention in which the simulator does not see
the adversary's random-oracle queries. In Unlink-1 the adversary chooses the key-generation coins
`ρ_se` and must supply a credential with `VfCred(ipk, cred, dpk, a) = 1`, so it needs `dpk`. It
obtains `dpk` by running key generation on `ρ_se`, which queries `H(ξ ‖ k ‖ l)` at the seed
`ξ = ρ_se`. A simulator that sees that query learns the device key and can sign honestly, and
then no test separates it from the real signer.

**The laws.**
* `toReal_acceptedCommitLawOf`, `isRealCommitLaw_realPresentationLaw`: the real law is the
  normalized real accepted mass `realMass` whenever that mass is positive. Where it is zero the
  signer never accepts; `IsRealCommitLaw` and the distance bound of `StandinError.lean` need
  nothing there, so no positivity hypothesis on the key remains.
* `standinCommitLaw`: the normalized stand-in weight `t0Weight` (density proportional to the
  stand-in score against the uniform law, as in `edge_test.cc`).
  `isStandinCommitLaw_standinCommitLaw`: it is a stand-in commitment law. When `τ · 2^12 < γ₂`
  (true at ML-DSA-65 and ML-DSA-87) its total weight is positive for every `t₀` with
  `‖t₀‖∞ ≤ 2^12` (`sum_t0Weight_pos`); at ML-DSA-44 it can vanish.

**The composition.**
* `PMF.abs_sum_toReal_mul_sub_le_tvDist`: a `[0, 1]`-valued test accepts with probabilities that
  differ by at most the total variation distance of the two laws.
* `simulatorEdgeAcceptProb_le`, `le_realKeyEdgeAcceptProb`: the simulator side and the real side.
* `oracleEdgeHybridAdv_sub_le_realKeyEdgeAdvantage`: for every key-independent joint law `R`,
  `Pr_real[g = 1] - Pr_R[g = 1] ≥ oracleEdgeHybridAdv - Pr[E]/(2·8193²) - Adv^MLWE_S(B_g) - ε - δ`,
  with `ε` bounding `Adv^MLWE_S(B_x)` for every oracle and observation, and `δ` bounding the
  averaged distance between the real and the stand-in laws.
* `edgeTest_real_sub_simulator_ge_mldsa65`, `_mldsa87`: the same with `δ` the stand-in error
  of `sum_expect_tvDist_standin_le_mldsa65` / `_mldsa87`.
* `edgeTest_real_sub_simulator_ge_mldsa44`: the same with `S = oracleSecretLaw` and `δ = 2^-95`,
  the stand-in error of `sum_expect_tvDist_standin_le_mldsa44`, which has no MLWE term.

**What is assumed and not formalized.** `oracleEdgeHybridAdv` is measured outside Lean
(`edge_test.cc`, with the SHAKE-based `SampleInBall` standing in for the oracle); this file
proves nothing about its size. The MLWE advantages of `B_g` (`oracleStandinTest`), `B_x`
(`observationTest`) and `B_typ` (`atypicalTest`) enter as terms or hypotheses: MLWE is an
assumption. The efficiency of these tests is not formalized. `Pr[E]` (`edgeEventProb`) is not
evaluated here.
-/

open Finset Real
open scoped BigOperators ENNReal

namespace GordieHowe.MLDSA.Regularity

open _root_.MLDSA _root_.MLDSA.Concrete GordieHowe.MLDSA
open LatticeCrypto TransformOps
open PMF (tvDist tvDist_le_one)

/-! ### Bounded tests and total variation -/

/-- **A bounded test separates two laws by at most their distance**: for `f` with values in
`[0, 1]`, `|𝔼_P f - 𝔼_Q f| ≤ tvDist P Q`. -/
theorem PMF.abs_sum_toReal_mul_sub_le_tvDist {X : Type*} [Fintype X] (P Q : PMF X) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    |∑ x, (P x).toReal * f x - ∑ x, (Q x).toReal * f x| ≤ tvDist P Q := by
  have heq : ∑ x, (P x).toReal * f x - ∑ x, (Q x).toReal * f x =
      ∑ x, ((P x).toReal - (Q x).toReal) * (f x - 1 / 2) := by
    have hP := PMF.sum_toReal_eq_one P
    have hQ := PMF.sum_toReal_eq_one Q
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP, hQ]
    ring
  rw [heq, PMF.tvDist_eq_sum, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  have h : |f x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [(hf x).1], by linarith [(hf x).2]⟩
  calc |(P x).toReal - (Q x).toReal| * |f x - 1 / 2|
      ≤ |(P x).toReal - (Q x).toReal| * (1 / 2) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |(P x).toReal - (Q x).toReal| / 2 := by ring

attribute [local instance] concreteNTTRingOps

/-! ### The real presentation law -/

section RealLaw

variable {p : Params} [NeZero (bucketCount p)] [Nonempty (MaskBox p)]
  (prims : Primitives p) (sk : SecretKey p) (aHat : TqMatrix p.k p.l)

/-- **The accepted commitment law** of the idealized FIPS 204 signer with primitives `prims`, key
`sk` and matrix `Â`: the pair `(w1, c̃) = (HighBits(Â·y), c̃)` of the first accepted attempt
(`y` uniform on the mask box, `c̃` a fresh uniform hash). If the attempt never accepts the signer
outputs nothing, and this definition falls back to the uniform law. `acceptedCommitLaw` is its
instance at the device key (`acceptedCommitLaw_eq_acceptedCommitLawOf`). -/
noncomputable def acceptedCommitLawOf : PMF (BucketVec p × CommitHashBytes p) :=
  if h : PMF.acceptProb (maskUniform p) (attemptAccept prims sk aHat) = 0 then
    PMF.uniformOfFintype _
  else
    (PMF.condSome (PMF.rejectionAttempt (maskUniform p) (attemptAccept prims sk aHat))
      (PMF.rejectionAttempt_apply_none_ne_one h)).map fun yc => (realBuckets aHat yc.1, yc.2)

/-- The accepted commitment law of the device key is `acceptedCommitLawOf` at the concrete
primitives, the device key and its matrix. -/
theorem acceptedCommitLaw_eq_acceptedCommitLawOf (seed : Bytes 32) :
    acceptedCommitLaw p seed =
      acceptedCommitLawOf (Spec.concretePrimitivesKeyGen p) (deviceKey p seed)
        (deviceMatrix p seed) :=
  rfl

/-- **The real accepted mass sums to `|C|` times the acceptance probability.** -/
theorem sum_realMass_eq :
    ∑ vc : BucketVec p × CommitHashBytes p, realMass prims sk aHat vc.1 vc.2 =
      (Fintype.card (CommitHashBytes p) : ℝ≥0∞) *
        PMF.acceptProb (maskUniform p) (attemptAccept prims sk aHat) := by
  classical
  have hC0 : (Fintype.card (CommitHashBytes p) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hCt : (Fintype.card (CommitHashBytes p) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [PMF.acceptProb, Finset.mul_sum]
  have hterm : ∀ c, (Fintype.card (CommitHashBytes p) : ℝ≥0∞) *
      (PMF.acceptProbAt (maskUniform p) (attemptAccept prims sk aHat) c *
        (Fintype.card (CommitHashBytes p) : ℝ≥0∞)⁻¹) =
      PMF.acceptProbAt (maskUniform p) (attemptAccept prims sk aHat) c := fun c => by
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel hC0 hCt, mul_one]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [realMass, PMF.signerMass, PMF.acceptProbAt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [ite_and]
  rw [Finset.sum_ite_eq]
  simp

/-- **The accepted commitment law has density proportional to the real accepted mass**:
`realMass v c̃ · |C|⁻¹ / ᾱ` when the acceptance probability `ᾱ` is positive. -/
theorem acceptedCommitLawOf_apply
    (h : PMF.acceptProb (maskUniform p) (attemptAccept prims sk aHat) ≠ 0)
    (vc : BucketVec p × CommitHashBytes p) :
    acceptedCommitLawOf prims sk aHat vc =
      realMass prims sk aHat vc.1 vc.2 * (Fintype.card (CommitHashBytes p) : ℝ≥0∞)⁻¹ /
        PMF.acceptProb (maskUniform p) (attemptAccept prims sk aHat) := by
  classical
  obtain ⟨v, c⟩ := vc
  rw [acceptedCommitLawOf, dite_eq_right_of_eq_false (eq_false h), PMF.map_apply, tsum_fintype,
    Fintype.sum_prod_type]
  simp_rw [PMF.condSome_rejectionAttempt_apply h, Prod.mk.injEq]
  simp only [realMass, PMF.signerMass, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single c (fun c' _ hc' => by simp [Ne.symm hc']) (by simp)]
  by_cases hv : v = realBuckets aHat y
  · subst hv
    by_cases ha : attemptAccept prims sk aHat y c = true <;> simp [ha]
  · simp [hv, Ne.symm hv]

/-- **The real law is the normalized real accepted mass**, whenever that mass is positive. -/
theorem toReal_acceptedCommitLawOf
    (hpos : 0 < ∑ vc' : BucketVec p × CommitHashBytes p,
      (realMass prims sk aHat vc'.1 vc'.2).toReal)
    (vc : BucketVec p × CommitHashBytes p) :
    (acceptedCommitLawOf prims sk aHat vc).toReal =
      (realMass prims sk aHat vc.1 vc.2).toReal /
        ∑ vc' : BucketVec p × CommitHashBytes p, (realMass prims sk aHat vc'.1 vc'.2).toReal := by
  have hfin : ∀ vc' : BucketVec p × CommitHashBytes p,
      realMass prims sk aHat vc'.1 vc'.2 ≠ ⊤ := fun vc' =>
    ENNReal.sum_ne_top.2 fun y _ => by split_ifs <;> simp [PMF.apply_ne_top]
  have hsum : ∑ vc' : BucketVec p × CommitHashBytes p,
      (realMass prims sk aHat vc'.1 vc'.2).toReal =
      (Fintype.card (CommitHashBytes p) : ℝ) *
        (PMF.acceptProb (maskUniform p) (attemptAccept prims sk aHat)).toReal := by
    rw [← ENNReal.toReal_sum fun vc' _ => hfin vc', sum_realMass_eq, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  have h : PMF.acceptProb (maskUniform p) (attemptAccept prims sk aHat) ≠ 0 := fun h0 => by
    rw [hsum, h0, ENNReal.toReal_zero, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hC : (0 : ℝ) < Fintype.card (CommitHashBytes p) := by exact_mod_cast Fintype.card_pos
  have hA : 0 < (PMF.acceptProb (maskUniform p) (attemptAccept prims sk aHat)).toReal := by
    rw [hsum] at hpos
    exact pos_of_mul_pos_right hpos hC.le
  rw [acceptedCommitLawOf_apply prims sk aHat h, hsum, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  field_simp

/-- **The device key with secret `(s₁, s₂)`.** The idealized signer reads only `s₁`, `s₂` and
`t₀` (`signAccept`), and the regularity key `matrixKey` recomputes `t₀` from `Â s₁ + s₂`; the
seeds `ρ`, `K` and `tr` are placeholders. -/
def secretKeyOfPair (s : RqVec p.l × RqVec p.k) : SecretKey p :=
  ⟨default, default, default, s.1, s.2, 0⟩

/-- **The real presentation law** in the random-oracle game: the accepted `(w₁, c̃)` of the
idealized signer with `SampleInBall = G`, under the key with secret `s` and `t₀` from
`t = Â s₁ + s₂`. -/
noncomputable def realPresentationLaw (s : RqVec p.l × RqVec p.k)
    (G : CommitHashBytes p → ChallengeBall p.tau) (aHat : TqMatrix p.k p.l) :
    PMF (BucketVec p × CommitHashBytes p) :=
  acceptedCommitLawOf (oraclePrims G) (matrixKey (secretKeyOfPair s) aHat) aHat

/-- The real presentation law is a real commitment law in the sense of `IsRealCommitLaw`. -/
theorem isRealCommitLaw_realPresentationLaw (s : RqVec p.l × RqVec p.k) :
    IsRealCommitLaw (secretKeyOfPair s) (realPresentationLaw s) :=
  fun _ _ hpos vc => toReal_acceptedCommitLawOf _ _ _ hpos vc

end RealLaw

/-! ### The stand-in law -/

section StandinLaw

variable {p : Params} [NeZero (bucketCount p)]

/-- **The random oracle `SampleInBall`**: a function from commitment hashes onto the challenge
set `B_τ`. -/
abbrev ChallengeOracle (p : Params) : Type := CommitHashBytes p → ChallengeBall p.tau

/-- **The stand-in commitment law** of `t₀` with `SampleInBall = G`: density proportional to the
stand-in weight `t0Weight` (the acceptance weight of the ct₀ and hint checks, `standinScore`)
against the uniform law on `(w₁, c̃)`. If the total weight is zero this definition falls back to
the uniform law. -/
noncomputable def standinCommitLaw (G : ChallengeOracle p) (t0 : RqVec p.k) :
    PMF (BucketVec p × CommitHashBytes p) :=
  if h : ∑ vc, (t0Weight (oraclePrims G) t0 vc : ℝ≥0∞) = 0 then PMF.uniformOfFintype _ else
    PMF.ofFintype
      (fun vc => (t0Weight (oraclePrims G) t0 vc : ℝ≥0∞) /
        ∑ vc', (t0Weight (oraclePrims G) t0 vc' : ℝ≥0∞))
      (by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact ENNReal.mul_inv_cancel h
          (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.nnratCast_ne_top _))

/-- **The stand-in weight has positive total** when the ct₀ check always passes:
for `τ · 2^12 < γ₂` and `‖t₀‖∞ ≤ 2^12`, every challenge `c ∈ B_τ` gives `‖c t₀‖∞ < γ₂`, so every
acceptance weight is positive (`acceptWeight_pos`). -/
theorem sum_t0Weight_pos (hp : p.isApproved) (hγ : p.tau * 4096 < p.gamma2)
    (G : ChallengeOracle p) (t0 : RqVec p.k) (ht0 : polyVecNorm t0 ≤ 4096) :
    0 < ∑ vc, (t0Weight (oraclePrims G) t0 vc : ℝ≥0∞).toReal := by
  have hsp := SigningParams.of_isApproved hp
  have := concreteNTTRingLaws
  obtain ⟨c0⟩ : Nonempty (CommitHashBytes p) := inferInstance
  obtain ⟨v0⟩ : Nonempty (BucketVec p) := inferInstance
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun vc _ => ENNReal.toReal_nonneg)
    (Finset.mem_univ (v0, c0)))
  rw [coe_t0Weight, ENNReal.toReal_ofReal (acceptWeight_nonneg hsp.beta_lt_gamma2 _ _ _)]
  refine acceptWeight_pos hsp.beta_lt_gamma2 _ (fun x => ?_) _
  have hn := norm_challenge_coeffScalarVecMul_le concreteNTTRingOps (G c0).1 t0 (G c0).2.1
    (G c0).2.2.le ht0
  have h := GordieHowe.MLDSA44.natAbs_centeredRepr_le_polyVecNorm ((G c0).1 • t0) x.1 x.2
  have h' : (centeredCoeffs ((G c0).1 • t0) x).natAbs < p.gamma2 := (h.trans hn).trans_lt hγ
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h'

/-- **The stand-in law is a stand-in commitment law.** -/
theorem isStandinCommitLaw_standinCommitLaw : IsStandinCommitLaw (standinCommitLaw (p := p)) := by
  intro G t0 _ hpos vc
  have hfin : ∀ vc' : BucketVec p × CommitHashBytes p,
      (t0Weight (oraclePrims G) t0 vc' : ℝ≥0∞) ≠ ⊤ :=
    fun _ => ENNReal.nnratCast_ne_top _
  rw [← ENNReal.toReal_sum fun vc' _ => hfin vc'] at hpos
  have h : ∑ vc', (t0Weight (oraclePrims G) t0 vc' : ℝ≥0∞) ≠ 0 := fun h0 => by
    rw [h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  rw [standinCommitLaw, dite_eq_right_of_eq_false (eq_false h), PMF.ofFintype_apply,
    ENNReal.toReal_div,
    ENNReal.toReal_sum fun vc' _ => hfin vc']

end StandinLaw

/-! ### Averages over the game -/

section Averages

variable {p : Params}

/-- **The average over the game** of a quantity `F s Â G`: `(s₁, s₂) ← S`, `Â` uniform (`ExpandA`
a random oracle) and `G` uniform (`SampleInBall` a random oracle). -/
noncomputable def realKeyMean (S : PMF (RqVec p.l × RqVec p.k))
    (F : RqVec p.l × RqVec p.k → TqMatrix p.k p.l → ChallengeOracle p → ℝ) : ℝ :=
  ∑ s, (S s).toReal * 𝔼 aHat : TqMatrix p.k p.l, 𝔼 G : ChallengeOracle p, F s aHat G

/-- **The acceptance probability of the edge test with real keys**: `Pr[g(t₁, x) = 1]` for
`(s₁, s₂) ← S`, `Â` and `G` uniform, `t = Â s₁ + s₂` and the presentation `x` drawn from
`obs s G Â`, with `c = G(c̃)` in the test. -/
noncomputable def realKeyEdgeAcceptProb (S : PMF (RqVec p.l × RqVec p.k))
    (obs : RqVec p.l × RqVec p.k → ChallengeOracle p → TqMatrix p.k p.l →
      PMF (BucketVec p × CommitHashBytes p)) : ℝ :=
  realKeyMean S fun s aHat G =>
    ∑ x, (obs s G aHat x).toReal * edgeTestOutput p (oraclePrims G) (t1Of p (aHat * s.1 + s.2)) x

/-- **The acceptance probability of the edge test against a simulator that controls the oracle**:
`Pr[g(t₁, x) = 1]` for `(s₁, s₂) ← S`, `Â` uniform, `t = Â s₁ + s₂`, and the pair `(G, x)` of the
`SampleInBall` oracle and the presentation drawn from a joint law `R` that does not depend on the
key, with `c = G(c̃)` in the test. A simulator in the programmable random-oracle model chooses `G`
together with `x`; `G` uniform and `x ← Q G` is the case `oracleThen Q`. -/
noncomputable def simulatorEdgeAcceptProb (S : PMF (RqVec p.l × RqVec p.k))
    (R : PMF (ChallengeOracle p × (BucketVec p × CommitHashBytes p))) : ℝ :=
  ∑ s, (S s).toReal * 𝔼 aHat : TqMatrix p.k p.l,
    ∑ Gx, (R Gx).toReal * edgeTestOutput p (oraclePrims Gx.1) (t1Of p (aHat * s.1 + s.2)) Gx.2

/-- The joint law of a uniform oracle `G` and a presentation `x ← Q G`. -/
noncomputable def oracleThen [Nonempty (ChallengeOracle p)]
    (Q : ChallengeOracle p → PMF (BucketVec p × CommitHashBytes p)) :
    PMF (ChallengeOracle p × (BucketVec p × CommitHashBytes p)) :=
  (PMF.uniformOfFintype (ChallengeOracle p)).bind fun G => (Q G).map fun x => (G, x)

/-- A uniform average is the sum against the uniform law. -/
theorem expect_eq_sum_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    𝔼 a, g a = ∑ a, (PMF.uniformOfFintype α a).toReal * g a := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.toReal_uniformOfFintype_apply]
  ring

/-- The game average is linear. -/
theorem realKeyMean_sub (S : PMF (RqVec p.l × RqVec p.k))
    (F H : RqVec p.l × RqVec p.k → TqMatrix p.k p.l → ChallengeOracle p → ℝ) :
    realKeyMean S (fun s aHat G => F s aHat G - H s aHat G) =
      realKeyMean S F - realKeyMean S H := by
  simp only [realKeyMean, Finset.expect_sub_distrib, mul_sub, Finset.sum_sub_distrib]

/-- The game average is monotone. -/
theorem realKeyMean_mono (S : PMF (RqVec p.l × RqVec p.k))
    {F H : RqVec p.l × RqVec p.k → TqMatrix p.k p.l → ChallengeOracle p → ℝ}
    (h : ∀ s aHat G, F s aHat G ≤ H s aHat G) : realKeyMean S F ≤ realKeyMean S H :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (Finset.expect_le_expect fun aHat _ => Finset.expect_le_expect fun G _ => h s aHat G)
    ENNReal.toReal_nonneg

/-- **A test that reads `(Â, t)`, averaged over the game**, is the oracle average of its real
MLWE means. -/
theorem realKeyMean_eq_expect_mlweRealMean (S : PMF (RqVec p.l × RqVec p.k))
    (f : ChallengeOracle p → TqMatrix p.k p.l → RqVec p.k → ℝ) :
    realKeyMean S (fun s aHat G => f G aHat (aHat * s.1 + s.2)) =
      𝔼 G : ChallengeOracle p, mlweRealMean S (f G) := by
  simp only [realKeyMean, mlweRealMean, Lattice.mlweRealMean,
    expect_eq_sum_uniformOfFintype (α := TqMatrix p.k p.l),
    Finset.expect_sum_comm, ← Finset.mul_expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun aHat _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The real MLWE mean commutes with an average over the oracle. -/
theorem mlweRealMean_expect (S : PMF (RqVec p.l × RqVec p.k))
    (f : ChallengeOracle p → TqMatrix p.k p.l → RqVec p.k → ℝ) :
    mlweRealMean S (fun aHat t => 𝔼 G : ChallengeOracle p, f G aHat t) =
      𝔼 G : ChallengeOracle p, mlweRealMean S (f G) := by
  simp only [mlweRealMean, Lattice.mlweRealMean, Finset.mul_expect, Finset.expect_sum_comm]

/-- The uniform MLWE mean commutes with an average over the oracle. -/
theorem mlweUniformMean_expect (f : ChallengeOracle p → TqMatrix p.k p.l → RqVec p.k → ℝ) :
    mlweUniformMean (fun aHat t => 𝔼 G : ChallengeOracle p, f G aHat t) =
      𝔼 G : ChallengeOracle p, mlweUniformMean (f G) := by
  simp only [mlweUniformMean, Lattice.mlweUniformMean, Finset.mul_expect,
    Finset.expect_sum_comm]

/-- **The simulator's acceptance probability is an average of fixed-presentation tests**: under
the joint law `R` of `(G, x)`, it is the `R`-average of the real MLWE means of `B_x`
(`observationTest`) at the oracle `G`. -/
theorem simulatorEdgeAcceptProb_eq (S : PMF (RqVec p.l × RqVec p.k))
    (R : PMF (ChallengeOracle p × (BucketVec p × CommitHashBytes p))) :
    simulatorEdgeAcceptProb S R =
      ∑ Gx, (R Gx).toReal * mlweRealMean S (observationTest p (oraclePrims Gx.1) Gx.2) := by
  simp only [simulatorEdgeAcceptProb, mlweRealMean, Lattice.mlweRealMean, observationTest,
    expect_eq_sum_uniformOfFintype (α := TqMatrix p.k p.l), Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Gx _ => Finset.sum_congr rfl fun A _ =>
    Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The joint law `oracleThen Q` gives the pair `(G, x)` the mass `|G|⁻¹ · Q G x`. -/
theorem oracleThen_apply [Nonempty (ChallengeOracle p)]
    (Q : ChallengeOracle p → PMF (BucketVec p × CommitHashBytes p))
    (G : ChallengeOracle p) (x : BucketVec p × CommitHashBytes p) :
    oracleThen Q (G, x) = PMF.uniformOfFintype (ChallengeOracle p) G * Q G x := by
  classical
  rw [oracleThen, PMF.bind_apply, tsum_fintype,
    Finset.sum_eq_single G _ fun h => absurd (Finset.mem_univ G) h]
  · congr 1
    rw [PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single x _ fun h => absurd (Finset.mem_univ x) h, if_pos rfl]
    intro x' _ hx'
    exact if_neg fun h => hx' (Prod.ext_iff.1 h).2.symm
  · intro G' _ hG'
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero, mul_zero]
    intro x' _
    exact if_neg fun h => hG' (Prod.ext_iff.1 h).1.symm

/-- **A uniform oracle and `x ← Q G` is a joint law**: the acceptance probability against `Q`
with a uniform oracle is `simulatorEdgeAcceptProb` at `oracleThen Q`. -/
theorem realKeyEdgeAcceptProb_eq_simulatorEdgeAcceptProb [Nonempty (ChallengeOracle p)]
    (S : PMF (RqVec p.l × RqVec p.k))
    (Q : ChallengeOracle p → PMF (BucketVec p × CommitHashBytes p)) :
    realKeyEdgeAcceptProb S (fun _ G _ => Q G) = simulatorEdgeAcceptProb S (oracleThen Q) := by
  simp only [realKeyEdgeAcceptProb, realKeyMean, simulatorEdgeAcceptProb]
  refine Finset.sum_congr rfl fun s _ => congrArg _ (Finset.expect_congr rfl fun A _ => ?_)
  rw [expect_eq_sum_uniformOfFintype]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun G _ => ?_
  simp only [oracleThen_apply, ENNReal.toReal_mul, Finset.mul_sum, mul_assoc]

end Averages

/-! ### The composition -/

section Compose

variable (p : Params) [NeZero (bucketCount p)] [Nonempty (MaskBox p)]

/-- **The hybrid advantage of the edge test in the random-oracle game**: `edgeHybridAdv` with
`SampleInBall = G` and presentations from the stand-in law, averaged over `G`. This is the
quantity `edge_test.cc` measures (with the SHAKE-based `SampleInBall` in place of the oracle);
its size is not proved here. -/
noncomputable def oracleEdgeHybridAdv : ℝ :=
  𝔼 G : ChallengeOracle p, edgeHybridAdv p (oraclePrims G) (standinCommitLaw G)

/-- **`B_g` in the random-oracle game**: on an MLWE instance `(Â, t)`, draw the oracle `G`,
sample a presentation from the stand-in law of `t₀` and run the edge test on `t₁`. -/
noncomputable def oracleStandinTest : TqMatrix p.k p.l → RqVec p.k → ℝ :=
  fun aHat t => 𝔼 G : ChallengeOracle p, standinTest p (oraclePrims G) (standinCommitLaw G) aHat t

omit [NeZero (bucketCount p)] [Nonempty (MaskBox p)] in
/-- **The simulator side**: if decision MLWE is hard at `ε` for a class `𝒜` of tests
(`Lattice.MLWEHard`) that contains every fixed-observation test `B_x` (`observationTest`, for
every oracle `G`), then for every joint law `R` of the oracle and the presentation that does not
depend on the key, the edge test accepts with probability at most
`1/2 + Pr[E]/(2·8193²) + ε`. -/
theorem simulatorEdgeAcceptProb_le (S : PMF (RqVec p.l × RqVec p.k)) {ε : ℝ}
    {𝒜 : Set (TqMatrix p.k p.l → RqVec p.k → ℝ)} (hε : Lattice.MLWEHard S 𝒜 ε)
    (h𝒜 : ∀ (G : ChallengeOracle p) x, observationTest p (oraclePrims G) x ∈ 𝒜)
    (R : PMF (ChallengeOracle p × (BucketVec p × CommitHashBytes p))) :
    simulatorEdgeAcceptProb S R ≤ 1 / 2 + edgeEventProb p / (2 * 8193 ^ 2) + ε := by
  rw [simulatorEdgeAcceptProb_eq]
  have hx : ∀ Gx : ChallengeOracle p × (BucketVec p × CommitHashBytes p),
      mlweRealMean S (observationTest p (oraclePrims Gx.1) Gx.2) ≤
        1 / 2 + edgeEventProb p / (2 * 8193 ^ 2) + ε := fun Gx => by
    have h1 := abs_mlweRealMean_sub_mlweUniformMean_le S (observationTest p (oraclePrims Gx.1) Gx.2)
    have h2 := abs_sum_hybrid_edgeTestOutput_sub_half_le p (oraclePrims Gx.1) Gx.2
    rw [mlweUniformMean_observationTest] at h1
    linarith [le_abs_self (mlweRealMean S (observationTest p (oraclePrims Gx.1) Gx.2) -
        ∑ t, (hybridKeyLaw p t).toReal * edgeTestOutput p (oraclePrims Gx.1) (t1Of p t) Gx.2),
      le_abs_self (∑ t, (hybridKeyLaw p t).toReal *
        edgeTestOutput p (oraclePrims Gx.1) (t1Of p t) Gx.2 - 1 / 2),
      hε _ (h𝒜 Gx.1 Gx.2) fun A t => observationTest_mem_Icc p (oraclePrims Gx.1) Gx.2 A t]
  calc ∑ Gx, (R Gx).toReal * mlweRealMean S (observationTest p (oraclePrims Gx.1) Gx.2)
      ≤ ∑ Gx, (R Gx).toReal * (1 / 2 + edgeEventProb p / (2 * 8193 ^ 2) + ε) :=
        Finset.sum_le_sum fun Gx _ => mul_le_mul_of_nonneg_left (hx Gx) ENNReal.toReal_nonneg
    _ = 1 / 2 + edgeEventProb p / (2 * 8193 ^ 2) + ε := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- **The real side**: with real keys and the idealized signer, the edge test accepts with
probability at least `1/2 + oracleEdgeHybridAdv - Adv^MLWE_S(B_g) - δ`, where `δ` bounds the
averaged distance between the real presentation law and the stand-in law. -/
theorem le_realKeyEdgeAcceptProb (hp : p.isApproved) (S : PMF (RqVec p.l × RqVec p.k)) {δ : ℝ}
    (hδ : realKeyMean S (fun s aHat G => tvDist (realPresentationLaw s G aHat)
      (standinCommitLaw G (matrixKey (secretKeyOfPair s) aHat).t0)) ≤ δ) :
    1 / 2 + oracleEdgeHybridAdv p - mlweAdvantage S (oracleStandinTest p) - δ ≤
      realKeyEdgeAcceptProb S realPresentationLaw := by
  have := challengeBall_nonempty (tau_le_ringDegree hp)
  set Sd : ChallengeOracle p → TqMatrix p.k p.l → RqVec p.k → ℝ := fun G =>
    standinTest p (oraclePrims G) (standinCommitLaw G)
  -- The real law against the stand-in law, pointwise.
  have hpt : ∀ s aHat (G : ChallengeOracle p),
      Sd G aHat (aHat * s.1 + s.2) -
          tvDist (realPresentationLaw s G aHat)
            (standinCommitLaw G (matrixKey (secretKeyOfPair s) aHat).t0) ≤
        ∑ x, (realPresentationLaw s G aHat x).toReal *
            edgeTestOutput p (oraclePrims G) (t1Of p (aHat * s.1 + s.2)) x := fun s aHat G => by
    have h := PMF.abs_sum_toReal_mul_sub_le_tvDist (realPresentationLaw s G aHat)
      (standinCommitLaw G (matrixKey (secretKeyOfPair s) aHat).t0)
      (edgeTestOutput p (oraclePrims G) (t1Of p (aHat * s.1 + s.2)))
      (edgeTestOutput_mem_Icc p (oraclePrims G) _)
    have hSd : Sd G aHat (aHat * s.1 + s.2) =
        ∑ x, (standinCommitLaw G (matrixKey (secretKeyOfPair s) aHat).t0 x).toReal *
          edgeTestOutput p (oraclePrims G) (t1Of p (aHat * s.1 + s.2)) x := by
      simp only [Sd, standinTest, matrixKey_t0]
      rfl
    rw [hSd]
    linarith [neg_abs_le (∑ x, (realPresentationLaw s G aHat x).toReal *
        edgeTestOutput p (oraclePrims G) (t1Of p (aHat * s.1 + s.2)) x -
      ∑ x, (standinCommitLaw G (matrixKey (secretKeyOfPair s) aHat).t0 x).toReal *
        edgeTestOutput p (oraclePrims G) (t1Of p (aHat * s.1 + s.2)) x)]
  have hmono : realKeyMean S (fun s aHat G => Sd G aHat (aHat * s.1 + s.2)) -
      realKeyMean S (fun s aHat G => tvDist (realPresentationLaw s G aHat)
        (standinCommitLaw G (matrixKey (secretKeyOfPair s) aHat).t0)) ≤
      realKeyEdgeAcceptProb S realPresentationLaw := by
    rw [← realKeyMean_sub]
    exact realKeyMean_mono S hpt
  have hkey := realKeyMean_eq_expect_mlweRealMean S Sd
  rw [hkey, ← mlweRealMean_expect] at hmono
  -- The stand-in side: the MLWE hop on the oracle-averaged `B_g`.
  have hunif : mlweUniformMean (oracleStandinTest p) = 1 / 2 + oracleEdgeHybridAdv p := by
    unfold oracleStandinTest
    rw [mlweUniformMean_expect, oracleEdgeHybridAdv]
    simp_rw [mlweUniformMean_standinTest]
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  have hBg := abs_mlweRealMean_sub_mlweUniformMean_le S (oracleStandinTest p)
  rw [hunif] at hBg
  have hOS : mlweRealMean S (fun aHat t => 𝔼 G : ChallengeOracle p, Sd G aHat t) =
      mlweRealMean S (oracleStandinTest p) := rfl
  rw [hOS] at hmono
  linarith [neg_abs_le (mlweRealMean S (oracleStandinTest p) - (1 / 2 + oracleEdgeHybridAdv p))]

/-- **The edge test against every simulator, with real keys and the real signer.** In the
random-oracle game, let decision MLWE be hard at `ε` for a class `𝒜` of tests (`Lattice.MLWEHard`)
that contains every fixed-observation test `B_x` (`observationTest`, for every oracle `G`), and
let `δ` bound the averaged distance between the real presentation law and the stand-in law. Then
for every joint law `R` of the `SampleInBall` oracle and the simulated presentation that does not
depend on the key (a simulator may program `G`),
`Pr_real[g = 1] - Pr_R[g = 1] ≥
  oracleEdgeHybridAdv - Pr[E]/(2·8193²) - Adv^MLWE_S(B_g) - ε - δ`.
The real side uses the uniform oracle. A uniform `G` with `x ← Q G` is `R = oracleThen Q`
(`realKeyEdgeAcceptProb_eq_simulatorEdgeAcceptProb`). -/
theorem oracleEdgeHybridAdv_sub_le_realKeyEdgeAdvantage (hp : p.isApproved)
    (S : PMF (RqVec p.l × RqVec p.k)) {ε δ : ℝ}
    {𝒜 : Set (TqMatrix p.k p.l → RqVec p.k → ℝ)} (hε : Lattice.MLWEHard S 𝒜 ε)
    (h𝒜 : ∀ (G : ChallengeOracle p) x, observationTest p (oraclePrims G) x ∈ 𝒜)
    (hδ : realKeyMean S (fun s aHat G => tvDist (realPresentationLaw s G aHat)
      (standinCommitLaw G (matrixKey (secretKeyOfPair s) aHat).t0)) ≤ δ)
    (R : PMF (ChallengeOracle p × (BucketVec p × CommitHashBytes p))) :
    oracleEdgeHybridAdv p - edgeEventProb p / (2 * 8193 ^ 2) -
        mlweAdvantage S (oracleStandinTest p) - ε - δ ≤
      realKeyEdgeAcceptProb S realPresentationLaw - simulatorEdgeAcceptProb S R := by
  have h1 := le_realKeyEdgeAcceptProb p hp S hδ
  have h2 := simulatorEdgeAcceptProb_le p S hε h𝒜 R
  linarith

omit [NeZero (bucketCount p)] [Nonempty (MaskBox p)] in
/-- The device secret `(s₁, s₂)` lies in the `η`-box. -/
theorem deviceSecretLaw_bounded (hp : p.isApproved) (s : RqVec p.l × RqVec p.k)
    (hs : deviceSecretLaw p s ≠ 0) :
    polyVecBounded s.1 p.eta ∧ polyVecBounded s.2 p.eta := by
  obtain ⟨seed, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hs)
  exact ⟨Spec.keyGenFromSeed_s1_bounded hp seed, Spec.keyGenFromSeed_s2_bounded hp seed⟩

end Compose

/-! ### ML-DSA-65 and ML-DSA-87 -/

section Instances

/-- **Result 3 at ML-DSA-65: the edge test separates every key-independent simulator from the
real signer, with real keys.** In the game where `SampleInBall` and `ExpandA` are random oracles
and the device secret comes from ExpandS on a uniform seed (`deviceSecretLaw`), suppose decision
MLWE is hard at `ε` (`Lattice.MLWEHard`) for a class `𝒜` of tests that contains every
fixed-observation test `B_x`. Then for every joint law `R` of the
`SampleInBall` oracle `G` and the simulated `(w₁, c̃)` that does not depend on the device key,
`Pr_real[g = 1] - Pr_R[g = 1] ≥ oracleEdgeHybridAdv - Pr[E]/(2·8193²) - Adv^MLWE(B_g) - ε -
(2^-60 + Adv^MLWE(B_typ) + 2^-56)`, where `B_typ` tests `‖t₀‖₂² > (9/20) · 1536 · 2^24`.

What is assumed: `oracleEdgeHybridAdv` is measured outside Lean (`edge_test.cc`), and nothing
about its size is proved here; the MLWE advantages of `B_g`, `B_x` and `B_typ` are assumptions
(`ε` is a hypothesis, the others are terms of the bound); the efficiency of the tests is not
formalized. -/
theorem edgeTest_real_sub_simulator_ge_mldsa65 {ε : ℝ}
    {𝒜 : Set (TqMatrix mldsa65.k mldsa65.l → RqVec mldsa65.k → ℝ)}
    (hε : Lattice.MLWEHard (deviceSecretLaw mldsa65) 𝒜 ε)
    (h𝒜 : ∀ (G : ChallengeOracle mldsa65) x, observationTest mldsa65 (oraclePrims G) x ∈ 𝒜)
    (R : PMF (ChallengeOracle mldsa65 × (BucketVec mldsa65 × CommitHashBytes mldsa65))) :
    oracleEdgeHybridAdv mldsa65 - edgeEventProb mldsa65 / (2 * 8193 ^ 2) -
        mlweAdvantage (deviceSecretLaw mldsa65) (oracleStandinTest mldsa65) - ε -
        (1 / 2 ^ 60 + mlweAdvantage (deviceSecretLaw mldsa65)
          (atypicalTest mldsa65 (Atypical (9 / 20 * (1536 * 4096 ^ 2)))) + 1 / 2 ^ 56) ≤
      realKeyEdgeAcceptProb (deviceSecretLaw mldsa65) realPresentationLaw -
        simulatorEdgeAcceptProb (deviceSecretLaw mldsa65) R := by
  have hp : mldsa65.isApproved := Or.inr (Or.inl rfl)
  refine oracleEdgeHybridAdv_sub_le_realKeyEdgeAdvantage mldsa65 hp _ hε h𝒜 ?_ R
  exact sum_expect_tvDist_standin_le_mldsa65 (deviceSecretLaw mldsa65)
    (deviceSecretLaw_bounded mldsa65 hp) secretKeyOfPair (fun _ => rfl) (fun _ => rfl)
    realPresentationLaw isRealCommitLaw_realPresentationLaw standinCommitLaw
    isStandinCommitLaw_standinCommitLaw

/-- **Result 3 at ML-DSA-87**: as `edgeTest_real_sub_simulator_ge_mldsa65`, with stand-in error
`2^-100 + Adv^MLWE(B_typ) + 2^-100`, where `B_typ` tests `‖t₀‖₂² > (1/2) · 2048 · 2^24`.

What is assumed: `oracleEdgeHybridAdv` is measured outside Lean (`edge_test.cc`), and nothing
about its size is proved here; the MLWE advantages of `B_g`, `B_x` and `B_typ` are assumptions
(`ε` is a hypothesis, the others are terms of the bound); the efficiency of the tests is not
formalized. -/
theorem edgeTest_real_sub_simulator_ge_mldsa87 {ε : ℝ}
    {𝒜 : Set (TqMatrix mldsa87.k mldsa87.l → RqVec mldsa87.k → ℝ)}
    (hε : Lattice.MLWEHard (deviceSecretLaw mldsa87) 𝒜 ε)
    (h𝒜 : ∀ (G : ChallengeOracle mldsa87) x, observationTest mldsa87 (oraclePrims G) x ∈ 𝒜)
    (R : PMF (ChallengeOracle mldsa87 × (BucketVec mldsa87 × CommitHashBytes mldsa87))) :
    oracleEdgeHybridAdv mldsa87 - edgeEventProb mldsa87 / (2 * 8193 ^ 2) -
        mlweAdvantage (deviceSecretLaw mldsa87) (oracleStandinTest mldsa87) - ε -
        (1 / 2 ^ 100 + mlweAdvantage (deviceSecretLaw mldsa87)
          (atypicalTest mldsa87 (Atypical (1 / 2 * (2048 * 4096 ^ 2)))) + 1 / 2 ^ 100) ≤
      realKeyEdgeAcceptProb (deviceSecretLaw mldsa87) realPresentationLaw -
        simulatorEdgeAcceptProb (deviceSecretLaw mldsa87) R := by
  have hp : mldsa87.isApproved := Or.inr (Or.inr rfl)
  refine oracleEdgeHybridAdv_sub_le_realKeyEdgeAdvantage mldsa87 hp _ hε h𝒜 ?_ R
  exact sum_expect_tvDist_standin_le_mldsa87 (deviceSecretLaw mldsa87)
    (deviceSecretLaw_bounded mldsa87 hp) secretKeyOfPair (fun _ => rfl) (fun _ => rfl)
    realPresentationLaw isRealCommitLaw_realPresentationLaw standinCommitLaw
    isStandinCommitLaw_standinCommitLaw

/-- **Result 3 at ML-DSA-44**: as `edgeTest_real_sub_simulator_ge_mldsa65`, in the game where
`ExpandS` is a random oracle as well, so that the device secret is a uniform box secret
(`oracleSecretLaw`), with stand-in error `2^-95` (`sum_expect_tvDist_standin_le_mldsa44`) and no
typicality test.

What is assumed: `oracleEdgeHybridAdv` is measured outside Lean (`edge_test.cc`), and nothing
about its size is proved here; the MLWE advantages of `B_g` and `B_x` are assumptions (`ε` is a
hypothesis, the other is a term of the bound); the efficiency of the tests is not formalized. -/
theorem edgeTest_real_sub_simulator_ge_mldsa44 {ε : ℝ}
    {𝒜 : Set (TqMatrix _root_.MLDSA.mldsa44.k _root_.MLDSA.mldsa44.l →
      RqVec _root_.MLDSA.mldsa44.k → ℝ)}
    (hε : Lattice.MLWEHard (oracleSecretLaw _root_.MLDSA.mldsa44) 𝒜 ε)
    (h𝒜 : ∀ (G : ChallengeOracle _root_.MLDSA.mldsa44) x,
      observationTest _root_.MLDSA.mldsa44 (oraclePrims G) x ∈ 𝒜)
    (R : PMF (ChallengeOracle _root_.MLDSA.mldsa44 ×
      (BucketVec _root_.MLDSA.mldsa44 × CommitHashBytes _root_.MLDSA.mldsa44))) :
    oracleEdgeHybridAdv _root_.MLDSA.mldsa44 - edgeEventProb _root_.MLDSA.mldsa44 / (2 * 8193 ^ 2) -
        mlweAdvantage (oracleSecretLaw _root_.MLDSA.mldsa44)
          (oracleStandinTest _root_.MLDSA.mldsa44) - ε - 1 / 2 ^ 95 ≤
      realKeyEdgeAcceptProb (oracleSecretLaw _root_.MLDSA.mldsa44) realPresentationLaw -
        simulatorEdgeAcceptProb (oracleSecretLaw _root_.MLDSA.mldsa44) R := by
  refine oracleEdgeHybridAdv_sub_le_realKeyEdgeAdvantage _root_.MLDSA.mldsa44 isApproved_mldsa44 _
    hε h𝒜 ?_ R
  exact sum_expect_tvDist_standin_le_mldsa44 secretKeyOfPair (fun _ => rfl) (fun _ => rfl)
    realPresentationLaw isRealCommitLaw_realPresentationLaw standinCommitLaw
    isStandinCommitLaw_standinCommitLaw

end Instances

end GordieHowe.MLDSA.Regularity
