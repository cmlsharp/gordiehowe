-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningEquations
public import GordieHowe.Foundations.Algebra.QuadraticSystem
public import GordieHowe.Foundations.Algebra.AffineForm

@[expose] public section

/-!
# Quadratic local circuit for the physical V2 evaluation sumcheck

The ports name every scalar read or sampled by the verifier. `eTail` is the
systematic E response at logical position `t+i`. The equality weights are
selector inputs: the caller must link them to the sampled point. Two helper
ports, the target mix and each challenge square, keep every equation degree
two. The claim ports are uniquely forced by the sigma and the round pairs.
-/

namespace GordieHowe.Folding.V2OpeningSumcheckPart

open GordieHowe MvPolynomial V2OpeningEquations V2ResponseReplay
  V2EvaluationTranscript GordieHowe.PolyTest
open scoped Classical

variable {K : Type} [Field K] {block s nk g l kS κ t : ℕ}
  (ht : t + κ ≤ block)

inductive Port (nk l κ : ℕ)
  | sigma | rho | targetMix
  | alpha : Fin l → Port nk l κ
  | target : Fin l → Port nk l κ
  | challenge : Fin nk → Port nk l κ
  | challengeSquare : Fin nk → Port nk l κ
  | roundZero : Fin nk → Port nk l κ
  | roundQuadratic : Fin nk → Port nk l κ
  | claim : Fin (nk+1) → Port nk l κ
  | equalityWeight : Fin κ → Port nk l κ
  | eTail : Fin κ → Port nk l κ
  deriving DecidableEq, Fintype

inductive Eq (nk : ℕ)
  | targetMix | initial | challengeSquare : Fin nk → Eq nk
  | round : Fin nk → Eq nk
  | endpoint
  deriving DecidableEq, Fintype

noncomputable abbrev V (p : Port nk l κ) : MvPolynomial (Port nk l κ) K := X p

noncomputable def polynomial : Eq nk → MvPolynomial (Port nk l κ) K
  | .targetMix => V .targetMix - ∑ j : Fin l, V (.target j) * V (.alpha j)
  | .initial => V (.claim 0) - V .sigma - V .rho * V .targetMix
  | .challengeSquare i => V (.challengeSquare i) - V (.challenge i) * V (.challenge i)
  | .round i =>
      V (.claim i.succ) - V (.roundZero i) -
        (V (.claim i.castSucc) - C 2 * V (.roundZero i) - V (.roundQuadratic i)) *
          V (.challenge i) -
        V (.roundQuadratic i) * V (.challengeSquare i)
  | .endpoint => V (.claim (Fin.last nk)) -
      ∑ i : Fin κ, V (.equalityWeight i) * V (.eTail i)

private theorem degree_linear (a : AffineForm K (Port nk l κ)) :
    a.toMvPolynomial.totalDegree ≤ 1 := AffineForm.totalDegree_toMvPolynomial_le a

private theorem degree_product (a b : AffineForm K (Port nk l κ)) :
    (a.toMvPolynomial * b.toMvPolynomial).totalDegree ≤ 2 := by
  apply (totalDegree_mul _ _).trans
  have ha := degree_linear a
  have hb := degree_linear b
  omega

private theorem degree_sum_product {ι : Type} [Fintype ι]
    (a b : ι → AffineForm K (Port nk l κ)) :
    (∑ i, (a i).toMvPolynomial * (b i).toMvPolynomial).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact degree_product (a i) (b i)

theorem degree_polynomial (e : Eq nk) : (polynomial (K := K) (l := l) (κ := κ) e).totalDegree ≤ 2 := by
  classical
  cases e with
  | targetMix =>
      unfold polynomial V
      apply (totalDegree_sub _ _).trans
      apply max_le
      · simp [totalDegree_X]
      · simpa [AffineForm.toMvPolynomial_var] using
          (degree_sum_product (K := K) (nk := nk) (l := l) (κ := κ)
            (fun j : Fin l => AffineForm.var (.target j))
            (fun j => AffineForm.var (.alpha j)))
  | initial =>
      unfold polynomial V
      apply (totalDegree_sub _ _).trans
      apply max_le
      · apply (totalDegree_sub _ _).trans
        simp [totalDegree_X]
      · simpa [AffineForm.toMvPolynomial_var] using
          (degree_product (K := K) (nk := nk) (l := l) (κ := κ)
            (AffineForm.var .rho) (AffineForm.var .targetMix))
  | challengeSquare i =>
      unfold polynomial V
      apply (totalDegree_sub _ _).trans
      apply max_le
      · simp [totalDegree_X]
      · simpa [AffineForm.toMvPolynomial_var] using
          (degree_product (K := K) (nk := nk) (l := l) (κ := κ)
            (AffineForm.var (.challenge i)) (AffineForm.var (.challenge i)))
  | round i =>
      let pc : Port nk l κ := .claim i.castSucc
      let pz : Port nk l κ := .roundZero i
      let pq : Port nk l κ := .roundQuadratic i
      let px : Port nk l κ := .challenge i
      have hc : (C (2 : K) * X pz).totalDegree ≤ 1 := by
        exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
      have hd : (X pc - C (2 : K) * X pz - X pq).totalDegree ≤ 1 := by
        apply (totalDegree_sub _ _).trans
        apply max_le
        · apply (totalDegree_sub _ _).trans
          exact max_le (by simp [totalDegree_X]) hc
        · simp [totalDegree_X]
      have hp : ((X pc - C (2 : K) * X pz - X pq) * X px).totalDegree ≤ 2 :=
        (totalDegree_mul _ _).trans (by simpa [totalDegree_X] using Nat.add_le_add_right hd 1)
      unfold polynomial V
      apply (totalDegree_sub _ _).trans
      apply max_le
      · apply (totalDegree_sub _ _).trans
        apply max_le
        · apply (totalDegree_sub _ _).trans
          simp [totalDegree_X]
        · exact hp
      · simpa [AffineForm.toMvPolynomial_var] using
          (degree_product (K := K) (nk := nk) (l := l) (κ := κ)
            (AffineForm.var (.roundQuadratic i))
            (AffineForm.var (.challengeSquare i)))
  | endpoint =>
      unfold polynomial V
      apply (totalDegree_sub _ _).trans
      apply max_le
      · simp [totalDegree_X]
      · simpa [AffineForm.toMvPolynomial_var] using
          (degree_sum_product (K := K) (nk := nk) (l := l) (κ := κ)
            (fun i : Fin κ => AffineForm.var (.equalityWeight i))
            (fun i => AffineForm.var (.eTail i)))

noncomputable def circuit : QuadraticSystem K (Port nk l κ) where
  Eq := Eq nk
  polynomial := polynomial
  degree := degree_polynomial

/-- Direct evaluation of the finite circuit, before any byte or transcript
binding is assumed. -/
theorem holds_iff (v : Port nk l κ → K) : (circuit (K := K) (nk := nk) (l := l) (κ := κ)).Holds v ↔
    v .targetMix = ∑ j : Fin l, v (.target j) * v (.alpha j) ∧
    v (.claim 0) = v .sigma + v .rho * v .targetMix ∧
    (∀ i : Fin nk, v (.challengeSquare i) = v (.challenge i) * v (.challenge i)) ∧
    (∀ i : Fin nk, v (.claim i.succ) = v (.roundZero i) +
      (v (.claim i.castSucc) - 2 * v (.roundZero i) - v (.roundQuadratic i)) *
        v (.challenge i) + v (.roundQuadratic i) * v (.challengeSquare i)) ∧
    v (.claim (Fin.last nk)) =
      ∑ i : Fin κ, v (.equalityWeight i) * v (.eTail i) := by
  constructor
  · intro hv
    have hmix := hv .targetMix
    have hstart := hv .initial
    have hsq (i : Fin nk) := hv (.challengeSquare i)
    have hr (i : Fin nk) := hv (.round i)
    have hend := hv .endpoint
    simp only [circuit, polynomial, V, eval_sub,
      eval_mul, eval_X, eval_C, map_sum, sub_eq_zero] at hmix hstart hsq hr hend
    refine ⟨hmix, ?_, hsq, ?_, hend⟩
    · linear_combination hstart
    · intro i
      linear_combination hr i
  · rintro ⟨hmix,hstart,hsq,hr,hend⟩ e
    cases e with
    | targetMix => simpa [circuit, polynomial, V] using sub_eq_zero.mpr hmix
    | initial =>
        simp [circuit, polynomial, V, hstart]
    | challengeSquare i => simpa [circuit, polynomial, V] using sub_eq_zero.mpr (hsq i)
    | round i =>
        simp [circuit, polynomial, V, hr i]
        ring
    | endpoint => simpa [circuit, polynomial, V] using sub_eq_zero.mpr hend

/-- Public and physical input binding. The equality weight equations belong
to the selector circuit, while the other ports read the parsed E response and
the native transcript's sampled scalars. Helper and claim ports are free. -/
def Bound (v : Port nk l κ → K) (r : Responses K block s nk)
    (ch : Challenges K g l nk kS) (target : Fin l → K) : Prop :=
  v .sigma = r.2 0 ∧ v .rho = ch.rho ∧
  (∀ j : Fin l, v (.alpha j) = ch.gammaAlpha (Fin.natAdd g j)) ∧
  (∀ j : Fin l, v (.target j) = target j) ∧
  (∀ i : Fin nk, v (.challenge i) = ch.point i) ∧
  (∀ i : Fin nk, v (.roundZero i) = pairAt r.2 i 0) ∧
  (∀ i : Fin nk, v (.roundQuadratic i) = pairAt r.2 i 1) ∧
  (∀ i : Fin κ, v (.equalityWeight i) = Fold.eqWeight ch.point i.val) ∧
  (∀ i : Fin κ, v (.eTail i) = eResponse r ⟨t+i.val, by omega⟩)

def roundPair (r : Responses K block s nk) (i : Fin nk) : K × K :=
  (pairAt r.2 i 0, pairAt r.2 i 1)

/-- A canonical assignment computes the helper values and all running
claims from the physical response and sampled point. -/
noncomputable def witness (r : Responses K block s nk)
    (ch : Challenges K g l nk kS) (target : Fin l → K) : Port nk l κ → K
  | .sigma => r.2 0
  | .rho => ch.rho
  | .targetMix => ∑ j : Fin l, target j * ch.gammaAlpha (Fin.natAdd g j)
  | .alpha j => ch.gammaAlpha (Fin.natAdd g j)
  | .target j => target j
  | .challenge i => ch.point i
  | .challengeSquare i => (ch.point i)^2
  | .roundZero i => pairAt r.2 i 0
  | .roundQuadratic i => pairAt r.2 i 1
  | .claim j => Fold.claims (initial r ch target) (roundPair r) ch.point j
  | .equalityWeight i => Fold.eqWeight ch.point i.val
  | .eTail i => eResponse r ⟨t+i.val, by omega⟩

theorem witness_bound (r : Responses K block s nk)
    (ch : Challenges K g l nk kS) (target : Fin l → K) :
    Bound ht (witness ht r ch target) r ch target := by
  simp [Bound, witness]

/-- Soundness: any satisfying assignment with the named ports bound to the
actual parsed response and transcript has the exact native sumcheck result. -/
theorem sound (r : Responses K block s nk)
    (ch : Challenges K g l nk kS) (target : Fin l → K)
    (v : Port nk l κ → K) (hb : Bound ht v r ch target)
    (hv : (circuit (K := K) (nk := nk) (l := l) (κ := κ)).Holds v) :
    sumcheckAccepts t ht r ch target := by
  obtain ⟨hm, h0, hs, hr, he⟩ := (holds_iff v).mp hv
  obtain ⟨bs, brho, ba, bt, bx, bz, bq, bw, be⟩ := hb
  have hm' : v .targetMix = ∑ j : Fin l,
      target j * ch.gammaAlpha (Fin.natAdd g j) := by
    simpa [ba, bt] using hm
  have claims_eq : ∀ j : Fin (nk+1),
      v (.claim j) = Fold.claims (initial r ch target) (roundPair r) ch.point j := by
    intro j
    induction j using Fin.induction with
    | zero =>
        simpa [Fold.claims, initial, bs, brho, hm'] using h0
    | succ i ih =>
        rw [Fold.claims_succ, ← ih]
        rw [hr i, bz i, bq i, bx i, hs i, bx i]
        simp only [Fold.nextClaim, roundPair, pow_two]
  unfold sumcheckAccepts endpoint
  have hp : roundPair r = (fun i => (pairAt r.2 i 0, pairAt r.2 i 1)) := rfl
  simpa [claims_eq (Fin.last nk), bw, be, hp] using he

/-- Completeness uses only the native endpoint equation; the selector and
hash inputs are supplied by the corresponding parsed response and point. -/
theorem complete (r : Responses K block s nk)
    (ch : Challenges K g l nk kS) (target : Fin l → K)
    (h : sumcheckAccepts t ht r ch target) :
    (circuit (K := K) (nk := nk) (l := l) (κ := κ)).Holds
      (witness ht r ch target) := by
  apply (holds_iff (witness ht r ch target)).mpr
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [witness, Fold.claims, initial]
  · intro i
    simp [witness, pow_two]
  · intro i
    simp only [witness, Fold.claims_succ, Fold.nextClaim, roundPair]
  · have hp : roundPair r = (fun i => (pairAt r.2 i 0, pairAt r.2 i 1)) := rfl
    simpa [sumcheckAccepts, endpoint, witness, hp] using h

end GordieHowe.Folding.V2OpeningSumcheckPart
