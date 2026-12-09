-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.ReedSolomon.RowDistance
public import GordieHowe.ProofSystem.PolyTest.Fold
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Transferring a linear claim across a code switch

The committed parent is an arbitrary matrix of received symbols. A child
message reassembles to a polynomial of degree less than the parent's message
length. A query uses the parent's domain. At unique radius the decoded
parent, when it exists, is fixed before any sumcheck messages. A child close
to the received fold must equal the fold of that decoded parent. This lets
the ordinary GH quadratic sumcheck carry an arbitrary linear constraint
through the switch, even when the parent has column errors.
-/

namespace GordieHowe.Folding.ConstrainedSwitch

open Finset Polynomial RSCode
open scoped Classical
open PolyTest.Fold (eqWeight mle claims RoundBad)

variable {K : Type} [Field K] {N v : ℕ}

def received (U : Matrix K (2^v) N) (r : Fin v → K) (j : Fin N) : K :=
  mle (fun i => U i j) r

noncomputable def folded (fs : Fin (2^v) → K[X]) (r : Fin v → K) : K[X] :=
  ∑ i, Polynomial.C (eqWeight r i.val) * fs i

theorem eval_folded (fs : Fin (2^v) → K[X]) (r : Fin v → K) (z : K) :
    (folded fs r).eval z = mle (fun i => (fs i).eval z) r := by
  simp [folded, mle, eval_finsetSum]

theorem degree_folded (C : RSCode K N) (fs : Fin (2^v) → K[X])
    (hf : ∀ i, (fs i).natDegree < C.k) (r : Fin v → K) :
    (folded fs r).natDegree < C.k := by
  apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := C.k-1) ?_) (by have := C.k_pos; omega)
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by have := hf i; omega)

theorem nearby_fold (C : RSCode K N) (U : Matrix K (2^v) N)
    (fs : Fin (2^v) → K[X]) (hf : Nearby C U fs) (r : Fin v → K) :
    errorCount C (received U r) (folded fs r) ≤ C.e := by
  apply (Finset.card_le_card ?_).trans hf.close
  intro j hj
  by_contra hn
  have heq : (fun i => U i j) = fun i => (fs i).eval (C.D j) := by
    funext i
    by_contra hh
    exact hn (mem_columnErrors.mpr ⟨i, hh⟩)
  exact ((mem_errorSet C _ _ _).mp hj) (by rw [eval_folded, received, heq])

def parentClaim (C : RSCode K N) (nodes : Fin C.k → K) (U : Matrix K (2^v) N)
    (W : Fin C.k → Fin (2^v) → K) (c : K) : Prop :=
  ∃ fs, Nearby C U fs ∧ c = ∑ q, ∑ i, W q i * (fs i).eval (nodes q)

def childClaim {k : ℕ} (nodes : Fin k → K) (W : Fin k → Fin (2^v) → K)
    (c : K) (msg : Fin v → K × K) (r : Fin v → K) (p : K[X]) : Prop :=
  claims c msg r (Fin.last v) = ∑ q, mle (W q) r * p.eval (nodes q)

/-- The public linear constraint on the child and a nearby folded word
imply the original constraint, unless a specific GH sumcheck round made an
incorrect claim correct. The bad-round charge is two field values. -/
theorem sound_of_nearby (C : RSCode K N) (nodes : Fin C.k → K) (U : Matrix K (2^v) N)
    (W : Fin C.k → Fin (2^v) → K) (c : K) (msg : Fin v → K × K) (r : Fin v → K)
    (fs : Fin (2^v) → K[X]) (hf : Nearby C U fs) (p : K[X]) (hp : p.natDegree < C.k)
    (hnear : errorCount C (received U r) p ≤ C.e) (hterm : childClaim nodes W c msg r p) :
    parentClaim C nodes U W c ∨ ∃ j, RoundBad W (fun q i => (fs i).eval (nodes q)) c msg r j := by
  have heq : p = folded fs r :=
    polynomial_unique_at C C.e C.radius (received U r) p _ hp
      (degree_folded C fs hf.degree r) hnear (nearby_fold C U fs hf r)
  unfold childClaim at hterm
  simp only [heq, eval_folded] at hterm
  rcases PolyTest.Fold.sound W (fun q i => (fs i).eval (nodes q)) c msg r hterm with hc | hbad
  · exact Or.inl ⟨fs, hf, hc⟩
  · exact Or.inr hbad

/-- For an honest matrix the honest coefficient-form round messages carry the
exact linear claim to the reassembled child. -/
theorem honest_terminal {k : ℕ} (nodes : Fin k → K) (fs : Fin (2^v) → K[X])
    (W : Fin k → Fin (2^v) → K) (r : Fin v → K) :
    ∃ msg : Fin v → K × K, childClaim nodes W
      (∑ q, ∑ i, W q i * (fs i).eval (nodes q)) msg r (folded fs r) := by
  let t := fun q i => (fs i).eval (nodes q)
  refine ⟨PolyTest.Fold.roundCoeffs W t r, ?_⟩
  unfold childClaim
  simpa only [PolyTest.Fold.partialSum_last, eval_folded, Fin.val_last, t] using
    PolyTest.Fold.claims_roundCoeffs W t r (Fin.last v)

/-- Parent positions authenticate against the reassembled child's polynomial. -/
def queriesPass (C : RSCode K N) (U : Matrix K (2^v) N) (r : Fin v → K)
    (p : K[X]) (Q : Finset (Fin N)) : Prop :=
  ∀ j ∈ Q, received U r j = p.eval (C.D j)

theorem accepting_queries_card (C : RSCode K N) (U : Matrix K (2^v) N) (r : Fin v → K)
    (p : K[X]) (q : ℕ) :
    (((univ : Finset (Fin N)).powersetCard q).filter (queriesPass C U r p)).card =
      (N - errorCount C (received U r) p).choose q := by
  let good := (univ : Finset (Fin N)) \ errorSet C (received U r) p
  have heq : ((univ : Finset (Fin N)).powersetCard q).filter (queriesPass C U r p) =
      good.powersetCard q := by
    ext Q
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hq⟩, hpass⟩
      refine ⟨fun j hj => ?_, hq⟩
      exact mem_sdiff.mpr ⟨mem_univ _, fun he => ((mem_errorSet C _ _ j).mp he) (hpass j hj)⟩
    · rintro ⟨hsub, hq⟩
      refine ⟨⟨subset_univ _, hq⟩, fun j hj => ?_⟩
      by_contra he
      exact (mem_sdiff.mp (hsub hj)).2 ((mem_errorSet C _ _ j).mpr he)
  rw [heq, card_powersetCard, card_sdiff_of_subset (subset_univ _)]
  simp [errorCount]

/-- With a fixed child and challenges selected after its commitment, at most
this many distinct subsets can accept a word outside the decoding radius. -/
theorem far_query_count (C : RSCode K N) (U : Matrix K (2^v) N) (r : Fin v → K)
    (p : K[X]) (q : ℕ) (hfar : C.e < errorCount C (received U r) p) :
    (((univ : Finset (Fin N)).powersetCard q).filter (queriesPass C U r p)).card ≤
      (N-C.e-1).choose q := by
  rw [accepting_queries_card]
  exact Nat.choose_le_choose q (by omega)

end GordieHowe.Folding.ConstrainedSwitch
