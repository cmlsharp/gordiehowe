-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningEquations
public import GordieHowe.ProofSystem.Folding.QuadraticLayer

@[expose] public section

/-!
# Quadratic reconstruction of the omitted opening rows

One pair of equations per queried column forces the unsent R and f-star
values from the projected E/H evaluations and sent R-prime/witness rows.
The verifier supplies the coefficient ports from gamma, alpha, rho, wiring,
the batch draw and the encoded grid point. The E/H ports read the two
projected extensions on the same original response, and the H port includes
native upper-node interpolation. This circuit has exactly `2*q` equations.
-/

namespace GordieHowe.Folding.V2OpeningSolvePart

open GordieHowe MvPolynomial V2OpeningEquations V2ResponseReplay V2EvaluationTranscript
  GordieHowe.PolyTest
open scoped Classical

variable {K : Type} [Field K] {g q : ℕ}

inductive Port (g q : ℕ)
  | linear
  | rowWeight : Fin g → Port g q
  | r : Fin q → Port g q
  | fstar : Fin q → Port g q
  | e : Fin q → Port g q
  | h : Fin q → Port g q
  | rPrime : Fin q → Port g q
  | witness : Fin q → Fin g → Port g q
  | batchR : Fin q → Port g q
  | batchRPrime : Fin q → Port g q
  | batchW : Fin q → Fin g → Port g q
  deriving DecidableEq, Fintype

abbrev Eq (q : ℕ) := Fin q × Fin 2

noncomputable abbrev V (p : Port g q) : MvPolynomial (Port g q) K := X p

noncomputable def polynomial : Eq q → MvPolynomial (Port g q) K
  | (j, ⟨0, _⟩) =>
      V (.r j) + V .linear * V (.rPrime j) +
        ∑ w : Fin g, V (.rowWeight w) * V (.witness j w) - V (.e j)
  | (j, ⟨1, _⟩) =>
      V (.fstar j) + V (.batchR j) * V (.r j) +
        V (.batchRPrime j) * V (.rPrime j) +
        ∑ w : Fin g, V (.batchW j w) * V (.witness j w) - V (.h j)

private theorem degree_prod (a b : Port g q) :
    (V a * V b : MvPolynomial (Port g q) K).totalDegree ≤ 2 := by
  exact (totalDegree_mul _ _).trans (by simp [V, totalDegree_X])

private theorem degree_sum {ι : Type} [Fintype ι]
    (a b : ι → Port g q) :
    (∑ i, (V (a i) * V (b i) : MvPolynomial (Port g q) K)).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact degree_prod (a i) (b i)

theorem degree_polynomial (e : Eq q) :
    (polynomial (K := K) (g := g) e).totalDegree ≤ 2 := by
  rcases e with ⟨j,i⟩
  fin_cases i
  · unfold polynomial
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_add _ _).trans
        exact max_le (by simp [V, totalDegree_X]) (degree_prod .linear (.rPrime j))
      · exact degree_sum (fun w : Fin g => .rowWeight w) (fun w => .witness j w)
    · simp [V, totalDegree_X]
  · unfold polynomial
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_add _ _).trans
        apply max_le
        · apply (totalDegree_add _ _).trans
          exact max_le (by simp [V, totalDegree_X])
            (degree_prod (.batchR j) (.r j))
        · exact degree_prod (.batchRPrime j) (.rPrime j)
      · exact degree_sum (fun w : Fin g => .batchW j w) (fun w => .witness j w)
    · simp [V, totalDegree_X]

noncomputable def circuit : QuadraticSystem K (Port g q) where
  Eq := Eq q
  polynomial := polynomial
  degree := degree_polynomial

theorem equation_count : Fintype.card (circuit (K := K) (g := g) (q := q)).Eq = 2*q := by
  change Fintype.card (Fin q × Fin 2) = 2*q
  simp [Fintype.card_prod, Nat.mul_comm]

/-- The two equations are exactly the native E and H opening equations,
with all coefficients named rather than baked into an opaque predicate. -/
theorem holds_iff (v : Port g q → K) : (circuit (K := K) (g := g) (q := q)).Holds v ↔
    (∀ j : Fin q,
      v (.r j) + v .linear * v (.rPrime j) +
        ∑ w : Fin g, v (.rowWeight w) * v (.witness j w) = v (.e j)) ∧
    (∀ j : Fin q,
      v (.fstar j) + v (.batchR j) * v (.r j) +
        v (.batchRPrime j) * v (.rPrime j) +
        ∑ w : Fin g, v (.batchW j w) * v (.witness j w) = v (.h j)) := by
  constructor
  · intro hv
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have h := hv (j,0)
      simpa [circuit, polynomial, V, sub_eq_zero] using h
    · have h := hv (j,1)
      simpa [circuit, polynomial, V, sub_eq_zero] using h
  · rintro ⟨he,hh⟩ ⟨j,i⟩
    fin_cases i
    · simpa [circuit, polynomial, V] using sub_eq_zero.mpr (he j)
    · simpa [circuit, polynomial, V] using sub_eq_zero.mpr (hh j)

variable {block s nk l kS κ n : ℕ}

/-- All non-reconstructed ports are tied to native values on the same
parsed response and at the same sampled non-systematic positions. -/
def Bound (v : Port g q → K) (G : Grid K block s n)
    (r : Responses K block s nk) (ch : Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n-block))
    (eExt hExt : Fin n → K) : Prop :=
  v .linear = Fold.linear ch.point ∧
  (∀ w, v (.rowWeight w) = rowWeight ch A w) ∧
  (∀ j, v (.e j) = eExt (G.leaf (ix j))) ∧
  (∀ j, v (.h j) = G.hAt r hExt (G.leaf (ix j))) ∧
  (∀ j, v (.rPrime j) = sent.rPrime j) ∧
  (∀ j w, v (.witness j w) = sent.witness w j) ∧
  (∀ j, v (.batchR j) = batchRow b.r (G.y (G.leaf (ix j)))) ∧
  (∀ j, v (.batchRPrime j) = batchRow b.rPrime (G.y (G.leaf (ix j)))) ∧
  (∀ j w, v (.batchW j w) = batchRow (b.witness w) (G.y (G.leaf (ix j))))

/-- The unique reconstructed omitted pair at each position. -/
noncomputable def witness (G : Grid K block s n)
    (r : Responses K block s nk) (ch : Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n-block))
    (eExt hExt : Fin n → K) : Port g q → K
  | .linear => Fold.linear ch.point
  | .rowWeight w => rowWeight ch A w
  | .r j => (reconstruct G r ch b A sent ix eExt hExt j).1
  | .fstar j => (reconstruct G r ch b A sent ix eExt hExt j).2
  | .e j => eExt (G.leaf (ix j))
  | .h j => G.hAt r hExt (G.leaf (ix j))
  | .rPrime j => sent.rPrime j
  | .witness j w => sent.witness w j
  | .batchR j => batchRow b.r (G.y (G.leaf (ix j)))
  | .batchRPrime j => batchRow b.rPrime (G.y (G.leaf (ix j)))
  | .batchW j w => batchRow (b.witness w) (G.y (G.leaf (ix j)))

theorem witness_bound (G : Grid K block s n)
    (r : Responses K block s nk) (ch : Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n-block))
    (eExt hExt : Fin n → K) :
    Bound (witness G r ch b A sent ix eExt hExt) G r ch b A sent ix eExt hExt := by
  simp [Bound, witness]

/-- Satisfying the equations forces both omitted values to be the verifier's
own reconstruction; neither can be chosen as an independent witness. -/
theorem sound (G : Grid K block s n)
    (r : Responses K block s nk) (ch : Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n-block))
    (eExt hExt : Fin n → K) (v : Port g q → K)
    (hb : Bound v G r ch b A sent ix eExt hExt)
    (hv : (circuit (K := K) (g := g) (q := q)).Holds v) :
    ∀ j, (v (.r j), v (.fstar j)) =
      reconstruct G r ch b A sent ix eExt hExt j := by
  obtain ⟨he,hh⟩ := (holds_iff v).mp hv
  obtain ⟨bl,bw,be,bh,bp,bwit,br,brp,brw⟩ := hb
  intro j
  apply (reconstruct_spec G r ch b A sent ix eExt hExt j _ _).mp
  constructor
  · simpa [sentSum, bl, bw, bp, bwit, be, add_assoc] using he j
  · simpa [batchSum, br, brp, brw, bp, bwit, bh, add_assoc] using hh j

/-- The actual reconstructed pairs satisfy every finite quadratic row. -/
theorem complete (G : Grid K block s n)
    (r : Responses K block s nk) (ch : Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n-block))
    (eExt hExt : Fin n → K) :
    (circuit (K := K) (g := g) (q := q)).Holds
      (witness G r ch b A sent ix eExt hExt) := by
  apply (holds_iff (witness G r ch b A sent ix eExt hExt)).mpr
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hs := (reconstruct_spec G r ch b A sent ix eExt hExt j
      (reconstruct G r ch b A sent ix eExt hExt j).1
      (reconstruct G r ch b A sent ix eExt hExt j).2).mpr rfl
    simpa [witness, sentSum, add_assoc] using hs.1
  · have hs := (reconstruct_spec G r ch b A sent ix eExt hExt j
      (reconstruct G r ch b A sent ix eExt hExt j).1
      (reconstruct G r ch b A sent ix eExt hExt j).2).mpr rfl
    simpa [witness, batchSum, add_assoc] using hs.2

theorem source_sound (G : Grid K block s n)
    (r : Responses K block s nk) (ch : Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n-block))
    (eExt hExt : Fin n → K) (v : Port g q → K)
    (hb : Bound v G r ch b A sent ix eExt hExt)
    (hv : (QuadraticLayer.source (circuit (K := K) (g := g) (q := q))).Satisfied
      (QuadraticLayer.input v)) :
    ∀ j, (v (.r j), v (.fstar j)) =
      reconstruct G r ch b A sent ix eExt hExt j :=
  sound G r ch b A sent ix eExt hExt v hb
    ((QuadraticLayer.satisfied_iff (circuit (K := K) (g := g) (q := q)) v).mp hv)

end GordieHowe.Folding.V2OpeningSolvePart
