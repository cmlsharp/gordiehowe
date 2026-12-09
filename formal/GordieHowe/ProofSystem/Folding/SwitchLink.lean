-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.ConstrainedSwitch
public import GordieHowe.ProofSystem.Ligero.Interpolation
public import GordieHowe.Foundations.Algebra.AffineBatching

@[expose] public section

/-!
# Carrying a code switch into a smaller interleaved message

A child need not reveal its polynomial. Its decoded message has enough
slots for the parent polynomial's evaluations on the parent message grid.
The fixed placement below permits rectangular padding. Both the sumcheck
endpoint and every queried parent symbol become ordinary *linear* claims
on those same child slots. The latter use the parent's evaluation domain.
-/

namespace GordieHowe.Folding.SwitchLink

open Finset Polynomial RSCode ConstrainedSwitch
open scoped Classical
open PolyTest.Fold (claims mle)

variable {K : Type} [Field K] {k w m v N : ℕ}

/-- Child messages have one row index and one message coordinate. The
coordinate comes first to agree with the GH quadratic sumcheck tables. -/
abbrev Message (K : Type) (w m : ℕ) := Fin w → Fin m → K

def dot (W M : Message K w m) : K := ∑ i, ∑ j, W i j * M i j

def basis (i : Fin w) (j : Fin m) : Message K w m :=
  Pi.single i (Pi.single j 1)

def coeffs (L : Message K w m →ₗ[K] K) : Message K w m :=
  fun i j => L (basis i j)

theorem expand (M : Message K w m) :
    ∑ i, ∑ j, M i j • basis i j = M := by
  funext a b
  simp [basis, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite, ite_apply]

theorem dot_coeffs (L : Message K w m →ₗ[K] K) (M : Message K w m) :
    dot (coeffs L) M = L M := by
  conv_rhs => rw [← expand M]
  simp [dot, coeffs, map_sum, map_smul, mul_comm]

/-- Locations in the decoded child of the parent's logical coordinates. -/
abbrev Placement (k w m : ℕ) := Fin k ↪ Fin w × Fin m

def read (I : Placement k w m) : Message K w m →ₗ[K] (Fin k → K) where
  toFun M i := M (I i).1 (I i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def split (I : Placement k w m) (a : Fin k → K) : Message K w m :=
  fun i j => Function.extend I a (fun _ => 0) (i,j)

theorem read_split (I : Placement k w m) (a : Fin k → K) : read I (split I a) = a := by
  funext i
  exact I.injective.extend_apply a (fun _ => (0 : K)) i

/-- Recover the parent polynomial by interpolation on the parent *message*
grid, regardless of the domain used to encode child rows. -/
noncomputable def reassemble (I : Placement k w m) (nodes : Fin k → K) :
    Message K w m →ₗ[K] K[X] :=
  (LigeroInterpolation.interpolate nodes).comp (read I)

theorem reassemble_honest (I : Placement k w m) (nodes : Fin k → K)
    (hinj : Function.Injective nodes) (p : K[X]) (hp : p.degree < k) :
    reassemble I nodes (split I (fun i => p.eval (nodes i))) = p := by
  rw [reassemble, LinearMap.comp_apply, read_split]
  exact LigeroInterpolation.interpolate_eval_nodes hinj hp

theorem degree_reassemble (I : Placement k w m) (nodes : Fin k → K)
    (hk : 0 < k) (hinj : Function.Injective nodes) (M : Message K w m) :
    (reassemble I nodes M).natDegree < k :=
  LigeroInterpolation.interpolate_degree hk hinj _

structure Claim (K : Type) (w m : ℕ) where
  weights : Message K w m
  target : K

def Claim.Holds (c : Claim K w m) (M : Message K w m) : Prop :=
  dot c.weights M = c.target

noncomputable def atPoint (I : Placement k w m) (nodes : Fin k → K) (z : K) :
    Message K w m →ₗ[K] K := (Polynomial.leval z).comp (reassemble I nodes)

noncomputable def endpoint (I : Placement k w m) (nodes : Fin k → K)
    (W : Message K k (2^v)) (r : Fin v → K) : Message K w m →ₗ[K] K :=
  ∑ q, mle (W q) r • atPoint I nodes (nodes q)

/-- One sumcheck claim and one equation per sampled parent column. -/
noncomputable def childClaims (C : RSCode K N) (nodes : Fin C.k → K)
    (I : Placement C.k w m) (U : Matrix K (2^v) N) (W : Message K C.k (2^v))
    (c : K) (msg : Fin v → K × K) (r : Fin v → K) (Q : Finset (Fin N)) :
    Option {j // j ∈ Q} → Claim K w m
  | none => ⟨coeffs (endpoint I nodes W r), claims c msg r (Fin.last v)⟩
  | some j => ⟨coeffs (atPoint I nodes (C.D j)), received U r j⟩

theorem holds_childClaims_iff (C : RSCode K N) (nodes : Fin C.k → K)
    (I : Placement C.k w m) (U : Matrix K (2^v) N) (W : Message K C.k (2^v))
    (c : K) (msg : Fin v → K × K) (r : Fin v → K) (Q : Finset (Fin N)) (M : Message K w m) :
    (∀ j, (childClaims C nodes I U W c msg r Q j).Holds M) ↔
      childClaim nodes W c msg r (reassemble I nodes M) ∧
      queriesPass C U r (reassemble I nodes M) Q := by
  have hterm : (childClaims C nodes I U W c msg r Q none).Holds M ↔
      childClaim nodes W c msg r (reassemble I nodes M) := by
    simp only [childClaims, Claim.Holds, dot_coeffs, endpoint, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, atPoint, LinearMap.comp_apply, Polynomial.leval_apply,
      childClaim]
    exact eq_comm
  constructor
  · intro h
    refine ⟨hterm.mp (h none), fun j hj => ?_⟩
    have hc := h (some ⟨j, hj⟩)
    simp only [childClaims, Claim.Holds, dot_coeffs, atPoint, LinearMap.comp_apply,
      Polynomial.leval_apply] at hc
    exact hc.symm
  · rintro ⟨h, hQ⟩ (_|j)
    · exact hterm.mpr h
    · simpa only [childClaims, Claim.Holds, dot_coeffs, atPoint, LinearMap.comp_apply,
        Polynomial.leval_apply] using (hQ j j.property).symm

/-- Independent public coefficients batch all the linear claims without
adding a proof message. The previous codeword selects M before the draw. -/
def batch {a : ℕ} (cs : Fin a → Claim K w m) (u : Fin a → K) : Claim K w m :=
  ⟨∑ j, u j • (cs j).weights, ∑ j, u j * (cs j).target⟩

theorem batch_residual {a : ℕ} (cs : Fin a → Claim K w m) (u : Fin a → K) (M : Message K w m) :
    dot (batch cs u).weights M - (batch cs u).target =
      AffineBatching.value 0 (fun j => dot (cs j).weights M - (cs j).target) u := by
  simp only [batch, dot, AffineBatching.value, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, zero_add, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]
  congr 1
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem batch_complete {a : ℕ} (cs : Fin a → Claim K w m) (u : Fin a → K) (M : Message K w m)
    (h : ∀ j, (cs j).Holds M) : (batch cs u).Holds M := by
  apply sub_eq_zero.mp
  rw [batch_residual]
  simp [AffineBatching.value, show ∀ j, dot (cs j).weights M = (cs j).target from h]

theorem batch_false_count [Fintype K] {a : ℕ} (cs : Fin a → Claim K w m) (M : Message K w m)
    (h : ∃ j, ¬(cs j).Holds M) :
    (univ.filter fun u : Fin a → K => (batch cs u).Holds M).card * Fintype.card K ≤
      Fintype.card K ^ a := by
  obtain ⟨j, hj⟩ := h
  have hbad : ∃ i, dot (cs i).weights M - (cs i).target ≠ 0 := ⟨j, sub_ne_zero.mpr hj⟩
  have heq (u : Fin a → K) : (batch cs u).Holds M ↔
      AffineBatching.value 0 (fun i => dot (cs i).weights M - (cs i).target) u = 0 := by
    rw [← batch_residual, sub_eq_zero]
    rfl
  simp_rw [heq]
  exact AffineBatching.card_zeros_mul_card_le 0 hbad

end GordieHowe.Folding.SwitchLink
