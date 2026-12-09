-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0
module

public import GordieHowe.ProofSystem.Folding.ProjectedRootClaims

@[expose] public section

/-!
# Transposing the wallet encoder's linear operations

The native recorder numbers inputs first and appends one wire per sum,
difference or constant product. Output wires may repeat. Accumulating
their weights and processing the operations backwards computes the
transpose with the same coefficients as the literal interpolation map.
-/
namespace GordieHowe.Folding.AggregateNativeTranspose

variable {K : Type} [Field K] {k n t : ℕ}

inductive Op (K : Type) (n : ℕ) where
  | add (l r : Fin n)
  | sub (l r : Fin n)
  | scale (l : Fin n) (a : K)

def Op.eval (op : Op K n) (x : Fin n → K) : K :=
  match op with
  | .add l r => x l + x r
  | .sub l r => x l - x r
  | .scale l a => a * x l

def Op.scatter (op : Op K n) (u : K) : Fin n → K :=
  match op with
  | .add l r => Pi.single l u + Pi.single r u
  | .sub l r => Pi.single l u - Pi.single r u
  | .scale l a => Pi.single l (u*a)

def dot (u x : Fin n → K) : K := ∑ i, u i * x i

private theorem single_dot (i : Fin n) (u : K) (x : Fin n → K) :
    dot (Pi.single i u) x = u * x i := by
  unfold dot
  rw [Finset.sum_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
  simp

theorem Op.dot_scatter (op : Op K n) (u : K) (x : Fin n → K) :
    dot (op.scatter u) x = u * op.eval x := by
  cases op with
  | add l r =>
    simp only [scatter,eval,dot,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
    rw [← dot,← dot,single_dot,single_dot]
  | sub l r =>
    simp only [scatter,eval,dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,mul_sub]
    rw [← dot,← dot,single_dot,single_dot]
  | scale l a => simp only [scatter,eval,single_dot,mul_assoc]

inductive Tape (K : Type) (k : ℕ) : ℕ → Type where
  | inputs : Tape K k k
  | append {n : ℕ} (prior : Tape K k n) (op : Op K n) : Tape K k (n+1)

def Tape.run : {n : ℕ} → Tape K k n → (Fin k → K) → (Fin n → K)
  | _,.inputs,x => x
  | _,.append prior op,x =>
    let v := prior.run x
    Fin.snoc v (op.eval v)

def Tape.reverse : {n : ℕ} → Tape K k n → (Fin n → K) → (Fin k → K)
  | _,.inputs,u => u
  | _,.append (n := n) prior op,u =>
    prior.reverse ((fun i => u i.castSucc) + op.scatter (u (Fin.last n)))

theorem Tape.dot_reverse (T : Tape K k n) (u : Fin n → K) (x : Fin k → K) :
    dot (T.reverse u) x = dot u (T.run x) := by
  induction T with
  | inputs => rfl
  | @append n prior op ih =>
    rw [reverse,ih]
    change dot _ (prior.run x) = ∑ i : Fin (n+1), u i * (Fin.snoc (prior.run x) (op.eval (prior.run x)) : Fin (n+1) → K) i
    rw [Fin.sum_univ_castSucc]
    simp only [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib,Fin.snoc_castSucc,Fin.snoc_last]
    exact congrArg ((∑ j, u j.castSucc * prior.run x j) + ·)
      (op.dot_scatter (u (Fin.last n)) (prior.run x))

/-- A constant zero output contributes no wire. Multiple physical outputs
referencing the same wire add their independent weights. -/
def outputs (atWire : Fin t → Option (Fin n)) (v : Fin n → K) (j : Fin t) : K :=
  (atWire j).elim 0 v

def collect (atWire : Fin t → Option (Fin n)) (u : Fin t → K) : Fin n → K :=
  ∑ j, (atWire j).elim 0 (fun i => Pi.single i (u j))

theorem dot_collect (atWire : Fin t → Option (Fin n)) (u : Fin t → K) (v : Fin n → K) :
    dot (collect atWire u) v = dot u (outputs atWire v) := by
  unfold dot collect
  simp_rw [Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  cases h : atWire j with
  | none => simp [outputs,h]
  | some i => simpa [outputs,h,dot] using (single_dot i (u j) v)

theorem recorded_transpose (T : Tape K k n) (atWire : Fin t → Option (Fin n))
    (u : Fin t → K) (x : Fin k → K) :
    dot (T.reverse (collect atWire u)) x = dot u (outputs atWire (T.run x)) := by
  rw [T.dot_reverse,dot_collect]

/-- An encoder computing the site's public map gives exactly the input
coefficients consumed by the first recursive opening. -/
theorem coefficients (T : Tape K k n) (atWire : Fin t → Option (Fin n))
    (A : (Fin k → K) →ₗ[K] (Fin t → K))
    (forward : ∀ x, outputs atWire (T.run x) = A x) (u : Fin t → K) :
    T.reverse (collect atWire u) = ProjectedRootClaims.transpose A u := by
  funext i
  have h := recorded_transpose T atWire u (Pi.single i 1)
  rw [forward] at h
  unfold dot at h
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at h
  simpa [ProjectedRootClaims.transpose] using h

/-- For a contiguous systematic codeword, the first `k` entries of `y`
also supply the encoder input. Transposing the public encoder moves every
encoded-output residual to a coefficient of the original `k+t` cells. -/
theorem systematic_residual_transpose
    (A : (Fin k → K) →ₗ[K] (Fin (k + t) → K))
    (u y : Fin (k + t) → K) :
    (∑ j, u j * (y j - A (fun i => y (Fin.castAdd t i)) j)) =
      (∑ i : Fin k,
        (u (Fin.castAdd t i) - ProjectedRootClaims.transpose A u i) *
          y (Fin.castAdd t i)) +
      ∑ i : Fin t, u (Fin.natAdd k i) * y (Fin.natAdd k i) := by
  simp only [mul_sub, Finset.sum_sub_distrib,
    ProjectedRootClaims.transpose_dot, Fin.sum_univ_add]
  simp only [sub_mul, Finset.sum_sub_distrib]
  abel

end GordieHowe.Folding.AggregateNativeTranspose
