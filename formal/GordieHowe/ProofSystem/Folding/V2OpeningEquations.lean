-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2EvaluationTranscript
public import GordieHowe.ProofSystem.PolyTest.Fold

@[expose] public section

/-!
# Equations on the V2 wallet verifier's opened columns

The evaluation sumcheck starts at sigma plus rho times the public target.
Its endpoint is an inner product with the parsed E vector. Two rows are
omitted on the wire. E determines R from the gamma, rho and wiring weights.
The low extension of H and its remaining interpolation points determine the
mask fstar. These are the two values hashed together with the sent columns.
The equations below are for one field, after wiring and Fiat–Shamir replay.
-/

namespace GordieHowe.Folding.V2OpeningEquations

open GordieHowe.LigeroInterpolation GordieHowe.PolyTest
open V2ResponseReplay V2EvaluationTranscript

variable {K : Type} [Field K]
variable {block s nk g l kS q n κ : ℕ}

/-- The value entering the first evaluation sumcheck round. -/
def initial (r : Responses K block s nk) (ch : Challenges K g l nk kS)
    (target : Fin l → K) : K :=
  r.2 0 + ch.rho * ∑ j, target j * ch.gammaAlpha (Fin.natAdd g j)

/-- The first kappa entries of the cube have witness columns; the remaining
cube entries are zero. The mask prefix in E starts at zero and the witness
part begins at t, exactly as in the native dot check. -/
def endpoint (t : ℕ) (ht : t + κ ≤ block) (r : Responses K block s nk)
    (ch : Challenges K g l nk kS) : K :=
  ∑ i : Fin κ, Fold.eqWeight ch.point i.val * eResponse r ⟨t+i.val, by omega⟩

def sumcheckAccepts (t : ℕ) (ht : t + κ ≤ block) (r : Responses K block s nk)
    (ch : Challenges K g l nk kS) (target : Fin l → K) : Prop :=
  let pair := fun i => (pairAt r.2 i 0, pairAt r.2 i 1)
  Fold.claims (initial r ch target) pair ch.point (Fin.last nk) = endpoint t ht r ch

/-- The public wiring vector A is the result of accumulating the constraint
rows using alpha, including contributions fixed before this opening test. -/
def rowWeight (ch : Challenges K g l nk kS) (A : Fin g → Fin κ → K) (w : Fin g) : K :=
  ch.gammaAlpha (Fin.castAdd l w) +
    ch.rho * ∑ i : Fin κ, Fold.eqWeight ch.point i.val * A w i

/-- Column contributions of all rows that were actually sent on the wire. -/
def sentSum (ch : Challenges K g l nk kS) (A : Fin g → Fin κ → K)
    (rPrime : Fin q → K) (wit : Fin g → Fin q → K) (j : Fin q) : K :=
  Fold.linear ch.point * rPrime j + ∑ w, rowWeight ch A w * wit w j

/-- Reconstruct the omitted R row by subtracting the sent-row sum from E. -/
def solvedR (e : Fin q → K) (sent : Fin q → K) : Fin q → K := fun j => e j - sent j

theorem solvedR_iff (e sent R : Fin q → K) :
    (∀ j, R j + sent j = e j) ↔ R = solvedR e sent := by
  constructor
  · intro h
    funext j
    exact eq_sub_of_add_eq (h j)
  · rintro rfl j
    simp [solvedR]

/-- Extend H from the low map and its s extra nodes. The caller provides V,
the public vanishing polynomial of the first block nodes. -/
def extendedH (upper : Fin s → K) (high : Fin s → K) (low V : K → K) (y : K) : K :=
  low y + V y * interpolateEval upper (fun i => (high i - low (upper i)) / V (upper i)) y

theorem extendedH_on_low (upper : Fin s → K) (high : Fin s → K) (low V : K → K)
    (y : K) (h : V y = 0) : extendedH upper high low V y = low y := by
  simp [extendedH, h]

theorem extendedH_on_upper (upper : Fin s → K) (hi : Function.Injective upper)
    (high : Fin s → K) (low V : K → K) (i : Fin s) (hn : V (upper i) ≠ 0) :
    extendedH upper high low V (upper i) = high i := by
  rw [extendedH, ← eval_interpolate, interpolate_eval hi]
  field_simp
  ring

/-- The polynomial row-batching coefficients, evaluated at an opened point. -/
def batchRow (b : Fin (s+1) → K) (y : K) : K := ∑ i, b i * y^i.val

/-- Fstar is the second omitted row. The first two batched rows are R and R',
followed by the g witness rows. -/
def batchSum (y : K) (bR bR' : Fin (s+1) → K) (bw : Fin g → Fin (s+1) → K)
    (R R' : K) (wit : Fin g → K) : K :=
  batchRow bR y * R + batchRow bR' y * R' + ∑ w, batchRow (bw w) y * wit w

/-- For any candidate column and authenticated position, these two native
opening equations have exactly the two values produced by reconstruction.
In particular a prover cannot supply an independent R in the H equation. -/
theorem reconstruct_iff (e h sent : K) (R fstar : K) (batched : K → K) :
    R + sent = e ∧ fstar + batched R = h ↔
    R = e - sent ∧ fstar = h - batched (e - sent) := by
  constructor
  · rintro ⟨hr, hf⟩
    have he := eq_sub_of_add_eq hr
    exact ⟨he, he ▸ eq_sub_of_add_eq hf⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The encoded positions, including the logical block and the extra H
nodes, in native order. All interpolation points are fixed by the verifier. -/
structure Grid (K : Type) (block s n : ℕ) where
  y : Fin n → K
  distinct : Function.Injective y
  fits : block + s ≤ n

def Grid.base (G : Grid K block s n) (i : Fin block) : Fin n :=
  ⟨i.val, by have := G.fits; omega⟩

def Grid.upper (G : Grid K block s n) (i : Fin s) : Fin n :=
  ⟨block + i.val, by have := G.fits; omega⟩

def Grid.leaf (G : Grid K block s n) (i : Fin (n-block)) : Fin n :=
  ⟨block + i.val, by have := G.fits; omega⟩

/-- Native V(Y) is Y^block minus the low extension of that monomial. -/
def Grid.v (G : Grid K block s n) (j : Fin n) : K :=
  let nodes := fun i => G.y (G.base i)
  G.y j ^ block - interpolateEval nodes (fun i => nodes i ^ block) (G.y j)

/-- The H response at an encoded position computed using only the claimed
low map and the parsed upper entries. -/
def Grid.hAt (G : Grid K block s n) (r : Responses K block s nk)
    (low : Fin n → K) (j : Fin n) : K :=
  low j + G.v j *
    interpolateEval (fun i => G.y (G.upper i))
      (fun i => (r.1 (Fin.natAdd block i) - low (G.upper i)) / G.v (G.upper i)) (G.y j)

/-- The sent row at index zero is R'. The remaining g rows carry witnesses. -/
structure Entries (K : Type) (g q : ℕ) where
  rPrime : Fin q → K
  witness : Fin g → Fin q → K

/-- Coefficients from the batching point before H. -/
structure Batch (K : Type) (g s : ℕ) where
  r : Fin (s+1) → K
  rPrime : Fin (s+1) → K
  witness : Fin g → Fin (s+1) → K

/-- Compute both omitted elements of a queried column from the two
extension outputs and the wallet's own transcript. -/
def reconstruct (G : Grid K block s n) (r : Responses K block s nk)
    (ch : Challenges K g l nk kS) (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n - block))
    (eExt hExt : Fin n → K) (j : Fin q) : K × K :=
  let pos := G.leaf (ix j)
  let R := eExt pos - sentSum ch A sent.rPrime sent.witness j
  let batched := batchSum (G.y pos) b.r b.rPrime b.witness R
    (sent.rPrime j) (fun i => sent.witness i j)
  (R, G.hAt r hExt pos - batched)

/-- For every queried position, the computed pair is the unique solution
of both native equations, including the dependence of fstar on R. -/
theorem reconstruct_spec (G : Grid K block s n) (r : Responses K block s nk)
    (ch : Challenges K g l nk kS) (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n - block))
    (eExt hExt : Fin n → K) (j : Fin q) (R fstar : K) :
    let pos := G.leaf (ix j)
    (R + sentSum ch A sent.rPrime sent.witness j = eExt pos ∧
      fstar + batchSum (G.y pos) b.r b.rPrime b.witness R (sent.rPrime j)
        (fun i => sent.witness i j) = G.hAt r hExt pos) ↔
    (R, fstar) = reconstruct G r ch b A sent ix eExt hExt j := by
  dsimp only
  rw [reconstruct, Prod.mk.injEq]
  apply reconstruct_iff

/-- Row order in the native leaf hash, including both solved rows. -/
def column (rf : K × K) (sent : Entries K g q) (j : Fin q) : Fin (g+3) → K :=
  Fin.cons rf.2 (Fin.cons rf.1 (Fin.cons (sent.rPrime j) (fun i => sent.witness i j)))

end GordieHowe.Folding.V2OpeningEquations
