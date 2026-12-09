-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningMixedDelta
public import GordieHowe.ProofSystem.Folding.V2OpeningBatchHorner
public import GordieHowe.ProofSystem.Folding.V2AuthenticatedOpening

@[expose] public section

/-!
# The 54 private words and two affine omitted-row equations

The compact signed-wallet block supplies one R' word and 53 witness words
at a selected H query. Its two affine rows use coefficients already drawn
by the public verifier. The original E and H response terms cancel against
the public placeholder reconstruction.
-/

namespace GordieHowe.Folding.V2OpeningPrivateLeaf

open V2OpeningEquations V2OpeningMixedDelta V2AuthenticatedOpening
open GordieHowe.PolyTest

variable {K : Type} [Field K]
variable {block s nk g l kS q n κ : ℕ}

/-- Native wire order: R' followed by all `g` sent witness rows. -/
def wordsOf (sent : Entries K g q) (j : Fin q) : Fin (g+1) → K :=
  Fin.cons (sent.rPrime j) (fun i => sent.witness i j)

/-- Replace just the selected query of a public placeholder table. -/
def privateEntries (placeholder : Entries K g q) (j : Fin q)
    (words : Fin (g+1) → K) : Entries K g q where
  rPrime k := if k = j then words 0 else placeholder.rPrime k
  witness i k := if k = j then words i.succ else placeholder.witness i k

theorem wordsOf_private (placeholder : Entries K g q) (j : Fin q)
    (words : Fin (g+1) → K) :
    wordsOf (privateEntries placeholder j words) j = words := by
  funext i
  cases i using Fin.cases with
  | zero => simp [wordsOf, privateEntries]
  | succ i => simp [wordsOf, privateEntries]

/-- The first row's coefficient vector, exactly C++ `coeff[0..54)`. -/
def rowCoefficients (ch : V2EvaluationTranscript.Challenges K g l nk kS)
    (A : Fin g → Fin κ → K) : Fin (g+1) → K :=
  Fin.cons (Fold.linear ch.point) (rowWeight ch A)

/-- The batch coefficients for R' and the sent rows at one sampled point. -/
def batchCoefficients (b : Batch K g s) (y : K) : Fin (g+1) → K :=
  Fin.cons (batchRow b.rPrime y) (fun i => batchRow (b.witness i) y)

def weighted (a words : Fin (g+1) → K) : K :=
  ∑ i, a i * words i

theorem weighted_row (ch : V2EvaluationTranscript.Challenges K g l nk kS)
    (A : Fin g → Fin κ → K) (sent : Entries K g q) (j : Fin q) :
    weighted (rowCoefficients ch A) (wordsOf sent j) =
      sentSum ch A sent.rPrime sent.witness j := by
  simp [weighted, rowCoefficients, wordsOf, sentSum, Fin.sum_univ_succ]

theorem weighted_batch (b : Batch K g s) (y : K)
    (sent : Entries K g q) (j : Fin q) :
    weighted (batchCoefficients b y) (wordsOf sent j) =
      batchRow b.rPrime y * sent.rPrime j +
        ∑ i, batchRow (b.witness i) y * sent.witness i j := by
  simp [weighted, batchCoefficients, wordsOf, Fin.sum_univ_succ]

/-- The two gates emitted by `SignedWalletPrivateLeafBlock::bind_one`, written
over the inner field. In characteristic two the C++ row's additions are these
same equations. -/
def Rows (base : K × K) (a beta : Fin (g+1) → K) (betaR : K)
    (placeholderWords words : Fin (g+1) → K) (R fstar : K) : Prop :=
  R + weighted a words = base.1 + weighted a placeholderWords ∧
  fstar + betaR * R + weighted beta words =
    base.2 + betaR * base.1 + weighted beta placeholderWords

/-- In the native binary field, the C++ gates add the public baseline
constant and the weighted private words; subtraction equals addition. -/
theorem rows_charTwo [CharP K 2]
    (base : K × K) (a beta : Fin (g+1) → K) (betaR : K)
    (placeholderWords words : Fin (g+1) → K) (R fstar : K) :
    Rows base a beta betaR placeholderWords words R fstar ↔
    R = base.1 + weighted a placeholderWords + weighted a words ∧
    fstar = base.2 + betaR * base.1 + weighted beta placeholderWords +
      betaR * R + weighted beta words := by
  constructor
  · rintro ⟨hr, hf⟩
    constructor
    · have h := eq_sub_of_add_eq hr
      simpa only [CharTwo.sub_eq_add] using h
    · have hh : fstar + (betaR * R + weighted beta words) =
          base.2 + betaR * base.1 + weighted beta placeholderWords := by
        linear_combination hf
      have h := eq_sub_of_add_eq hh
      simpa only [CharTwo.sub_eq_add, add_assoc] using h
  · rintro ⟨hr, hf⟩
    constructor
    · rw [hr]
      have hh := CharTwo.add_self_eq_zero (weighted a words)
      linear_combination hh
    · rw [hf]
      have h1 := CharTwo.add_self_eq_zero (betaR * R)
      have h2 := CharTwo.add_self_eq_zero (weighted beta words)
      linear_combination h1 + h2

theorem rows_iff_native
    (G : Grid K block s n) (r : V2ResponseReplay.Responses K block s nk)
    (ch : V2EvaluationTranscript.Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (placeholder : Entries K g q)
    (ix : Fin q ↪ Fin (n - block))
    (eExt hExt : Fin n → K) (j : Fin q)
    (base : K × K)
    (hbase : base = reconstruct G r ch b A placeholder ix eExt hExt j)
    (words : Fin (g+1) → K) (R fstar : K) :
    Rows base (rowCoefficients ch A)
      (batchCoefficients b (G.y (G.leaf (ix j))))
      (batchRow b.r (G.y (G.leaf (ix j))))
      (wordsOf placeholder j) words R fstar ↔
    (R, fstar) = reconstruct G r ch b A
      (privateEntries placeholder j words) ix eExt hExt j := by
  let actual := privateEntries placeholder j words
  have hw : wordsOf actual j = words := wordsOf_private placeholder j words
  have hrowBase : base.1 +
      sentSum ch A placeholder.rPrime placeholder.witness j =
      eExt (G.leaf (ix j)) := by
    rw [hbase]
    simp [reconstruct]
  have hbatchBase : base.2 +
      batchSum (G.y (G.leaf (ix j))) b.r b.rPrime b.witness base.1
        (placeholder.rPrime j) (fun i => placeholder.witness i j) =
      G.hAt r hExt (G.leaf (ix j)) := by
    rw [hbase]
    simp [reconstruct]
  have hrowActual : weighted (rowCoefficients ch A) words =
      sentSum ch A actual.rPrime actual.witness j := by
    rw [← hw, weighted_row]
  have hrowPlace := weighted_row ch A placeholder j
  have hbatchActual : batchRow b.r (G.y (G.leaf (ix j))) * R +
      weighted (batchCoefficients b (G.y (G.leaf (ix j)))) words =
      batchSum (G.y (G.leaf (ix j))) b.r b.rPrime b.witness R
        (actual.rPrime j) (fun i => actual.witness i j) := by
    rw [← hw, weighted_batch]
    simp only [batchSum]
    ring
  have hbatchPlace : batchRow b.r (G.y (G.leaf (ix j))) * base.1 +
      weighted (batchCoefficients b (G.y (G.leaf (ix j))))
        (wordsOf placeholder j) =
      batchSum (G.y (G.leaf (ix j))) b.r b.rPrime b.witness base.1
        (placeholder.rPrime j) (fun i => placeholder.witness i j) := by
    rw [weighted_batch]
    simp only [batchSum]
    ring
  apply Iff.trans ?_ (V2OpeningEquations.reconstruct_spec
    G r ch b A actual ix eExt hExt j R fstar)
  constructor
  · rintro ⟨hr, hf⟩
    constructor
    · rw [hrowActual, hrowPlace] at hr
      calc
        R + sentSum ch A actual.rPrime actual.witness j =
            base.1 + sentSum ch A placeholder.rPrime placeholder.witness j := hr
        _ = eExt (G.leaf (ix j)) := hrowBase
    · rw [← hbatchActual]
      rw [← hbatchPlace] at hbatchBase
      calc
        fstar + (batchRow b.r (G.y (G.leaf (ix j))) * R +
            weighted (batchCoefficients b (G.y (G.leaf (ix j)))) words) =
          base.2 + (batchRow b.r (G.y (G.leaf (ix j))) * base.1 +
            weighted (batchCoefficients b (G.y (G.leaf (ix j))))
              (wordsOf placeholder j)) := by linear_combination hf
        _ = G.hAt r hExt (G.leaf (ix j)) := hbatchBase
  · rintro ⟨hr, hf⟩
    constructor
    · rw [hrowActual, hrowPlace]
      calc
        R + sentSum ch A actual.rPrime actual.witness j =
          eExt (G.leaf (ix j)) := hr
        _ = base.1 + sentSum ch A placeholder.rPrime placeholder.witness j :=
          hrowBase.symm
    · rw [← hbatchActual] at hf
      rw [← hbatchPlace] at hbatchBase
      linear_combination hf - hbatchBase

end GordieHowe.Folding.V2OpeningPrivateLeaf
