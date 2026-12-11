-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivateNonce

@[expose] public section

/-!
# Source-shaped native corner rows of the compact binary leaf

These lists retain the source operand order and numeric slots of the C++
`AggregateFieldProgram<GF2_256>` rows. Zero coefficients are filtered by
the C++ emitter; their inclusion does not change row evaluation.
-/

namespace GordieHowe.Folding.V2SignedPrivateCorners

open GordieHowe GordieHowe.Folding.V2SignedPrivateOuter
open GordieHowe.Folding.V2SignedPrivateLeaf
open GordieHowe.Folding.SwitchFields

structure Corner where
  left : ℕ
  right : ℕ
  coefficient : GF2_256
  deriving DecidableEq, Repr

def Corner.eval (v : ℕ → GF2_256) (c : Corner) : GF2_256 :=
  c.coefficient * v c.left * v c.right

def rowEval (v : ℕ → GF2_256) (row : List Corner) : GF2_256 :=
  (row.map (Corner.eval v)).sum

/-- `gate` suppresses zero-weight source terms before storing corners. -/
def nonzeroRow (row : List Corner) : List Corner :=
  row.filter fun c => c.coefficient ≠ 0

theorem nonzeroRow_eval (v : ℕ → GF2_256) (row : List Corner) :
    rowEval v (nonzeroRow row) = rowEval v row := by
  induction row with
  | nil => rfl
  | cons c cs ih =>
      by_cases hc : c.coefficient = 0
      · simpa [nonzeroRow, rowEval, hc, Corner.eval] using ih
      · simpa [nonzeroRow, rowEval, hc] using ih

theorem rowEval_append (v : ℕ → GF2_256) (a b : List Corner) :
    rowEval v (a ++ b) = rowEval v a + rowEval v b := by
  simp [rowEval]

structure Slots where
  nonceBit : Fin 512 → ℕ
  wordCell : Fin 56 → ℕ
  wordBit : Fin 56 → Fin 128 → ℕ
  inverseCell : Fin 54 → ℕ

/-- The C++ value convention: slot zero is constant one. -/
def Interprets (s : Slots) (v : ℕ → GF2_256)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256) : Prop :=
  v 0 = 1 ∧
  (∀ i, v (s.wordCell i) = cells i) ∧
  (∀ i b, v (s.wordBit i b) = booleanValue (bits i b)) ∧
  (∀ i, v (s.inverseCell i) = inverse i)

/-- Closed public tables computed once by the evaluator. Every row reads the
same 128 basis powers and Frobenius differences by index. -/
def basisPowers : Array GF2_256 :=
  Array.ofFn (fun b : Fin 128 => binaryRoot ^ b.val)

def basisPower (b : Fin 128) : GF2_256 :=
  basisPowers[b.val]'(by simp [basisPowers])

def frobeniusDiffs : Array GF2_256 :=
  Array.ofFn (fun b : Fin 128 => outerDelta (basisPower b))

def frobeniusDiff (b : Fin 128) : GF2_256 :=
  frobeniusDiffs[b.val]'(by simp [frobeniusDiffs])

theorem basisPower_eq (b : Fin 128) :
    basisPower b = binaryRoot ^ b.val := by
  simp [basisPower, basisPowers]

theorem frobeniusDiff_eq (b : Fin 128) :
    frobeniusDiff b = outerDelta (binaryRoot ^ b.val) := by
  simp [frobeniusDiff, frobeniusDiffs, basisPower_eq]

def wordRow (s : Slots) (i : Fin 56) : List Corner :=
  ⟨s.wordCell i, 0, 1⟩ ::
    List.ofFn (fun b : Fin 128 =>
      ⟨s.wordBit i b, 0, basisPower b⟩)

theorem wordRow_legacy (s : Slots) (i : Fin 56) :
    wordRow s i = ⟨s.wordCell i, 0, 1⟩ ::
      List.ofFn (fun b : Fin 128 =>
        ⟨s.wordBit i b, 0, binaryRoot ^ b.val⟩) := by
  simp only [wordRow, basisPower_eq]

theorem wordRow_eval (s : Slots) (v : ℕ → GF2_256)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (h : Interprets s v bits cells inverse) (i : Fin 56) :
    rowEval v (wordRow s i) = cells i + liftBits (bits i) := by
  obtain ⟨hzero, hword, hbit, _⟩ := h
  simp only [rowEval, wordRow, List.map_cons, List.map_ofFn,
    List.sum_cons, List.sum_ofFn, Function.comp_apply, Corner.eval,
    hzero, hword i, hbit, one_mul, mul_one, basisPower_eq]
  rw [liftBits_native_powers]
  apply congrArg (cells i + ·)
  apply Finset.sum_congr rfl
  intro b _
  cases bits i b <;> simp [booleanValue]

noncomputable def linearTerms (s : Slots) (a : Fin 54 → GF2_128) : List Corner :=
  List.ofFn fun i : Fin 54 =>
    ⟨s.wordCell i.succ.succ, 0, binaryEmbedding (a i)⟩

theorem linearTerms_eval (s : Slots) (v : ℕ → GF2_256)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (h : Interprets s v bits cells inverse)
    (a : Fin 54 → GF2_128) :
    rowEval v (linearTerms s a) = weightedCells a cells := by
  obtain ⟨hzero, hword, _, _⟩ := h
  simp only [rowEval, linearTerms, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, Corner.eval, hzero, hword, mul_one,
    weightedCells]

/-- Source `gate(p,next,r_terms)`: 54 sent terms, one constant, output R.
Characteristic two makes the source `mone` output coefficient equal one. -/
noncomputable def rRow (s : Slots) (base : GF2_128 × GF2_128)
    (a placeholder : Fin 54 → GF2_128) : List Corner :=
  linearTerms s a ++
    [⟨0, 0, binaryEmbedding
      (base.1 + V2OpeningPrivateLeaf.weighted a placeholder)⟩,
     ⟨s.wordCell 1, 0, 1⟩]

noncomputable def fRow (s : Slots) (base : GF2_128 × GF2_128)
    (beta placeholder : Fin 54 → GF2_128) (betaR : GF2_128) : List Corner :=
  linearTerms s beta ++
    [⟨0, 0, binaryEmbedding
      (base.2 + betaR * base.1 +
        V2OpeningPrivateLeaf.weighted beta placeholder)⟩,
     ⟨s.wordCell 1, 0, binaryEmbedding betaR⟩,
     ⟨s.wordCell 0, 0, 1⟩]

theorem rRow_eval (s : Slots) (v : ℕ → GF2_256)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (h : Interprets s v bits cells inverse)
    (base : GF2_128 × GF2_128)
    (a placeholder : Fin 54 → GF2_128) :
    rowEval v (rRow s base a placeholder) =
      weightedCells a cells +
      binaryEmbedding (base.1 + V2OpeningPrivateLeaf.weighted a placeholder) +
      cells 1 := by
  have hlin := linearTerms_eval s v bits cells inverse h a
  obtain ⟨hzero, hword, _, _⟩ := h
  simp [rRow, rowEval, List.map_append, List.sum_append, Corner.eval,
    hzero, hword, rowEval] at hlin ⊢
  rw [hlin]
  ring

theorem fRow_eval (s : Slots) (v : ℕ → GF2_256)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (h : Interprets s v bits cells inverse)
    (base : GF2_128 × GF2_128)
    (beta placeholder : Fin 54 → GF2_128) (betaR : GF2_128) :
    rowEval v (fRow s base beta placeholder betaR) =
      weightedCells beta cells +
      binaryEmbedding (base.2 + betaR * base.1 +
        V2OpeningPrivateLeaf.weighted beta placeholder) +
      binaryEmbedding betaR * cells 1 + cells 0 := by
  have hlin := linearTerms_eval s v bits cells inverse h beta
  obtain ⟨hzero, hword, _, _⟩ := h
  simp [fRow, rowEval, List.map_append, List.sum_append, Corner.eval,
    hzero, hword, rowEval] at hlin ⊢
  rw [hlin]
  ring

/-- The exact short/full Frobenius row emitted after the SHA gate block.
Zero coefficients are omitted, as in `bind_one`. -/
def frobeniusRow (s : Slots) (i : Fin 54) (short : Bool) : List Corner :=
  (if short then [] else [⟨0, 0, 1⟩]) ++
    nonzeroRow (List.ofFn fun b : Fin 128 =>
      ⟨s.wordBit i.succ.succ b,
        if short then 0 else s.inverseCell i,
        frobeniusDiff b⟩)

theorem frobeniusRow_legacy (s : Slots) (i : Fin 54) (short : Bool) :
    frobeniusRow s i short =
      (if short then [] else [⟨0, 0, 1⟩]) ++
        nonzeroRow (List.ofFn fun b : Fin 128 =>
          ⟨s.wordBit i.succ.succ b,
            if short then 0 else s.inverseCell i,
            outerDelta (binaryRoot ^ b.val)⟩) := by
  simp only [frobeniusRow, frobeniusDiff_eq]

/-- Executable realization of the proved embedding for trace checking. -/
def binaryLiftExec (x : GF2_128) : GF2_256 :=
  ∑ i : Fin 128, if gf2_128Unpack x i then basisPower i else 0

theorem binaryLiftExec_legacy (x : GF2_128) :
    binaryLiftExec x =
      ∑ i : Fin 128, if gf2_128Unpack x i then binaryRoot ^ i.val else 0 := by
  simp only [binaryLiftExec, basisPower_eq]

theorem binaryLiftExec_eq (x : GF2_128) :
    binaryLiftExec x = binaryEmbedding x := by
  calc
    binaryLiftExec x =
        ∑ i : Fin 128,
          if gf2_128Unpack x i then binaryEmbedding (gf2_128E i) else 0 := by
            simp only [binaryLiftExec, basisPower_eq, lifted_basis_native]
    _ = binaryEmbedding
          (∑ i : Fin 128, if gf2_128Unpack x i then gf2_128E i else 0) := by
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro i _
            split_ifs <;> simp
    _ = binaryEmbedding x := by rw [gf2_128_pack_unpack]

def linearTermsExec (s : Slots) (a : Fin 54 → GF2_128) : List Corner :=
  List.ofFn fun i : Fin 54 =>
    ⟨s.wordCell i.succ.succ, 0, binaryLiftExec (a i)⟩

theorem linearTermsExec_eq (s : Slots) (a : Fin 54 → GF2_128) :
    linearTermsExec s a = linearTerms s a := by
  simp [linearTermsExec, linearTerms, binaryLiftExec_eq]

def rRowExec (s : Slots) (base : GF2_128 × GF2_128)
    (a placeholder : Fin 54 → GF2_128) : List Corner :=
  linearTermsExec s a ++
    [⟨0, 0, binaryLiftExec
      (base.1 + V2OpeningPrivateLeaf.weighted a placeholder)⟩,
     ⟨s.wordCell 1, 0, 1⟩]

theorem rRowExec_eq (s : Slots) (base : GF2_128 × GF2_128)
    (a placeholder : Fin 54 → GF2_128) :
    rRowExec s base a placeholder = rRow s base a placeholder := by
  simp [rRowExec, rRow, linearTermsExec_eq, binaryLiftExec_eq]

def fRowExec (s : Slots) (base : GF2_128 × GF2_128)
    (beta placeholder : Fin 54 → GF2_128) (betaR : GF2_128) : List Corner :=
  linearTermsExec s beta ++
    [⟨0, 0, binaryLiftExec
      (base.2 + betaR * base.1 +
        V2OpeningPrivateLeaf.weighted beta placeholder)⟩,
     ⟨s.wordCell 1, 0, binaryLiftExec betaR⟩,
     ⟨s.wordCell 0, 0, 1⟩]

theorem fRowExec_eq (s : Slots) (base : GF2_128 × GF2_128)
    (beta placeholder : Fin 54 → GF2_128) (betaR : GF2_128) :
    fRowExec s base beta placeholder betaR =
      fRow s base beta placeholder betaR := by
  simp [fRowExec, fRow, linearTermsExec_eq, binaryLiftExec_eq]

set_option maxRecDepth 4096 in
theorem frobeniusRow_eval (s : Slots) (v : ℕ → GF2_256)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (h : Interprets s v bits cells inverse)
    (hbind : WordBinds bits cells)
    (i : Fin 54) (short : Bool) :
    rowEval v (frobeniusRow s i short) =
      if short then outerDelta (cells i.succ.succ)
      else 1 + outerDelta (cells i.succ.succ) * inverse i := by
  obtain ⟨hzero, _, hbit, hinv⟩ := h
  have hfield := hbind i.succ.succ
  have hterms (right : ℕ) :
      rowEval v (nonzeroRow (List.ofFn fun b : Fin 128 =>
        ⟨s.wordBit i.succ.succ b, right,
          frobeniusDiff b⟩)) =
      outerDelta (cells i.succ.succ) * v right := by
    rw [nonzeroRow_eval]
    simp only [rowEval, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply, Corner.eval, hbit, frobeniusDiff_eq]
    calc
      (∑ b : Fin 128,
        outerDelta (binaryRoot ^ b.val) *
          booleanValue (bits i.succ.succ b) * v right) =
        (∑ b : Fin 128,
          if bits i.succ.succ b then outerDelta (binaryRoot ^ b.val) else 0) *
          v right := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _
          cases bits i.succ.succ b <;> simp [booleanValue]
      _ = outerDelta (cells i.succ.succ) * v right := by
        rw [← outerDelta_liftBits, ← hfield]
  cases short with
  | true =>
      simp only [frobeniusRow, ↓reduceIte, List.nil_append]
      rw [hterms 0, hzero]
      simp
  | false =>
      simp only [frobeniusRow, Bool.false_eq_true, ↓reduceIte]
      rw [rowEval_append, hterms (s.inverseCell i), hinv i]
      simp [rowEval, Corner.eval, hzero]

/-- Source row acceptance implies the exact typed 56-word and 54 canonical
gate relation used by the compact-leaf extraction theorem. -/
theorem cornerRows_sound (s : Slots) (v : ℕ → GF2_256)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (h : Interprets s v bits cells inverse)
    (base : GF2_128 × GF2_128)
    (a beta : Fin 54 → GF2_128) (betaR : GF2_128)
    (placeholder : Fin 54 → GF2_128)
    (short : Fin 54 → Bool)
    (hword : ∀ i : Fin 56, rowEval v (wordRow s i) = 0)
    (hr : rowEval v (nonzeroRow (rRow s base a placeholder)) = 0)
    (hf : rowEval v (nonzeroRow (fRow s base beta placeholder betaR)) = 0)
    (hcanon : ∀ i : Fin 54,
      rowEval v (frobeniusRow s i (short i)) = 0) :
    PayloadGates base a beta betaR placeholder bits cells ∧
      CanonicalGates short bits cells inverse := by
  have hbind : WordBinds bits cells := by
    intro i
    have hh := hword i
    rw [wordRow_eval s v bits cells inverse h i] at hh
    exact (eq_sub_of_add_eq hh).trans (by simp [CharTwo.neg_eq])
  have hr' : rowEval v (rRow s base a placeholder) = 0 := by
    rw [← nonzeroRow_eval]
    exact hr
  have hf' : rowEval v (fRow s base beta placeholder betaR) = 0 := by
    rw [← nonzeroRow_eval]
    exact hf
  have hR : cells 1 + weightedCells a cells +
      binaryEmbedding base.1 + liftedWeighted a placeholder = 0 := by
    rw [rRow_eval s v bits cells inverse h, map_add] at hr'
    rw [liftedWeighted_eq]
    linear_combination hr'
  have hF : cells 0 + binaryEmbedding betaR * cells 1 +
      weightedCells beta cells + binaryEmbedding base.2 +
      binaryEmbedding betaR * binaryEmbedding base.1 +
      liftedWeighted beta placeholder = 0 := by
    rw [fRow_eval s v bits cells inverse h, map_add, map_add] at hf'
    rw [liftedWeighted_eq, ← map_mul]
    linear_combination hf'
  refine ⟨⟨hbind, hR, hF⟩, ?_⟩
  intro i
  have hh := hcanon i
  rw [frobeniusRow_eval s v bits cells inverse h hbind i (short i)] at hh
  by_cases hi : short i = true
  · simpa [CanonicalGates, hi] using hh
  · have hf : short i = false := Bool.eq_false_iff.mpr hi
    simpa [CanonicalGates, hf] using hh

/-- A typed native local witness satisfies every source-shaped compact
corner row, including the 54 full/short canonicality rows. -/
theorem cornerRows_complete (s : Slots) (v : ℕ → GF2_256)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (h : Interprets s v bits cells inverse)
    (base : GF2_128 × GF2_128)
    (a beta : Fin 54 → GF2_128) (betaR : GF2_128)
    (placeholder : Fin 54 → GF2_128)
    (short : Fin 54 → Bool)
    (hgates : PayloadGates base a beta betaR placeholder bits cells)
    (hcanon : CanonicalGates short bits cells inverse) :
    (∀ i : Fin 56, rowEval v (wordRow s i) = 0) ∧
      rowEval v (nonzeroRow (rRow s base a placeholder)) = 0 ∧
      rowEval v (nonzeroRow (fRow s base beta placeholder betaR)) = 0 ∧
      (∀ i : Fin 54, rowEval v (frobeniusRow s i (short i)) = 0) := by
  obtain ⟨hbind, hr, hf⟩ := hgates
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [wordRow_eval s v bits cells inverse h i, hbind i]
    exact CharTwo.add_self_eq_zero _
  · rw [nonzeroRow_eval, rRow_eval s v bits cells inverse h, map_add]
    rw [liftedWeighted_eq] at hr
    linear_combination hr
  · rw [nonzeroRow_eval, fRow_eval s v bits cells inverse h,
      map_add, map_add, map_mul]
    rw [liftedWeighted_eq] at hf
    linear_combination hf
  · intro i
    rw [frobeniusRow_eval s v bits cells inverse h hbind i (short i)]
    by_cases hi : short i = true
    · simpa [hi] using hcanon i
    · have hf : short i = false := Bool.eq_false_iff.mpr hi
      simpa [hf] using hcanon i

end GordieHowe.Folding.V2SignedPrivateCorners
