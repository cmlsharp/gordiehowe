-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.QuarticRows
public import GordieHowe.Foundations.Fields.GF2_128Dual

@[expose] public section

/-!
# The dense operand form of a quartic field batch

`batch.h` obtains the opening row's dense form by multiplying each affine
operand by `instance_weights[t] * u[j]` and accumulating its constant and
word coefficients. Here `SourceForm` records each literal source term,
including duplicates. The nested skip and Boolean-cube folds reproduce
`MaskedFieldSkip::instance_weights`. The result is the negative form used
by `QuarticRows.openingExpr`.

This covers the field-operand `AffineOperandMap` path. Keccak's bit-operand
`BitOperandMap` uses a Frobenius/trace dual map and needs a separate source
refinement before its exported fixture can instantiate this theorem.
-/

namespace GordieHowe.BatchedZerocheck.QuarticDense

open GordieHowe.BatchedZerocheck.Quartic
open GordieHowe.BatchedZerocheck.QuarticRows
open GordieHowe.Sumcheck.FieldSkip

variable {K : Type} [Field K] {w n k m : ℕ}

/-- `AffineOperandMap::Operand`, with the same ordered source terms. -/
structure SourceForm (K : Type) (m : ℕ) where
  constant : K
  terms : List (Fin m × K)

def SourceForm.eval (f : SourceForm K m) (words : Fin m → K) : K :=
  f.constant + (f.terms.map fun t => t.2 * words t.1).sum

/-- The coefficient in `AffineOperandMap::adjoint` after native
`a[word] += weight * term.k` accumulation. -/
def SourceForm.coeff (f : SourceForm K m) (word : Fin m) : K :=
  (f.terms.map fun t => if t.1 = word then t.2 else 0).sum

private theorem terms_eval_coalesced (terms : List (Fin m × K))
    (words : Fin m → K) :
    (terms.map fun t => t.2 * words t.1).sum =
      ∑ word : Fin m,
        (terms.map fun t => if t.1 = word then t.2 else 0).sum * words word := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    rw [← ih]
    simp

theorem SourceForm.eval_coalesced (f : SourceForm K m)
    (words : Fin m → K) :
    f.eval words = f.constant + ∑ word, f.coeff word * words word := by
  unfold SourceForm.eval SourceForm.coeff
  rw [terms_eval_coalesced]

private theorem weighted_forms_coalesced {α : Type} [Fintype α]
    (weight : α → K) (forms : α → SourceForm K m)
    (words : Fin m → K) :
    (∑ a, weight a * (forms a).eval words) =
      (∑ a, weight a * (forms a).constant) +
      ∑ word : Fin m,
        (∑ a, weight a * (forms a).coeff word) * words word := by
  simp_rw [SourceForm.eval_coalesced, mul_add, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro word _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Each operand at a native instance is an affine form on committed words. -/
structure SourceMap (K : Type) (w n k m : ℕ) where
  form : Fin (2^n) → Fin w → Fin k → SourceForm K m

def SourceMap.operands (M : SourceMap K w n k m) (words : Fin m → K) :
    Operands K w n k :=
  fun row z j => (M.form row z j).eval words

/-- Bind `batch.h`'s source word index to its actual witness cell. -/
def SourceCells (pads : ℕ → K) (sourceBase : ℕ)
    (words : Fin m → K) : Prop :=
  ∀ word, pads (sourceBase + word.val) = words word

/-- The source form with native witness addresses, before the adjoint
coalesces duplicate word indices into `BitForms.a`. -/
def SourceForm.toExpr (f : SourceForm K m)
    (sourceBase : ℕ) : AffineExpr K :=
  (AffineExpr.const f.constant).add
    (AffineExpr.sum f.terms fun t =>
      AffineExpr.term (sourceBase + t.1.val) t.2)

theorem SourceForm.toExpr_eval (f : SourceForm K m)
    (pads : ℕ → K) (sourceBase : ℕ) (words : Fin m → K)
    (hcells : SourceCells pads sourceBase words) :
    (f.toExpr sourceBase).eval pads = f.eval words := by
  simp only [SourceForm.toExpr, AffineExpr.eval_add,
    AffineExpr.eval_const, AffineExpr.eval_sum, AffineExpr.eval_term,
    SourceForm.eval]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [hcells t.1]

private theorem eval_univ {α : Type} [Fintype α] [DecidableEq α]
    (f : α → AffineExpr K) (pads : ℕ → K) :
    (AffineExpr.sum (Finset.univ.toList : List α) f).eval pads =
      ∑ x, (f x).eval pads := by
  rw [AffineExpr.eval_sum, Finset.sum_map_toList]

/-- The skip-domain interpolation weight `L_z(r)` from
`MaskedFieldSkip::instance_weights`. -/
def skipWeight (dom : SkipPoints K w 4) (r : K) (z : Fin w) : K :=
  Lagrange.basisEval Finset.univ dom.pt z r

/-- The actual `batch.h` adjoint expression, before coalescing terms:
`weight[t] = eq(s,row) * L_z(r)` and each operand gets `u[j]`. -/
noncomputable def denseExpr (M : SourceMap K w n k m)
    (dom : SkipPoints K w 4) (s : Fin n → K) (r : K)
    (u : Fin k → K) (sourceBase : ℕ) : AffineExpr K :=
  AffineExpr.sum (Finset.univ.toList : List (Fin k)) fun j =>
    let rows := AffineExpr.sum (Finset.univ.toList : List (Fin (2^n))) fun row =>
      let slots := AffineExpr.sum (Finset.univ.toList : List (Fin w)) fun z =>
        AffineExpr.scale (skipWeight dom r z)
          ((M.form row z j).toExpr sourceBase)
      AffineExpr.scale (PackedClaim.eqPt s row.val) slots
    AffineExpr.scale (-u j) rows

/-- Evaluation of the concrete adjoint expression recovers exactly the
multilinear terminal operand claims. -/
theorem denseExpr_eval (M : SourceMap K w n k m)
    (dom : SkipPoints K w 4) (s : Fin n → K) (r : K)
    (u : Fin k → K) (sourceBase : ℕ)
    (pads : ℕ → K) (words : Fin m → K)
    (hcells : SourceCells pads sourceBase words) :
    (denseExpr M dom s r u sourceBase).eval pads =
      -(∑ j : Fin k, u j *
        trueTerminal (M.operands words) dom s r j) := by
  simp only [denseExpr, eval_univ, AffineExpr.eval_scale,
    SourceForm.toExpr_eval _ _ _ _ hcells]
  simp only [trueTerminal, opEval, GKR.ClaimEvaluation.evalTable,
    SkipPoints.eval_interp, SkipPoints.interpEval, skipWeight]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [neg_mul]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro row _
  apply congrArg (PackedClaim.eqPt s row.val * ·)
  apply Finset.sum_congr rfl
  intro z _
  simp only [SourceMap.operands]
  ring

/-- The exact scalar multiplied into each source term by
`AffineOperandMap::adjoint`: `u[j] * eq(s,row) * L_z(r)`. -/
def nativeWeight (dom : SkipPoints K w 4) (s : Fin n → K)
    (r : K) (u : Fin k → K)
    (a : Fin k × (Fin (2^n) × Fin w)) : K :=
  u a.1 * PackedClaim.eqPt s a.2.1.val * skipWeight dom r a.2.2

/-- `forms.constant` after the native adjoint accumulation. -/
def adjointConstant (M : SourceMap K w n k m)
    (dom : SkipPoints K w 4) (s : Fin n → K)
    (r : K) (u : Fin k → K) : K :=
  ∑ a : Fin k × (Fin (2^n) × Fin w),
    nativeWeight dom s r u a * (M.form a.2.1 a.2.2 a.1).constant

/-- `forms.a[word]` after the native `a[word] += c * term.k` loop.
Duplicates at one source word are added, never discarded. -/
def adjointCoeff (M : SourceMap K w n k m)
    (dom : SkipPoints K w 4) (s : Fin n → K)
    (r : K) (u : Fin k → K) (word : Fin m) : K :=
  ∑ a : Fin k × (Fin (2^n) × Fin w),
    nativeWeight dom s r u a * (M.form a.2.1 a.2.2 a.1).coeff word

/-- The coalesced native forms evaluate to the weighted terminal operand
claim; this is the `batch.h` field-operand adjoint identity. -/
theorem adjoint_eval (M : SourceMap K w n k m)
    (dom : SkipPoints K w 4) (s : Fin n → K)
    (r : K) (u : Fin k → K) (words : Fin m → K) :
    adjointConstant M dom s r u +
      (∑ word : Fin m, adjointCoeff M dom s r u word * words word) =
      ∑ j : Fin k, u j * trueTerminal (M.operands words) dom s r j := by
  have h := weighted_forms_coalesced
    (nativeWeight dom s r u)
    (fun a => M.form a.2.1 a.2.2 a.1) words
  change (∑ a : Fin k × (Fin (2^n) × Fin w),
      nativeWeight dom s r u a * (M.form a.2.1 a.2.2 a.1).eval words) =
    adjointConstant M dom s r u +
      ∑ word : Fin m, adjointCoeff M dom s r u word * words word at h
  rw [← h]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, nativeWeight, trueTerminal, opEval,
    GKR.ClaimEvaluation.evalTable, SkipPoints.eval_interp,
    SkipPoints.interpEval, SourceMap.operands, skipWeight]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro row _
  rw [Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- The exact coalesced form used by `batch.h` for one field-operand part:
negative `forms.constant` and one coefficient per committed word. -/
noncomputable def nativeDenseExpr (M : SourceMap K w n k m)
    (dom : SkipPoints K w 4) (s : Fin n → K) (r : K)
    (u : Fin k → K) (sourceBase : ℕ) : AffineExpr K :=
  (AffineExpr.const (-adjointConstant M dom s r u)).add
    (AffineExpr.sum (Finset.univ.toList : List (Fin m)) fun word =>
      AffineExpr.term (sourceBase + word.val)
        (-adjointCoeff M dom s r u word))

theorem nativeDenseExpr_eval (M : SourceMap K w n k m)
    (dom : SkipPoints K w 4) (s : Fin n → K) (r : K)
    (u : Fin k → K) (sourceBase : ℕ)
    (pads : ℕ → K) (words : Fin m → K)
    (hcells : SourceCells pads sourceBase words) :
    (nativeDenseExpr M dom s r u sourceBase).eval pads =
      -(∑ j : Fin k, u j *
        trueTerminal (M.operands words) dom s r j) := by
  simp only [nativeDenseExpr, AffineExpr.eval_add,
    AffineExpr.eval_const, AffineExpr.eval_sum, AffineExpr.eval_term]
  rw [Finset.sum_map_toList]
  simp only [hcells, neg_mul, Finset.sum_neg_distrib]
  rw [← neg_add, adjoint_eval]
  have hwords : (fun word : Fin m => pads (sourceBase + word.val)) = words :=
    funext hcells
  rw [hwords]

/-- A local source map certificate: each physical operand equals its
published affine source form on the committed words. -/
def SourceCorrect (c : Context K w n k)
    (M : SourceMap K w n k m) (words : Fin m → K) : Prop :=
  c.operands = M.operands words

/-- The actual field-map adjoint discharges `DenseCorrect`. Neither row
satisfaction nor the desired dense equality is assumed. -/
theorem denseCorrect (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (M : SourceMap K w n k m) (words : Fin m → K)
    (pads : ℕ → K) (sourceBase : ℕ)
    (hcells : SourceCells pads sourceBase words)
    (hsource : SourceCorrect c M words) :
    DenseCorrect c tr pads
      (denseExpr M c.domain
        (fun i => (roundValsOf (fullOf tr) i).2)
        (skipChallengeOf (fullOf tr))
        (terminalOf (terminalSuffix (fullOf tr))).opening sourceBase) := by
  rw [DenseCorrect, hsource]
  exact denseExpr_eval M c.domain
    (fun i => (roundValsOf (fullOf tr) i).2)
    (skipChallengeOf (fullOf tr))
    (terminalOf (terminalSuffix (fullOf tr))).opening
    sourceBase pads words hcells

/-- The same result for the actual coalesced `BitForms.a` and
`BitForms.constant` accumulated by `batch.h`. -/
theorem nativeDenseCorrect (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (M : SourceMap K w n k m) (words : Fin m → K)
    (pads : ℕ → K) (sourceBase : ℕ)
    (hcells : SourceCells pads sourceBase words)
    (hsource : SourceCorrect c M words) :
    DenseCorrect c tr pads
      (nativeDenseExpr M c.domain
        (fun i => (roundValsOf (fullOf tr) i).2)
        (skipChallengeOf (fullOf tr))
        (terminalOf (terminalSuffix (fullOf tr))).opening sourceBase) := by
  rw [DenseCorrect, hsource]
  exact nativeDenseExpr_eval M c.domain
    (fun i => (roundValsOf (fullOf tr) i).2)
    (skipChallengeOf (fullOf tr))
    (terminalOf (terminalSuffix (fullOf tr))).opening
    sourceBase pads words hcells

theorem accepts_of_native_source_rows (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (M : SourceMap K w n k m) (words : Fin m → K)
    (pads : ℕ → K) (sourceBase padBase : ℕ)
    (hsourceCells : SourceCells pads sourceBase words)
    (hsource : SourceCorrect c M words)
    (hpad : PadsAt c pads padBase)
    (hterminal : (terminalExpr c tr padBase).eval pads = 0)
    (hopening :
      (openingExpr c tr padBase
        (nativeDenseExpr M c.domain
          (fun i => (roundValsOf (fullOf tr) i).2)
          (skipChallengeOf (fullOf tr))
          (terminalOf (terminalSuffix (fullOf tr))).opening sourceBase)).eval pads = 0) :
    c.accepts tr :=
  accepts_of_sparse_rows c tr pads padBase _ hpad
    (nativeDenseCorrect c tr M words pads sourceBase hsourceCells hsource)
    hterminal hopening

/-- End-to-end field-operand row bridge. The application proves local
source-cell and operand-map bindings, then checks the two emitted affine
rows on the committed valuation. The dense equality follows here. -/
theorem accepts_of_source_rows (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (M : SourceMap K w n k m) (words : Fin m → K)
    (pads : ℕ → K) (sourceBase padBase : ℕ)
    (hsourceCells : SourceCells pads sourceBase words)
    (hsource : SourceCorrect c M words)
    (hpad : PadsAt c pads padBase)
    (hterminal : (terminalExpr c tr padBase).eval pads = 0)
    (hopening :
      (openingExpr c tr padBase
        (denseExpr M c.domain
          (fun i => (roundValsOf (fullOf tr) i).2)
          (skipChallengeOf (fullOf tr))
          (terminalOf (terminalSuffix (fullOf tr))).opening sourceBase)).eval pads = 0) :
    c.accepts tr :=
  accepts_of_sparse_rows c tr pads padBase _ hpad
    (denseCorrect c tr M words pads sourceBase hsourceCells hsource)
    hterminal hopening


/-! ## Bit-operand trace adjoint

The Keccak bit map uses the same GF(2^16) dual basis and absolute
Frobenius twists. This lemma certifies the contraction for arbitrary
public bit weights. The Keccak-specific rotation/source map is not yet
instantiated. -/

namespace BitAdjoint

open GordieHowe

private theorem untwist (x : GF2_128) (i : Fin 16) :
    (x ^ (2 ^ (128 - i.val))) ^ (2 ^ i.val) = x := by
  rw [← pow_mul, ← pow_add]
  have hi : 128 - i.val + i.val = 128 := by omega
  rw [hi]
  exact FrobeniusOrder.pow_eq x


def bitCoeff (weight : Fin 16 → GF2_128) (i : Fin 16) : GF2_128 :=
  ∑ b : Fin 16, weight b ^ (2 ^ (128 - i.val)) * gf2_128DualBasis b

def bitFormValue (weight : Fin 16 → GF2_128) (word : GF2_128) : GF2_128 :=
  ∑ i : Fin 16, (bitCoeff weight i * word) ^ (2 ^ i.val)

theorem bitFormValue_eq_decode (weight : Fin 16 → GF2_128)
    (word : GF2_128) :
    bitFormValue weight word =
      ∑ b : Fin 16, weight b *
        PackedClaim.decode gf2_128PackedBasis word b := by
  unfold bitFormValue bitCoeff PackedClaim.decode PackedClaim.trace
  simp_rw [Finset.sum_mul, sum_pow_char_pow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, mul_pow, mul_pow, untwist]
  simp only [gf2_128PackedBasis, mul_pow]


end BitAdjoint

end GordieHowe.BatchedZerocheck.QuarticDense
