-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.QuarticRBR

@[expose] public section

/-!
# Physical rows for one selector-free quartic component

Offsets reproduce `MaskedFieldSkip` with D=4 and one unmerged relation.
The terminal and opening equations below are the `linear_row` and
`opening_row` expressions evaluated on one committed pad vector.
-/

namespace GordieHowe.BatchedZerocheck.QuarticRows

open GordieHowe.BatchedZerocheck.Quartic
open GordieHowe.Sumcheck.FieldSkip

variable {K : Type} [Field K] {w n k : ℕ}

/-- The native `Expr`: a constant and an ordered list of sparse terms.
Repeated addresses are retained, as in `Context::a`. -/
structure AffineExpr (K : Type) where
  known : K
  terms : List (ℕ × K)

namespace AffineExpr

def eval (e : AffineExpr K) (pads : ℕ → K) : K :=
  e.known + (e.terms.map fun t => t.2 * pads t.1).sum

def const (x : K) : AffineExpr K := ⟨x, []⟩
def term (idx : ℕ) (coefficient : K) : AffineExpr K :=
  ⟨0, [(idx, coefficient)]⟩
def add (a b : AffineExpr K) : AffineExpr K :=
  ⟨a.known + b.known, a.terms ++ b.terms⟩
def scale (z : K) (e : AffineExpr K) : AffineExpr K :=
  ⟨z * e.known, e.terms.map fun t => (t.1, z * t.2)⟩
def message (x : K) (idx : ℕ) : AffineExpr K :=
  ⟨x, [(idx, -1)]⟩

@[simp] theorem eval_const (x : K) (pads : ℕ → K) :
    (const x).eval pads = x := by simp [eval, const]
@[simp] theorem eval_term (idx : ℕ) (z : K) (pads : ℕ → K) :
    (term idx z).eval pads = z * pads idx := by simp [eval, term]
@[simp] theorem eval_message (x : K) (idx : ℕ) (pads : ℕ → K) :
    (message x idx).eval pads = x - pads idx := by simp [eval, message]; ring
@[simp] theorem eval_add (a b : AffineExpr K) (pads : ℕ → K) :
    (a.add b).eval pads = a.eval pads + b.eval pads := by
  simp [eval, add, List.map_append, List.sum_append]
  ring
@[simp] theorem eval_scale (z : K) (e : AffineExpr K) (pads : ℕ → K) :
    (scale z e).eval pads = z * e.eval pads := by
  unfold eval scale
  simp only [List.map_map, Function.comp_def]
  have h (l : List (ℕ × K)) :
      (l.map fun t => (z * t.2) * pads t.1).sum =
        z * (l.map fun t => t.2 * pads t.1).sum := by
    induction l with
    | nil => simp
    | cons t ts ih => simp [ih]; ring
  rw [h]
  ring

def sum {α : Type} (l : List α) (f : α → AffineExpr K) : AffineExpr K :=
  l.foldl (fun e x => e.add (f x)) (const 0)

theorem eval_sum {α : Type} (l : List α) (f : α → AffineExpr K) (pads : ℕ → K) :
    (sum l f).eval pads = (l.map fun x => (f x).eval pads).sum := by
  have h (l : List α) (init : AffineExpr K) :
      (l.foldl (fun e x => e.add (f x)) init).eval pads =
        init.eval pads + (l.map fun x => (f x).eval pads).sum := by
    induction l generalizing init with
    | nil => simp
    | cons x xs ih => simp [ih, eval_add]; ring
  simpa [sum] using h l (const 0)

end AffineExpr

def skipCount (w : ℕ) := 3 * (w - 1)
def roundPad (w : ℕ) (i : Fin n) (d : Fin 4) := skipCount w + 4*i.val + d.val
def terminal (w n : ℕ) := skipCount w + 4*n
def product (w n k : ℕ) := terminal w n + k

def skipValue (pads : ℕ → K) (base : ℕ)
    (sent : Fin (skipCount w) → K) (j : Fin (skipCount w)) : K :=
  sent j - pads (base + j.val)

def roundValue (pads : ℕ → K) (base : ℕ)
    (sent : Fin n → Fin 4 → K) (i : Fin n) (d : Fin 4) : K :=
  sent i d - pads (base + roundPad w i d)

/-- The exact `message` terms appended for the skip interpolation. -/
noncomputable def skipExpr (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (base : ℕ) : AffineExpr K :=
  let t := fullOf tr
  AffineExpr.sum (Finset.univ.toList : List (Fin (skipCount w))) fun j =>
    AffineExpr.scale
      (Lagrange.basisEval Finset.univ c.domain.point (Sum.inr j)
        (skipChallengeOf t))
      (AffineExpr.message (skipOf t j) (base + j.val))

/-- One `rows_of` selector-free update, preserving term insertion order. -/
def stepExpr (ρ s : K) (prior : AffineExpr K)
    (q : Fin 4 → AffineExpr K) : AffineExpr K :=
  (((prior.add ((q 0).scale (s-ρ))).add ((q 1).scale (s^2-ρ))).add
    ((q 2).scale (s^3-ρ))).add ((q 3).scale (s^4-ρ))

theorem stepExpr_eval (ρ s : K) (prior : AffineExpr K)
    (q : Fin 4 → AffineExpr K) (pads : ℕ → K) :
    (stepExpr ρ s prior q).eval pads =
      Quartic.step ρ s (prior.eval pads) (fun d => (q d).eval pads) := by
  simp [stepExpr, Quartic.step, AffineExpr.eval_add, AffineExpr.eval_scale]

def claimsExpr (init : AffineExpr K) (ρ s : Fin n → K)
    (q : Fin n → Fin 4 → AffineExpr K) : Fin (n+1) → AffineExpr K :=
  fun j => Fin.induction (motive := fun _ => AffineExpr K) init
    (fun i c => stepExpr (ρ i) (s i) c (q i)) j

theorem claimsExpr_eval (init : AffineExpr K) (ρ s : Fin n → K)
    (q : Fin n → Fin 4 → AffineExpr K) (pads : ℕ → K)
    (j : Fin (n+1)) :
    (claimsExpr init ρ s q j).eval pads =
      Quartic.claims (init.eval pads) ρ
        (fun i d => (q i d).eval pads) s j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Quartic.claims_succ]
    change (stepExpr (ρ i) (s i) (claimsExpr init ρ s q i.castSucc) (q i)).eval pads = _
    rw [stepExpr_eval, ih]

/-- Complete ordered sparse expression constructed by `rows_of` up to
the quartic terminal, before `linear_row` adds its final pad terms. -/
noncomputable def claimExpr (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (base : ℕ) : AffineExpr K :=
  let t := fullOf tr
  claimsExpr (skipExpr c tr base) (rhoOf t)
    (fun i => (roundValsOf t i).2)
    (fun i d => AffineExpr.message ((roundValsOf t i).1 d)
      (base + roundPad w i d)) (Fin.last n)

theorem skipExpr_eval (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ) :
    (skipExpr c tr base).eval pads =
      c.domain.skipClaim
        (skipValue pads base (skipOf (fullOf tr)))
        (skipChallengeOf (fullOf tr)) := by
  simp only [skipExpr, AffineExpr.eval_sum, AffineExpr.eval_scale,
    AffineExpr.eval_message]
  rw [Finset.sum_map_toList]
  simp only [SkipPoints.skipClaim, skipValue]
  apply Finset.sum_congr rfl
  intro j _
  ring

def PadsAt (c : Context K w n k) (pads : ℕ → K) (base : ℕ) : Prop :=
  (∀ j : Fin (skipCount w), pads (base + j.val) = c.pskip j) ∧
  (∀ i : Fin n, ∀ d : Fin 4, pads (base + roundPad w i d) = c.pround i d) ∧
  (∀ j : Fin k, pads (base + terminal w n + j.val) = c.pterm j) ∧
  (∀ j : Fin 3, pads (base + product w n k + j.val) = c.b j) ∧
  pads (base + product w n k + 3) = c.top

def nativeClaim (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ) : K :=
  let t := fullOf tr
  Quartic.claims
    (c.domain.skipClaim (skipValue pads base (skipOf t)) (skipChallengeOf t))
    (rhoOf t) (roundValue (w := w) pads base (fun i => (roundValsOf t i).1))
    (fun i => (roundValsOf t i).2) (Fin.last n)

theorem claimExpr_eval (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ) :
    (claimExpr c tr base).eval pads = nativeClaim c tr pads base := by
  rw [claimExpr, claimsExpr_eval, skipExpr_eval]
  simp only [AffineExpr.eval_message]
  rfl

theorem nativeClaim_eq (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ) (hp : PadsAt c pads base) :
    nativeClaim c tr pads base =
      Quartic.claims
        (c.domain.skipClaim (skipOf (fullOf tr) - c.pskip)
          (skipChallengeOf (fullOf tr)))
        (rhoOf (fullOf tr))
        (fun i => (roundValsOf (fullOf tr) i).1 - c.pround i)
        (fun i => (roundValsOf (fullOf tr) i).2) (Fin.last n) := by
  have hs : skipValue pads base (skipOf (fullOf tr)) =
      skipOf (fullOf tr) - c.pskip := by
    funext j
    change skipOf (fullOf tr) j - pads (base + j.val) =
      skipOf (fullOf tr) j - c.pskip j
    rw [hp.1 j]
  have hr : roundValue (w := w) pads base (fun i => (roundValsOf (fullOf tr) i).1) =
      (fun i => (roundValsOf (fullOf tr) i).1 - c.pround i) := by
    funext i d
    change (roundValsOf (fullOf tr) i).1 d -
      pads (base + roundPad w i d) =
      (roundValsOf (fullOf tr) i).1 d - c.pround i d
    rw [hp.2.1 i d]
  simp only [nativeClaim, hs, hr]

/-- Literal expression before `row(ctx,last)` for one unmerged D=4
component. Its ordered sparse terms comprise the skip messages, four
messages per round, `layout.product+j` for j<3, and
`layout.product+3` for the top pad. -/
noncomputable def terminalExpr (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (base : ℕ) : AffineExpr K :=
  let tt := terminalOf (terminalSuffix (fullOf tr))
  let e := (claimExpr c tr base).add
    (AffineExpr.const
      (-c.relation.eval tt.terminal +
        ∑ j : Fin 3, tt.challenge.val^(j.val+1) * tt.middle j))
  let e := e.add (AffineExpr.sum (Finset.univ.toList : List (Fin 3)) fun j =>
      AffineExpr.term (base + product w n k + j.val)
        (tt.challenge.val^(j.val+1)))
  e.add (AffineExpr.term (base + product w n k + 3) (tt.challenge.val^4))

theorem terminalExpr_eval (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ) :
    (terminalExpr c tr base).eval pads =
      let tt := terminalOf (terminalSuffix (fullOf tr))
      nativeClaim c tr pads base - c.relation.eval tt.terminal +
        (∑ j : Fin 3, tt.challenge.val^(j.val+1) * tt.middle j) +
        (∑ j : Fin 3, tt.challenge.val^(j.val+1) *
          pads (base + product w n k + j.val)) +
        tt.challenge.val^4 * pads (base + product w n k + 3) := by
  simp only [terminalExpr, AffineExpr.eval_add, AffineExpr.eval_const,
    AffineExpr.eval_sum, AffineExpr.eval_term, claimExpr_eval]
  rw [Finset.sum_map_toList]
  simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  ring

/-- `opening_row` appends the sparse terms to the caller's dense affine
form. The caller provides that form and its constant separately. -/
noncomputable def openingExpr (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (base : ℕ) (dense : AffineExpr K) : AffineExpr K :=
  let tt := terminalOf (terminalSuffix (fullOf tr))
  (dense.add (AffineExpr.const (∑ j : Fin k, tt.opening j * tt.terminal j))).add
    (AffineExpr.sum (Finset.univ.toList : List (Fin k)) fun j =>
      AffineExpr.term (base + terminal w n + j.val)
        (-(tt.opening j * tt.challenge.val)))

theorem openingExpr_eval (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ) (dense : AffineExpr K) :
    (openingExpr c tr base dense).eval pads =
      let tt := terminalOf (terminalSuffix (fullOf tr))
      dense.eval pads + (∑ j : Fin k, tt.opening j * tt.terminal j) -
        ∑ j : Fin k, tt.opening j * tt.challenge.val *
          pads (base + terminal w n + j.val) := by
  simp only [openingExpr, AffineExpr.eval_add, AffineExpr.eval_const,
    AffineExpr.eval_sum, AffineExpr.eval_term]
  rw [Finset.sum_map_toList]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- Literal `linear_row`: the known claim and middle messages, the three
product-pad coefficients r, r², r³, and the top coefficient r⁴. -/
def terminalRow (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ) : Prop :=
  let tt := terminalOf (terminalSuffix (fullOf tr))
  nativeClaim c tr pads base = c.relation.eval tt.terminal -
    (∑ j : Fin 3, tt.challenge.val^(j.val+1) *
      (tt.middle j + pads (base + product w n k + j.val))) -
    tt.challenge.val^4 * pads (base + product w n k + 3)

/-- Literal `opening_row` sparse pad terms after the caller's dense
form is evaluated at the true operand opening. -/
def openingRow (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ) : Prop :=
  let t := fullOf tr
  let tt := terminalOf (terminalSuffix t)
  (∑ j : Fin k, tt.opening j *
    (tt.terminal j - tt.challenge.val *
      pads (base + terminal w n + j.val))) =
    ∑ j : Fin k, tt.opening j *
      trueTerminal c.operands c.domain
        (fun i => (roundValsOf t i).2) (skipChallengeOf t) j

private theorem terminal_of_zero (a b r top : K) (d p : Fin 3 → K)
    (h : a - b + (∑ j : Fin 3, r^(j.val+1) * d j) +
      (∑ j : Fin 3, r^(j.val+1) * p j) + r^4 * top = 0) :
    a = b - (∑ j : Fin 3, r^(j.val+1) * (d j + p j)) - r^4 * top := by
  have hs : (∑ j : Fin 3, r^(j.val+1) * (d j + p j)) =
      (∑ j : Fin 3, r^(j.val+1) * d j) +
      (∑ j : Fin 3, r^(j.val+1) * p j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  linear_combination h

private theorem opening_of_zero (dense : K) (u m p x : Fin k → K) (r : K)
    (hdense : dense = -(∑ j : Fin k, u j * x j))
    (h : dense + (∑ j : Fin k, u j * m j) -
      (∑ j : Fin k, u j * r * p j) = 0) :
    (∑ j : Fin k, u j * (m j - r * p j)) =
      ∑ j : Fin k, u j * x j := by
  have hs : (∑ j : Fin k, u j * (m j - r * p j)) =
      (∑ j : Fin k, u j * m j) -
      (∑ j : Fin k, u j * r * p j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  rw [hdense] at h
  linear_combination h

theorem terminalRow_of_sparse (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ)
    (h : (terminalExpr c tr base).eval pads = 0) :
    terminalRow c tr pads base := by
  rw [terminalExpr_eval] at h
  exact terminal_of_zero
    (nativeClaim c tr pads base)
    (c.relation.eval (terminalOf (terminalSuffix (fullOf tr))).terminal)
    (terminalOf (terminalSuffix (fullOf tr))).challenge.val
    (pads (base + product w n k + 3))
    (terminalOf (terminalSuffix (fullOf tr))).middle
    (fun j => pads (base + product w n k + j.val)) h

/-- The caller's dense affine form is the negative weighted value of the
true operands. This is the remaining application-level forms/residual
completeness premise; it is distinct from either row-satisfaction test. -/
def DenseCorrect (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (dense : AffineExpr K) : Prop :=
  let t := fullOf tr
  let tt := terminalOf (terminalSuffix t)
  dense.eval pads = -(∑ j : Fin k, tt.opening j *
    trueTerminal c.operands c.domain
      (fun i => (roundValsOf t i).2) (skipChallengeOf t) j)

theorem openingRow_of_sparse (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ) (dense : AffineExpr K)
    (hdense : DenseCorrect c tr pads dense)
    (h : (openingExpr c tr base dense).eval pads = 0) :
    openingRow c tr pads base := by
  rw [openingExpr_eval] at h
  exact opening_of_zero (dense.eval pads)
    (terminalOf (terminalSuffix (fullOf tr))).opening
    (terminalOf (terminalSuffix (fullOf tr))).terminal
    (fun j => pads (base + terminal w n + j.val))
    (trueTerminal c.operands c.domain
      (fun i => (roundValsOf (fullOf tr) i).2) (skipChallengeOf (fullOf tr)))
    (terminalOf (terminalSuffix (fullOf tr))).challenge.val hdense h

/-- The two emitted affine rows and their actual pad cells imply the
abstract quartic verifier predicate. -/
theorem accepts_of_rows (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ)
    (hp : PadsAt c pads base)
    (ht : terminalRow c tr pads base)
    (ho : openingRow c tr pads base) : c.accepts tr := by
  let t := fullOf tr
  let tt := terminalOf (terminalSuffix t)
  change OpenOut c.relation
    (Quartic.claims
      (c.domain.skipClaim (skipOf t - c.pskip) (skipChallengeOf t))
      (rhoOf t) (fun i => (roundValsOf t i).1 - c.pround i)
      (fun i => (roundValsOf t i).2) (Fin.last n))
    (trueTerminal c.operands c.domain
      (fun i => (roundValsOf t i).2) (skipChallengeOf t))
    c.pterm tt.middle c.b c.top tt.challenge.val tt.terminal tt.opening
  constructor
  · have hc := nativeClaim_eq c tr pads base hp
    dsimp only [terminalRow] at ht
    rw [hc] at ht
    simp only [hp.2.2.2.1, hp.2.2.2.2] at ht
    exact ht
  · dsimp only [openingRow] at ho
    simp only [hp.2.2.1] at ho
    exact ho

/-- The literal sparse rows accepted by the native emitter imply the
quartic verifier predicate. The dense caller form has its own explicit
semantic premise, separate from the two row-satisfaction hypotheses. -/
theorem accepts_of_sparse_rows (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (pads : ℕ → K) (base : ℕ) (dense : AffineExpr K)
    (hp : PadsAt c pads base)
    (hdense : DenseCorrect c tr pads dense)
    (hterminal : (terminalExpr c tr base).eval pads = 0)
    (hopening : (openingExpr c tr base dense).eval pads = 0) :
    c.accepts tr :=
  accepts_of_rows c tr pads base hp
    (terminalRow_of_sparse c tr pads base hterminal)
    (openingRow_of_sparse c tr pads base dense hdense hopening)

end GordieHowe.BatchedZerocheck.QuarticRows
