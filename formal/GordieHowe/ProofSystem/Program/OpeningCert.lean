-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldPacking
public import GordieHoweNative.Language.OpeningMatch
public import GordieHoweNative.ProofSystem.Program.OpeningFigures

@[expose] public section

/-!
# The certificate of a domain's opening test

A domain's ready data certifies its opening test (`OpeningCert`): Ligero with the prefix-row test
at a certified shape (`OpeningCert.ligero`, a `LigeroCert`), or the evaluation test at its four
numbers (`OpeningCert.eval`, an `EvalNums`). The certificate is of a declared kind and fits the
field (`OpeningCert.fitB`), and it is the parameters' opening at its domain
(`OpeningCert.matchesB`). Its numbers for the figures are `OpeningCert.fig`.
-/

namespace GordieHowe.RealizedProgram

open Export

/-! ### The certificate -/

/-- **The certificate of a domain's opening test**: Ligero with the prefix-row test at a certified
shape, or the evaluation test at its numbers. -/
inductive OpeningCert where
  /-- Ligero with the prefix-row test at a certified shape. -/
  | ligero (c : LigeroCert)
  /-- The evaluation test at the numbers `n`. -/
  | eval (n : EvalNums)

namespace OpeningCert

/-- **The kind of opening test the certificate is for.** -/
def kind : OpeningCert → OpeningKind
  | .ligero _ => .ligero
  | .eval _ => .eval

/-- **The column point's numbers of the certificate**: the evaluation numbers when their column
point is ground (`0 < w`), none at Ligero (`lib/gordiehowe/domain.h:758-763`). -/
def columnGrind : OpeningCert → Option EvalNums
  | .ligero _ => none
  | .eval n => if 0 < n.w then some n else none

/-- **The certificate's numbers for the figures** (`FigCheck.OpeningFig`): a Ligero certificate's
numbers (`LigeroCert.nums`), or the evaluation numbers. -/
def fig : OpeningCert → FigCheck.OpeningFig
  | .ligero c => .ligero c.nums
  | .eval n => .eval n

/-- **The certificate's column point is its figures'** (`OpeningFig.columnGrind`). -/
theorem columnGrind_eq_fig (c : OpeningCert) : c.columnGrind = c.fig.columnGrind := by
  cases c <;> rfl

/-- **The certificate is of the kind `k` and fits the field** whose point domain has `q` points:
a Ligero certificate's layout facts (`LigeroCert.validB`), or the evaluation numbers' fit
(`EvalNums.Valid` and `blockEnc ≤ q`). False when the kinds differ. -/
def fitB (k : OpeningKind) : OpeningCert → ℕ → Bool
  | .ligero c, q => k == .ligero && c.validB q
  | .eval n, q => k == .eval && n.validB && decide (n.blockEnc ≤ q)

/-- **The certificate is the parameters' opening at domain `d`**: a Ligero certificate whose
numbers are those of the tableau the parameters name (`ProofParams.openingMatchesB`), or the
evaluation numbers the parameters state. False when the parameters have no domain `d`. -/
def matchesB (P : ProofParams) (d : ℕ) : OpeningCert → Bool
  | .ligero c => P.openingMatchesB d c.nums
  | .eval n => P.domains[d]?.map (·.opening) == some (.eval n)

/-- **A certificate that fits the kind `.ligero` is a Ligero certificate** with its layout facts. -/
theorem eq_ligero_of_fitB {c : OpeningCert} {q : ℕ} (h : c.fitB .ligero q = true) :
    ∃ l : LigeroCert, c = .ligero l ∧ l.validB q = true := by
  cases c with
  | ligero l =>
    simp only [fitB, Bool.and_eq_true, beq_self_eq_true, true_and] at h
    exact ⟨l, rfl, h⟩
  | eval n => simp [fitB] at h

/-- **A Ligero certificate fits the kind `.ligero`** exactly at its layout facts. -/
@[simp] theorem fitB_ligero (l : LigeroCert) (q : ℕ) :
    (OpeningCert.ligero l).fitB .ligero q = l.validB q := by
  simp [fitB]

/-- **A Ligero certificate that fits a kind has its layout facts.** -/
theorem validB_of_fitB {k : OpeningKind} {l : LigeroCert} {q : ℕ}
    (h : (OpeningCert.ligero l).fitB k q = true) : l.validB q = true := by
  simp only [fitB, Bool.and_eq_true] at h
  exact h.2

/-- **Evaluation numbers that fit a kind fit the field** (`EvalNums.Fits`). -/
theorem fits_of_fitB {k : OpeningKind} {n : EvalNums} {q : ℕ}
    (h : (OpeningCert.eval n).fitB k q = true) : n.Fits q := by
  simp only [fitB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨EvalNums.validB_iff.1 h.1.2, h.2⟩

/-- **A Ligero certificate matches the parameters** exactly when its numbers do. -/
@[simp] theorem matchesB_ligero (P : ProofParams) (d : ℕ) (l : LigeroCert) :
    (OpeningCert.ligero l).matchesB P d = P.openingMatchesB d l.nums := rfl

end OpeningCert

/-- **The certificate fits domain `d`'s declared opening test** (`OpeningCert.fitB` at the
declaration's kind) at a point domain of `q` points. False when the program has no domain `d`. -/
def openingFitB (ir : RealizedProgram) (d : ℕ) (c : OpeningCert) (q : ℕ) : Bool :=
  match ir.domains[d]? with
  | some x => c.fitB x.opening q
  | none => false

/-- **A certificate fitting domain `d`'s declared opening test fits some kind.** -/
theorem exists_fitB_of_openingFitB {ir : RealizedProgram} {d : ℕ} {c : OpeningCert} {q : ℕ}
    (h : ir.openingFitB d c q = true) : ∃ k, c.fitB k q = true := by
  unfold openingFitB at h
  split at h
  · exact ⟨_, h⟩
  · cases h

/-- **At a domain declared with Ligero, a fitting certificate is a Ligero certificate** with its
layout facts. -/
theorem eq_ligero_of_openingFitB {ir : RealizedProgram} {d : ℕ} {c : OpeningCert} {q : ℕ}
    (hd : d < ir.domains.length) (ho : ir.domains[d].opening = .ligero)
    (h : ir.openingFitB d c q = true) :
    ∃ l : LigeroCert, c = .ligero l ∧ l.validB q = true := by
  rw [openingFitB, List.getElem?_eq_getElem hd] at h
  change c.fitB ir.domains[d].opening q = true at h
  rw [ho] at h
  exact OpeningCert.eq_ligero_of_fitB h

/-- **A Ligero certificate fits a domain declared with Ligero** exactly at its layout facts. -/
theorem openingFitB_ligero {ir : RealizedProgram} {d : ℕ} (hd : d < ir.domains.length)
    (ho : ir.domains[d].opening = .ligero) (l : LigeroCert) (q : ℕ) :
    ir.openingFitB d (.ligero l) q = l.validB q := by
  rw [openingFitB, List.getElem?_eq_getElem hd]
  change (OpeningCert.ligero l).fitB ir.domains[d].opening q = _
  rw [ho, OpeningCert.fitB_ligero]

end GordieHowe.RealizedProgram
