-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.RealizedProgram.RealizationValid
public import GordieHoweNative.Language.RealizedProgram.Source
public import GordieHoweNative.Language.Realizations.Realized

/-!
# GordieHowe: the checks of a program's redraws that the derivation check runs

A challenge `j` with a redraw (`RealizedProgram.redrawOf`) is drawn twice in its phase. The checks
here read only the program, below the derivation check (`derivsB` runs `redrawsOkB` and
`doubledReadsEarlyB`):

- `redrawsOkB`: the redraw pairs are read without ambiguity (`redrawsWfB`), and every redraw is
  drawn again as its challenge is (`redrawOkB`) and has no realization terms; a doubled source
  challenge has the full sampler, is no table's challenge, has no realization terms, and its
  redraw is a source challenge at which the source predicates have the same positive degrees
  (`sourceDegs`); a doubled lookup challenge is some table's challenge, and no MAC chunk is keyed
  at it.
- `doubledReadsEarlyB`: every position a doubled lookup's groups read is fixed before the first
  challenge of the phase (`ReadBeforePhase`).

Their lemmas are in `GordieHowe/Language/Realizations/Redraws.lean`.
-/

public section

namespace GordieHowe.RealizedProgram

open Export

section

variable (ir : RealizedProgram)

/-- **Read `rd` is fixed before phase `p`**: a challenge of an earlier phase, a late value of an
earlier phase, the pad of a late value of an earlier phase (the pad is drawn with its value's
message), a range message of an earlier phase, or the pad of a range message of an earlier phase
(drawn with its message). The pad order contract (`PadsBefore`) orders a late value's pad reads
against earlier
messages and does not place a pad before the first challenge of a phase, so the check tests the
placement per read. -/
@[expose] def ReadBeforePhase (p : Nat) : Read → Prop
  | .chal c => (ir.challenge c).phase < p
  | .late u => (ir.value u).phase < p
  | .pad u => (ir.value u).phase < p
  | .range r => r < ir.rangeMessages.length ∧ (ir.rangeMessage r).phase < p
  | .rangePad r => r < ir.rangeMessages.length ∧ (ir.rangeMessage r).phase < p

instance (p : Nat) (rd : Read) : Decidable (ir.ReadBeforePhase p rd) := by
  cases rd <;> unfold ReadBeforePhase <;> infer_instance

/-- **Value `v` reads only what is fixed before phase `p`**, through the reads table. -/
@[expose] def readsBeforePhaseB (p v : Nat) : Bool :=
  (ir.readsT.getD v []).all fun rd => decide (ir.ReadBeforePhase p rd)

end

namespace FigCheck

variable (ir : RealizedProgram)

/-- The challenges of phase `k + 1` (`chalList`). -/
@[expose] def chalsOf (k : Nat) : List Nat :=
  (List.range ir.challenges.length).filter fun j => (ir.challenge j).phase == k + 1

/-- **The fields with a doubled challenge in phase `k + 1`**, without repetition. -/
@[expose] def doubledFields (k : Nat) : List Nat :=
  ((chalsOf ir k).filterMap fun j => (ir.redrawOf j).map fun _ => ir.chalField j).eraseDups

/-- **Challenge `j` is the redraw of some challenge** (the second component of a redraw pair). -/
@[expose] def isRedrawN (j : Nat) : Bool := ir.redraws.any fun r => r.second == j

/-- **Challenge `j` is drawn twice or is a redraw**: a member of a redraw pair, charged by the
phase's units and not by a term of its own. -/
@[expose] def inRedrawPairN (j : Nat) : Bool := (ir.redrawOf j).isSome || isRedrawN ir j

/-- **The source predicates' positive degrees in challenge `j`**, in predicate order (a predicate's
degree in `j` is its declared `degree` entry at `j`, `0` when absent). -/
@[expose] def sourceDegs (j : Nat) : List Nat :=
  (ir.predicates.filterMap fun p =>
    if ir.inSource p then some ((p.degree.lookup j).getD 0) else none).filter (0 < ·)

/-- `IsSourceChal`. -/
@[expose] def isSourceChal (j : Nat) : Bool :=
  decide (j < ir.challenges.length) && decide (1 ≤ (ir.challenge j).phase) &&
    decide ((ir.challenge j).phase ≤ ir.phases) && ir.chalIsSource j

/-- **The values a table's rows read**: none for a range, the first column for a committed table,
the expression's nodes for a table of an expression's coordinates. -/
@[expose] def tableRowValues (t : Nat) : List Nat :=
  match (ir.table t).rows with
  | .range _ => []
  | .columns cols => [cols.headD 0]
  | .expr e' => ir.exprNodes e'

/-- **The doubled lookups read only what is fixed before their phase**: for every table whose
challenge is doubled and not a source challenge, and every group of it, the values of its members'
needles, its histograms and the table's rows read only what is fixed before the challenge's
phase. -/
@[expose] def doubledReadsEarlyB : Bool :=
  (List.range ir.tables.length).all fun t =>
    !((ir.redrawOf (ir.alphaOf t)).isSome && !isSourceChal ir (ir.alphaOf t)) ||
      (List.range (ir.groupCountOf t)).all fun g =>
        ((ir.members t g).all fun m => (ir.exprNodes (ir.needleExpr m.pred m.needle)).all fun v =>
            ir.readsBeforePhaseB (ir.challenge (ir.alphaOf t)).phase v) &&
          ((ir.histValues t g).all fun v =>
            ir.readsBeforePhaseB (ir.challenge (ir.alphaOf t)).phase v) &&
          (tableRowValues ir t).all fun v =>
            ir.readsBeforePhaseB (ir.challenge (ir.alphaOf t)).phase v

/-- **The redraw pairs are read without ambiguity**: their first components are distinct, and
both components of each are challenges of the program. -/
@[expose] def redrawsWfB : Bool :=
  decide (ir.redraws.map Redraw.chal).Nodup &&
    ir.redraws.all fun r => decide (r.chal < ir.challenges.length) &&
      decide (r.second < ir.challenges.length)

/-- **The redraws are well formed** (`RedrawsOk`): the pairs are read without ambiguity
(`redrawsWfB`), and for every challenge `j` with a redraw `j'`: a doubled source challenge has the
full sampler, is no table's challenge, has no realization terms, its redraw is a source challenge,
and the source predicates' positive degrees in `j'` are theirs in `j` (`sourceDegs`); a doubled
lookup challenge is some table's challenge and no MAC chunk is keyed at it; the redraw has no
realization terms and is drawn again as `j` is (`redrawOkB`). -/
@[expose] def redrawsOkB : Bool :=
  redrawsWfB ir && (List.range ir.challenges.length).all fun j =>
    match ir.redrawOf j with
    | none => true
    | some j' =>
      (if isSourceChal ir j then
          decide ((ir.challenge j).sampler = .full) &&
            ((List.range ir.tables.length).all fun t => ir.alphaOf t != j) &&
            (ir.realErrorTerms j).isEmpty && isSourceChal ir j' &&
            (sourceDegs ir j).isPerm (sourceDegs ir j')
        else ((List.range ir.tables.length).any fun t => ir.alphaOf t == j) &&
          (ir.macNumeratorsAt j).isEmpty) &&
        (ir.realErrorTerms j').isEmpty && ir.redrawOkB j j'

/-- **Every redraw that is a source challenge has the source error `0`** in the source errors
`src` (the numerator of `src j'`). -/
@[expose] def redrawSourcesB (src : Nat → Nat × Nat) : Bool :=
  ir.redraws.all fun r => !isSourceChal ir r.second || (src r.second).1 == 0

/-- **The doubled challenges of phase `k + 1` in field `f`.** -/
@[expose] def doubledChals (k f : Nat) : List Nat :=
  (chalsOf ir k).filter fun j => (ir.redrawOf j).isSome && ir.chalField j == f

/-- **The one-draw numerator of challenge `j`**: its source term's (`src`) for a source
challenge, plus its realization terms' (`realErrorTerms`). -/
@[expose] def chalNum (src : Nat → Nat × Nat) (j : Nat) : Nat :=
  (if isSourceChal ir j then (src j).1 else 0) + ((ir.realErrorTerms j).map Prod.fst).sum

/-- **The one-draw numerators of the doubled challenges** of phase `k + 1` in field `f`. -/
@[expose] def doubledNums (src : Nat → Nat × Nat) (k f : Nat) : List Nat :=
  (doubledChals ir k f).map (chalNum ir src)

/-- **The largest number of values a doubled challenge** of phase `k + 1` in field `f` avoids. -/
@[expose] def doubledU (k f : Nat) : Nat :=
  ((doubledChals ir k f).map ir.tmaxOf).foldr max 0

/-- **Some source challenge is doubled**: a redraw's challenge is a source challenge. The figures
carry this flag (`ProgramFigures.doubledSources`), and the source bound of a challenge with no
redraw is its generated fraction (`RealizedProgram.sourceBound_of_none`), so the generated
fractions bound the source errors at a program without the flag. -/
@[expose] def doubledSourcesB : Bool :=
  ir.redraws.any fun r => isSourceChal ir r.chal

/-- **The check of the redraws** on fields of `cf f` elements: at every phase and every field with
a doubled challenge, `(Σ N)² + 2U ≤ |K|`. -/
@[expose] def doubledOkB (cf : Nat → Nat) (src : Nat → Nat × Nat) : Bool :=
  (List.range ir.phases).all fun k => (doubledFields ir k).all fun f =>
    decide ((doubledNums ir src k f).sum ^ 2 + 2 * doubledU ir k f ≤ cf f)

end FigCheck

end GordieHowe.RealizedProgram
