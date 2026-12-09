-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchTerminalRBR

@[expose] public section

/-!
# The terminal parent is the actual first prover oracle

The terminal verifier reads the round-0 Merkle table through its openings.
Its ideal parent state must therefore be formed from that same table. This
file performs that extraction without a separate `ParentExtracted` premise.
For a recursive switch, the preceding stage must separately prove that this
table is its committed child before the terminal challenge phase.
-/

namespace GordieHowe.Folding.SwitchTerminalExtract

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchTerminalProtocol
open GordieHowe.Folding.SwitchTerminalSPIOP

variable {K : Type} [Field K]
  (state : State K) (shape : Shape K state.O.code.k)

abbrev Term := IOP.SPTerm.leaf PUnit.unit
abbrev Tr := FullTr (fun _ : PUnit => spec state shape) Term

/-- Replace the reference table by exactly the columns sent as the first
prover message. All public code, interpolation nodes and claims remain the
same. -/
def parentState (f : Tr state shape) : State K :=
  { state with O := { state.O with table :=
      fun i j => (read state shape (f (.here PUnit.unit)) 0) j i } }

theorem parent_extracted (f : Tr state shape) :
    ParentExtracted (parentState state shape f) shape f := by
  intro i j
  rfl

/-- The terminal SPIOP verifier extracts validity of its *actual* parent
oracle outside the exact four stage-local switch events. -/
theorem extract_actual_parent (f : Tr state shape)
    (hv : verifier state shape f = true)
    (hgood : ¬ (stepOfTranscript (parentState state shape f) shape f).Bad) :
    (parentState state shape f).Valid := by
  apply extract_of_verifier (parentState state shape f) shape f
  · exact parent_extracted state shape f
  · exact hv
  · exact hgood

/-- If a preceding commitment authenticates the terminal round-0 columns,
the transcript-derived state is exactly the prior stage's output state. -/
theorem parentState_eq (f : Tr state shape)
    (hlink : ∀ i j, state.O.table i j =
      (read state shape (f (.here PUnit.unit)) 0) j i) :
    parentState state shape f = state := by
  have htable : (fun i j => (read state shape (f (.here PUnit.unit)) 0) j i) =
      state.O.table := by
    funext i j
    exact (hlink i j).symm
  cases state with
  | mk O num claim =>
    cases O with
    | mk n code nodes distinct table =>
      simp only [parentState]
      congr 1
      congr 1

/-- An authenticated terminal transcript recovers validity of the preceding
switch's child state. The linkage is an equality of the child's *whole*
committed table with the terminal round-0 tree, checked before applying
either stage's bad-event bound. -/
theorem extract_predecessor {prior : State K} (S : Step prior)
    (terminalShape : Shape K S.child.code.k)
    (f : Tr S.out terminalShape)
    (hlink : ∀ i j, S.child.table i j =
      (read S.out terminalShape (f (.here PUnit.unit)) 0) j i)
    (hv : verifier S.out terminalShape f = true)
    (hgoodTerminal : ¬ (stepOfTranscript
      (parentState S.out terminalShape f) terminalShape f).Bad)
    (hgoodPrior : ¬ S.Bad) : prior.Valid := by
  have hchild := extract_actual_parent S.out terminalShape f hv hgoodTerminal
  rw [parentState_eq S.out terminalShape f hlink] at hchild
  exact (S.backwards hchild).resolve_right hgoodPrior

end GordieHowe.Folding.SwitchTerminalExtract
