-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchTerminalExtract

@[expose] public section

/-!
# Public witness relation and causal terminal extractor

The NP witness is the `k × 16` polynomial evaluation message satisfying
the public linear claims. It does not contain the committed parent table.
Every verifier challenge follows the round-0 parent commitment, so the
extractor reads that table from its causal past and runs the pinned RS
decoder. A decoded valid parent gives a witness for the public relation.

Running time: the extractor reads one N-column parent table and invokes
the polynomial-time Berlekamp--Welch decoder once. Its other operations are
linear in the table and message sizes.
-/

namespace GordieHowe.Folding.SwitchTerminalKnowledge

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open Polynomial RSCode
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchTerminalProtocol
open GordieHowe.Folding.SwitchTerminalExtract
open scoped Classical

variable {K : Type} [Field K]
  (state : State K) (shape : Shape K state.O.code.k)

abbrev Witness := SwitchLink.Message K state.O.code.k 16

/-- The public relation asks for a message satisfying every compiled claim.
The interpolation nodes determine a degree-bounded polynomial from each
message row, so no committed table appears in this relation. -/
def publicRel : Set (PUnit × Witness state) :=
  { pair | ∀ j, (state.claim j).Holds pair.2 }

/-- Every verifier move is later than the parent commitment at round 0. -/
theorem challenge_after_parent (i : (spec state shape).ChallengeIdx) :
    0 < i.1.val := by
  by_contra h
  have hz : i.1 = 0 := Fin.ext (by omega)
  have hv := i.2
  rw [hz] at hv
  simp [spec] at hv

/-- The round-0 parent table, available at any causal challenge past. -/
def pastParent (c : ChIdx (fun _ : PUnit => spec state shape)
    (IOP.SPTerm.leaf PUnit.unit))
    (past : CausalPast (fun _ : PUnit => spec state shape) c) :
    ParentColumns state := by
  have hpos : 0 < c.idx.1.val := challenge_after_parent state shape c.idx
  exact past.own ⟨0, hpos⟩

/-- Extract the parent oracle that was actually sent before this challenge. -/
def pastOracle (c : ChIdx (fun _ : PUnit => spec state shape)
    (IOP.SPTerm.leaf PUnit.unit))
    (past : CausalPast (fun _ : PUnit => spec state shape) c) : Oracle K :=
  { state.O with table := fun i j => (pastParent state shape c past) j i }

/-- Causal straight-line candidate from the already committed parent
table. A decoding failure returns the zero message, which may or may not
satisfy the public relation.

Running time: one Berlekamp--Welch decode on 16 rows of N symbols, plus
linear-time message evaluation and table access. -/
noncomputable def extractor : CausalExtractor
    (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit)
    PUnit (Witness state) where
  extract c _ past :=
    (pastOracle state shape c past).decodeMessage.getD (fun _ _ => 0)

theorem decode_rel_of_valid (f : Tr state shape) (fs : Fin 16 → K[X])
    (hnear : Nearby (parentState state shape f).O.code
      (parentState state shape f).O.table fs)
    (hclaims : ∀ j, (state.claim j).Holds
      ((parentState state shape f).O.message fs)) :
    (PUnit.unit, (parentState state shape f).O.decodeMessage.getD (fun _ _ => 0)) ∈
      publicRel state := by
  classical
  let O := (parentState state shape f).O
  have hco (i) : BerlekampWelch.ofCoeffs (fun q : Fin O.code.k => (fs i).coeff q) = fs i :=
    BerlekampWelch.ofCoeffs_coeff (hnear.degree i)
  have hd : RSCode.decode O.code O.table =
      some (fun i (q : Fin O.code.k) => (fs i).coeff q) :=
    RSCode.decode_eq_some_iff.mpr (by simpa only [hco] using hnear)
  have hm : O.decodeMessage = some (O.message fs) := by
    simp only [Oracle.decodeMessage, hd, Option.map_some, Option.some.injEq]
    funext q i
    rw [← BerlekampWelch.eval_ofCoeffs, hco]
    rfl
  change ∀ j, (state.claim j).Holds
    ((parentState state shape f).O.decodeMessage.getD (fun _ _ => 0))
  rw [hm]
  exact hclaims

/-- Restricting a full transcript to any challenge past preserves its first
parent table exactly. -/
theorem pastOracle_eq_parentState (f : Tr state shape)
    (c : ChIdx (fun _ : PUnit => spec state shape)
      (IOP.SPTerm.leaf PUnit.unit)) :
    pastOracle state shape c (f.past c) = (parentState state shape f).O := by
  cases c with
  | mk leaf idx =>
    cases leaf with
    | here p =>
      cases p
      simp only [pastOracle, parentState, pastParent, FullTr.past,
        ProtocolSpec.Transcript.take, SwitchTerminalProtocol.read]
      congr 1

theorem pastParent_eq_round0 (f : Tr state shape)
    (c : ChIdx (fun _ : PUnit => spec state shape)
      (IOP.SPTerm.leaf PUnit.unit)) :
    pastParent state shape c (f.past c) =
      read state shape (f (.here PUnit.unit)) 0 := by
  cases c with
  | mk leaf idx =>
    cases leaf with
    | here p =>
      cases p
      funext j
      rfl

set_option maxHeartbeats 1000000

/-- A valid committed parent makes the candidate extracted at every later
challenge satisfy the table-independent public NP relation. -/
theorem extractor_rel_of_parent_valid (f : Tr state shape)
    (hvalid : (parentState state shape f).Valid)
    (c : ChIdx (fun _ : PUnit => spec state shape)
      (IOP.SPTerm.leaf PUnit.unit)) :
    (PUnit.unit, extractor state shape c PUnit.unit (f.past c)) ∈ publicRel state := by
  obtain ⟨fs, hnear, hclaims⟩ := hvalid
  have h := decode_rel_of_valid state shape f fs hnear hclaims
  change (PUnit.unit,
    (pastOracle state shape c (f.past c)).decodeMessage.getD (fun _ _ => 0)) ∈
    publicRel state
  unfold pastOracle
  rw [pastParent_eq_round0 state shape f c]
  change (PUnit.unit,
    (parentState state shape f).O.decodeMessage.getD (fun _ _ => 0)) ∈ publicRel state
  exact h

/-- Acceptance together with failure of the causal decoder at even one
challenge forces a named ideal switch bad event on the actual round-0 parent
table. This is the deterministic terminal implication required before the
round-by-round flip argument. -/
theorem bad_of_accept_and_extractor_failure (f : Tr state shape)
    (hv : SwitchTerminalSPIOP.verifier state shape f = true)
    (c : ChIdx (fun _ : PUnit => spec state shape)
      (IOP.SPTerm.leaf PUnit.unit))
    (hfail : (PUnit.unit, extractor state shape c PUnit.unit (f.past c)) ∉
      publicRel state) :
    (SwitchTerminalSPIOP.stepOfTranscript
      (parentState state shape f) shape f).Bad := by
  by_contra hgood
  have hvalid := extract_actual_parent state shape f hv hgood
  exact hfail (extractor_rel_of_parent_valid state shape f hvalid c)

end GordieHowe.Folding.SwitchTerminalKnowledge
