-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatSemantics

@[expose] public section

/-!
# Rooted causal extraction at arbitrary flat depth

Round zero is the circuit's initial column commitment. Every verifier
challenge follows it, so the same straight-line Berlekamp--Welch decoder
uses that root from every causal past. The public relation checks only
the original claims on the decoded message.

Running time: one decode of the initial sixteen-row Reed--Solomon table,
plus linear-time message evaluation and claim checks.
-/

namespace GordieHowe.Folding.SwitchFlatCausal

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatSchedule
open Polynomial RSCode

variable {K : Type} [Field K] [DecidableEq K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev P := spec state d sh
abbrev T := term
abbrev Full := FullTr (fun _ : PUnit => P state d sh) T

def rootColumns (f : Full state d sh) :
    SwitchTerminalProtocol.ParentColumns state := by
  have htype : (P state d sh).Type 0 =
      SwitchTerminalProtocol.ParentColumns state := rfl
  exact htype ▸ f (.here PUnit.unit) ⟨0, by simp⟩

def rootOracle (f : Full state d sh) : Oracle K :=
  { state.O with table := fun row j => (rootColumns state d sh f) j row }

def rootState (f : Full state d sh) : State K :=
  { state with O := rootOracle state d sh f }

omit [DecidableEq K] in theorem root_parentColumn
    (f : Full state d sh) (hpos : 0 < d) (j : Fin state.O.n) :
    SwitchFlatView.parentColumn state d sh f ⟨0, hpos⟩
        (Fin.cast (by simp [ShapeChain.nodeN_zero]) j) =
      rootColumns state d sh f j := by
  rfl

omit [DecidableEq K] in theorem rootOracle_eq_parentOracle
    (f : Full state d sh) (hpos : 0 < d) :
    rootOracle state d sh f =
      SwitchFlatSemantics.parentOracle state d sh f ⟨0, hpos⟩ := by
  rfl

def publicRel : Set (PUnit × SwitchLink.Message K state.O.code.k 16) :=
  SwitchTerminalKnowledge.publicRel state

omit [DecidableEq K] in theorem challenge_after_root
    (i : (P state d sh).ChallengeIdx) : 0 < i.1.val := by
  by_contra h
  have hval : i.1.val = 0 := by omega
  have hz : i.1 = 0 := Fin.ext (by simpa using hval)
  have hv := i.2
  rw [hz] at hv
  simp [P, spec] at hv

def pastRoot (c : ChIdx (fun _ : PUnit => P state d sh) T)
    (past : CausalPast (fun _ : PUnit => P state d sh) c) :
    SwitchTerminalProtocol.ParentColumns state := by
  have hpos : 0 < c.idx.1.val := challenge_after_root state d sh c.idx
  exact past.own ⟨0, hpos⟩

def pastOracle (c : ChIdx (fun _ : PUnit => P state d sh) T)
    (past : CausalPast (fun _ : PUnit => P state d sh) c) : Oracle K :=
  { state.O with table := fun row j => (pastRoot state d sh c past) j row }

/-- Causal decoder of the single root sent before every challenge.

Running time: one Berlekamp--Welch decode of sixteen length-N rows,
followed by evaluation at the public interpolation nodes. -/
noncomputable def extractor : CausalExtractor
    (fun _ : PUnit => P state d sh) T PUnit
    (SwitchLink.Message K state.O.code.k 16) where
  extract c _ past :=
    (pastOracle state d sh c past).decodeMessage.getD (fun _ _ => 0)

omit [DecidableEq K] in theorem pastRoot_eq_round0
    (f : Full state d sh)
    (c : ChIdx (fun _ : PUnit => P state d sh) T) :
    pastRoot state d sh c (f.past c) = rootColumns state d sh f := by
  cases c with
  | mk leaf idx =>
    cases leaf with
    | here x =>
      cases x
      funext j
      rfl

omit [DecidableEq K] in theorem pastOracle_eq_rootOracle
    (f : Full state d sh)
    (c : ChIdx (fun _ : PUnit => P state d sh) T) :
    pastOracle state d sh c (f.past c) = rootOracle state d sh f := by
  unfold pastOracle rootOracle
  rw [pastRoot_eq_round0 state d sh f c]

set_option maxHeartbeats 1000000

theorem extractor_rel_of_root_valid
    (f : Full state d sh)
    (hvalid : (rootState state d sh f).Valid)
    (c : ChIdx (fun _ : PUnit => P state d sh) T) :
    (PUnit.unit, extractor state d sh c PUnit.unit (f.past c)) ∈
      publicRel state := by
  obtain ⟨fs, hnear, hclaims⟩ := hvalid
  let O := (rootState state d sh f).O
  have hco (row) :
      BerlekampWelch.ofCoeffs (fun q : Fin O.code.k => (fs row).coeff q) = fs row :=
    BerlekampWelch.ofCoeffs_coeff (hnear.degree row)
  have hd : RSCode.decode O.code O.table =
      some (fun row (q : Fin O.code.k) => (fs row).coeff q) :=
    RSCode.decode_eq_some_iff.mpr (by simpa only [hco] using hnear)
  have hm : O.decodeMessage = some (O.message fs) := by
    simp only [Oracle.decodeMessage, hd, Option.map_some, Option.some.injEq]
    funext q row
    rw [← BerlekampWelch.eval_ofCoeffs, hco]
    rfl
  change ∀ j, (state.claim j).Holds
    ((pastOracle state d sh c (f.past c)).decodeMessage.getD (fun _ _ => 0))
  unfold pastOracle
  rw [pastRoot_eq_round0 state d sh f c]
  change ∀ j, ((rootState state d sh f).claim j).Holds
    (((rootState state d sh f).O).decodeMessage.getD (fun _ _ => 0))
  change ((rootState state d sh f).O).decodeMessage =
    some (((rootState state d sh f).O).message fs) at hm
  simp only [hm, Option.getD_some]
  exact hclaims

end GordieHowe.Folding.SwitchFlatCausal
