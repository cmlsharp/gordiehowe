-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatTransport

@[expose] public section

/-!
# Causal extraction from the flat shared-tree switch

Every challenge follows the initial column commitment. The straight-line
extractor decodes that commitment once. The relation checks the original
public claims on the extracted message, independently of the committed table.

Running time: one Berlekamp--Welch decode on the initial 16-row table,
followed by linear-time message evaluation and public-claim checks.
-/

namespace GordieHowe.Folding.SwitchFlatKnowledge

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatProtocol
open GordieHowe.Folding.SwitchFlatSPIOP
open GordieHowe.Folding.SwitchFlatTransport
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchTerminalProtocol

variable {K : Type} [Field K] [DecidableEq K]
  (state : State K)
  (middle : Shape K state.O.code.k)
  (final : Shape K middle.code.k)

abbrev Full := FullTr (fun _ : PUnit => spec state middle final) term

noncomputable def chain (f : Full state middle final) :
    Chain { state with O := initialOracle state middle final (f (.here PUnit.unit)) } :=
  let tr := f (.here PUnit.unit)
  .switch (firstStep state middle final tr)
    (.switch (secondStep state middle final tr)
      (.disclose (SwitchFlatProtocol.read state middle final tr 21)))

omit [DecidableEq K] in theorem chain_accepts_of_verifier (f : Full state middle final)
    (hv : verifier state middle final f = true) :
    (chain state middle final f).accepts := by
  classical
  let tr := f (.here PUnit.unit)
  have hcheck : terminalCheck state middle final tr := of_decide_eq_true hv
  change baseAccepts (secondStep state middle final tr).out
    (SwitchFlatProtocol.read state middle final tr 21)
  constructor
  · intro i j
    rfl
  · intro j
    rw [← second_out_claim_eq state middle final tr j]
    exact hcheck j

omit [DecidableEq K] in theorem chain_badEvent_iff (f : Full state middle final) :
    (chain state middle final f).badEvent ↔
      (firstStep state middle final (f (.here PUnit.unit))).Bad ∨
      (secondStep state middle final (f (.here PUnit.unit))).Bad := by
  simp [chain, Chain.badEvent]

def publicRel : Set (PUnit × SwitchLink.Message K state.O.code.k 16) :=
  SwitchTerminalKnowledge.publicRel state

omit [DecidableEq K] in theorem challenge_after_parent
    (i : (spec state middle final).ChallengeIdx) :
    0 < i.1.val := by
  by_contra h
  have hz : i.1 = 0 := Fin.ext (by omega)
  have hv := i.2
  rw [hz] at hv
  simp [SwitchFlatProtocol.spec] at hv

def pastParent (c : ChIdx (fun _ : PUnit => spec state middle final) term)
    (past : CausalPast (fun _ : PUnit => spec state middle final) c) :
    ParentColumns state := by
  have hpos : 0 < c.idx.1.val := challenge_after_parent state middle final c.idx
  exact past.own ⟨0, hpos⟩

def pastOracle (c : ChIdx (fun _ : PUnit => spec state middle final) term)
    (past : CausalPast (fun _ : PUnit => spec state middle final) c) : Oracle K :=
  { state.O with table := fun i j => (pastParent state middle final c past) j i }

noncomputable def extractor : CausalExtractor
    (fun _ : PUnit => spec state middle final) term PUnit
    (SwitchLink.Message K state.O.code.k 16) where
  extract c _ past :=
    (pastOracle state middle final c past).decodeMessage.getD (fun _ _ => 0)

omit [DecidableEq K] in theorem pastOracle_eq_initial (f : Full state middle final)
    (c : ChIdx (fun _ : PUnit => spec state middle final) term) :
    pastOracle state middle final c (f.past c) =
      initialOracle state middle final (f (.here PUnit.unit)) := by
  cases c with
  | mk leaf idx =>
    cases leaf with
    | here p =>
      cases p
      simp only [pastOracle, initialOracle, pastParent, FullTr.past,
        ProtocolSpec.Transcript.take, SwitchFlatProtocol.parent₀,
        SwitchFlatProtocol.read]
      congr 1

omit [DecidableEq K] in theorem pastParent_eq_round0 (f : Full state middle final)
    (c : ChIdx (fun _ : PUnit => spec state middle final) term) :
    pastParent state middle final c (f.past c) =
      parent₀ state middle final (f (.here PUnit.unit)) := by
  cases c with
  | mk leaf idx =>
    cases leaf with
    | here p =>
      cases p
      funext j
      rfl

set_option maxHeartbeats 1000000

/-- Accepted full-table transcripts with no named stage-local bad event
yield a witness for the table-independent public relation at every causal
challenge. The root and both parent tables are the transcript commitments. -/
theorem extractor_rel_of_accept_no_bad
    (f : Full state middle final)
    (hv : verifier state middle final f = true)
    (hgood : ¬ (firstStep state middle final (f (.here PUnit.unit))).Bad ∧
      ¬ (secondStep state middle final (f (.here PUnit.unit))).Bad)
    (c : ChIdx (fun _ : PUnit => spec state middle final) term) :
    (PUnit.unit, extractor state middle final c PUnit.unit (f.past c)) ∈
      publicRel state := by
  have hno : ¬ (chain state middle final f).badEvent := by
    rw [chain_badEvent_iff]
    exact not_or.mpr hgood
  obtain ⟨M, hdecode, hclaims⟩ :=
    (chain state middle final f).decode_satisfies
      (chain_accepts_of_verifier state middle final f hv) hno
  change ∀ j, (state.claim j).Holds
    ((pastOracle state middle final c (f.past c)).decodeMessage.getD (fun _ _ => 0))
  unfold pastOracle
  rw [pastParent_eq_round0 state middle final f c]
  change ∀ j, (state.claim j).Holds
    ((initialOracle state middle final (f (.here PUnit.unit))).decodeMessage.getD
      (fun _ _ => 0))
  simp only [hdecode, Option.getD_some]
  change ∀ j, (state.claim j).Holds M at hclaims
  exact hclaims

/-- A failed causal witness at an accepted transcript forces a bad event on
one of the two complete parent commitments. This is the deterministic
handoff to a stage-by-stage RBR probability proof. -/
theorem bad_of_accept_and_extractor_failure
    (f : Full state middle final)
    (hv : verifier state middle final f = true)
    (c : ChIdx (fun _ : PUnit => spec state middle final) term)
    (hfail : (PUnit.unit, extractor state middle final c PUnit.unit (f.past c)) ∉
      publicRel state) :
    (firstStep state middle final (f (.here PUnit.unit))).Bad ∨
      (secondStep state middle final (f (.here PUnit.unit))).Bad := by
  by_contra hgood
  have hg : ¬ (firstStep state middle final (f (.here PUnit.unit))).Bad ∧
      ¬ (secondStep state middle final (f (.here PUnit.unit))).Bad :=
    not_or.mp hgood
  exact hfail (extractor_rel_of_accept_no_bad state middle final f hv hg c)

end GordieHowe.Folding.SwitchFlatKnowledge
