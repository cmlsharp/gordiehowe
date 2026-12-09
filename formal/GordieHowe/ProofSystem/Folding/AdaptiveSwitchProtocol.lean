-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AdaptiveSwitch

@[expose] public section

/-!
# A typed 13-round switch transcript

The public-coin order is parent oracle; batch coefficients; four alternating
sumcheck coefficients and scalar challenges; child oracle with its placement;
column-subset challenge; and final child disclosure. The disclosure carries
its own degree index because `ProtocolSpec` message types cannot depend on an
earlier message. The verifier must compare that index and oracle with the
child commitment from round 10.
-/

namespace GordieHowe.Folding.AdaptiveSwitchProtocol

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.AdaptiveSwitch
open GordieHowe.Folding.SwitchLink

variable {K : Type} [Field K] (state : State K)

structure ChildCommit where
  oracle : Oracle K
  place : Placement state.O.code.k oracle.code.k 16

abbrev Disclosure (K : Type) := Σ k : ℕ, Message K k 16

/-- Exactly the deployed number of distinct parent columns. -/
abbrev Query (n : ℕ) := {Q : Finset (Fin n) // Q.card = min 178 n}

/-- The thirteen typed public-coin moves. The otherwise branch is unreachable
for a `Fin 13`, but keeps the type family total. -/
def spec : ProtocolSpec 13 where
  dir i := match i.val with
    | 1 | 3 | 5 | 7 | 9 | 11 => .V_to_P
    | _ => .P_to_V
  «Type» i := match i.val with
    | 0 => Oracle K
    | 1 => Fin state.num → K
    | 2 | 4 | 6 | 8 => K × K
    | 3 | 5 | 7 | 9 => K
    | 10 => ChildCommit state
    | 11 => Query state.O.n
    | 12 => Disclosure K
    | _ => PUnit

/-- The causal strategy fills all prover messages; only the six verifier
challenges are externally supplied. -/
def transcript (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Query state.O.n) :
    (spec state).Transcript (Fin.last 13) := by
  intro i
  change (spec state).Type i
  refine Fin.cases state.O (fun i => ?_) i
  refine Fin.cases weights (fun i => ?_) i
  refine Fin.cases (A.roundMsg weights 0 (earlier point 0)) (fun i => ?_) i
  refine Fin.cases (point 0) (fun i => ?_) i
  refine Fin.cases (A.roundMsg weights 1 (earlier point 1)) (fun i => ?_) i
  refine Fin.cases (point 1) (fun i => ?_) i
  refine Fin.cases (A.roundMsg weights 2 (earlier point 2)) (fun i => ?_) i
  refine Fin.cases (point 2) (fun i => ?_) i
  refine Fin.cases (A.roundMsg weights 3 (earlier point 3)) (fun i => ?_) i
  refine Fin.cases (point 3) (fun i => ?_) i
  refine Fin.cases ⟨A.child weights point, A.place weights point⟩ (fun i => ?_) i
  refine Fin.cases Q (fun i => ?_) i
  exact Fin.cases ⟨(A.child weights point).code.k, A.disclose weights point Q⟩
    (fun i => i.elim0) i

/-- Read a fixed round of the full transcript. -/
def read (tr : (spec state).Transcript (Fin.last 13)) (i : Fin 13) :
    (spec state).Type i := tr i

/-- The four scalar verifier challenges in protocol order. -/
def pointOf (tr : (spec state).Transcript (Fin.last 13)) : Fin 4 → K :=
  Fin.cases (read state tr 3) (fun i => Fin.cases (read state tr 5)
    (fun i => Fin.cases (read state tr 7) (fun i => Fin.cases (read state tr 9) (fun i => i.elim0) i) i) i)

/-- The four committed sumcheck coefficients in protocol order. -/
def roundMsgOf (tr : (spec state).Transcript (Fin.last 13)) : Fin 4 → K × K :=
  Fin.cases (read state tr 2) (fun i => Fin.cases (read state tr 4)
    (fun i => Fin.cases (read state tr 6) (fun i => Fin.cases (read state tr 8) (fun i => i.elim0) i) i) i)

/-- Decode the public transcript into the ideal step. The child commitment
in round 10 determines both the oracle and the placement. -/
def stepOf (tr : (spec state).Transcript (Fin.last 13)) : Step state where
  weights := read state tr 1
  roundMsg := roundMsgOf state tr
  point := pointOf state tr
  child := (read state tr 10).oracle
  place := (read state tr 10).place
  queries := (read state tr 11).val

/-- Reading the generated transcript returns the actual four scalar coins. -/
theorem pointOf_transcript (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Query state.O.n) :
    pointOf state (transcript state A weights point Q) = point := by
  funext j
  fin_cases j <;> rfl

/-- Each generated sumcheck message is the strategy's response to exactly
the prior scalar coins. -/
theorem roundMsgOf_transcript (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Query state.O.n) :
    roundMsgOf state (transcript state A weights point Q) =
      fun j => A.roundMsg weights j (earlier point j) := by
  funext j
  fin_cases j <;> rfl

/-- The typed protocol's decoded step agrees with the causal strategy's
ideal step. -/
theorem stepOf_transcript (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Query state.O.n) :
    stepOf state (transcript state A weights point Q) = A.step weights point Q := by
  cases A
  simp only [stepOf, Strategy.step, pointOf_transcript, roundMsgOf_transcript]
  rfl

/-- The independent column-subset challenge. -/
def queriesOf (tr : (spec state).Transcript (Fin.last 13)) : Finset (Fin state.O.n) :=
  (read state tr 11).val

/-- The transcript's query round always contains the deployed number of
separate parent columns. -/
theorem queriesOf_card (tr : (spec state).Transcript (Fin.last 13)) :
    (queriesOf state tr).card = min 178 state.O.n :=
  (read state tr 11).property

/-- The Merkle opening data for the parent-column query, ordered by the
subset in round 11. -/
structure Openings (tr : (spec state).Transcript (Fin.last 13)) where
  parent : (j : {j : Fin state.O.n // j ∈ queriesOf state tr}) → Fin 16 → K

theorem queriesOf_transcript (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Query state.O.n) :
    queriesOf state (transcript state A weights point Q) = Q.val := rfl

/-- The opened parent leaves supplied by a causal strategy after the query. -/
def openingsOf (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Query state.O.n) :
    Openings state (transcript state A weights point Q) where
  parent j := A.openParent weights point Q ⟨j.val, by
    simpa only [queriesOf_transcript] using j.property⟩

/-- The exact parent-opening binding property used in the reduction. -/
def Authentic (tr : (spec state).Transcript (Fin.last 13)) (op : Openings state tr) : Prop :=
  read state tr 0 = state.O ∧
    ∀ j, op.parent j = fun i => state.O.table i j.val

theorem authentic_openingsOf (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Query state.O.n)
    (hauth : AdaptiveSwitch.Authentic A weights point Q) :
    Authentic state (transcript state A weights point Q)
      (openingsOf state A weights point Q) := by
  constructor
  · rfl
  intro j
  simpa only [openingsOf] using hauth ⟨j.val, by
    simpa only [queriesOf_transcript] using j.property⟩

/-- The verifier reads the thirteen messages, the opened parent columns,
and the terminal child disclosure. The disclosed degree index must match
the committed child oracle. -/
def Accepts (tr : (spec state).Transcript (Fin.last 13))
    (op : Openings state tr) : Prop :=
  ∃ M : Message K (stepOf state tr).child.code.k 16,
    read state tr 12 = ⟨(stepOf state tr).child.code.k, M⟩ ∧
    (∀ i j, (stepOf state tr).child.table i j =
      (LigeroInterpolation.interpolate (stepOf state tr).child.nodes (fun q => M q i)).eval
        ((stepOf state tr).child.code.D j)) ∧
    ConstrainedSwitch.childClaim state.O.nodes (stepOf state tr).merged.weights
      (stepOf state tr).merged.target (stepOf state tr).roundMsg (pointOf state tr)
      (reassemble (stepOf state tr).place state.O.nodes M) ∧
    (∀ j : {j : Fin state.O.n // j ∈ queriesOf state tr},
      PolyTest.Fold.mle (op.parent j) (pointOf state tr) =
        (reassemble (stepOf state tr).place state.O.nodes M).eval (state.O.code.D j.val))

/-- The transcript verifier, with authenticated Merkle openings, reconstructs
the ideal child validity from its actual checks. -/
theorem valid_child_of_accepts (tr : (spec state).Transcript (Fin.last 13))
    (op : Openings state tr) (hauth : Authentic state tr op)
    (hacc : Accepts state tr op) : (stepOf state tr).out.Valid := by
  let S := stepOf state tr
  obtain ⟨M, _, htable, hend, hopen⟩ := hacc
  have hqueries : ConstrainedSwitch.queriesPass state.O.code state.O.table S.point
      (reassemble S.place state.O.nodes M) S.queries := by
    intro j hj
    have h := hopen ⟨j, hj⟩
    rw [hauth.2 ⟨j, hj⟩] at h
    exact h
  have hbase : baseAccepts S.out M := by
    constructor
    · exact htable
    · apply (S.out_claims M).mpr
      apply (holds_childClaims_iff state.O.code state.O.nodes S.place state.O.table
        S.merged.weights S.merged.target S.roundMsg S.point S.queries M).mpr
      exact ⟨hend, hqueries⟩
  exact valid_of_base S.out M hbase

/-- An accepted typed transcript extracts the original state whenever its
Merkle openings authenticate and none of the four precise stage events
occurs. -/
theorem extract_of_accepts (tr : (spec state).Transcript (Fin.last 13))
    (op : Openings state tr) (hauth : Authentic state tr op)
    (hacc : Accepts state tr op) (hgood : ¬ (stepOf state tr).Bad) : state.Valid := by
  exact ((stepOf state tr).backwards (valid_child_of_accepts state tr op hauth hacc)).resolve_right hgood

end GordieHowe.Folding.AdaptiveSwitchProtocol
