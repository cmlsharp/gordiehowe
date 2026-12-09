-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchChain

@[expose] public section

/-!
# One operational code-switch interaction

The parent oracle belongs to the fixed input state. The verifier draws batch
coefficients, then four fold coordinates. A prover strategy chooses each
sumcheck message from only the preceding fold coordinates. It chooses the
child oracle and placement after the fold, before the independently drawn
parent column subset. Opened parent columns and the terminal child disclosure
may depend on that subset. The verifier uses the opened parent columns, not
the ideal parent table, and checks the entire disclosed child at the terminal.
`Authentic` is the Merkle-opening binding obligation for those columns.
-/

namespace GordieHowe.Folding.AdaptiveSwitch

open Finset Polynomial RSCode SwitchLink ConstrainedSwitch SwitchChain
open scoped Classical

variable {K : Type} [Field K] {state : State K}

/-- A causal prover strategy for one switch. The child oracle is selected
before `Q`; each round message sees only the earlier fold challenges. -/
structure Strategy (state : State K) where
  roundMsg : (weights : Fin state.num → K) →
    (j : Fin 4) → (Fin j.val → K) → K × K
  child : (weights : Fin state.num → K) → (point : Fin 4 → K) → Oracle K
  place : (weights : Fin state.num → K) → (point : Fin 4 → K) →
    Placement state.O.code.k (child weights point).code.k 16
  openParent : (weights : Fin state.num → K) → (point : Fin 4 → K) →
    (Q : Finset (Fin state.O.n)) → (j : {j : Fin state.O.n // j ∈ Q}) → Fin 16 → K
  disclose : (weights : Fin state.num → K) → (point : Fin 4 → K) →
    (Q : Finset (Fin state.O.n)) →
      Message K (child weights point).code.k 16

/-- Restrict the fold tuple to the challenges preceding round `j`. -/
def earlier (point : Fin 4 → K) (j : Fin 4) : Fin j.val → K :=
  fun i => point ⟨i.val, by omega⟩

/-- The ideal step reconstructed from a causal run, before the query is
answered. The child and placement have no `Q` argument. -/
def Strategy.step (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Finset (Fin state.O.n)) : Step state where
  weights := weights
  roundMsg := fun j => A.roundMsg weights j (earlier point j)
  point := point
  child := A.child weights point
  place := A.place weights point
  queries := Q

/-- Every parent opening equals the column of the committed parent oracle.
This is the exact property supplied by a collision-free Merkle opening. -/
def Authentic (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Finset (Fin state.O.n)) : Prop :=
  ∀ j : {j : Fin state.O.n // j ∈ Q},
    A.openParent weights point Q j = fun i => state.O.table i j.val

/-- A revealed parent column passes the switch check at its original parent
Reed-Solomon domain point. -/
def OpenedQueryPass (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Finset (Fin state.O.n)) (p : K[X]) : Prop :=
  ∀ j : {j : Fin state.O.n // j ∈ Q},
    PolyTest.Fold.mle (A.openParent weights point Q j) point =
      p.eval (state.O.code.D j.val)

/-- The operational verifier's complete checks. It reads the opened parent
columns and the fully disclosed child message. All child rows are checked
against the committed child oracle, and the sumcheck endpoint is checked on
that same disclosed message. -/
def Accepts (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Finset (Fin state.O.n)) : Prop :=
  let S := A.step weights point Q
  let M := A.disclose weights point Q
  (∀ i j, S.child.table i j =
    (LigeroInterpolation.interpolate S.child.nodes (fun q => M q i)).eval (S.child.code.D j)) ∧
  childClaim state.O.nodes S.merged.weights S.merged.target S.roundMsg point
    (reassemble S.place state.O.nodes M) ∧
  OpenedQueryPass A weights point Q (reassemble S.place state.O.nodes M)

/-- Valid Merkle openings turn the concrete opened-column test into the
ideal query equation carried by the GH child claims. -/
theorem opened_queriesPass (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Finset (Fin state.O.n)) (p : K[X])
    (hauth : Authentic A weights point Q)
    (hpass : OpenedQueryPass A weights point Q p) :
    queriesPass state.O.code state.O.table point p Q := by
  intro j hj
  have h := hpass ⟨j, hj⟩
  rw [hauth ⟨j, hj⟩] at h
  exact h

/-- An accepting operational run with authentic parent openings gives the
ideal `Step.out` a valid witness, without postulating an extraction axiom. -/
theorem valid_child_of_accepts (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Finset (Fin state.O.n))
    (hauth : Authentic A weights point Q) (hacc : Accepts A weights point Q) :
    (A.step weights point Q).out.Valid := by
  let S := A.step weights point Q
  let M := A.disclose weights point Q
  have hbase : baseAccepts S.out M := by
    constructor
    · exact hacc.1
    · apply (S.out_claims M).mpr
      apply (holds_childClaims_iff state.O.code state.O.nodes S.place state.O.table
        S.merged.weights S.merged.target S.roundMsg point Q M).mpr
      exact ⟨hacc.2.1, opened_queriesPass A weights point Q _ hauth hacc.2.2⟩
  exact valid_of_base S.out M hbase

/-- End-to-end extraction for one concrete interaction, conditional only on
Merkle authenticity and exclusion of the four stage-local bad events
(`BatchError`, `SumcheckError`, `FoldError`, `QueryError`). -/
theorem extract_of_accepts (A : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : Finset (Fin state.O.n))
    (hauth : Authentic A weights point Q) (hacc : Accepts A weights point Q)
    (hgood : ¬ (A.step weights point Q).Bad) : state.Valid := by
  exact ((A.step weights point Q).backwards
    (valid_child_of_accepts A weights point Q hauth hacc)).resolve_right hgood

end GordieHowe.Folding.AdaptiveSwitch
