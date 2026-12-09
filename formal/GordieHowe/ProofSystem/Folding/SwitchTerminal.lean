-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AdaptiveSwitchProtocol

@[expose] public section

/-!
# Last code switch with disclosure before the column challenge

The small child is disclosed after the four fold challenges and before the
parent-column query. Its oracle table is the deterministic Reed-Solomon
encoding of that message, so this terminal step carries no additional child
Merkle root. The parent opening still needs binding to the committed parent
columns. The final query is an exact-size subset.
-/

namespace GordieHowe.Folding.SwitchTerminal

open Finset Polynomial RSCode SwitchLink ConstrainedSwitch SwitchChain
open GordieHowe.Folding.AdaptiveSwitch (earlier)
open scoped Classical

variable {K : Type} [Field K] {state : State K}

/-- The terminal child's public code and interpolation grid. -/
structure Shape (K : Type) [Field K] (parentK : ℕ) where
  n : ℕ
  code : RSCode K n
  nodes : Fin code.k → K
  distinct : Function.Injective nodes
  place : Placement parentK code.k 16

/-- The terminal strategy chooses its sumcheck messages causally and fixes
the full child disclosure before the query subset is sampled. -/
structure Strategy (state : State K) where
  shape : Shape K state.O.code.k
  roundMsg : (weights : Fin state.num → K) →
    (j : Fin 4) → (Fin j.val → K) → K × K
  disclose : (weights : Fin state.num → K) → (point : Fin 4 → K) →
    Message K shape.code.k 16
  openParent : (weights : Fin state.num → K) → (point : Fin 4 → K) →
    (Q : AdaptiveSwitchProtocol.Query state.O.n) →
    (j : {j : Fin state.O.n // j ∈ Q.val}) → Fin 16 → K

/-- Encode every disclosed row at the child Reed-Solomon domain. -/
noncomputable def Strategy.child (T : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) : Oracle K where
  n := T.shape.n
  code := T.shape.code
  nodes := T.shape.nodes
  distinct := T.shape.distinct
  table := fun i j =>
    (LigeroInterpolation.interpolate T.shape.nodes
      (fun q => T.disclose weights point q i)).eval (T.shape.code.D j)

/-- The ideal step's child is fixed by the pre-query disclosure. -/
noncomputable def Strategy.step (T : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : AdaptiveSwitchProtocol.Query state.O.n) : Step state where
  weights := weights
  roundMsg := fun j => T.roundMsg weights j (earlier point j)
  point := point
  child := T.child weights point
  place := T.shape.place
  queries := Q.val

/-- Valid parent openings bind the opened column vector to the committed
16-row parent oracle. -/
def Authentic (T : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : AdaptiveSwitchProtocol.Query state.O.n) : Prop :=
  ∀ j : {j : Fin state.O.n // j ∈ Q.val},
    T.openParent weights point Q j = fun i => state.O.table i j.val

/-- The terminal verifier checks the sumcheck endpoint and every opened
parent column at the parent RS point against the same disclosed child. -/
noncomputable def Accepts (T : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : AdaptiveSwitchProtocol.Query state.O.n) : Prop :=
  let S := T.step weights point Q
  let M := T.disclose weights point
  childClaim state.O.nodes S.merged.weights S.merged.target S.roundMsg point
    (reassemble S.place state.O.nodes M) ∧
    ∀ j : {j : Fin state.O.n // j ∈ Q.val},
      PolyTest.Fold.mle (T.openParent weights point Q j) point =
        (reassemble S.place state.O.nodes M).eval (state.O.code.D j.val)

/-- The disclosed message is automatically consistent with its derived
child oracle, and acceptance reconstructs all the ideal child claims. -/
theorem valid_child_of_accepts (T : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : AdaptiveSwitchProtocol.Query state.O.n)
    (hauth : Authentic T weights point Q) (hacc : Accepts T weights point Q) :
    (T.step weights point Q).out.Valid := by
  let S := T.step weights point Q
  let M := T.disclose weights point
  have hqueries : queriesPass state.O.code state.O.table point
      (reassemble S.place state.O.nodes M) Q.val := by
    intro j hj
    have h := hacc.2 ⟨j, hj⟩
    rw [hauth ⟨j, hj⟩] at h
    exact h
  have hbase : baseAccepts S.out M := by
    constructor
    · intro i j
      rfl
    · apply (S.out_claims M).mpr
      apply (holds_childClaims_iff state.O.code state.O.nodes S.place state.O.table
        S.merged.weights S.merged.target S.roundMsg point Q.val M).mpr
      exact ⟨hacc.1, hqueries⟩
  exact valid_of_base S.out M hbase

/-- Extraction of the original state from an accepted terminal switch,
conditional on parent Merkle authenticity and the precise GH stage events. -/
theorem extract_of_accepts (T : Strategy state) (weights : Fin state.num → K)
    (point : Fin 4 → K) (Q : AdaptiveSwitchProtocol.Query state.O.n)
    (hauth : Authentic T weights point Q) (hacc : Accepts T weights point Q)
    (hgood : ¬ (T.step weights point Q).Bad) : state.Valid := by
  exact ((T.step weights point Q).backwards
    (valid_child_of_accepts T weights point Q hauth hacc)).resolve_right hgood

end GordieHowe.Folding.SwitchTerminal
