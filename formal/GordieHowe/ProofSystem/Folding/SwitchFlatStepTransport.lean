-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatColumnTransport

@[expose] public section

/-!
# One-step claim transport across opened parent columns

The parent and child codes, nodes, placement and claims are fixed. Two
steps may use different complete parent and child tables. If their sampled
parent columns agree, every carried child claim agrees. This isolates the
inductive algebraic obligation of the recursive sparse/full comparison.
-/

namespace GordieHowe.Folding.SwitchFlatStepTransport

open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatColumnTransport
open RSCode ConstrainedSwitch SwitchLink

variable {K : Type} [Field K]
  (O D : Oracle K) (num : ℕ)
  (claims : Fin num → Claim K O.code.k 16)

def stateWith (U : Matrix K 16 O.n) : State K :=
  { O := { O with table := U }, num := num, claim := claims }

def stepWith (U : Matrix K 16 O.n) (V : Matrix K 16 D.n)
    (weights : Fin num → K) (msg : Fin 4 → K × K)
    (point : Fin 4 → K) (place : Placement O.code.k D.code.k 16)
    (Q : Finset (Fin O.n)) : Step (stateWith O num claims U) :=
  { weights := weights
    roundMsg := msg
    point := point
    child := { D with table := V }
    place := place
    queries := Q }

/-- The entire outgoing claim array depends on the parent table only at
the sampled columns; the child table does not enter any outgoing claim. -/
theorem out_claim_eq
    (U U' : Matrix K 16 O.n) (V V' : Matrix K 16 D.n)
    (weights : Fin num → K) (msg : Fin 4 → K × K)
    (point : Fin 4 → K) (place : Placement O.code.k D.code.k 16)
    (Q : Finset (Fin O.n))
    (hcol : ∀ j ∈ Q, ∀ row, U row j = U' row j)
    (j : Fin ((stepWith O D num claims U V weights msg point place Q).out.num)) :
    (stepWith O D num claims U V weights msg point place Q).out.claim j =
      (stepWith O D num claims U' V' weights msg point place Q).out.claim j := by
  have hcarry (q : Option {a // a ∈ Q}) :
      (stepWith O D num claims U V weights msg point place Q).carry q =
      (stepWith O D num claims U' V' weights msg point place Q).carry q := by
    cases q with
    | none => rfl
    | some q =>
      have hword : (fun row => U row q.val) = (fun row => U' row q.val) := by
        funext row
        exact hcol q.val q.property row
      have hrecv : received U point q.val = received U' point q.val :=
        congrArg (fun word => PolyTest.Fold.mle word point) hword
      simp [Step.carry, childClaims, Step.merged, stepWith, stateWith, hrecv]
  cases j using Fin.cases with
  | zero =>
    convert hcarry none using 1 <;> rfl
  | succ j =>
    convert hcarry (some (Q.orderIsoOfFin rfl j)) using 1 <;> rfl

end GordieHowe.Folding.SwitchFlatStepTransport
