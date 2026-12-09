-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatStageTransport
public import GordieHowe.ProofSystem.Folding.SwitchExtraClaims
public import GordieHowe.Model.IOP.OneMove
public import GordieHowe.Model.IOP.DropMessage

@[expose] public section

/-!
# Moving both root commitments ahead of the aggregation challenges

A field branch sends the ordinary GKR transcript, discloses its product-pad
factors, and executes every round of the flat switch except its root. The
root was already supplied by the common header. Reattaching that exact
table yields the original physical sparse verifier on the same transcript.
-/

namespace GordieHowe.Folding.AggregationFieldProtocol

open GKR IOP SwitchChain SwitchFlatSchedule SwitchTerminalProtocol GKRClaims
open scoped Classical

variable {K : Type} [Field K]

abbrev Tail (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d) :=
  (spec s d sh).dropMsg 0

def restore (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d)
    (root : ParentColumns s) (tr : (Tail s d sh).Transcript (Fin.last (11*d + 1 - 1))) :
    SwitchFlatCausal.Full s d sh :=
  fun _ => ProtocolSpec.dropFull (P := spec s d sh) (s := 0) root tr

def withColumns (O : Oracle K) (root : Fin O.n → Fin 16 → K) : Oracle K :=
  { O with table := fun row j => root j row }

theorem restore_root (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d)
    (root : ParentColumns s) (tr : (Tail s d sh).Transcript (Fin.last (11*d + 1 - 1))) :
    SwitchFlatCausal.rootColumns s d sh (restore s d sh root tr) = root :=
  ProtocolSpec.dropFull_apply_self (P := spec s d sh) (s := 0) root tr

theorem restore_state (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d)
    (root : ParentColumns s) (tr : (Tail s d sh).Transcript (Fin.last (11*d + 1 - 1))) :
    SwitchFlatCausal.rootState s d sh (restore s d sh root tr) =
      { s with O := withColumns s.O root } := by
  unfold SwitchFlatCausal.rootState SwitchFlatCausal.rootOracle
  rw [restore_root]
  rfl

theorem restored_valid_or_bad (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d)
    (root : ParentColumns s) (tail : (Tail s d sh).Transcript (Fin.last (11*d + 1 - 1)))
    (hpos : 0 < d)
    (hv : (SwitchFlatRecursive.physicalModel s d sh hpos).V PUnit.unit (restore s d sh root tail) = true) :
    ({s with O := withColumns s.O root} : State K).Valid ∨
      (SwitchFlatRecursive.chain s d sh (restore s d sh root tail) hpos).badEvent := by
  have hr := SwitchFlatStageTransport.physical_accept_implies_valid_or_bad s d sh
    (restore s d sh root tail) hpos hv
  exact hr.imp_left (fun valid => (congrArg State.Valid (restore_state s d sh root tail)).mp valid)

variable [Fintype K] [DecidableEq K] {p a d : ℕ}
  (O : Oracle K) (S : LayeredCircuit K p) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Unit p)
  (pad : S.PadIdx → Coordinate O.code.k)
  (extra : Fin a → SwitchLink.Claim K O.code.k 16)
  (sh : ShapeChain K O.code.k d)

def geometry (O : Oracle K) (S : LayeredCircuit K p) (a : ℕ) : State K where
  O := O
  num := (1+(S.tail.depth+1)+(S.tail.depth+1)*3)+a
  claim _ := ⟨0,0⟩

def branchSpec :=
  (((S.interaction nodes).spec ++ IOP.one .P_to_V (UnmaskedGKR.Factors S)) ++
    Tail (geometry O S a) d sh)

abbrev BranchTape :=
  (branchSpec (a := a) O S nodes sh).Transcript (Fin.last _)

def gkr (tr : BranchTape (a := a) O S nodes sh) : SwitchCircuitGame.Transcript S nodes :=
  tr.left.left

def factors (tr : BranchTape (a := a) O S nodes sh) : UnmaskedGKR.Factors S :=
  IOP.oneValue tr.left.right

def claims (tr : BranchTape (a := a) O S nodes sh) : State K :=
  SwitchExtraClaims.append (UnmaskedGKR.initial O S nodes I pad ()
    (gkr O S nodes sh tr) (factors O S nodes sh tr)) extra

/-- The verifier's round types and exact sampler cardinalities do not depend
on a GKR value, projected weight, or count response. -/
theorem schedule_fixed (tr : BranchTape (a := a) O S nodes sh) :
    spec (claims O S nodes I pad extra sh tr) d sh = spec (geometry O S a) d sh := rfl

def full (root : Fin O.n → Fin 16 → K) (tr : BranchTape (a := a) O S nodes sh) :=
  restore (claims O S nodes I pad extra sh tr) d sh root tr.right

noncomputable def check (hpos : 0 < d) (root : Fin O.n → Fin 16 → K)
    (tr : BranchTape (a := a) O S nodes sh) : Bool :=
  (SwitchFlatRecursive.physicalModel (claims O S nodes I pad extra sh tr) d sh hpos).V
    PUnit.unit (full O S nodes I pad extra sh root tr)

noncomputable def bad (hpos : 0 < d) (root : Fin O.n → Fin 16 → K)
    (tr : BranchTape (a := a) O S nodes sh) : Prop :=
  (SwitchFlatRecursive.chain (claims O S nodes I pad extra sh tr) d sh
    (full O S nodes I pad extra sh root tr) hpos).badEvent

theorem valid_or_bad (hpos : 0 < d) (root : Fin O.n → Fin 16 → K)
    (tr : BranchTape (a := a) O S nodes sh) (hv : check O S nodes I pad extra sh hpos root tr = true) :
    (SwitchExtraClaims.append (UnmaskedGKR.initial (withColumns O root) S nodes I pad ()
      (gkr O S nodes sh tr) (factors O S nodes sh tr)) extra).Valid ∨
      bad O S nodes I pad extra sh hpos root tr :=
  restored_valid_or_bad (claims O S nodes I pad extra sh tr) d sh root tr.right hpos hv

end GordieHowe.Folding.AggregationFieldProtocol
