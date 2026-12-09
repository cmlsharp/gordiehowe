-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationFieldProtocol
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatSparseTransport

@[expose] public section

/-!
# Variable-query field branch under a previously committed root

The common aggregate header writes the root. This field branch contains
GKR, its product-pad factors, then the flat switch with its first write
removed. The public query schedule is fixed in the branch type.
-/

namespace GordieHowe.Folding.AggregationVariableFieldProtocol

open GKR IOP SwitchChain SwitchTerminalProtocol GKRClaims
open SwitchFlatSchedule (ShapeChain)
open scoped Classical

variable {K : Type} [Field K]

abbrev Tail (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d)
    (q : Fin d → ℕ) :=
  (SwitchVariableFlatSchedule.spec s d sh q).dropMsg 0

def restore (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d)
    (q : Fin d → ℕ) (root : ParentColumns s)
    (tr : (Tail s d sh q).Transcript (Fin.last (11*d + 1 - 1))) :
    SwitchVariableFlatCausal.Full s d sh q :=
  fun _ => ProtocolSpec.dropFull
    (P := SwitchVariableFlatSchedule.spec s d sh q) (s := 0) root tr

theorem restore_root (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d)
    (q : Fin d → ℕ) (root : ParentColumns s)
    (tr : (Tail s d sh q).Transcript (Fin.last (11*d + 1 - 1))) :
    SwitchVariableFlatCausal.rootColumns s d sh q (restore s d sh q root tr) = root :=
  ProtocolSpec.dropFull_apply_self
    (P := SwitchVariableFlatSchedule.spec s d sh q) (s := 0) root tr

theorem restore_state (s : State K) (d : ℕ) (sh : ShapeChain K s.O.code.k d)
    (q : Fin d → ℕ) (root : ParentColumns s)
    (tr : (Tail s d sh q).Transcript (Fin.last (11*d + 1 - 1))) :
    SwitchVariableFlatCausal.rootState s d sh q (restore s d sh q root tr) =
      { s with O := AggregationFieldProtocol.withColumns s.O root } := by
  unfold SwitchVariableFlatCausal.rootState SwitchVariableFlatCausal.rootOracle
  rw [restore_root]
  rfl

theorem restored_valid_or_bad (s : State K) (d : ℕ)
    (sh : ShapeChain K s.O.code.k d) (q : Fin d → ℕ)
    (root : ParentColumns s)
    (tail : (Tail s d sh q).Transcript (Fin.last (11*d + 1 - 1)))
    (hpos : 0 < d)
    (hv : (SwitchVariableFlatRecursive.physicalModel s d sh q hpos).V PUnit.unit
      (restore s d sh q root tail) = true) :
    ({s with O := AggregationFieldProtocol.withColumns s.O root} : State K).Valid ∨
      (SwitchVariableFlatRecursive.chain s d sh q
        (restore s d sh q root tail) hpos).badEvent := by
  have hr := SwitchVariableFlatStageTransport.physical_accept_implies_valid_or_bad
    s d sh q (restore s d sh q root tail) hpos hv
  exact hr.imp_left (fun valid =>
    (congrArg State.Valid (restore_state s d sh q root tail)).mp valid)

variable [Fintype K] [DecidableEq K] {p a d : ℕ}
  (O : Oracle K) (S : LayeredCircuit K p) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Unit p)
  (pad : S.PadIdx → Coordinate O.code.k)
  (extra : Fin a → SwitchLink.Claim K O.code.k 16)
  (sh : ShapeChain K O.code.k d) (q : Fin d → ℕ)

abbrev geometry (O : Oracle K) (S : LayeredCircuit K p) (a : ℕ) :=
  AggregationFieldProtocol.geometry O S a

noncomputable def branchSpec :=
  (((S.interaction nodes).spec ++ IOP.one .P_to_V (UnmaskedGKR.Factors S)) ++
    Tail (geometry O S a) d sh q)

abbrev BranchTape :=
  (branchSpec (a := a) O S nodes sh q).Transcript (Fin.last _)

def gkr (tr : BranchTape (a := a) O S nodes sh q) :
    SwitchCircuitGame.Transcript S nodes := tr.left.left

def factors (tr : BranchTape (a := a) O S nodes sh q) :
    UnmaskedGKR.Factors S := IOP.oneValue tr.left.right

def claims (tr : BranchTape (a := a) O S nodes sh q) : State K :=
  SwitchExtraClaims.append (UnmaskedGKR.initial O S nodes I pad ()
    (gkr O S nodes sh q tr) (factors O S nodes sh q tr)) extra

theorem schedule_fixed (tr : BranchTape (a := a) O S nodes sh q) :
    SwitchVariableFlatSchedule.spec (claims O S nodes I pad extra sh q tr) d sh q =
      SwitchVariableFlatSchedule.spec (geometry O S a) d sh q := rfl

def full (root : Fin O.n → Fin 16 → K)
    (tr : BranchTape (a := a) O S nodes sh q) :=
  restore (claims O S nodes I pad extra sh q tr) d sh q root tr.right

theorem full_root (root : Fin O.n → Fin 16 → K)
    (tr : BranchTape (a := a) O S nodes sh q) :
    SwitchVariableFlatCausal.rootColumns
      (claims O S nodes I pad extra sh q tr) d sh q
      (full O S nodes I pad extra sh q root tr) = root :=
  restore_root (claims O S nodes I pad extra sh q tr) d sh q root tr.right

theorem full_state (root : Fin O.n → Fin 16 → K)
    (tr : BranchTape (a := a) O S nodes sh q) :
    SwitchVariableFlatCausal.rootState
      (claims O S nodes I pad extra sh q tr) d sh q
      (full O S nodes I pad extra sh q root tr) =
      SwitchExtraClaims.append (UnmaskedGKR.initial
        (AggregationFieldProtocol.withColumns O root) S nodes I pad ()
        (gkr O S nodes sh q tr) (factors O S nodes sh q tr)) extra := by
  exact restore_state (claims O S nodes I pad extra sh q tr)
    d sh q root tr.right

noncomputable def check (hpos : 0 < d) (root : Fin O.n → Fin 16 → K)
    (tr : BranchTape (a := a) O S nodes sh q) : Bool :=
  (SwitchVariableFlatRecursive.physicalModel
    (claims O S nodes I pad extra sh q tr) d sh q hpos).V
      PUnit.unit (full O S nodes I pad extra sh q root tr)

theorem check_eq_physical (hpos : 0 < d) (root : Fin O.n → Fin 16 → K)
    (tr : BranchTape (a := a) O S nodes sh q) :
    check O S nodes I pad extra sh q hpos root tr =
      (SwitchVariableFlatRecursive.physicalModel
        (claims O S nodes I pad extra sh q tr) d sh q hpos).V
          PUnit.unit (full O S nodes I pad extra sh q root tr) := rfl

noncomputable def bad (hpos : 0 < d) (root : Fin O.n → Fin 16 → K)
    (tr : BranchTape (a := a) O S nodes sh q) : Prop :=
  (SwitchVariableFlatRecursive.chain
    (claims O S nodes I pad extra sh q tr) d sh q
    (full O S nodes I pad extra sh q root tr) hpos).badEvent

theorem valid_or_bad (hpos : 0 < d) (root : Fin O.n → Fin 16 → K)
    (tr : BranchTape (a := a) O S nodes sh q)
    (hv : check O S nodes I pad extra sh q hpos root tr = true) :
    (SwitchExtraClaims.append (UnmaskedGKR.initial
      (AggregationFieldProtocol.withColumns O root) S nodes I pad ()
      (gkr O S nodes sh q tr) (factors O S nodes sh q tr)) extra).Valid ∨
      bad O S nodes I pad extra sh q hpos root tr :=
  restored_valid_or_bad (claims O S nodes I pad extra sh q tr)
    d sh q root tr.right hpos hv

end GordieHowe.Folding.AggregationVariableFieldProtocol
