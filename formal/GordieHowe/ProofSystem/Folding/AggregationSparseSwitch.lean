-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationViewAgreement

@[expose] public section

/-!
# Reading a switch whose root was committed earlier

Restoring the root preserves each challenge and plain write. A sampled
column lives in the early root exactly at stage zero. At a later stage it
is read at the corresponding position in the shortened switch transcript.
-/

namespace GordieHowe.Folding.AggregationSparseSwitch

open IOP SPBCS ProtocolSpec SwitchChain SwitchFlatSchedule AggregationFieldProtocol
  AggregationPositions AggregationViewAgreement

variable {K : Type} [Field K] [DecidableEq K] (s : State K) (d : ℕ)
  (sh : ShapeChain K s.O.code.k d)

abbrev tailShape := AggregationDropPositions.kept (messageShape s d sh) 0
abbrev Tape := (Tail s d sh).Transcript (Fin.last _)
abbrev Address := SwitchFlatSchedule.Address s d sh

def index0 (x : Address s d sh) (hz : x.1.val = 0) : Fin s.O.n :=
  ⟨x.2.val,by
    have h := x.2.isLt
    have eqi : (⟨x.1.val,by omega⟩ : Fin (d+1)) = 0 := Fin.ext hz
    change x.2.val < sh.nodeN s.O.n ⟨x.1.val,by omega⟩ at h
    simpa only [eqi,ShapeChain.nodeN_zero] using h⟩

theorem later (x : Address s d sh) (hz : x.1.val ≠ 0) :
    (parentMessage s d sh x.1).1 ≠ 0 := by
  intro h
  have e := congrArg Fin.val h
  simp only [parentMessage,parentRound,hz,ite_false,Fin.val_mk,Fin.val_zero] at e
  omega

def readAt (r r' : SwitchTerminalProtocol.ParentColumns s) (t u : Tape s d sh)
    (x : Address s d sh) : Prop :=
  if hz : x.1.val = 0 then r (index0 s d sh x hz) = r' (index0 s d sh x hz)
  else leafAt (tailShape s d sh) t u
    (AggregationDropPositions.remove _ 0 (SwitchFlatSchedule.pos s d sh x).pos (later s d sh x hz))

def coins (t : Tape s d sh) : Chs (fun _ : PUnit => spec s d sh) SwitchFlatSchedule.term :=
  fun i => dropChEquiv (s := 0) rfl (fun j => t j.1) i.2

variable (r r' : SwitchTerminalProtocol.ParentColumns s) (t u : Tape s d sh)

theorem restore_coins : (restore s d sh r t).challenges = coins s d sh t := by
  funext i
  exact dropFull_challenge (s := 0) rfl r (fun _ => rfl) i.2

theorem restore_plain (hp : SamePlain (tailShape s d sh) t u) (i : (spec s d sh).MessageIdx) :
    plainAt (messageShape s d sh) (dropFull (s := 0) r t) (dropFull (s := 0) r' u) i := by
  by_cases h : i.1 = 0
  · obtain ⟨i,hi⟩ := i
    change i = 0 at h
    subst i
    rfl
  · let j := AggregationDropPositions.removeIdx 0 i h
    have e := (AggregationDropPositions.plain_kept (messageShape s d sh) 0 r r' t u j).mpr (hp j)
    simpa only [j,AggregationDropPositions.recovered] using e

theorem restore_leaf (x : Address s d sh) (hr : readAt s d sh r r' t u x) :
    leafAt (messageShape s d sh) (dropFull (s := 0) r t) (dropFull (s := 0) r' u)
      (SwitchFlatSchedule.pos s d sh x).pos := by
  unfold readAt at hr
  split at hr
  next h =>
    obtain ⟨⟨i,hi⟩,j⟩ := x
    change i = 0 at h
    subst i
    apply (Equiv.cast (parent_leaf_type s d sh ⟨0,hi⟩)).injective
    change SwitchFlatView.parentColumn s d sh (restore s d sh r t) ⟨0,hi⟩ j =
      SwitchFlatView.parentColumn s d sh (restore s d sh r' u) ⟨0,hi⟩ j
    let k : Fin s.O.n := index0 s d sh ⟨⟨0,hi⟩,j⟩ rfl
    have hj : j = Fin.cast (by simp [ShapeChain.nodeN_zero]) k := Fin.ext rfl
    rw [hj,SwitchFlatCausal.root_parentColumn,SwitchFlatCausal.root_parentColumn,restore_root,restore_root]
    exact hr
  next hz => exact (AggregationDropPositions.leaf_remove _ 0 r r' t u _ (later s d sh x hz)).mpr hr

theorem check_agree (positive : 0 < d) (hc : SameChallenges t u)
    (hp : SamePlain (tailShape s d sh) t u)
    (hl : ∀ x ∈ querySet s d sh (coins s d sh t), readAt s d sh r r' t u x) :
    (SwitchFlatRecursive.physicalModel s d sh positive).V PUnit.unit (restore s d sh r t) =
      (SwitchFlatRecursive.physicalModel s d sh positive).V PUnit.unit (restore s d sh r' u) := by
  apply (SwitchFlatRecursive.physicalModel s d sh positive).reads
  · intro c
    rw [restore_coins,restore_coins]
    exact congrFun (congrArg (dropChEquiv (s := 0) rfl) (funext hc)) c.2
  · exact fun _ i => restore_plain s d sh r r' t u hp i
  · intro q hq
    change q ∈ queryPos s d sh (restore s d sh r t).challenges at hq
    rw [restore_coins] at hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact restore_leaf s d sh r r' t u x (hl x (Finset.mem_toList.mp hx))

end GordieHowe.Folding.AggregationSparseSwitch
