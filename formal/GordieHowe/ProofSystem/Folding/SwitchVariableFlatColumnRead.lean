-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatCausal
public import GordieHowe.ProofSystem.Folding.SwitchFlatColumnRead

@[expose] public section

/-! # Authentic raw column access in variable-q parent trees -/

namespace GordieHowe.Folding.SwitchVariableFlatColumnRead

open IOP SPBCS SwitchChain SwitchSPIOP
open GordieHowe.Folding.SwitchFlatSchedule
  (ShapeChain stageOf slotOf parentMessage_next)
open GordieHowe.Folding.SwitchFlatRead
  (stageRound stageRound_pos stageRound_stage stageRound_slot)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatRead
open GordieHowe.Folding.SwitchVariableFlatPositions

variable {K : Type} [Field K]

private def columnCast {M : Type} {n : ℕ} (e : M = Table K n) : MessageShape M where
  NonOracle := Unit
  nTrees := 1
  nLeaves _ := n
  Leaf _ := Column K
  leafDefault _ _ := 0
  parts := (Equiv.cast e).trans (columnShape (K := K) (N := n)).parts

private theorem column_of_shape {M : Type} {n N : ℕ}
    (e : M = Table K n) (hsize : n = N) (raw : M = Table K N)
    (S : MessageShape M) (hs : S = columnCast e) (tree : Fin S.nTrees)
    (hn : S.nLeaves tree = N) (ht : S.Leaf tree = Column K) (v : M) (j : Fin N) :
    cast ht ((S.parts v).leaves tree (Fin.cast hn.symm j)) = (cast raw v) j := by
  subst N
  subst S
  rfl

variable (state : State K) (d : ℕ) (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

private theorem inner (s : Fin d) (h : s.val + 1 < d) (tr : SwitchVariableFlatRead.Tr state d sh q)
    (i : (spec state d sh q).MessageIdx) (hi : i.1 = stageRound d s 9)
    (tree : Fin ((SwitchVariableFlatSchedule.component state d sh q).nTrees i))
    (hn : (SwitchVariableFlatSchedule.component state d sh q).nLeaves i tree = sh.nodeN state.O.n ⟨s.val+1,by omega⟩)
    (ht : (SwitchVariableFlatSchedule.component state d sh q).Leaf i tree = Column K)
    (j : Fin (sh.nodeN state.O.n ⟨s.val+1,by omega⟩)) :
    cast ht (((SwitchVariableFlatSchedule.component state d sh q).parts i (tr i.1)).leaves tree (Fin.cast hn.symm j)) =
      childColumns state d sh q tr s h j := by
  rcases i with ⟨ix,dir⟩
  dsimp only at hi
  subst ix
  let i : (spec state d sh q).MessageIdx := ⟨stageRound d s 9,dir⟩
  have nz : i.1.val ≠ 0 := stageRound_pos d s 9
  have ixStage : stageOf d i.1 = s.val := stageRound_stage d s 9
  have phase : stageOf d i.1 < d := ixStage ▸ s.isLt
  have slot : slotOf d i.1 = 9 := stageRound_slot d s 9
  have inner : stageOf d i.1 + 1 ≠ d := by omega
  let n := sh.nodeN state.O.n ⟨stageOf d i.1 + 1,by omega⟩
  have e : (spec state d sh q).Type i.1 = Table K n := by
    simp only [spec,show i.1 ≠ 0 from fun h => nz (congrArg Fin.val h),phase,slot,inner,↓reduceDIte]
    rfl
  have hs : messageShape state d sh q i = columnCast e := by
    unfold messageShape
    simp only [nz,phase,slot,↓reduceDIte]
    rw [dif_pos inner]
    rfl
  have size : n = sh.nodeN state.O.n ⟨s.val+1,by omega⟩ :=
    congrArg (sh.nodeN state.O.n) (Fin.ext (congrArg (· + 1) ixStage))
  exact column_of_shape e size (child_type state d sh q s h) _ hs tree hn ht (tr i.1) j

theorem parent (f : SwitchVariableFlatCausal.Full state d sh q) (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val,by omega⟩)) :
    SwitchVariableFlatView.parentColumn state d sh q f s j =
      SwitchVariableFlatRead.parentColumns state d sh q (f (.here PUnit.unit)) s j := by
  rcases s with ⟨v,hv⟩
  cases v with
  | zero =>
    rw [parentColumns_zero]
    rfl
  | succ v =>
    let prev : Fin d := ⟨v,by omega⟩
    change SwitchVariableFlatView.parentColumn state d sh q f ⟨prev.val+1,hv⟩ j =
      parentColumns state d sh q (f (.here PUnit.unit)) ⟨prev.val+1,hv⟩ j
    rw [parentColumns_next state d sh q _ prev hv]
    exact inner state d sh q prev hv _ _ (by
      change SwitchFlatSchedule.parentRound d ⟨prev.val+1,hv⟩ = stageRound d prev 9
      rw [SwitchFlatSchedule.parentRound_next]
      apply Fin.ext
      change 11 * prev.val + 10 = 11 * prev.val + 1 + 9
      omega) (parentTree state d sh q ⟨prev.val+1,hv⟩)
        (parent_leaf_count state d sh q ⟨prev.val+1,hv⟩) (parent_leaf_type state d sh q ⟨prev.val+1,hv⟩) j

end GordieHowe.Folding.SwitchVariableFlatColumnRead
