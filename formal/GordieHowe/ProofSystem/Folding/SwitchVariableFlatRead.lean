-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatView
public import GordieHowe.ProofSystem.Folding.SwitchFlatRead

@[expose] public section

/-! # Typed readers for public variable-size queries -/

namespace GordieHowe.Folding.SwitchVariableFlatRead

open GordieHowe.IOP GordieHowe.SPBCS
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain stageOf slotOf)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchFlatRead (stageRound stageRound_ne_zero stageRound_stage stageRound_slot)

variable {K : Type} [Field K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Tr := (spec state d sh q).Transcript (Fin.last (11 * d + 1))

theorem batch_type (s : Fin d) :
    (spec state d sh q).Type (stageRound d s 0) =
      (Fin (claimCount state d q s) → K) := by
  simp [spec, stageRound_ne_zero, stageRound_stage, stageRound_slot]

theorem batch_dir (s : Fin d) :
    (spec state d sh q).dir (stageRound d s 0) = .V_to_P := by
  simp [spec, stageRound_ne_zero, stageRound_slot]

def batchIndex (s : Fin d) : (spec state d sh q).ChallengeIdx :=
  ⟨stageRound d s 0, batch_dir state d sh q s⟩

theorem roundMsg_type (s : Fin d) (j : Fin 4) :
    (spec state d sh q).Type (stageRound d s ⟨2 * j.val + 1, by omega⟩) = (K × K) := by
  fin_cases j <;> simp [spec, stageRound_ne_zero, stageRound_stage, stageRound_slot]

theorem roundMsg_dir (s : Fin d) (j : Fin 4) :
    (spec state d sh q).dir (stageRound d s ⟨2 * j.val + 1, by omega⟩) =
      .P_to_V := by
  fin_cases j <;> simp [spec, stageRound_ne_zero, stageRound_slot]

def roundMsgIndex (s : Fin d) (j : Fin 4) : (spec state d sh q).MessageIdx :=
  ⟨stageRound d s ⟨2 * j.val + 1, by omega⟩, roundMsg_dir state d sh q s j⟩


theorem finalMsg_dir (s : Fin d) :
    (spec state d sh q).dir (stageRound d s 9) = .P_to_V := by
  simp [spec, stageRound_ne_zero, stageRound_slot]

def finalMsgIndex (s : Fin d) : (spec state d sh q).MessageIdx :=
  ⟨stageRound d s 9, finalMsg_dir state d sh q s⟩


theorem point_type (s : Fin d) (j : Fin 4) :
    (spec state d sh q).Type (stageRound d s ⟨2 * j.val + 2, by omega⟩) = K := by
  fin_cases j <;> simp [spec, stageRound_ne_zero, stageRound_stage, stageRound_slot]

theorem point_dir (s : Fin d) (j : Fin 4) :
    (spec state d sh q).dir (stageRound d s ⟨2 * j.val + 2, by omega⟩) =
      .V_to_P := by
  fin_cases j <;> simp [spec, stageRound_ne_zero, stageRound_slot]

def pointIndex (s : Fin d) (j : Fin 4) : (spec state d sh q).ChallengeIdx :=
  ⟨stageRound d s ⟨2 * j.val + 2, by omega⟩, point_dir state d sh q s j⟩

theorem child_type (s : Fin d) (h : s.val + 1 < d) :
    (spec state d sh q).Type (stageRound d s 9) =
      (Fin (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) → Fin 16 → K) := by
  have hn : s.val + 1 ≠ d := by omega
  simp [spec, stageRound_ne_zero, stageRound_stage, stageRound_slot, hn]

theorem final_type (s : Fin d) (h : s.val + 1 = d) :
    (spec state d sh q).Type (stageRound d s 9) =
      SwitchLink.Message K sh.finalK 16 := by
  simp [spec, stageRound_ne_zero, stageRound_stage, stageRound_slot, h]

def weights (tr : Tr state d sh q) (s : Fin d) :
    Fin (claimCount state d q s) → K :=
  (batch_type state d sh q s) ▸ tr (stageRound d s 0)


def roundMsg (tr : Tr state d sh q) (s : Fin d) (j : Fin 4) : K × K :=
  (roundMsg_type state d sh q s j) ▸
    tr (stageRound d s ⟨2 * j.val + 1, by omega⟩)

def point (tr : Tr state d sh q) (s : Fin d) (j : Fin 4) : K :=
  (point_type state d sh q s j) ▸
    tr (stageRound d s ⟨2 * j.val + 2, by omega⟩)

def childColumns (tr : Tr state d sh q) (s : Fin d) (h : s.val + 1 < d) :
    Fin (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) → Fin 16 → K :=
  (child_type state d sh q s h) ▸ tr (stageRound d s 9)

def finalMessage (tr : Tr state d sh q) (s : Fin d) (h : s.val + 1 = d) :
    SwitchLink.Message K sh.finalK 16 :=
  (final_type state d sh q s h) ▸ tr (stageRound d s 9)


def initialColumns (tr : Tr state d sh q) :
    SwitchTerminalProtocol.ParentColumns state := by
  have htype : (spec state d sh q).Type 0 =
      SwitchTerminalProtocol.ParentColumns state := rfl
  exact htype ▸ tr ⟨0, by simp⟩

/-- The parent table for stage zero is round zero. Every later parent is
the previous stage's sole child commitment, read at the same address. -/
def parentColumns (tr : Tr state d sh q) (s : Fin d) :
    Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩) → Fin 16 → K := by
  by_cases hz : s.val = 0
  · have hs0 : (⟨s.val, by omega⟩ : Fin (d+1)) = 0 := Fin.ext hz
    have he : sh.nodeN state.O.n ⟨s.val, by omega⟩ = state.O.n := by
      rw [hs0, ShapeChain.nodeN_zero]
    exact fun j row => (initialColumns state d sh q tr) (Fin.cast he j) row
  · let prev : Fin d := ⟨s.val - 1, by omega⟩
    have hp : prev.val + 1 < d := by dsimp [prev]; omega
    have hi : (⟨prev.val + 1, by omega⟩ : Fin (d+1)) =
        ⟨s.val, by omega⟩ := Fin.ext (by dsimp [prev]; omega)
    have he : sh.nodeN state.O.n ⟨prev.val + 1, by omega⟩ =
        sh.nodeN state.O.n ⟨s.val, by omega⟩ := congrArg (sh.nodeN state.O.n) hi
    exact fun j row => (childColumns state d sh q tr prev hp) (Fin.cast he.symm j) row

theorem parentColumns_zero (tr : Tr state d sh q) (h : 0 < d) :
    parentColumns state d sh q tr ⟨0, h⟩ =
      (fun j row => (initialColumns state d sh q tr)
        (Fin.cast (by simp [ShapeChain.nodeN_zero]) j) row) := by
  funext j row
  rfl

theorem parentColumns_next (tr : Tr state d sh q) (s : Fin d)
    (h : s.val + 1 < d) :
    parentColumns state d sh q tr ⟨s.val + 1, h⟩ =
      childColumns state d sh q tr s h := by
  funext j row
  rfl

theorem roundMsg_noTrees (s : Fin d) (j : Fin 4) :
    (component state d sh q).nTrees (roundMsgIndex state d sh q s j) = 0 := by
  fin_cases j <;>
    simp [component, CompIOP.ofShape, messageShape, roundMsgIndex,
      stageRound_ne_zero, stageRound_stage, stageRound_slot, MessageShape.plain]


theorem finalMsg_noTrees (s : Fin d) (hlast : s.val + 1 = d) :
    (component state d sh q).nTrees (finalMsgIndex state d sh q s) = 0 := by
  simp [component, CompIOP.ofShape, messageShape, finalMsgIndex,
    stageRound_ne_zero, stageRound_stage, stageRound_slot, hlast,
    MessageShape.plain]


theorem weights_mask
    (f : FullTr (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term)
    (s : Fin d) :
    weights state d sh q ((SwitchVariableFlatView.maskFull state d sh q f) (.here PUnit.unit)) s =
      weights state d sh q (f (.here PUnit.unit)) s := by
  unfold weights
  have h := congrFun (SwitchVariableFlatView.maskFull_challenges state d sh q f)
    ⟨.here PUnit.unit, batchIndex state d sh q s⟩
  change (SwitchVariableFlatView.maskFull state d sh q f) (.here PUnit.unit)
      (stageRound d s 0) = f (.here PUnit.unit) (stageRound d s 0) at h
  exact congrArg (fun m => (batch_type state d sh q s) ▸ m) h


theorem point_mask
    (f : FullTr (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term)
    (s : Fin d) (j : Fin 4) :
    point state d sh q ((SwitchVariableFlatView.maskFull state d sh q f) (.here PUnit.unit)) s j =
      point state d sh q (f (.here PUnit.unit)) s j := by
  unfold point
  have h := congrFun (SwitchVariableFlatView.maskFull_challenges state d sh q f)
    ⟨.here PUnit.unit, pointIndex state d sh q s j⟩
  change (SwitchVariableFlatView.maskFull state d sh q f) (.here PUnit.unit)
      (stageRound d s ⟨2 * j.val + 2, by omega⟩) =
    f (.here PUnit.unit) (stageRound d s ⟨2 * j.val + 2, by omega⟩) at h
  exact congrArg (fun m => (point_type state d sh q s j) ▸ m) h


theorem roundMsg_mask
    (f : FullTr (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term)
    (s : Fin d) (j : Fin 4) :
    roundMsg state d sh q ((SwitchVariableFlatView.maskFull state d sh q f) (.here PUnit.unit)) s j =
      roundMsg state d sh q (f (.here PUnit.unit)) s j := by
  unfold roundMsg
  exact congrArg (fun m => (roundMsg_type state d sh q s j) ▸ m)
    (SwitchVariableFlatView.maskFull_plain_message state d sh q f
      (roundMsgIndex state d sh q s j) (roundMsg_noTrees state d sh q s j))

theorem finalMessage_mask
    (f : FullTr (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term)
    (s : Fin d) (hlast : s.val + 1 = d) :
    finalMessage state d sh q ((SwitchVariableFlatView.maskFull state d sh q f) (.here PUnit.unit))
        s hlast = finalMessage state d sh q (f (.here PUnit.unit)) s hlast := by
  unfold finalMessage
  exact congrArg (fun m => (final_type state d sh q s hlast) ▸ m)
    (SwitchVariableFlatView.maskFull_plain_message state d sh q f
      (finalMsgIndex state d sh q s) (finalMsg_noTrees state d sh q s hlast))

end GordieHowe.Folding.SwitchVariableFlatRead
