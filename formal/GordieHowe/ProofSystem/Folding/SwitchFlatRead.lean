-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatView

@[expose] public section

/-!
# Typed stage readers for the arbitrary-depth flat protocol

The stage/slot arithmetic below obtains every batch vector, sumcheck
message, scalar, child commitment or disclosure, and exact-size query from
its unique round in the public flat stream. This is the typed input for a
recursive algebraic verifier.
-/

namespace GordieHowe.Folding.SwitchFlatRead

open GordieHowe.IOP
open GordieHowe.SPBCS
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatSchedule

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev Tr := (spec state d sh).Transcript (Fin.last (11 * d + 1))

def stageRound (s : Fin d) (slot : Fin 11) : Fin (11 * d + 1) :=
  ⟨11 * s.val + 1 + slot.val, by omega⟩

theorem stageRound_stage (s : Fin d) (slot : Fin 11) :
    stageOf d (stageRound d s slot) = s.val := by
  simp [stageOf, stageRound]
  omega

theorem stageRound_slot (s : Fin d) (slot : Fin 11) :
    slotOf d (stageRound d s slot) = slot.val := by
  simp [slotOf, stageRound]

theorem stageRound_pos (s : Fin d) (slot : Fin 11) :
    (stageRound d s slot).val ≠ 0 := by
  simp [stageRound]

theorem stageRound_ne_zero (s : Fin d) (slot : Fin 11) :
    stageRound d s slot ≠ 0 := by
  intro h
  exact stageRound_pos d s slot (congrArg Fin.val h)

/-- The unique parent tree is fixed before all challenges of its stage. -/
theorem parent_before_stage (s : Fin d) (slot : Fin 11) :
    parentRound d s < stageRound d s slot := by
  change (parentRound d s).val < (stageRound d s slot).val
  simp only [parentRound, stageRound, Fin.val_mk]
  split_ifs <;> omega

/-- The child is committed or disclosed before the parent's exact-size
column query is sampled. -/
theorem child_before_query (s : Fin d) :
    stageRound d s 9 < stageRound d s 10 := by
  change (stageRound d s 9).val < (stageRound d s 10).val
  simp [stageRound]

/-- The current column query precedes all challenges of the next stage. -/
theorem query_before_next_stage (s : Fin d) (h : s.val + 1 < d)
    (slot : Fin 11) :
    stageRound d s 10 < stageRound d ⟨s.val + 1, h⟩ slot := by
  change (stageRound d s 10).val <
    (stageRound d ⟨s.val + 1, h⟩ slot).val
  simp [stageRound]
  omega

theorem batch_type (s : Fin d) :
    (spec state d sh).Type (stageRound d s 0) =
      (Fin (claimCount state d sh s) → K) := by
  simp [spec, stageRound_ne_zero, stageRound_stage, stageRound_slot]

theorem batch_dir (s : Fin d) :
    (spec state d sh).dir (stageRound d s 0) = .V_to_P := by
  simp [spec, stageRound_ne_zero, stageRound_slot]

def batchIndex (s : Fin d) : (spec state d sh).ChallengeIdx :=
  ⟨stageRound d s 0, batch_dir state d sh s⟩

theorem roundMsg_type (s : Fin d) (j : Fin 4) :
    (spec state d sh).Type (stageRound d s ⟨2 * j.val + 1, by omega⟩) = (K × K) := by
  fin_cases j <;> simp [spec, stageRound_ne_zero, stageRound_stage, stageRound_slot]

theorem roundMsg_dir (s : Fin d) (j : Fin 4) :
    (spec state d sh).dir (stageRound d s ⟨2 * j.val + 1, by omega⟩) =
      .P_to_V := by
  fin_cases j <;> simp [spec, stageRound_ne_zero, stageRound_slot]

def roundMsgIndex (s : Fin d) (j : Fin 4) : (spec state d sh).MessageIdx :=
  ⟨stageRound d s ⟨2 * j.val + 1, by omega⟩, roundMsg_dir state d sh s j⟩

theorem roundMsg_noTrees (s : Fin d) (j : Fin 4) :
    (component state d sh).nTrees (roundMsgIndex state d sh s j) = 0 := by
  fin_cases j <;>
    simp [component, CompIOP.ofShape, messageShape, roundMsgIndex,
      stageRound_ne_zero, stageRound_stage, stageRound_slot, MessageShape.plain]

theorem finalMsg_dir (s : Fin d) :
    (spec state d sh).dir (stageRound d s 9) = .P_to_V := by
  simp [spec, stageRound_ne_zero, stageRound_slot]

def finalMsgIndex (s : Fin d) : (spec state d sh).MessageIdx :=
  ⟨stageRound d s 9, finalMsg_dir state d sh s⟩

theorem finalMsg_noTrees (s : Fin d) (hlast : s.val + 1 = d) :
    (component state d sh).nTrees (finalMsgIndex state d sh s) = 0 := by
  simp [component, CompIOP.ofShape, messageShape, finalMsgIndex,
    stageRound_ne_zero, stageRound_stage, stageRound_slot, hlast,
    MessageShape.plain]

theorem point_type (s : Fin d) (j : Fin 4) :
    (spec state d sh).Type (stageRound d s ⟨2 * j.val + 2, by omega⟩) = K := by
  fin_cases j <;> simp [spec, stageRound_ne_zero, stageRound_stage, stageRound_slot]

theorem point_dir (s : Fin d) (j : Fin 4) :
    (spec state d sh).dir (stageRound d s ⟨2 * j.val + 2, by omega⟩) =
      .V_to_P := by
  fin_cases j <;> simp [spec, stageRound_ne_zero, stageRound_slot]

def pointIndex (s : Fin d) (j : Fin 4) : (spec state d sh).ChallengeIdx :=
  ⟨stageRound d s ⟨2 * j.val + 2, by omega⟩, point_dir state d sh s j⟩

theorem child_type (s : Fin d) (h : s.val + 1 < d) :
    (spec state d sh).Type (stageRound d s 9) =
      (Fin (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) → Fin 16 → K) := by
  have hn : s.val + 1 ≠ d := by omega
  simp [spec, stageRound_ne_zero, stageRound_stage, stageRound_slot, hn]

theorem final_type (s : Fin d) (h : s.val + 1 = d) :
    (spec state d sh).Type (stageRound d s 9) =
      SwitchLink.Message K sh.finalK 16 := by
  simp [spec, stageRound_ne_zero, stageRound_stage, stageRound_slot, h]

def weights (tr : Tr state d sh) (s : Fin d) :
    Fin (claimCount state d sh s) → K :=
  (batch_type state d sh s) ▸ tr (stageRound d s 0)

theorem weights_mask
    (f : FullTr (fun _ : PUnit => spec state d sh) term)
    (s : Fin d) :
    weights state d sh ((SwitchFlatView.maskFull state d sh f) (.here PUnit.unit)) s =
      weights state d sh (f (.here PUnit.unit)) s := by
  unfold weights
  have h := congrFun (SwitchFlatView.maskFull_challenges state d sh f)
    ⟨.here PUnit.unit, batchIndex state d sh s⟩
  change (SwitchFlatView.maskFull state d sh f) (.here PUnit.unit)
      (stageRound d s 0) = f (.here PUnit.unit) (stageRound d s 0) at h
  exact congrArg (fun m => (batch_type state d sh s) ▸ m) h

def roundMsg (tr : Tr state d sh) (s : Fin d) (j : Fin 4) : K × K :=
  (roundMsg_type state d sh s j) ▸
    tr (stageRound d s ⟨2 * j.val + 1, by omega⟩)

def point (tr : Tr state d sh) (s : Fin d) (j : Fin 4) : K :=
  (point_type state d sh s j) ▸
    tr (stageRound d s ⟨2 * j.val + 2, by omega⟩)

theorem point_mask
    (f : FullTr (fun _ : PUnit => spec state d sh) term)
    (s : Fin d) (j : Fin 4) :
    point state d sh ((SwitchFlatView.maskFull state d sh f) (.here PUnit.unit)) s j =
      point state d sh (f (.here PUnit.unit)) s j := by
  unfold point
  have h := congrFun (SwitchFlatView.maskFull_challenges state d sh f)
    ⟨.here PUnit.unit, pointIndex state d sh s j⟩
  change (SwitchFlatView.maskFull state d sh f) (.here PUnit.unit)
      (stageRound d s ⟨2 * j.val + 2, by omega⟩) =
    f (.here PUnit.unit) (stageRound d s ⟨2 * j.val + 2, by omega⟩) at h
  exact congrArg (fun m => (point_type state d sh s j) ▸ m) h

def childColumns (tr : Tr state d sh) (s : Fin d) (h : s.val + 1 < d) :
    Fin (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) → Fin 16 → K :=
  (child_type state d sh s h) ▸ tr (stageRound d s 9)

def finalMessage (tr : Tr state d sh) (s : Fin d) (h : s.val + 1 = d) :
    SwitchLink.Message K sh.finalK 16 :=
  (final_type state d sh s h) ▸ tr (stageRound d s 9)

theorem roundMsg_mask
    (f : FullTr (fun _ : PUnit => spec state d sh) term)
    (s : Fin d) (j : Fin 4) :
    roundMsg state d sh ((SwitchFlatView.maskFull state d sh f) (.here PUnit.unit)) s j =
      roundMsg state d sh (f (.here PUnit.unit)) s j := by
  unfold roundMsg
  exact congrArg (fun m => (roundMsg_type state d sh s j) ▸ m)
    (SwitchFlatView.maskFull_plain_message state d sh f
      (roundMsgIndex state d sh s j) (roundMsg_noTrees state d sh s j))

theorem finalMessage_mask
    (f : FullTr (fun _ : PUnit => spec state d sh) term)
    (s : Fin d) (hlast : s.val + 1 = d) :
    finalMessage state d sh ((SwitchFlatView.maskFull state d sh f) (.here PUnit.unit))
        s hlast = finalMessage state d sh (f (.here PUnit.unit)) s hlast := by
  unfold finalMessage
  exact congrArg (fun m => (final_type state d sh s hlast) ▸ m)
    (SwitchFlatView.maskFull_plain_message state d sh f
      (finalMsgIndex state d sh s) (finalMsg_noTrees state d sh s hlast))

def initialColumns (tr : Tr state d sh) :
    SwitchTerminalProtocol.ParentColumns state := by
  have htype : (spec state d sh).Type 0 =
      SwitchTerminalProtocol.ParentColumns state := rfl
  exact htype ▸ tr ⟨0, by simp⟩

/-- The parent table for stage zero is round zero. Every later parent is
the previous stage's sole child commitment, read at the same address. -/
def parentColumns (tr : Tr state d sh) (s : Fin d) :
    Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩) → Fin 16 → K := by
  by_cases hz : s.val = 0
  · have hs0 : (⟨s.val, by omega⟩ : Fin (d+1)) = 0 := Fin.ext hz
    have he : sh.nodeN state.O.n ⟨s.val, by omega⟩ = state.O.n := by
      rw [hs0, ShapeChain.nodeN_zero]
    exact fun j row => (initialColumns state d sh tr) (Fin.cast he j) row
  · let prev : Fin d := ⟨s.val - 1, by omega⟩
    have hp : prev.val + 1 < d := by dsimp [prev]; omega
    have hi : (⟨prev.val + 1, by omega⟩ : Fin (d+1)) =
        ⟨s.val, by omega⟩ := Fin.ext (by dsimp [prev]; omega)
    have he : sh.nodeN state.O.n ⟨prev.val + 1, by omega⟩ =
        sh.nodeN state.O.n ⟨s.val, by omega⟩ := congrArg (sh.nodeN state.O.n) hi
    exact fun j row => (childColumns state d sh tr prev hp) (Fin.cast he.symm j) row

theorem parentColumns_zero (tr : Tr state d sh) (h : 0 < d) :
    parentColumns state d sh tr ⟨0, h⟩ =
      (fun j row => (initialColumns state d sh tr)
        (Fin.cast (by simp [ShapeChain.nodeN_zero]) j) row) := by
  funext j row
  rfl

theorem parentColumns_next (tr : Tr state d sh) (s : Fin d)
    (h : s.val + 1 < d) :
    parentColumns state d sh tr ⟨s.val + 1, h⟩ =
      childColumns state d sh tr s h := by
  funext j row
  rfl

end GordieHowe.Folding.SwitchFlatRead
