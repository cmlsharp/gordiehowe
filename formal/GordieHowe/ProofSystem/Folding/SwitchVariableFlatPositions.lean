-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatFormat

@[expose] public section

/-!
# Sparse Merkle positions for the variable-query flat schedule

Each query address carries its stage tag. Stage zero reads the initial root;
later stages read the preceding child's one shared tree. The public query
size changes only the selected address set, never the committed leaf layout.
-/

namespace GordieHowe.Folding.SwitchVariableFlatPositions

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
  (ShapeChain stageOf slotOf stageOf_lt parentRound parent_slot parent_stage
    parentRound_injective)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open scoped Classical

variable {K : Type} [Field K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Address := Σ s : Fin d,
  Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩)

noncomputable def querySet
    (ch : Chs (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term) :
    Finset (Address state d sh) :=
  Finset.univ.sigma (fun s : Fin d => (queryVal state d sh q ch s).val)

theorem querySet_card
    (ch : Chs (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term) :
    (querySet state d sh q ch).card = ∑ s : Fin d, q s := by
  classical
  simp [querySet, Finset.card_sigma, queryVal_card]

theorem parent_dir (s : Fin d) :
    (spec state d sh q).dir (parentRound d s) = .P_to_V := by
  by_cases hz : s.val = 0
  · simp [spec, parentRound, hz]
  · have hslot := parent_slot d s hz
    have hnonzero : (parentRound d s).val ≠ 0 := by
      simp [parentRound, hz]
      omega
    simp only [spec, hnonzero, hslot, ↓reduceIte]
    decide

def parentMessage (s : Fin d) : (spec state d sh q).MessageIdx :=
  ⟨parentRound d s, parent_dir state d sh q s⟩

theorem parentMessage_injective :
    Function.Injective (parentMessage state d sh q) := by
  intro a b h
  apply parentRound_injective d
  exact congrArg Subtype.val h

theorem parent_has_one_tree (s : Fin d) :
    (component state d sh q).nTrees (parentMessage state d sh q s) = 1 := by
  by_cases hz : s.val = 0
  · simp [component, CompIOP.ofShape, messageShape, parentMessage, parentRound, hz]
  · have hstage : stageOf d (parentRound d s) < d := by
      rw [parent_stage d s hz]
      omega
    have hslot := parent_slot d s hz
    have hinner : stageOf d (parentRound d s) + 1 ≠ d := by
      rw [parent_stage d s hz]
      omega
    have hnonzero : (parentRound d s).val ≠ 0 := by
      simp [parentRound, hz]
      omega
    simp [component, CompIOP.ofShape, messageShape, parentMessage,
      hnonzero, hstage, hslot, hinner]

def parentTree (s : Fin d) :
    Fin ((component state d sh q).nTrees (parentMessage state d sh q s)) :=
  ⟨0, by rw [parent_has_one_tree]; decide⟩

private theorem nLeaves_eq_of_shape_eq {α : Type}
    (S T : MessageShape α) (h : S = T) (n : ℕ)
    (hn : ∀ t : Fin T.nTrees, T.nLeaves t = n)
    (t : Fin S.nTrees) : S.nLeaves t = n := by
  cases h
  exact hn t

theorem root_nLeaves (i : (spec state d sh q).MessageIdx)
    (hroot : i.1.val = 0)
    (t : Fin ((component state d sh q).nTrees i)) :
    (component state d sh q).nLeaves i t = state.O.n := by
  have hshape : messageShape state d sh q i =
      { NonOracle := Unit
        nTrees := 1
        nLeaves := fun _ => state.O.n
        Leaf := fun _ => SwitchSPIOP.Column K
        leafDefault := fun _ _ => 0
        parts := (Equiv.cast (by
          have hzero : i.1 = 0 := Fin.ext hroot
          simp [spec, hzero])).trans
          (SwitchSPIOP.columnShape (K := K) (N := state.O.n)).parts } := by
    unfold messageShape
    exact dite_eq_left hroot
  change (messageShape state d sh q i).nLeaves t = state.O.n
  exact nLeaves_eq_of_shape_eq _ _ hshape state.O.n (fun _ => rfl) t

theorem inner_nLeaves (i : (spec state d sh q).MessageIdx)
    (hnonzero : i.1.val ≠ 0)
    (hs : stageOf d i.1 < d)
    (hslot : slotOf d i.1 = 9)
    (hinner : stageOf d i.1 + 1 ≠ d)
    (t : Fin ((component state d sh q).nTrees i)) :
    (component state d sh q).nLeaves i t =
      sh.nodeN state.O.n ⟨stageOf d i.1 + 1, by omega⟩ := by
  let N := sh.nodeN state.O.n ⟨stageOf d i.1 + 1, by omega⟩
  have hshape : messageShape state d sh q i =
      { NonOracle := Unit
        nTrees := 1
        nLeaves := fun _ => N
        Leaf := fun _ => SwitchSPIOP.Column K
        leafDefault := fun _ _ => 0
        parts := (Equiv.cast (by
          have hzero : i.1 ≠ 0 := by
            intro h
            exact hnonzero (congrArg Fin.val h)
          simp [spec, hzero, hs, hslot, hinner, N])).trans
          (SwitchSPIOP.columnShape (K := K) (N := N)).parts } := by
    unfold messageShape
    simp [hnonzero, hs, hslot, hinner, N]
  change (messageShape state d sh q i).nLeaves t = N
  exact nLeaves_eq_of_shape_eq _ _ hshape N (fun _ => rfl) t

theorem parent_leaf_count (s : Fin d) :
    (component state d sh q).nLeaves (parentMessage state d sh q s)
      (parentTree state d sh q s) =
      sh.nodeN state.O.n ⟨s.val, by omega⟩ := by
  by_cases hz : s.val = 0
  · have hroot : (parentMessage state d sh q s).1.val = 0 := by
      simp [parentMessage, parentRound, hz]
    rw [root_nLeaves state d sh q _ hroot]
    have hs0 : (⟨s.val, by omega⟩ : Fin (d+1)) = 0 := Fin.ext hz
    rw [hs0, ShapeChain.nodeN_zero]
  · have hstage : stageOf d (parentRound d s) < d := by
      rw [parent_stage d s hz]
      omega
    have hslot := parent_slot d s hz
    have hinner : stageOf d (parentRound d s) + 1 ≠ d := by
      rw [parent_stage d s hz]
      omega
    have hnonzero : (parentRound d s).val ≠ 0 := by
      simp [parentRound, hz]
      omega
    rw [inner_nLeaves state d sh q _ hnonzero hstage hslot hinner]
    congr 1
    apply Fin.ext
    change stageOf d (parentRound d s) + 1 = s.val
    have hp := parent_stage d s hz
    omega

private theorem leafType_eq_of_shape_eq {α β : Type}
    (S T : MessageShape α) (h : S = T)
    (ht : ∀ t : Fin T.nTrees, T.Leaf t = β)
    (t : Fin S.nTrees) : S.Leaf t = β := by
  cases h
  exact ht t

theorem root_leaf_type (i : (spec state d sh q).MessageIdx)
    (hroot : i.1.val = 0)
    (t : Fin ((component state d sh q).nTrees i)) :
    (component state d sh q).Leaf i t = SwitchSPIOP.Column K := by
  have hshape : messageShape state d sh q i =
      { NonOracle := Unit
        nTrees := 1
        nLeaves := fun _ => state.O.n
        Leaf := fun _ => SwitchSPIOP.Column K
        leafDefault := fun _ _ => 0
        parts := (Equiv.cast (by
          have hzero : i.1 = 0 := Fin.ext hroot
          simp [spec, hzero])).trans
          (SwitchSPIOP.columnShape (K := K) (N := state.O.n)).parts } := by
    unfold messageShape
    exact dif_pos hroot
  change (messageShape state d sh q i).Leaf t = SwitchSPIOP.Column K
  exact leafType_eq_of_shape_eq _ _ hshape (fun _ => rfl) t

theorem inner_leaf_type (i : (spec state d sh q).MessageIdx)
    (hnonzero : i.1.val ≠ 0)
    (hs : stageOf d i.1 < d)
    (hslot : slotOf d i.1 = 9)
    (hinner : stageOf d i.1 + 1 ≠ d)
    (t : Fin ((component state d sh q).nTrees i)) :
    (component state d sh q).Leaf i t = SwitchSPIOP.Column K := by
  let N := sh.nodeN state.O.n ⟨stageOf d i.1 + 1, by omega⟩
  have hshape : messageShape state d sh q i =
      { NonOracle := Unit
        nTrees := 1
        nLeaves := fun _ => N
        Leaf := fun _ => SwitchSPIOP.Column K
        leafDefault := fun _ _ => 0
        parts := (Equiv.cast (by
          have hzero : i.1 ≠ 0 := by
            intro h
            exact hnonzero (congrArg Fin.val h)
          simp [spec, hzero, hs, hslot, hinner, N])).trans
          (SwitchSPIOP.columnShape (K := K) (N := N)).parts } := by
    unfold messageShape
    simp [hnonzero, hs, hslot, hinner, N]
  change (messageShape state d sh q i).Leaf t = SwitchSPIOP.Column K
  exact leafType_eq_of_shape_eq _ _ hshape (fun _ => rfl) t

theorem parent_leaf_type (s : Fin d) :
    (component state d sh q).Leaf (parentMessage state d sh q s)
      (parentTree state d sh q s) = SwitchSPIOP.Column K := by
  by_cases hz : s.val = 0
  · have hroot : (parentMessage state d sh q s).1.val = 0 := by
      simp [parentMessage, parentRound, hz]
    exact root_leaf_type state d sh q _ hroot _
  · have hstage : stageOf d (parentRound d s) < d := by
      rw [parent_stage d s hz]
      omega
    have hslot := parent_slot d s hz
    have hinner : stageOf d (parentRound d s) + 1 ≠ d := by
      rw [parent_stage d s hz]
      omega
    have hnonzero : (parentRound d s).val ≠ 0 := by
      simp [parentRound, hz]
      omega
    exact inner_leaf_type state d sh q _ hnonzero hstage hslot hinner _


def pos (a : Address state d sh) :
    CausalPos (t := SwitchFlatSchedule.term)
      (comp := fun _ => component state d sh q) :=
  ⟨.here PUnit.unit,
    ⟨parentMessage state d sh q a.1,
      parentTree state d sh q a.1,
      Fin.cast (parent_leaf_count state d sh q a.1).symm a.2⟩⟩

theorem pos_injective : Function.Injective (pos state d sh q) := by
  intro a b h
  have hm : parentMessage state d sh q a.1 = parentMessage state d sh q b.1 :=
    congrArg (fun p : CausalPos (t := SwitchFlatSchedule.term)
      (comp := fun _ => component state d sh q) => p.pos.msg) h
  have hs : a.1 = b.1 := parentMessage_injective state d sh q hm
  cases a with
  | mk sa ja =>
    cases b with
    | mk sb jb =>
      cases hs
      have hval : ja.val = jb.val := by
        have hh := congrArg (fun p : CausalPos (t := SwitchFlatSchedule.term)
          (comp := fun _ => component state d sh q) => p.pos.leaf.val) h
        exact hh
      have hj : ja = jb := Fin.ext hval
      cases hj
      rfl

noncomputable def queryPos
    (ch : Chs (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term) :
    List (CausalPos (t := SwitchFlatSchedule.term)
      (comp := fun _ => component state d sh q)) :=
  (querySet state d sh q ch).toList.map (pos state d sh q)

theorem queryPos_nodup
    (ch : Chs (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term) :
    (queryPos state d sh q ch).Nodup := by
  unfold queryPos
  apply List.Nodup.map_on
  · intro a _ b _ h
    exact pos_injective state d sh q h
  · exact Finset.nodup_toList _

theorem queryPos_length
    (ch : Chs (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term) :
    (queryPos state d sh q ch).length = ∑ s : Fin d, q s := by
  simp [queryPos, querySet_card]

theorem mem_queryPos
    (ch : Chs (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term)
    (s : Fin d) (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh q ch s).val) :
    pos state d sh q ⟨s, j⟩ ∈ queryPos state d sh q ch := by
  unfold queryPos
  apply List.mem_map.mpr
  refine ⟨⟨s, j⟩, ?_, rfl⟩
  simp [querySet, hj]

/-- The legacy fixed query positions are the definitional specialization
of the public-q position map. -/
theorem queryPos_fixed
    (ch : Chs (fun _ : PUnit => spec state d sh
      (fixedQueries state d sh)) SwitchFlatSchedule.term) :
    queryPos state d sh (fixedQueries state d sh) ch =
      SwitchFlatSchedule.queryPos state d sh ch := by
  rfl

end GordieHowe.Folding.SwitchVariableFlatPositions
