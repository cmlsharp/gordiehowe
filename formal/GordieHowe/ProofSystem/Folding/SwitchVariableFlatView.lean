-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatPositions

@[expose] public section

/-!
# Stock sparse view of the public variable-query flat switch

The algebraic verifier may evaluate a transcript with unopened leaves
replaced by the component default. This module proves that such a verifier
reads only the exact stage-tagged authenticated leaves selected after each
parent tree was committed.
-/

namespace GordieHowe.Folding.SwitchVariableFlatView

open GordieHowe.IOP GordieHowe.SPBCS
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatPositions
open scoped Classical

variable {K : Type} [Field K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev P := spec state d sh q
abbrev T := SwitchFlatSchedule.term
abbrev C := component state d sh q

noncomputable def maskMessage
    (ch : Chs (fun _ : PUnit => P state d sh q) T)
    (i : (P state d sh q).MessageIdx)
    (m : (P state d sh q).Type i.1) :
    (P state d sh q).Type i.1 := by
  classical
  let c := C state d sh q
  let parts := c.parts i m
  exact (c.parts i).symm
    { nonOracle := parts.nonOracle
      leaves := fun tree leaf =>
        if (⟨.here PUnit.unit, ⟨i, tree, leaf⟩⟩ : CausalPos (t := T)
              (comp := fun _ => c)) ∈ queryPos state d sh q ch then
          parts.leaves tree leaf
        else c.leafDefault i tree }

noncomputable def maskFull
    (f : FullTr (fun _ : PUnit => P state d sh q) T) :
    FullTr (fun _ : PUnit => P state d sh q) T := by
  intro p i
  by_cases h : (P state d sh q).dir i = .P_to_V
  · exact maskMessage state d sh q f.challenges ⟨i, h⟩ (f p i)
  · exact f p i

theorem maskFull_challenges
    (f : FullTr (fun _ : PUnit => P state d sh q) T) :
    (maskFull state d sh q f).challenges = f.challenges := by
  funext c
  cases c with
  | mk leaf idx =>
    cases leaf with
    | here x =>
      cases x
      have h : (P state d sh q).dir idx.1 ≠ .P_to_V := by
        rw [idx.2]
        decide
      simp [FullTr.challenges, maskFull, h]

theorem maskFull_message
    (f : FullTr (fun _ : PUnit => P state d sh q) T)
    (i : (P state d sh q).MessageIdx) :
    maskFull state d sh q f (.here PUnit.unit) i.1 =
      maskMessage state d sh q f.challenges i (f (.here PUnit.unit) i.1) := by
  simp [maskFull, i.property]
  congr 1

theorem maskFull_plain
    (f : FullTr (fun _ : PUnit => P state d sh q) T)
    (i : (P state d sh q).MessageIdx) :
    ((C state d sh q).parts i
      (maskFull state d sh q f (.here PUnit.unit) i.1)).nonOracle =
      ((C state d sh q).parts i (f (.here PUnit.unit) i.1)).nonOracle := by
  classical
  rw [maskFull_message state d sh q f i]
  simp [maskMessage]

theorem maskFull_opened
    (f : FullTr (fun _ : PUnit => P state d sh q) T)
    (i : (P state d sh q).MessageIdx)
    (tree : Fin ((C state d sh q).nTrees i))
    (leaf : Fin ((C state d sh q).nLeaves i tree))
    (hp : (⟨.here PUnit.unit, ⟨i, tree, leaf⟩⟩ : CausalPos (t := T)
      (comp := fun _ => C state d sh q)) ∈ queryPos state d sh q f.challenges) :
    ((C state d sh q).parts i
      (maskFull state d sh q f (.here PUnit.unit) i.1)).leaves tree leaf =
      ((C state d sh q).parts i (f (.here PUnit.unit) i.1)).leaves tree leaf := by
  classical
  rw [maskFull_message state d sh q f i]
  simp [maskMessage, hp]

/-- A column is read directly from the sole authenticated tree assigned to
its stage. The equality casts merely expose the publicly pinned leaf type
and leaf count. -/
def parentColumn
    (f : FullTr (fun _ : PUnit => P state d sh q) T)
    (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩)) :
    SwitchSPIOP.Column K :=
  let i := parentMessage state d sh q s
  let tree := parentTree state d sh q s
  let leaf := Fin.cast (parent_leaf_count state d sh q s).symm j
  (parent_leaf_type state d sh q s).mp
    (((C state d sh q).parts i (f (.here PUnit.unit) i.1)).leaves tree leaf)

def parentTable
    (f : FullTr (fun _ : PUnit => P state d sh q) T)
    (s : Fin d) :
    Fin 16 → Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩) → K :=
  fun row j => parentColumn state d sh q f s j row

/-- Every sampled column of the masked verifier table is exactly the
column of the previously fixed committed table, at arbitrary depth. -/
theorem parentColumn_mask_on_query
    (f : FullTr (fun _ : PUnit => P state d sh q) T)
    (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh q f.challenges s).val) :
    parentColumn state d sh q (maskFull state d sh q f) s j =
      parentColumn state d sh q f s j := by
  unfold parentColumn
  have hleaf := maskFull_opened state d sh q f
    (parentMessage state d sh q s) (parentTree state d sh q s)
    (Fin.cast (parent_leaf_count state d sh q s).symm j)
    (mem_queryPos state d sh q f.challenges s j hj)
  exact congrArg (Eq.mp (parent_leaf_type state d sh q s)) hleaf

theorem parentTable_mask_on_query
    (f : FullTr (fun _ : PUnit => P state d sh q) T)
    (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh q f.challenges s).val) :
    (fun row => parentTable state d sh q (maskFull state d sh q f) s row j) =
      (fun row => parentTable state d sh q f s row j) := by
  funext row
  exact congrFun (parentColumn_mask_on_query state d sh q f s j hj) row


theorem maskMessage_eq_of_view
    (ch : Chs (fun _ : PUnit => P state d sh q) T)
    (i : (P state d sh q).MessageIdx)
    (m m' : (P state d sh q).Type i.1)
    (hn : ((C state d sh q).parts i m).nonOracle =
      ((C state d sh q).parts i m').nonOracle)
    (hl : ∀ (tree : Fin ((C state d sh q).nTrees i))
      (leaf : Fin ((C state d sh q).nLeaves i tree)),
      (⟨.here PUnit.unit, ⟨i, tree, leaf⟩⟩ : CausalPos (t := T)
        (comp := fun _ => C state d sh q)) ∈ queryPos state d sh q ch →
      ((C state d sh q).parts i m).leaves tree leaf =
        ((C state d sh q).parts i m').leaves tree leaf) :
    maskMessage state d sh q ch i m = maskMessage state d sh q ch i m' := by
  classical
  apply (C state d sh q).parts i |>.injective
  apply MessageParts.ext
  · simpa [maskMessage] using hn
  · funext tree leaf
    by_cases hp : (⟨.here PUnit.unit, ⟨i, tree, leaf⟩⟩ : CausalPos (t := T)
        (comp := fun _ => C state d sh q)) ∈ queryPos state d sh q ch
    · simp [maskMessage, hp, hl tree leaf hp]
    · simp [maskMessage, hp]

theorem maskMessage_eq_self_of_no_trees
    (ch : Chs (fun _ : PUnit => P state d sh q) T)
    (i : (P state d sh q).MessageIdx)
    (hn : (C state d sh q).nTrees i = 0)
    (m : (P state d sh q).Type i.1) :
    maskMessage state d sh q ch i m = m := by
  classical
  apply ((C state d sh q).parts i).injective
  apply MessageParts.ext
  · simp [maskMessage]
  · funext tree leaf
    exact (Fin.elim0 (Fin.cast hn tree))

theorem maskFull_plain_message
    (f : FullTr (fun _ : PUnit => P state d sh q) T)
    (i : (P state d sh q).MessageIdx)
    (hn : (C state d sh q).nTrees i = 0) :
    maskFull state d sh q f (.here PUnit.unit) i.1 =
      f (.here PUnit.unit) i.1 := by
  rw [maskFull_message state d sh q f i]
  exact maskMessage_eq_self_of_no_trees state d sh q f.challenges i hn _


theorem maskFull_eq_of_views
    {f f' : FullTr (fun _ : PUnit => P state d sh q) T}
    (hc : ∀ c : ChIdx (fun _ : PUnit => P state d sh q) T,
      f.challenges c = f'.challenges c)
    (hn : ∀ (p : T.Leaf) (i : (P state d sh q).MessageIdx),
      ((C state d sh q).parts i (f p i.1)).nonOracle =
        ((C state d sh q).parts i (f' p i.1)).nonOracle)
    (hl : ∀ a ∈ queryPos state d sh q f.challenges,
      ((C state d sh q).parts a.pos.msg (f a.leaf a.pos.msg.1)).leaves
          a.pos.tree a.pos.leaf =
        ((C state d sh q).parts a.pos.msg (f' a.leaf a.pos.msg.1)).leaves
          a.pos.tree a.pos.leaf) :
    maskFull state d sh q f = maskFull state d sh q f' := by
  have hch : f.challenges = f'.challenges := funext hc
  funext p i
  cases p with
  | here x =>
    cases x
    by_cases h : (P state d sh q).dir i = .P_to_V
    · simp only [maskFull, dite_eq_left h]
      rw [← hch]
      apply maskMessage_eq_of_view state d sh q f.challenges ⟨i, h⟩
      · exact hn (.here PUnit.unit) ⟨i, h⟩
      · intro tree leaf hp
        exact hl ⟨.here PUnit.unit, ⟨⟨i, h⟩, tree, leaf⟩⟩ hp
    · simp only [maskFull, dite_eq_right h]
      have hv : (P state d sh q).dir i = .V_to_P := by
        cases hd : (P state d sh q).dir i <;> simp_all
      exact hc ⟨.here PUnit.unit, ⟨i, hv⟩⟩

noncomputable def modelOfCheck
    (check : FullTr (fun _ : PUnit => P state d sh q) T → Bool) :
    SPIOP (fun _ : PUnit => P state d sh q) T PUnit where
  comp := fun _ => C state d sh q
  V := fun _ f => check (maskFull state d sh q f)
  pos := queryPos state d sh q
  pos_nodup := queryPos_nodup state d sh q
  reads := by
    intro _ f f' hc hn hl
    exact congrArg check (maskFull_eq_of_views state d sh q hc hn hl)

/-- Sparse reconstruction agrees definitionally with the published fixed
schedule when every public query count is `min 178 n`. -/
theorem maskFull_fixed
    (f : FullTr (fun _ : PUnit => P state d sh
      (fixedQueries state d sh)) T) :
    maskFull state d sh (fixedQueries state d sh) f =
      SwitchFlatView.maskFull state d sh f := by
  rfl

theorem modelOfCheck_fixed
    (check : FullTr (fun _ : PUnit => P state d sh
      (fixedQueries state d sh)) T → Bool) :
    modelOfCheck state d sh (fixedQueries state d sh) check =
      SwitchFlatView.modelOfCheck state d sh check := by
  rfl

end GordieHowe.Folding.SwitchVariableFlatView
