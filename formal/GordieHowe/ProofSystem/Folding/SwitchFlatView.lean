-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatSchedule

@[expose] public section

/-!
# Authenticated sparse view of the arbitrary-depth flat stream

Each prover message is split by the stock `CompIOP` into its plain part and
tree leaves. Only leaves in the exact tagged query set are retained. All
other leaves receive the component's fixed default. This file proves that
the reconstructed transcript is completely determined by the stock spBCS
view, so any algebraic verifier on that reconstructed transcript has the
required `SPIOP.reads` property.
-/

namespace GordieHowe.Folding.SwitchFlatView

open GordieHowe.IOP GordieHowe.SPBCS
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatSchedule

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev P := spec state d sh
abbrev T := term
abbrev C := component state d sh

/-- Replace every unauthenticated leaf by the fixed component default,
while retaining every plain message part. -/
noncomputable def maskMessage
    (ch : Chs (fun _ : PUnit => P state d sh) T)
    (i : (P state d sh).MessageIdx)
    (m : (P state d sh).Type i.1) :
    (P state d sh).Type i.1 := by
  classical
  let c := C state d sh
  let parts := c.parts i m
  exact (c.parts i).symm
    { nonOracle := parts.nonOracle
      leaves := fun tree leaf =>
        if (⟨.here PUnit.unit, ⟨i, tree, leaf⟩⟩ : CausalPos (t := T)
              (comp := fun _ => c)) ∈ queryPos state d sh ch then
          parts.leaves tree leaf
        else c.leafDefault i tree }

/-- The masked full transcript keeps challenge values and every plain
prover part; queried Merkle leaves are the only retained tree data. -/
noncomputable def maskFull
    (f : FullTr (fun _ : PUnit => P state d sh) T) :
    FullTr (fun _ : PUnit => P state d sh) T := by
  intro p i
  by_cases h : (P state d sh).dir i = .P_to_V
  · exact maskMessage state d sh f.challenges ⟨i, h⟩ (f p i)
  · exact f p i

theorem maskFull_challenges
    (f : FullTr (fun _ : PUnit => P state d sh) T) :
    (maskFull state d sh f).challenges = f.challenges := by
  funext c
  cases c with
  | mk leaf idx =>
    cases leaf with
    | here x =>
      cases x
      have h : (P state d sh).dir idx.1 ≠ .P_to_V := by
        rw [idx.2]
        decide
      simp [FullTr.challenges, maskFull, h]

theorem maskFull_message
    (f : FullTr (fun _ : PUnit => P state d sh) T)
    (i : (P state d sh).MessageIdx) :
    maskFull state d sh f (.here PUnit.unit) i.1 =
      maskMessage state d sh f.challenges i (f (.here PUnit.unit) i.1) := by
  simp [maskFull, i.property]
  congr 1

theorem maskFull_plain
    (f : FullTr (fun _ : PUnit => P state d sh) T)
    (i : (P state d sh).MessageIdx) :
    ((C state d sh).parts i
      (maskFull state d sh f (.here PUnit.unit) i.1)).nonOracle =
      ((C state d sh).parts i (f (.here PUnit.unit) i.1)).nonOracle := by
  classical
  rw [maskFull_message state d sh f i]
  simp [maskMessage]

theorem maskFull_opened
    (f : FullTr (fun _ : PUnit => P state d sh) T)
    (i : (P state d sh).MessageIdx)
    (tree : Fin ((C state d sh).nTrees i))
    (leaf : Fin ((C state d sh).nLeaves i tree))
    (hp : (⟨.here PUnit.unit, ⟨i, tree, leaf⟩⟩ : CausalPos (t := T)
      (comp := fun _ => C state d sh)) ∈ queryPos state d sh f.challenges) :
    ((C state d sh).parts i
      (maskFull state d sh f (.here PUnit.unit) i.1)).leaves tree leaf =
      ((C state d sh).parts i (f (.here PUnit.unit) i.1)).leaves tree leaf := by
  classical
  rw [maskFull_message state d sh f i]
  simp [maskMessage, hp]

/-- A column is read directly from the sole authenticated tree assigned to
its stage. The equality casts merely expose the publicly pinned leaf type
and leaf count. -/
def parentColumn
    (f : FullTr (fun _ : PUnit => P state d sh) T)
    (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩)) :
    SwitchSPIOP.Column K :=
  let i := parentMessage state d sh s
  let tree := parentTree state d sh s
  let leaf := Fin.cast (parent_leaf_count state d sh s).symm j
  (parent_leaf_type state d sh s).mp
    (((C state d sh).parts i (f (.here PUnit.unit) i.1)).leaves tree leaf)

def parentTable
    (f : FullTr (fun _ : PUnit => P state d sh) T)
    (s : Fin d) :
    Fin 16 → Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩) → K :=
  fun row j => parentColumn state d sh f s j row

/-- Every sampled column of the masked verifier table is exactly the
column of the previously fixed committed table, at arbitrary depth. -/
theorem parentColumn_mask_on_query
    (f : FullTr (fun _ : PUnit => P state d sh) T)
    (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh f.challenges s).val) :
    parentColumn state d sh (maskFull state d sh f) s j =
      parentColumn state d sh f s j := by
  unfold parentColumn
  have hleaf := maskFull_opened state d sh f
    (parentMessage state d sh s) (parentTree state d sh s)
    (Fin.cast (parent_leaf_count state d sh s).symm j)
    (mem_queryPos state d sh f.challenges s j hj)
  exact congrArg (Eq.mp (parent_leaf_type state d sh s)) hleaf

theorem parentTable_mask_on_query
    (f : FullTr (fun _ : PUnit => P state d sh) T)
    (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh f.challenges s).val) :
    (fun row => parentTable state d sh (maskFull state d sh f) s row j) =
      (fun row => parentTable state d sh f s row j) := by
  funext row
  exact congrFun (parentColumn_mask_on_query state d sh f s j hj) row

theorem maskMessage_eq_of_view
    (ch : Chs (fun _ : PUnit => P state d sh) T)
    (i : (P state d sh).MessageIdx)
    (m m' : (P state d sh).Type i.1)
    (hn : ((C state d sh).parts i m).nonOracle =
      ((C state d sh).parts i m').nonOracle)
    (hl : ∀ (tree : Fin ((C state d sh).nTrees i))
      (leaf : Fin ((C state d sh).nLeaves i tree)),
      (⟨.here PUnit.unit, ⟨i, tree, leaf⟩⟩ : CausalPos (t := T)
        (comp := fun _ => C state d sh)) ∈ queryPos state d sh ch →
      ((C state d sh).parts i m).leaves tree leaf =
        ((C state d sh).parts i m').leaves tree leaf) :
    maskMessage state d sh ch i m = maskMessage state d sh ch i m' := by
  classical
  apply (C state d sh).parts i |>.injective
  apply MessageParts.ext
  · simpa [maskMessage] using hn
  · funext tree leaf
    by_cases hp : (⟨.here PUnit.unit, ⟨i, tree, leaf⟩⟩ : CausalPos (t := T)
        (comp := fun _ => C state d sh)) ∈ queryPos state d sh ch
    · simp [maskMessage, hp, hl tree leaf hp]
    · simp [maskMessage, hp]

theorem maskMessage_eq_self_of_no_trees
    (ch : Chs (fun _ : PUnit => P state d sh) T)
    (i : (P state d sh).MessageIdx)
    (hn : (C state d sh).nTrees i = 0)
    (m : (P state d sh).Type i.1) :
    maskMessage state d sh ch i m = m := by
  classical
  apply ((C state d sh).parts i).injective
  apply MessageParts.ext
  · simp [maskMessage]
  · funext tree leaf
    exact (Fin.elim0 (Fin.cast hn tree))

theorem maskFull_plain_message
    (f : FullTr (fun _ : PUnit => P state d sh) T)
    (i : (P state d sh).MessageIdx)
    (hn : (C state d sh).nTrees i = 0) :
    maskFull state d sh f (.here PUnit.unit) i.1 =
      f (.here PUnit.unit) i.1 := by
  rw [maskFull_message state d sh f i]
  exact maskMessage_eq_self_of_no_trees state d sh f.challenges i hn _

/-- The arbitrary-depth masked transcript is a function of precisely the
stock SPIOP view: all challenges, all plain parts, and the sampled Merkle
leaves. -/
theorem maskFull_eq_of_views
    {f f' : FullTr (fun _ : PUnit => P state d sh) T}
    (hc : ∀ c : ChIdx (fun _ : PUnit => P state d sh) T,
      f.challenges c = f'.challenges c)
    (hn : ∀ (p : T.Leaf) (i : (P state d sh).MessageIdx),
      ((C state d sh).parts i (f p i.1)).nonOracle =
        ((C state d sh).parts i (f' p i.1)).nonOracle)
    (hl : ∀ q ∈ queryPos state d sh f.challenges,
      ((C state d sh).parts q.pos.msg (f q.leaf q.pos.msg.1)).leaves
          q.pos.tree q.pos.leaf =
        ((C state d sh).parts q.pos.msg (f' q.leaf q.pos.msg.1)).leaves
          q.pos.tree q.pos.leaf) :
    maskFull state d sh f = maskFull state d sh f' := by
  have hch : f.challenges = f'.challenges := funext hc
  funext p i
  cases p with
  | here x =>
    cases x
    by_cases h : (P state d sh).dir i = .P_to_V
    · simp only [maskFull, dif_pos h]
      rw [← hch]
      apply maskMessage_eq_of_view state d sh f.challenges ⟨i, h⟩
      · exact hn (.here PUnit.unit) ⟨i, h⟩
      · intro tree leaf hp
        exact hl ⟨.here PUnit.unit, ⟨⟨i, h⟩, tree, leaf⟩⟩ hp
    · simp only [maskFull, dif_neg h]
      have hv : (P state d sh).dir i = .V_to_P := by
        cases hd : (P state d sh).dir i <;> simp_all
      exact hc ⟨.here PUnit.unit, ⟨i, hv⟩⟩

/-- A verifier that evaluates the arbitrary-depth sparse transcript is a
stock SPIOP over the exact physical Merkle opening schedule. The code-switch
algebraic check is supplied separately; the locality proof is uniform in it. -/
noncomputable def modelOfCheck
    (check : FullTr (fun _ : PUnit => P state d sh) T → Bool) :
    SPIOP (fun _ : PUnit => P state d sh) T PUnit where
  comp := fun _ => C state d sh
  V := fun _ f => check (maskFull state d sh f)
  pos := queryPos state d sh
  pos_nodup := queryPos_nodup state d sh
  reads := by
    intro _ f f' hc hn hl
    exact congrArg check (maskFull_eq_of_views state d sh hc hn hl)

end GordieHowe.Folding.SwitchFlatView
