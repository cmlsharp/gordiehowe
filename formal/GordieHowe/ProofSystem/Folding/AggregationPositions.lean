-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationShape

@[expose] public section

/-!
# Numbering Merkle openings in the serial protocol

Appending two typed protocols changes only the round offset. Tree numbers,
leaf numbers and the authenticated leaf fields stay local to each message.
-/

namespace GordieHowe.Folding.AggregationPositions

open IOP SPBCS AggregationShape ProtocolSpec

structure Trees where
  count : ℕ
  leaves : Fin count → ℕ

def trees {M : Type} (s : MessageShape M) : Trees := ⟨s.nTrees,s.nLeaves⟩
def Address (g : Trees) := LeafPos g.count g.leaves

abbrev Pos {n : ℕ} {P : ProtocolSpec n} (s : Shapes P) :=
  Position P (fun i => (s i).nTrees) (fun i => (s i).nLeaves)

def key {n : ℕ} {P : ProtocolSpec n} {s : Shapes P} (p : Pos s) : ℕ × ℕ × ℕ :=
  (p.msg.1.val,p.tree.val,p.leaf.val)

theorem key_injective {n : ℕ} {P : ProtocolSpec n} (s : Shapes P) : Function.Injective (key (s := s)) := by
  rintro ⟨mi,ti,li⟩ ⟨mj,tj,lj⟩ e
  have hm : mi = mj := Subtype.ext (Fin.ext (congrArg Prod.fst e))
  cases hm
  have ht : ti = tj := Fin.ext (congrArg (fun k => k.2.1) e)
  cases ht
  have hl : li = lj := Fin.ext (congrArg (fun k => k.2.2) e)
  cases hl
  rfl

def move {g g' : Trees} (e : g = g') (p : Address g) : Address g' := e ▸ p

theorem move_values {g g' : Trees} (e : g = g') (p : Address g) :
    ((move e p).tree.val,(move e p).leaf.val) = (p.tree.val,p.leaf.val) := by cases e; rfl

variable {m n : ℕ} {P : ProtocolSpec m} {Q : ProtocolSpec n} (l : Shapes P) (r : Shapes Q)

theorem shape_left (i : P.MessageIdx) : AggregationShape.append l r (MessageIdx.inl i) =
    along (l i) (Equiv.cast (ProtocolSpec.append_Type_castAdd (P₂ := Q) i.1)) := by
  simp only [AggregationShape.append,MessageIdx.inl,Fin.addCases_left]
  rfl

theorem shape_right (i : Q.MessageIdx) : AggregationShape.append l r (MessageIdx.inr i) =
    along (r i) (Equiv.cast (ProtocolSpec.append_Type_natAdd (P₁ := P) i.1)) := by
  simp only [AggregationShape.append,MessageIdx.inr,Fin.addCases_right]
  rfl

theorem trees_left (i : P.MessageIdx) : trees (AggregationShape.append l r (MessageIdx.inl i)) = trees (l i) := by
  rw [shape_left]
  rfl

theorem trees_right (i : Q.MessageIdx) : trees (AggregationShape.append l r (MessageIdx.inr i)) = trees (r i) := by
  rw [shape_right]
  rfl

def left (p : Pos l) : Pos (AggregationShape.append l r) :=
  let a := move (trees_left l r p.msg).symm (⟨p.tree,p.leaf⟩ : Address (trees (l p.msg)))
  ⟨MessageIdx.inl p.msg,a.tree,a.leaf⟩

def right (p : Pos r) : Pos (AggregationShape.append l r) :=
  let a := move (trees_right l r p.msg).symm (⟨p.tree,p.leaf⟩ : Address (trees (r p.msg)))
  ⟨MessageIdx.inr p.msg,a.tree,a.leaf⟩

theorem key_left (p : Pos l) : key (left l r p) = key p :=
  congrArg (Prod.mk p.msg.1.val) (move_values (trees_left l r p.msg).symm _)

theorem key_right (p : Pos r) : key (right l r p) = (m+p.msg.1.val,p.tree.val,p.leaf.val) :=
  congrArg (Prod.mk (m+p.msg.1.val)) (move_values (trees_right l r p.msg).symm _)

theorem left_injective : Function.Injective (left l r) := by
  intro x y e
  exact key_injective l ((key_left l r x).symm.trans ((congrArg key e).trans (key_left l r y)))

theorem right_injective : Function.Injective (right l r) := by
  intro x y e
  have h := (key_right l r x).symm.trans ((congrArg key e).trans (key_right l r y))
  obtain ⟨hm,hv⟩ := Prod.mk.inj h
  exact key_injective r (congrArg₂ Prod.mk (Nat.add_left_cancel hm) hv)

theorem disjoint (x : Pos l) (y : Pos r) : left l r x ≠ right l r y := by
  intro h
  have kh := congrArg Prod.fst ((key_left l r x).symm.trans ((congrArg key h).trans (key_right l r y)))
  have small := x.msg.1.isLt
  change x.msg.1.val = m + y.msg.1.val at kh
  omega

def samePlain {M : Type} (s : MessageShape M) (x y : M) : Prop :=
  (s.parts x).nonOracle = (s.parts y).nonOracle

def sameLeaf {M : Type} (s : MessageShape M) (p : Address (trees s)) (x y : M) : Prop :=
  (s.parts x).leaves p.tree p.leaf = (s.parts y).leaves p.tree p.leaf

theorem along_plain {M N : Type} {s : MessageShape M} (q : MessageShape N) (e : M ≃ N)
    (hs : s = along q e) (x y : M) : samePlain s x y ↔ samePlain q (e x) (e y) := by cases hs; rfl

theorem along_leaf {M N : Type} {s : MessageShape M} (q : MessageShape N) (e : M ≃ N)
    (hs : s = along q e) (p : Address (trees q)) (x y : M) :
    sameLeaf s (move (congrArg trees hs).symm p) x y ↔ sameLeaf q p (e x) (e y) := by
  cases hs
  rfl

def plainAt {P : ProtocolSpec m} (s : Shapes P) (t u : P.Transcript (Fin.last _)) (i : P.MessageIdx) :=
  samePlain (s i) (t i.1) (u i.1)

def leafAt {P : ProtocolSpec m} (s : Shapes P) (t u : P.Transcript (Fin.last _)) (p : Pos s) :=
  sameLeaf (s p.msg) ⟨p.tree,p.leaf⟩ (t p.msg.1) (u p.msg.1)

variable (t u : (P ++ Q).Transcript (Fin.last _))

theorem plain_left (i : P.MessageIdx) :
    plainAt (AggregationShape.append l r) t u (MessageIdx.inl i) ↔ plainAt l t.left u.left i :=
  along_plain (l i) _ (shape_left l r i) _ _

theorem plain_right (i : Q.MessageIdx) :
    plainAt (AggregationShape.append l r) t u (MessageIdx.inr i) ↔ plainAt r t.right u.right i :=
  along_plain (r i) _ (shape_right l r i) _ _

theorem leaf_left (p : Pos l) :
    leafAt (AggregationShape.append l r) t u (left l r p) ↔ leafAt l t.left u.left p :=
  along_leaf (l p.msg) _ (shape_left l r p.msg) ⟨p.tree,p.leaf⟩ _ _

theorem leaf_right (p : Pos r) :
    leafAt (AggregationShape.append l r) t u (right l r p) ↔ leafAt r t.right u.right p :=
  along_leaf (r p.msg) _ (shape_right l r p.msg) ⟨p.tree,p.leaf⟩ _ _

end GordieHowe.Folding.AggregationPositions
