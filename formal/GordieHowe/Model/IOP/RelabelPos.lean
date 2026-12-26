-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.Relabel
public import GordieHowe.Model.IOP.SPIOP

@[expose] public section

/-!
# Query positions of a renamed composite

The components of a composite over `ι` renamed along `f : ι → ι'`, at the components `comp'` of
the renamed composite: a position at a leaf of the renamed term read at the leaf it comes from
(`Position.pull`: the message, the tree and the leaf read through `Leaf.pullFam`,
`Leaf.pullFam₂`, `Leaf.pullFam₃`), and a query position of the composite carried to the renamed
composite and back (`CausalPos.push`, `CausalPos.pull`), which are inverse
(`CausalPos.pull_push`, `CausalPos.push_pull`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.IOP IOP.SPTerm

variable {ι ι' : Type} (f : ι → ι') {n' : ι' → ℕ} {P' : (j : ι') → ProtocolSpec (n' j)}
  (comp' : (j : ι') → CompIOP (P' j))

/-- **A position at a leaf of the renamed term, read at the leaf it comes from.** -/
def Position.pull {t : SPTerm ι} (x : (t.map f).Leaf)
    (a : Position (P' x.label) (comp' x.label).nTrees (comp' x.label).nLeaves) :
    Position (P' (f (Leaf.pull f x).label)) (comp' (f (Leaf.pull f x).label)).nTrees
      (comp' (f (Leaf.pull f x).label)).nLeaves where
  msg := Leaf.pullFam f (fun j => (P' j).MessageIdx) x a.msg
  tree := Leaf.pullFam₂ f (fun j => (P' j).MessageIdx) (fun j i => Fin ((comp' j).nTrees i)) x
    a.msg a.tree
  leaf := Leaf.pullFam₃ f (fun j => (P' j).MessageIdx) (fun j i => Fin ((comp' j).nTrees i))
    (fun j i τ => Fin ((comp' j).nLeaves i τ)) x a.msg a.tree a.leaf

/-- **The entries of a message at a leaf of the renamed term, read at the leaf it comes from**
(`Leaf.pullFam₂` at the entries of `comp'`). -/
abbrev Entry.pull {t : SPTerm ι} (x : (t.map f).Leaf) (i : (P' x.label).MessageIdx) :
    Entry ((comp' x.label).nTrees i) ((comp' x.label).nLeaves i) ≃
      Entry ((comp' (f (Leaf.pull f x).label)).nTrees (Leaf.pullFam f (fun j => (P' j).MessageIdx) x i))
        ((comp' (f (Leaf.pull f x).label)).nLeaves (Leaf.pullFam f (fun j => (P' j).MessageIdx) x i)) :=
  Leaf.pullFam₂ f (fun j => (P' j).MessageIdx)
    (fun j i => Entry ((comp' j).nTrees i) ((comp' j).nLeaves i)) x i

/-- **The non-oracle entry, read at the leaf it comes from**, is the non-oracle entry. -/
theorem Entry.pull_nonOracle : {t : SPTerm ι} → (x : (t.map f).Leaf) →
    (i : (P' x.label).MessageIdx) → Entry.pull f comp' x i .nonOracle = .nonOracle
  | .nil, x, _ => nomatch x
  | .leaf _, .here _, _ => rfl
  | .node _ _ _, .left x, i => Entry.pull_nonOracle x i
  | .node _ _ _, .right x, i => Entry.pull_nonOracle x i

/-- **A leaf entry, read at the leaf it comes from**, is the leaf entry of the position read there
(`Position.pull`). -/
theorem Entry.pull_leaf : {t : SPTerm ι} → (x : (t.map f).Leaf) →
    (a : Position (P' x.label) (comp' x.label).nTrees (comp' x.label).nLeaves) →
    Entry.pull f comp' x a.msg (.leaf a.tree a.leaf) =
      .leaf (a.pull f comp' x).tree (a.pull f comp' x).leaf
  | .nil, x, _ => nomatch x
  | .leaf _, .here _, _ => rfl
  | .node _ _ _, .left x, a => Entry.pull_leaf x a
  | .node _ _ _, .right x, a => Entry.pull_leaf x a

/-- **A query position of the composite, at the renamed composite**: the image of its leaf and its
position there. -/
def CausalPos.push {t : SPTerm ι} (q : CausalPos (t := t) fun j => comp' (f j)) :
    CausalPos (t := t.map f) comp' where
  leaf := Leaf.push f q.leaf
  pos := Leaf.pushFam f (fun j => Position (P' j) (comp' j).nTrees (comp' j).nLeaves) q.leaf q.pos

/-- **A query position of the renamed composite, at the composite**: the leaf it comes from and
its position read there (`Position.pull`). -/
def CausalPos.pull {t : SPTerm ι} (q : CausalPos (t := t.map f) comp') :
    CausalPos (t := t) fun j => comp' (f j) where
  leaf := Leaf.pull f q.leaf
  pos := Position.pull f comp' q.leaf q.pos

/-- **A query position carried to the renamed composite and back** is the position. -/
theorem CausalPos.pull_push : {t : SPTerm ι} → (q : CausalPos (t := t) fun j => comp' (f j)) →
    (q.push f comp').pull f comp' = q
  | _, ⟨.here _, _⟩ => rfl
  | .node k a b, ⟨.left p, pos⟩ =>
    congrArg (fun s : CausalPos (t := a) fun j => comp' (f j) =>
      (⟨.left (k := k) (b := b) s.leaf, s.pos⟩ : CausalPos (t := node k a b) fun j => comp' (f j)))
      (CausalPos.pull_push ⟨p, pos⟩)
  | .node k a b, ⟨.right p, pos⟩ =>
    congrArg (fun s : CausalPos (t := b) fun j => comp' (f j) =>
      (⟨.right (k := k) (a := a) s.leaf, s.pos⟩ : CausalPos (t := node k a b) fun j => comp' (f j)))
      (CausalPos.pull_push ⟨p, pos⟩)

/-- **A query position of the renamed composite carried to the composite and back** is the
position. -/
theorem CausalPos.push_pull : {t : SPTerm ι} → (q : CausalPos (t := t.map f) comp') →
    (q.pull f comp').push f comp' = q
  | .nil, ⟨x, _⟩ => nomatch x
  | .leaf _, ⟨.here _, _⟩ => rfl
  | .node k a b, ⟨.left x, pos⟩ =>
    congrArg (fun s : CausalPos (t := a.map f) comp' =>
      (⟨.left (k := k) (b := b.map f) s.leaf, s.pos⟩ : CausalPos (t := (node k a b).map f) comp'))
      (CausalPos.push_pull ⟨x, pos⟩)
  | .node k a b, ⟨.right x, pos⟩ =>
    congrArg (fun s : CausalPos (t := b.map f) comp' =>
      (⟨.right (k := k) (a := a.map f) s.leaf, s.pos⟩ : CausalPos (t := (node k a b).map f) comp'))
      (CausalPos.push_pull ⟨x, pos⟩)

theorem CausalPos.push_injective {t : SPTerm ι} :
    Function.Injective (CausalPos.push (t := t) f comp') := fun q q' h => by
  rw [← CausalPos.pull_push f comp' q, ← CausalPos.pull_push f comp' q', h]

end GordieHowe.SPBCS
