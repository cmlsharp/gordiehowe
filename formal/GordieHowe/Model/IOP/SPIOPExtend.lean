-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.RelabelHonest
public import GordieHowe.Model.IOP.RelabelPos

@[expose] public section

/-!
# Extending a composite IOP with oracles to more labels, and appending a part it does not read

* `IOP.sumSpec P Q`: components over the labels `ι ⊕ κ`, `P` at `Sum.inl j` and `Q` at
  `Sum.inr k`. It is defined by `Sum.casesOn`, so `sumSpec P Q (.inl j)` reduces to `P j` at a
  variable `j`.
* `SPIOP.extend I K`: an object `I` over the labels `ι` read over `ι ⊕ κ`, with the message
  structures `K` of the added labels supplied by the caller. Its term is `I`'s renamed along
  `Sum.inl`. Its components (`SPIOP.extendComp`) are defined by cases, `I.comp j` at `Sum.inl j`
  and `K k` at `Sum.inr k`, so that the components at the old labels are `I.comp` up to unfolding
  at a variable `I`, and its positions are `I`'s carried along the renaming (`CausalPos.push`)
  with no transport of their type. Its verifier is `I`'s on the transcript read at `I`'s term.
  The views it computes query, at every leaf, the positions the renamed views of `I` query
  (`SPIOP.extend_queries_iff`).
* `SPIOP.appendUnread I k b`: an object `I` on the term `a`, followed at the combinator `k` by a
  part `b` the verifier does not read. The components are `I`'s (at the labels of `b` too, so the
  appended part need not be read in full), the verifier is `I`'s on the first part, and the
  positions are `I`'s in the first part (`CausalPos.left`). At a leaf of the first part, its
  views query what `I`'s views query (`SPIOP.appendUnread_queries_left`).
-/

namespace GordieHowe

open IOP IOP.SPTerm SPBCS

variable {ι κ : Type} {n : ι → ℕ} {m : κ → ℕ}

/-- **The components over `ι ⊕ κ`**: `P` at the labels of `ι`, `Q` at those of `κ`. -/
def IOP.sumSpec (P : (j : ι) → ProtocolSpec (n j)) (Q : (k : κ) → ProtocolSpec (m k))
    (j : ι ⊕ κ) : ProtocolSpec (Sum.elim n m j) :=
  Sum.casesOn (motive := fun j => ProtocolSpec (Sum.elim n m j)) j P Q

/-! ### Query positions of the first part of a node -/

namespace SPBCS.CausalPos

variable {P : (j : ι) → ProtocolSpec (n j)} {comp : (j : ι) → CompIOP (P j)} {k : Comp}
  {a b : SPTerm ι}

/-- **A query position of the first part of a node, at the node.** -/
def left (q : CausalPos (t := a) comp) : CausalPos (t := node k a b) comp where
  leaf := .left q.leaf
  pos := q.pos

/-- The query position of the first part a query position of a node is the image of, if it lies
in the first part. -/
def unleft : CausalPos (t := node k a b) comp → Option (CausalPos (t := a) comp)
  | { leaf := .left x, pos := pos } => some { leaf := x, pos := pos }
  | { leaf := .right _, .. } => none

theorem left_injective :
    Function.Injective (left : CausalPos (t := a) comp → CausalPos (t := node k a b) comp) :=
  fun _ _ h => Option.some.inj (congrArg unleft h)

end SPBCS.CausalPos

namespace IOP.SPIOP

/-! ### The extension to more labels -/

section Extend

variable {P : (j : ι) → ProtocolSpec (n j)} {Q : (k : κ) → ProtocolSpec (m k)} {t : SPTerm ι}
  {X : Type} (I : SPIOP P t X) (K : (k : κ) → CompIOP (Q k))

/-- **The components of the extension**: `I`'s at the labels of `ι`, `K`'s at the added ones. -/
def extendComp (j : ι ⊕ κ) : CompIOP (sumSpec P Q j) :=
  Sum.casesOn (motive := fun j => CompIOP (sumSpec P Q j)) j I.comp K

/-- **The query positions of the extension**: `I`'s at the challenges read at `I`'s term, carried
to the renamed term. -/
def extendPos (ch : Chs (sumSpec P Q) (t.map Sum.inl)) :
    List (CausalPos (t := t.map Sum.inl) (I.extendComp K)) :=
  (I.pos ((Chs.relabel (P' := sumSpec P Q) Sum.inl).symm ch)).map
    (CausalPos.push Sum.inl (I.extendComp K))

/-- **Query locality of the extension**: `I`'s verifier on the transcript read at `I`'s term is a
function of the extension's view. -/
theorem extend_reads (x : X) (f f' : FullTr (sumSpec P Q) (t.map Sum.inl))
    (hc : ∀ c : ChIdx (sumSpec P Q) (t.map Sum.inl), f.challenges c = f'.challenges c)
    (hn : ∀ (p : (t.map Sum.inl).Leaf) (i : (sumSpec P Q p.label).MessageIdx),
      ((I.extendComp K p.label).parts i (f p i.1)).nonOracle =
        ((I.extendComp K p.label).parts i (f' p i.1)).nonOracle)
    (hl : ∀ q ∈ I.extendPos K f.challenges,
      ((I.extendComp K q.leaf.label).parts q.pos.msg (f q.leaf q.pos.msg.1)).leaves q.pos.tree
          q.pos.leaf =
        ((I.extendComp K q.leaf.label).parts q.pos.msg (f' q.leaf q.pos.msg.1)).leaves
          q.pos.tree q.pos.leaf) :
    I.V x (FullTr.pull (P' := sumSpec P Q) Sum.inl f) =
      I.V x (FullTr.pull (P' := sumSpec P Q) Sum.inl f') := by
  refine I.reads x _ _ (fun c => ?_) (fun p i => ?_) (fun q hq => ?_)
  · exact congrFun ((FullTr.challenges_pull_eq _ f).trans
      ((congrArg _ (funext hc)).trans (FullTr.challenges_pull_eq _ f').symm)) c
  · have h := hn (Leaf.push Sum.inl p)
      (Leaf.pushFam Sum.inl (fun j => (sumSpec P Q j).MessageIdx) p i)
    rw [← Equiv.apply_symm_apply (Leaf.pushFam Sum.inl
        (fun j => (sumSpec P Q j).Transcript (Fin.last (Sum.elim n m j))) p)
        (f (Leaf.push Sum.inl p)),
      ← Equiv.apply_symm_apply (Leaf.pushFam Sum.inl
        (fun j => (sumSpec P Q j).Transcript (Fin.last (Sum.elim n m j))) p)
        (f' (Leaf.push Sum.inl p))] at h
    exact (Leaf.pushFam_rel₃ Sum.inl (fun j (i : (sumSpec P Q j).MessageIdx)
        (T T' : (sumSpec P Q j).Transcript (Fin.last (Sum.elim n m j))) =>
      ((I.extendComp K j).parts i (T i.1)).nonOracle =
        ((I.extendComp K j).parts i (T' i.1)).nonOracle) p i _ _).1 h
  · have h : ((I.extendComp K (Leaf.push Sum.inl q.leaf).label).parts
          (CausalPos.push Sum.inl (I.extendComp K) q).pos.msg
          (f (Leaf.push Sum.inl q.leaf)
            (CausalPos.push Sum.inl (I.extendComp K) q).pos.msg.1)).leaves
          (CausalPos.push Sum.inl (I.extendComp K) q).pos.tree
          (CausalPos.push Sum.inl (I.extendComp K) q).pos.leaf =
        ((I.extendComp K (Leaf.push Sum.inl q.leaf).label).parts
          (CausalPos.push Sum.inl (I.extendComp K) q).pos.msg
          (f' (Leaf.push Sum.inl q.leaf)
            (CausalPos.push Sum.inl (I.extendComp K) q).pos.msg.1)).leaves
          (CausalPos.push Sum.inl (I.extendComp K) q).pos.tree
          (CausalPos.push Sum.inl (I.extendComp K) q).pos.leaf :=
      hl (CausalPos.push Sum.inl (I.extendComp K) q)
        (List.mem_map_of_mem ((FullTr.challenges_pull_eq _ f) ▸ hq))
    rw [← Equiv.apply_symm_apply (Leaf.pushFam Sum.inl
        (fun j => (sumSpec P Q j).Transcript (Fin.last (Sum.elim n m j))) q.leaf)
        (f (Leaf.push Sum.inl q.leaf)),
      ← Equiv.apply_symm_apply (Leaf.pushFam Sum.inl
        (fun j => (sumSpec P Q j).Transcript (Fin.last (Sum.elim n m j))) q.leaf)
        (f' (Leaf.push Sum.inl q.leaf))] at h
    exact (Leaf.pushFam_rel₃ Sum.inl
      (fun j (a : Position (sumSpec P Q j) (I.extendComp K j).nTrees (I.extendComp K j).nLeaves)
        (T T' : (sumSpec P Q j).Transcript (Fin.last (Sum.elim n m j))) =>
        ((I.extendComp K j).parts a.msg (T a.msg.1)).leaves a.tree a.leaf =
          ((I.extendComp K j).parts a.msg (T' a.msg.1)).leaves a.tree a.leaf) q.leaf q.pos _ _).1 h

/-- **The extension of `I` to the labels `ι ⊕ κ`** (module docstring): the components
`extendComp`, `I`'s verifier on the transcript read at `I`'s term, and `I`'s query positions
carried to the renamed term. -/
def extend : SPIOP (sumSpec P Q) (t.map Sum.inl) X where
  comp := I.extendComp K
  V x f := I.V x (FullTr.pull (P' := sumSpec P Q) Sum.inl f)
  pos := I.extendPos K
  pos_nodup _ := (I.pos_nodup _).map (CausalPos.push_injective Sum.inl (I.extendComp K))
  reads := I.extend_reads K

/-- **The views of the extension query the positions of `I`'s views renamed**: at every leaf, a
leaf of a tree is queried by the extension's views exactly when the same leaf, read at `I`'s
term, is queried by `I.views.relabel`. -/
theorem extend_queries_iff (ch : Chs (sumSpec P Q) (t.map Sum.inl)) (x : (t.map Sum.inl).Leaf)
    (a : Position (sumSpec P Q x.label) (I.extendComp K x.label).nTrees
      (I.extendComp K x.label).nLeaves) :
    Entry.leaf a.tree a.leaf ∈ ((I.extend K).views.msg x a.msg).queries ch ↔
      Entry.leaf (a.pull Sum.inl (I.extendComp K) x).tree
          (a.pull Sum.inl (I.extendComp K) x).leaf ∈
        ((I.views.relabel (P' := sumSpec P Q) Sum.inl).msg x a.msg).queries ch := by
  change _ ∈ CausalIOPViews.queries (I.extend K) x a.msg ch ↔
    _ ∈ ((I.views.relabel (P' := sumSpec P Q) Sum.inl).msg x a.msg).queries ch
  rw [CausalViews.queries_relabel (P' := sumSpec P Q) Sum.inl I.views x a.msg ch]
  have hL : Entry.leaf a.tree a.leaf ∈ CausalIOPViews.queries (I.extend K) x a.msg ch ↔
      (⟨x, a⟩ : (I.extend K).Pos) ∈ I.extendPos K ch := by
    refine Finset.mem_filter.trans ?_
    simp only [decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hR : Entry.leaf (a.pull Sum.inl (I.extendComp K) x).tree
        (a.pull Sum.inl (I.extendComp K) x).leaf ∈
        CausalIOPViews.queries I (Leaf.pull Sum.inl x) (a.pull Sum.inl (I.extendComp K) x).msg
          ((Chs.relabel (P' := sumSpec P Q) Sum.inl).symm ch) ↔
      (CausalPos.pull Sum.inl (I.extendComp K) ⟨x, a⟩ : I.Pos) ∈
        I.pos ((Chs.relabel (P' := sumSpec P Q) Sum.inl).symm ch) := by
    refine Finset.mem_filter.trans ?_
    simp only [decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  refine (hL.trans ?_).trans hR.symm
  constructor
  · intro hm
    obtain ⟨q, hq₀, he⟩ := List.mem_map.1 hm
    have h := (congrArg (· ∈ I.pos ((Chs.relabel (P' := sumSpec P Q) Sum.inl).symm ch))
      (CausalPos.pull_push Sum.inl (I.extendComp K) q)).mpr hq₀
    rw [he] at h
    exact h
  · intro hm
    exact List.mem_map.2 ⟨_, hm, CausalPos.push_pull Sum.inl (I.extendComp K) ⟨x, a⟩⟩

end Extend

/-! ### A part the verifier does not read -/

section Append

variable {P : (j : ι) → ProtocolSpec (n j)} {a : SPTerm ι} {X : Type} (I : SPIOP P a X)
  (k : Comp) (b : SPTerm ι)

/-- **The query positions of `I` followed by `b`**: `I`'s, in the first part. -/
def appendPos (ch : Chs P (node k a b)) : List (CausalPos (t := node k a b) I.comp) :=
  (I.pos ch.left).map CausalPos.left

/-- **Query locality of `I` followed by `b`**: `I`'s verifier on the first part is a function of
the view. -/
theorem appendUnread_reads (x : X) (f f' : FullTr P (node k a b))
    (hc : ∀ c : ChIdx P (node k a b), f.challenges c = f'.challenges c)
    (hn : ∀ (p : (node k a b).Leaf) (i : (P p.label).MessageIdx),
      ((I.comp p.label).parts i (f p i.1)).nonOracle =
        ((I.comp p.label).parts i (f' p i.1)).nonOracle)
    (hl : ∀ q ∈ I.appendPos k b f.challenges,
      ((I.comp q.leaf.label).parts q.pos.msg (f q.leaf q.pos.msg.1)).leaves q.pos.tree
          q.pos.leaf =
        ((I.comp q.leaf.label).parts q.pos.msg (f' q.leaf q.pos.msg.1)).leaves q.pos.tree
          q.pos.leaf) :
    I.V x f.left = I.V x f'.left :=
  I.reads x f.left f'.left (fun c => hc c.left) (fun p i => hn (.left p) i)
    (fun q hq => hl q.left (List.mem_map_of_mem hq))

/-- **`I` followed at `k` by a part `b` the verifier does not read** (module docstring): `I`'s
components, `I`'s verifier on the first part, `I`'s query positions in the first part. -/
def appendUnread : SPIOP P (node k a b) X where
  comp := I.comp
  V x f := I.V x f.left
  pos := I.appendPos k b
  pos_nodup _ := (I.pos_nodup _).map CausalPos.left_injective
  reads := I.appendUnread_reads k b

/-- **At a leaf of the first part, the views of `I` followed by `b` query what `I`'s views
query**, at the first part's challenges. -/
theorem appendUnread_queries_left (ch : Chs P (node k a b)) (x : a.Leaf)
    (i : (P x.label).MessageIdx) :
    ((I.appendUnread k b).views.msg (.left x) i).queries ch =
      (I.views.msg x i).queries ch.left := by
  ext o
  change o ∈ CausalIOPViews.queries (I.appendUnread k b) (.left x) i ch ↔
    o ∈ CausalIOPViews.queries I x i ch.left
  rcases o with _ | ⟨τ, l⟩
  · exact iff_of_true (CausalIOPViews.nonOracle_mem_queries _ _ _ _)
      (CausalIOPViews.nonOracle_mem_queries _ _ _ _)
  · have hL : Entry.leaf τ l ∈ CausalIOPViews.queries (I.appendUnread k b) (.left x) i ch ↔
        CausalPos.left (k := k) (b := b) (⟨x, ⟨i, τ, l⟩⟩ : I.Pos) ∈ I.appendPos k b ch := by
      refine Finset.mem_filter.trans ?_
      simp only [decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    have hR : Entry.leaf τ l ∈ CausalIOPViews.queries I x i ch.left ↔
        (⟨x, ⟨i, τ, l⟩⟩ : I.Pos) ∈ I.pos ch.left := by
      refine Finset.mem_filter.trans ?_
      simp only [decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    refine hL.trans (Iff.trans ⟨fun h => ?_, fun h => List.mem_map_of_mem h⟩ hR.symm)
    obtain ⟨q, hq, he⟩ := List.mem_map.1 h
    rwa [CausalPos.left_injective he] at hq

end Append

end IOP.SPIOP

end GordieHowe
