-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.CausalSound
public import GordieHowe.Model.IOP.CausalLeaves

@[expose] public section

/-!
# Renaming the components of a composite

A map of component labels `f : ι → ι'` renames the components of a term (`SPTerm.map f`). A
composite on `ι` with the components `fun j => P' (f j)` and the composite on `ι'` with the
components `P'` at the renamed term have the same leaves (`Leaf.relabel`, an isomorphism of the
causal orders) and the same transcripts at corresponding leaves.

The label of the image of a leaf is `f` of the leaf's label only after the leaf is known, so the
objects at a leaf are carried across by two transports defined by structural recursion on the
leaf, each the identity at a one-component term: `Leaf.pushFam` from a leaf of the term to its
image, and `Leaf.pullFam` (with its dependent form `Leaf.pullFam₂`) from a leaf of the renamed
term to the leaf it comes from. From them:

* `ChIdx.pull`, `FullTr.pull`, `CausalCtx.pull`, `CausalPast.pull`: a challenge, a composite
  transcript, a causal context and a causal past of the renamed composite read at the composite;
* `CausalExtractor.relabel`, `CausalStateFn.relabel`: the composite's extractor and state function
  at the renamed composite;
* `CausalRBRStmt.relabel`: causal round-by-round soundness carries over, with every challenge's
  error.
-/

namespace GordieHowe.IOP

open scoped NNReal
open SPTerm

universe u v w w'

variable {ι ι' : Type}

/-- **A term with its components renamed by `f`.** -/
def SPTerm.map (f : ι → ι') : SPTerm ι → SPTerm ι'
  | .nil => .nil
  | .leaf j => .leaf (f j)
  | .node k a b => .node k (a.map f) (b.map f)

/-- **A renamed term has the term's rounds**, read through `f`. -/
theorem SPTerm.size_map (f : ι → ι') (n' : ι' → ℕ) :
    (t : SPTerm ι) → (t.map f).size n' = t.size fun j => n' (f j)
  | .nil => rfl
  | .leaf j => by simp [SPTerm.map]
  | .node k a b => by
    rw [SPTerm.map, SPTerm.size_node, SPTerm.size_node, SPTerm.size_map f n' a,
      SPTerm.size_map f n' b]

namespace SPTerm.Leaf

variable (f : ι → ι')

/-- **The image of a leaf in the renamed term.** -/
def push : {t : SPTerm ι} → t.Leaf → (t.map f).Leaf
  | _, here j => here (f j)
  | _, left p => left (push p)
  | _, right p => right (push p)

/-- **The leaf that a leaf of the renamed term comes from.** -/
def pull : {t : SPTerm ι} → (t.map f).Leaf → t.Leaf
  | .nil, q => nomatch q
  | .leaf j, here _ => here j
  | .node _ _ _, left q => left (pull q)
  | .node _ _ _, right q => right (pull q)

theorem pull_push : {t : SPTerm ι} → (p : t.Leaf) → pull f (push f p) = p
  | _, here _ => rfl
  | _, left p => congrArg left (pull_push p)
  | _, right p => congrArg right (pull_push p)

theorem push_pull : {t : SPTerm ι} → (q : (t.map f).Leaf) → push f (pull f q) = q
  | .nil, q => nomatch q
  | .leaf _, here _ => rfl
  | .node _ _ _, left q => congrArg left (push_pull q)
  | .node _ _ _, right q => congrArg right (push_pull q)

/-- The image of a leaf carries `f` of its label. -/
theorem label_push : {t : SPTerm ι} → (p : t.Leaf) → (push f p).label = f p.label
  | _, here _ => rfl
  | _, left p => label_push p
  | _, right p => label_push p

/-- **A leaf of the renamed term is sequenced after an image exactly when the leaf it comes from
is sequenced after the preimage.** -/
theorem push_before_iff : {t : SPTerm ι} → (r : t.Leaf) → (q : (t.map f).Leaf) →
    ((push f r).Before q ↔ r.Before (pull f q))
  | _, here _, here _ => Iff.rfl
  | _, left r, left q => push_before_iff r q
  | _, left _, right _ => Iff.rfl
  | _, right _, left _ => Iff.rfl
  | _, right r, right q => push_before_iff r q

/-- **The leaves of the renamed term are the term's** (with their causal order,
`push_before_push_iff`). -/
def relabel {t : SPTerm ι} : t.Leaf ≃ (t.map f).Leaf where
  toFun := push f
  invFun := pull f
  left_inv := pull_push f
  right_inv := push_pull f

/-- **A sum of a function of the label over the leaves of the renamed term** is the sum over the
term's leaves at the renamed labels. -/
theorem sum_label_map {M : Type*} [AddCommMonoid M] (G : ι' → M) {t : SPTerm ι} :
    ∑ q : (t.map f).Leaf, G q.label = ∑ p : t.Leaf, G (f p.label) := by
  rw [← Equiv.sum_comp (relabel f)]
  exact Finset.sum_congr rfl fun p _ => congrArg G (label_push f p)

/-- **Renaming keeps the causal order.** -/
theorem push_before_push_iff {t : SPTerm ι} (r p : t.Leaf) :
    (push f r).Before (push f p) ↔ r.Before p := by
  rw [push_before_iff, pull_push]

/-- **A family of label-indexed types read at the image of a leaf** (the identity at a
one-component term). -/
def pushFam (F : ι' → Sort u) : {t : SPTerm ι} → (p : t.Leaf) → F (f p.label) ≃ F (push f p).label
  | _, here _ => Equiv.refl _
  | _, left p => pushFam F p
  | _, right p => pushFam F p

/-- **A function of the label and the family's value reads the same at the image of a leaf**:
`pushFam` changes only the spelling of the label. -/
theorem apply_pushFam {F : ι' → Sort u} {M : Sort v} (G : (j : ι') → F j → M) :
    {t : SPTerm ι} → (p : t.Leaf) → (a : F (f p.label)) →
      G (push f p).label (pushFam f F p a) = G (f p.label) a
  | _, here _, _ => rfl
  | _, left p, a => apply_pushFam G p a
  | _, right p, a => apply_pushFam G p a

/-- **A family of label-indexed types read at the leaf that a leaf of the renamed term comes from**
(the identity at a one-component term). -/
def pullFam (F : ι' → Sort u) :
    {t : SPTerm ι} → (q : (t.map f).Leaf) → F q.label ≃ F (f (pull f q).label)
  | .nil, q => nomatch q
  | .leaf _, here _ => Equiv.refl _
  | .node _ _ _, left q => pullFam F q
  | .node _ _ _, right q => pullFam F q

/-- **`pullFam` for a family over a family**: `B j a` for `a : A j`, read at the leaf that a leaf
of the renamed term comes from, at the image of `a` under `pullFam A`. -/
def pullFam₂ (A : ι' → Sort u) (B : (j : ι') → A j → Sort v) :
    {t : SPTerm ι} → (q : (t.map f).Leaf) → (a : A q.label) →
      B q.label a ≃ B (f (pull f q).label) (pullFam f A q a)
  | .nil, q => nomatch q
  | .leaf _, here _ => fun _ => Equiv.refl _
  | .node _ _ _, left q => pullFam₂ A B q
  | .node _ _ _, right q => pullFam₂ A B q

/-- **A relation of values at the image of a leaf** is the relation of the values at the leaf. -/
theorem pushFam_rel₃ {F₁ F₂ F₃ : ι' → Sort u} (R : (j : ι') → F₁ j → F₂ j → F₃ j → Prop) :
    {t : SPTerm ι} → (p : t.Leaf) → (a : F₁ (f p.label)) → (b : F₂ (f p.label)) →
    (c : F₃ (f p.label)) →
    (R (push f p).label (pushFam f F₁ p a) (pushFam f F₂ p b) (pushFam f F₃ p c) ↔
      R (f p.label) a b c)
  | _, here _, _, _, _ => Iff.rfl
  | _, left p, a, b, c => pushFam_rel₃ R p a b c
  | _, right p, a, b, c => pushFam_rel₃ R p a b c

/-- **A leaf and a value at its label, read back from their images.** -/
theorem pull_pushFam (F : ι' → Sort u) : {t : SPTerm ι} → (p : t.Leaf) → (a : F (f p.label)) →
    (⟨pull f (push f p), pullFam f F (push f p) (pushFam f F p a)⟩ :
      (p : t.Leaf) ×' F (f p.label)) = ⟨p, a⟩
  | _, here _, _ => rfl
  | .node k a b, left p, x => by
    have h := pull_pushFam F p x
    exact congrArg (fun s : (p : _) ×' F (f p.label) =>
      (⟨Leaf.left (k := k) (a := a) (b := b) s.1, s.2⟩ :
        (p : (SPTerm.node k a b).Leaf) ×' F (f p.label))) h
  | .node k a b, right p, x => by
    have h := pull_pushFam F p x
    exact congrArg (fun s : (p : _) ×' F (f p.label) =>
      (⟨Leaf.right (k := k) (a := a) (b := b) s.1, s.2⟩ :
        (p : (SPTerm.node k a b).Leaf) ×' F (f p.label))) h

/-- **The images of leaves with values are injective.** -/
theorem pushFam_psigma_injective (F : ι' → Sort u) {t : SPTerm ι} {p p' : t.Leaf}
    {a : F (f p.label)} {a' : F (f p'.label)}
    (h : (⟨push f p, pushFam f F p a⟩ : (q : (t.map f).Leaf) ×' F q.label) =
      ⟨push f p', pushFam f F p' a'⟩) :
    (⟨p, a⟩ : (p : t.Leaf) ×' F (f p.label)) = ⟨p', a'⟩ := by
  rw [← pull_pushFam f F p a, ← pull_pushFam f F p' a']
  exact congrArg (fun s : (q : (t.map f).Leaf) ×' F q.label =>
    (⟨pull f s.1, pullFam f F s.1 s.2⟩ : (p : t.Leaf) ×' F (f p.label))) h

/-- **`pullFam` for a family over a family over a family.** -/
def pullFam₃ (A : ι' → Sort u) (B : (j : ι') → A j → Sort v)
    (C : (j : ι') → (a : A j) → B j a → Sort w) :
    {t : SPTerm ι} → (q : (t.map f).Leaf) → (a : A q.label) → (b : B q.label a) →
      C q.label a b ≃ C (f (pull f q).label) (pullFam f A q a) (pullFam₂ f A B q a b)
  | .nil, q, _, _ => nomatch q
  | .leaf _, .here _, _, _ => Equiv.refl _
  | .node _ _ _, .left q, a, b => pullFam₃ A B C q a b
  | .node _ _ _, .right q, a, b => pullFam₃ A B C q a b

/-- **A dependent map commutes with `pullFam₂`.** -/
theorem pullFam₂_symm_natural {A : ι' → Sort u} {C : (j : ι') → A j → Sort v}
    {D : (j : ι') → A j → Sort w} (g : (j : ι') → (a : A j) → C j a → D j a) :
    {t : SPTerm ι} → (q : (t.map f).Leaf) → (a : A q.label) → (c : C q.label a) →
    (pullFam₂ f A D q a).symm (g _ (pullFam f A q a) (pullFam₂ f A C q a c)) = g q.label a c
  | .nil, q, _, _ => nomatch q
  | .leaf _, .here _, _, _ => rfl
  | .node _ _ _, .left q, a, c => pullFam₂_symm_natural g q a c
  | .node _ _ _, .right q, a, c => pullFam₂_symm_natural g q a c

/-- **A dependent map of two arguments commutes with `pullFam₂`.** -/
theorem pullFam₂_symm_natural₂ {A : ι' → Sort u} {C : (j : ι') → A j → Sort v}
    {D : (j : ι') → A j → Sort w} {E : (j : ι') → A j → Sort w'}
    (g : (j : ι') → (a : A j) → C j a → D j a → E j a) :
    {t : SPTerm ι} → (q : (t.map f).Leaf) → (a : A q.label) → (c : C q.label a) →
    (d : D q.label a) →
    (pullFam₂ f A E q a).symm
        (g _ (pullFam f A q a) (pullFam₂ f A C q a c) (pullFam₂ f A D q a d)) =
      g q.label a c d
  | .nil, q, _, _, _ => nomatch q
  | .leaf _, .here _, _, _, _ => rfl
  | .node _ _ _, .left q, a, c, d => pullFam₂_symm_natural₂ g q a c d
  | .node _ _ _, .right q, a, c, d => pullFam₂_symm_natural₂ g q a c d

/-- **A function into a fixed type of values at a leaf of the renamed term** is the function at
the leaf it comes from. -/
theorem pullFam₂_symm_apply_eq {A : ι' → Sort u} {B C : (j : ι') → A j → Sort v} {E : Sort w}
    (g : (j : ι') → (a : A j) → B j a → C j a → E) :
    {t : SPTerm ι} → (q : (t.map f).Leaf) → (a : A q.label) →
    (b : B (f (pull f q).label) (pullFam f A q a)) → (c : C q.label a) →
    g q.label a ((pullFam₂ f A B q a).symm b) c =
      g _ (pullFam f A q a) b (pullFam₂ f A C q a c)
  | .nil, q, _, _, _ => nomatch q
  | .leaf _, .here _, _, _, _ => rfl
  | .node _ _ _, .left q, a, b, c => pullFam₂_symm_apply_eq g q a b c
  | .node _ _ _, .right q, a, b, c => pullFam₂_symm_apply_eq g q a b c

/-- **A function into a fixed type of four values at a leaf of the renamed term** is the function
at the leaf it comes from. -/
theorem pullFam_apply_eq₄ {A : ι' → Sort u} {B : (j : ι') → A j → Sort v}
    {C : (j : ι') → (a : A j) → B j a → Sort w} {D : (j : ι') → A j → Sort w'} {E : Sort u}
    (g : (j : ι') → (a : A j) → (b : B j a) → C j a b → D j a → E) :
    {t : SPTerm ι} → (q : (t.map f).Leaf) → (a : A q.label) → (b : B q.label a) →
    (c : C q.label a b) → (d : D q.label a) →
    g q.label a b c d = g _ (pullFam f A q a) (pullFam₂ f A B q a b) (pullFam₃ f A B C q a b c)
      (pullFam₂ f A D q a d)
  | .nil, q, _, _, _, _ => nomatch q
  | .leaf _, .here _, _, _, _, _ => rfl
  | .node _ _ _, .left q, a, b, c, d => pullFam_apply_eq₄ g q a b c d
  | .node _ _ _, .right q, a, b, c, d => pullFam_apply_eq₄ g q a b c d

end SPTerm.Leaf

variable (f : ι → ι') {n' : ι' → ℕ} {P' : (j : ι') → ProtocolSpec (n' j)} {t : SPTerm ι}

/-- **A challenge of the renamed composite, at the composite.** -/
def ChIdx.pull (c : ChIdx P' (t.map f)) : ChIdx (fun j => P' (f j)) t :=
  ⟨Leaf.pull f c.leaf, Leaf.pullFam f (fun j => (P' j).ChallengeIdx) c.leaf c.idx⟩

/-- **A challenge value at a challenge of the renamed composite, at the composite.** -/
def ChIdx.pullChallenge (c : ChIdx P' (t.map f)) : c.Challenge ≃ (ChIdx.pull f c).Challenge :=
  Leaf.pullFam₂ f (fun j => (P' j).ChallengeIdx) (fun j i => (P' j).Challenge i) c.leaf c.idx

/-- **A challenge of the composite, at the renamed composite.** -/
def ChIdx.push (c : ChIdx (fun j => P' (f j)) t) : ChIdx P' (t.map f) :=
  ⟨Leaf.push f c.leaf, Leaf.pushFam f (fun j => (P' j).ChallengeIdx) c.leaf c.idx⟩

/-- **A composite transcript of the renamed composite, at the composite.** -/
def FullTr.pull (g : FullTr P' (t.map f)) : FullTr (fun j => P' (f j)) t :=
  fun p => (Leaf.pushFam f (fun j => (P' j).Transcript (Fin.last (n' j))) p).symm
    (g (Leaf.push f p))

/-- **The renamed composite has a full transcript** when the composite has one: each leaf's
transcript, read at the leaf's image (`Leaf.pushFam`, `Leaf.push_pull`). -/
theorem FullTr.nonempty_map [h : Nonempty (FullTr (fun j => P' (f j)) t)] :
    Nonempty (FullTr P' (t.map f)) := by
  obtain ⟨g⟩ := h
  refine ⟨fun q => ?_⟩
  have tr := Leaf.pushFam f (fun j => (P' j).Transcript (Fin.last (n' j))) (Leaf.pull f q)
    (g (Leaf.pull f q))
  rwa [Leaf.push_pull] at tr

/-- **A causal context of the renamed composite, at the composite.** -/
def CausalCtx.pull {q : (t.map f).Leaf} (ctx : CausalCtx P' q) :
    CausalCtx (fun j => P' (f j)) (Leaf.pull f q) :=
  fun r => (Leaf.pushFam f (fun j => (P' j).Transcript (Fin.last (n' j))) r.1).symm
    (ctx ⟨Leaf.push f r.1, (Leaf.push_before_iff f r.1 q).2 r.2⟩)

/-- **A causal past of the renamed composite, at the composite.** -/
def CausalPast.pull {c : ChIdx P' (t.map f)} (past : CausalPast P' c) :
    CausalPast (fun j => P' (f j)) (ChIdx.pull f c) :=
  ⟨CausalCtx.pull f past.ctx,
    Leaf.pullFam₂ f (fun j => (P' j).ChallengeIdx) (fun j i => (P' j).Transcript i.before) c.leaf
      c.idx past.own⟩

/-- **The extractor of a composite at the renamed composite**: `E` at the challenge and the causal
past read at the composite.

Running time: one call of `E` (its Running time paragraph) on the causal past read at the
composite, a selection of entries linear in the number of leaves and the transcript lengths;
polynomial when `E` is. This running time is argued here, not proved in Lean. -/
def CausalExtractor.relabel {Stmt Wit : Type}
    (E : CausalExtractor (fun j => P' (f j)) t Stmt Wit) : CausalExtractor P' (t.map f) Stmt Wit :=
  ⟨fun c x past => E (ChIdx.pull f c) x (CausalPast.pull f past)⟩

/-- **The state function of a composite at the renamed composite**: `S` at the leaf, the prefix
length, the causal context and the prefix read at the composite. -/
def CausalStateFn.relabel {Stmt : Type} (S : CausalStateFn (fun j => P' (f j)) t Stmt) :
    CausalStateFn P' (t.map f) Stmt :=
  fun q k x ctx tr =>
    S (Leaf.pull f q) (Leaf.pullFam f (fun j => Fin (n' j + 1)) q k) x (CausalCtx.pull f ctx)
      (Leaf.pullFam₂ f (fun j => Fin (n' j + 1)) (fun j k => (P' j).Transcript k) q k tr)

/-! ### Reading the renamed composite's objects at the composite -/

/-- **Every challenge of the composite is read off one of the renamed composite.** -/
theorem ChIdx.pull_push_mk : {t : SPTerm ι} → (p : t.Leaf) →
    (i : (P' (f p.label)).ChallengeIdx) →
    ChIdx.pull f (ChIdx.push (P' := P') f ⟨p, i⟩) = ⟨p, i⟩
  | _, .here _, _ => rfl
  | _, .left p, i => congrArg (ChIdx.left (k := _) (b := _)) (ChIdx.pull_push_mk p i)
  | _, .right p, i => congrArg (ChIdx.right (k := _) (a := _)) (ChIdx.pull_push_mk p i)

theorem ChIdx.pull_surjective : Function.Surjective (ChIdx.pull (P' := P') (t := t) f) :=
  fun c => ⟨ChIdx.push f c, ChIdx.pull_push_mk f c.leaf c.idx⟩

/-- **Every challenge of the renamed composite is the image of the challenge it is read at.** -/
theorem ChIdx.push_pull_mk : {t : SPTerm ι} → (q : (t.map f).Leaf) →
    (i : (P' q.label).ChallengeIdx) →
    ChIdx.push f (ChIdx.pull (P' := P') f ⟨q, i⟩) = ⟨q, i⟩
  | .nil, q, _ => nomatch q
  | .leaf _, .here _, _ => rfl
  | .node _ _ _, .left q, i => congrArg (ChIdx.left (k := _) (b := _)) (ChIdx.push_pull_mk q i)
  | .node _ _ _, .right q, i => congrArg (ChIdx.right (k := _) (a := _)) (ChIdx.push_pull_mk q i)

/-- **The challenges of a composite are those of the renamed composite** (`ChIdx.push`, with
inverse `ChIdx.pull`). -/
def ChIdx.relabel : ChIdx (fun j => P' (f j)) t ≃ ChIdx P' (t.map f) where
  toFun := ChIdx.push f
  invFun := ChIdx.pull f
  left_inv c := ChIdx.pull_push_mk f c.leaf c.idx
  right_inv c := ChIdx.push_pull_mk f c.leaf c.idx

/-- **A sum of a function of the label and the challenge round over the challenges of the
renamed composite** is the sum over the composite's challenges at the renamed labels. -/
theorem ChIdx.sum_map {M : Type*} [AddCommMonoid M] (G : (j : ι') → (P' j).ChallengeIdx → M) :
    ∑ c : ChIdx P' (t.map f), G c.leaf.label c.idx =
      ∑ c : ChIdx (fun j => P' (f j)) t, G (f c.leaf.label) c.idx := by
  rw [← Equiv.sum_comp (ChIdx.relabel f)]
  exact Finset.sum_congr rfl fun c _ => Leaf.apply_pushFam f G c.leaf c.idx

/-- The own messages of a leaf of the renamed composite, read at the composite. -/
theorem FullTr.take_pull : {t : SPTerm ι} → (q : (t.map f).Leaf) →
    (i : (P' q.label).ChallengeIdx) → (g : FullTr P' (t.map f)) →
    (FullTr.pull f g (Leaf.pull f q)).take
        (Leaf.pullFam f (fun j => (P' j).ChallengeIdx) q i).before (Fin.le_last _) =
      Leaf.pullFam₂ f (fun j => (P' j).ChallengeIdx) (fun j i => (P' j).Transcript i.before) q i
        ((g q).take i.before (Fin.le_last _))
  | .nil, q, _, _ => nomatch q
  | .leaf _, .here _, _, _ => rfl
  | .node _ _ _, .left q, i, g => FullTr.take_pull q i g.left
  | .node _ _ _, .right q, i, g => FullTr.take_pull q i g.right

/-- **The causal past of a challenge, read at the composite**, is the composite transcript's past
read at the composite. -/
theorem FullTr.past_pull (g : FullTr P' (t.map f)) (c : ChIdx P' (t.map f)) :
    (FullTr.pull f g).past (ChIdx.pull f c) = CausalPast.pull f (g.past c) := by
  unfold FullTr.past CausalPast.pull
  congr 1
  exact FullTr.take_pull f c.leaf c.idx g

/-- **The challenges of a composite transcript, read at the composite.** -/
theorem FullTr.challenges_pull : {t : SPTerm ι} → (g : FullTr P' (t.map f)) →
    (c : ChIdx P' (t.map f)) →
    (FullTr.pull f g).challenges (ChIdx.pull f c) =
      ChIdx.pullChallenge f c (g.challenges c)
  | .nil, _, ⟨q, _⟩ => nomatch q
  | .leaf _, _, ⟨.here _, _⟩ => rfl
  | .node _ _ _, g, ⟨.left q, i⟩ => FullTr.challenges_pull g.left ⟨q, i⟩
  | .node _ _ _, g, ⟨.right q, i⟩ => FullTr.challenges_pull g.right ⟨q, i⟩

/-- A proposition on a prefix before a challenge round, read at the composite through the prefix
lengths or through the challenge index. -/
theorem Leaf.pull_before_iff : {t : SPTerm ι} → (q : (t.map f).Leaf) →
    (i : (P' q.label).ChallengeIdx) → (own : (P' q.label).Transcript i.before) →
    (Q : (k : Fin (n' (f (Leaf.pull f q).label) + 1)) →
      (P' (f (Leaf.pull f q).label)).Transcript k → Prop) →
    (Q (Leaf.pullFam f (fun j => Fin (n' j + 1)) q i.before)
        (Leaf.pullFam₂ f (fun j => Fin (n' j + 1)) (fun j k => (P' j).Transcript k) q i.before
          own) ↔
      Q (Leaf.pullFam f (fun j => (P' j).ChallengeIdx) q i).before
        (Leaf.pullFam₂ f (fun j => (P' j).ChallengeIdx) (fun j i => (P' j).Transcript i.before) q
          i own))
  | .nil, q, _, _, _ => nomatch q
  | .leaf _, .here _, _, _, _ => Iff.rfl
  | .node _ _ _, .left q, i, own, Q => Leaf.pull_before_iff q i own Q
  | .node _ _ _, .right q, i, own, Q => Leaf.pull_before_iff q i own Q

/-- A proposition on a prefix after a challenge round, read at the composite through the prefix
lengths or through the challenge index. -/
theorem Leaf.pull_after_iff : {t : SPTerm ι} → (q : (t.map f).Leaf) →
    (i : (P' q.label).ChallengeIdx) → (own : (P' q.label).Transcript i.before) →
    (ch : (P' q.label).Challenge i) →
    (Q : (k : Fin (n' (f (Leaf.pull f q).label) + 1)) →
      (P' (f (Leaf.pull f q).label)).Transcript k → Prop) →
    (Q (Leaf.pullFam f (fun j => Fin (n' j + 1)) q i.after)
        (Leaf.pullFam₂ f (fun j => Fin (n' j + 1)) (fun j k => (P' j).Transcript k) q i.after
          ((P' q.label).concat own ch)) ↔
      Q (Leaf.pullFam f (fun j => (P' j).ChallengeIdx) q i).after
        ((P' (f (Leaf.pull f q).label)).concat
          (Leaf.pullFam₂ f (fun j => (P' j).ChallengeIdx) (fun j i => (P' j).Transcript i.before)
            q i own)
          (Leaf.pullFam₂ f (fun j => (P' j).ChallengeIdx) (fun j i => (P' j).Challenge i) q i
            ch)))
  | .nil, q, _, _, _, _ => nomatch q
  | .leaf _, .here _, _, _, _, _ => Iff.rfl
  | .node _ _ _, .left q, i, own, ch, Q => Leaf.pull_after_iff q i own ch Q
  | .node _ _ _, .right q, i, own, ch, Q => Leaf.pull_after_iff q i own ch Q

/-- **A challenge moves the renamed state exactly when its image moves the state** at the causal
past read at the composite. -/
theorem flipAt_relabel {Stmt : Type} (S : CausalStateFn (fun j => P' (f j)) t Stmt)
    (c : ChIdx P' (t.map f)) (x : Stmt) (past : CausalPast P' c) (ch : c.Challenge) :
    FlipAt (S.relabel f) c x past ch ↔
      FlipAt S (ChIdx.pull f c) x (CausalPast.pull f past) (ChIdx.pullChallenge f c ch) :=
  and_congr
    (not_congr (Leaf.pull_before_iff f c.leaf c.idx past.own fun k tr =>
      S (Leaf.pull f c.leaf) k x (CausalCtx.pull f past.ctx) tr))
    (Leaf.pull_after_iff f c.leaf c.idx past.own ch fun k tr =>
      S (Leaf.pull f c.leaf) k x (CausalCtx.pull f past.ctx) tr)

/-- **Renaming the components keeps causal round-by-round soundness**, at the renamed extractor
and state function, with every challenge's error and the output claim read at the composite. -/
theorem CausalRBRStmt.relabel [∀ j (i : (P' j).ChallengeIdx), Fintype ((P' j).Challenge i)]
    [∀ j (i : (P' j).ChallengeIdx), Nonempty ((P' j).Challenge i)] {Stmt Wit : Type}
    {rel : Set (Stmt × Wit)} {E : CausalExtractor (fun j => P' (f j)) t Stmt Wit}
    {S : CausalStateFn (fun j => P' (f j)) t Stmt} {ε : Stmt → ChIdx (fun j => P' (f j)) t → ℝ≥0}
    {claim : Stmt → Prop} {claimOut : Stmt → FullTr (fun j => P' (f j)) t → Prop}
    (h : CausalRBRStmt rel E S ε claim claimOut) :
    CausalRBRStmt rel (E.relabel f) (S.relabel f) (fun x c => ε x (ChIdx.pull f c)) claim
      fun x g => claimOut x (FullTr.pull f g) where
  exists_flip x g hout hclaim hE := by
    obtain ⟨c, hc⟩ := h.exists_flip x (FullTr.pull f g) hout hclaim fun c => by
      obtain ⟨c', rfl⟩ := ChIdx.pull_surjective f c
      rw [FullTr.past_pull]
      exact hE c'
    obtain ⟨c', rfl⟩ := ChIdx.pull_surjective f c
    rw [FullTr.past_pull, FullTr.challenges_pull] at hc
    exact ⟨c', (flipAt_relabel f S c' x _ _).2 hc⟩
  rbr c x past := by
    let e := ChIdx.pullChallenge f c
    rw [probUniform_equiv e]
    refine le_trans (probUniform_mono fun b hb => ⟨hb.1, ?_⟩)
      (h.rbr (ChIdx.pull f c) x (CausalPast.pull f past))
    have := (flipAt_relabel f S c x past (e.symm b)).1 hb.2
    rwa [Equiv.apply_symm_apply] at this

end GordieHowe.IOP
