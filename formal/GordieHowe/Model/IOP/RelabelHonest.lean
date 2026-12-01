-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.Relabel
public import GordieHowe.Model.IOP.CausalRun
public import GordieHowe.Model.IOP.CausalHVZK

@[expose] public section

/-!
# Renaming the components of a composite: the honest side

The honest side of a composite on `ι` with the components `fun j => P' (f j)`, carried to the
renamed composite (`GordieHowe/Model/IOP/Relabel.lean`) by the same transports:

* `Chs.relabel`: the challenges of the composite and of the renamed composite, an equivalence
  built from `Chs.equivLeaf` and `Chs.equivNode`;
* `CausalProver.relabel`, with its run read at the composite (`CausalProver.pull_run_relabel`);
* `CausalViews.relabel`, `CausalView.relabel`, `CausalJointSimulator.relabel`;
* `CausalCompleteStmt.relabel`, `CausalHVZKStmt.relabel`: completeness and honest-verifier zero
  knowledge carry over with the same errors.
-/

namespace GordieHowe.IOP

open scoped NNReal
open SPTerm

universe u

variable {ι ι' : Type} (f : ι → ι') {n' : ι' → ℕ} {P' : (j : ι') → ProtocolSpec (n' j)}

/-- **The challenges of a composite are those of the renamed composite.** -/
def Chs.relabel : {t : SPTerm ι} → Chs (fun j => P' (f j)) t ≃ Chs P' (t.map f)
  | .nil =>
    { toFun := fun _ c => nomatch c.leaf
      invFun := fun _ c => nomatch c.leaf
      left_inv := fun _ => funext fun c => nomatch c.leaf
      right_inv := fun _ => funext fun c => nomatch c.leaf }
  | .leaf j => (Chs.equivLeaf (P := fun j => P' (f j)) (j := j)).trans
      (Chs.equivLeaf (P := P') (j := f j)).symm
  | .node _ a b => Chs.equivNode.trans
      (((Chs.relabel (t := a)).prodCongr (Chs.relabel (t := b))).trans Chs.equivNode.symm)

/-- **A leaf's challenges, read at the composite.** -/
theorem Chs.relabel_symm_at : {t : SPTerm ι} → (ch : Chs P' (t.map f)) →
    (q : (t.map f).Leaf) →
    ((Chs.relabel f).symm ch).at (Leaf.pull f q) =
      Leaf.pullFam f (fun j => (P' j).Challenges) q (ch.at q)
  | .nil, _, q => nomatch q
  | .leaf _, _, .here _ => rfl
  | .node _ _ _, ch, .left q => Chs.relabel_symm_at ch.left q
  | .node _ _ _, ch, .right q => Chs.relabel_symm_at ch.right q

/-- **A challenge of the renamed composite, read at the composite.** -/
theorem Chs.relabel_symm_apply : {t : SPTerm ι} → (ch : Chs P' (t.map f)) →
    (c : ChIdx P' (t.map f)) →
    (Chs.relabel f).symm ch (ChIdx.pull f c) =
      ChIdx.pullChallenge f c (ch c)
  | .nil, _, ⟨q, _⟩ => nomatch q
  | .leaf _, _, ⟨.here _, _⟩ => rfl
  | .node _ _ _, ch, ⟨.left q, i⟩ => Chs.relabel_symm_apply ch.left ⟨q, i⟩
  | .node _ _ _, ch, ⟨.right q, i⟩ => Chs.relabel_symm_apply ch.right ⟨q, i⟩

/-- **The challenges of a composite transcript read at the composite** are its challenges read at
the composite. -/
theorem FullTr.challenges_pull_eq {t : SPTerm ι} (g : FullTr P' (t.map f)) :
    (FullTr.pull f g).challenges = (Chs.relabel f).symm g.challenges := by
  funext c
  obtain ⟨c, rfl⟩ := ChIdx.pull_surjective f c
  rw [FullTr.challenges_pull, Chs.relabel_symm_apply]

namespace SPTerm.Leaf

/-- **A value at the image of a leaf, read back at the leaf**, is the value at the leaf. -/
theorem pushFam_symm_pullFam_symm (F : ι' → Sort u) : {t : SPTerm ι} → (p : t.Leaf) →
    (φ : (p : t.Leaf) → F (f p.label)) →
    (pushFam f F p).symm ((pullFam f F (push f p)).symm (φ (pull f (push f p)))) = φ p
  | _, here _, _ => rfl
  | _, left p, φ => pushFam_symm_pullFam_symm F p fun p => φ (left p)
  | _, right p, φ => pushFam_symm_pullFam_symm F p fun p => φ (right p)

/-- **The run of a prover read at a leaf of the renamed term** is the prover's run, read there. -/
theorem run_pullFam_symm {S : Type} : {t : SPTerm ι} → (q : (t.map f).Leaf) →
    (pr : Prover (P' (f (pull f q).label)) S) → (s : S) → (chs : (P' q.label).Challenges) →
    ((pullFam f (fun j => Prover (P' j) S) q).symm pr).run s chs =
      (pullFam f (fun j => (P' j).Transcript (Fin.last (n' j))) q).symm
        (pr.run s (pullFam f (fun j => (P' j).Challenges) q chs))
  | .nil, q, _, _, _ => nomatch q
  | .leaf _, .here _, _, _, _ => rfl
  | .node _ _ _, .left q, pr, s, chs => run_pullFam_symm q pr s chs
  | .node _ _ _, .right q, pr, s, chs => run_pullFam_symm q pr s chs

/-- **What the verifier sees of a message read at a leaf of the renamed term** is what it sees of
the message at the leaf it comes from. -/
theorem see_pullFam₂ {Ch I A : Type} : {t : SPTerm ι} → (q : (t.map f).Leaf) →
    (i : (P' q.label).MessageIdx) →
    (mv : MessageView
      ((P' (f (pull f q).label)).Type (pullFam f (fun j => (P' j).MessageIdx) q i).1) Ch I A) →
    (ch : Ch) →
    (T : (P' (f (pull f q).label)).Transcript (Fin.last _)) →
    ((pullFam₂ f (fun j => (P' j).MessageIdx) (fun j i' => MessageView ((P' j).Type i'.1) Ch I A)
        q i).symm mv).see ch
        (((pullFam f (fun j => (P' j).Transcript (Fin.last (n' j))) q).symm T) i.1) =
      mv.see ch (T (pullFam f (fun j => (P' j).MessageIdx) q i).1)
  | .nil, q, _, _, _, _ => nomatch q
  | .leaf _, .here _, _, _, _, _ => rfl
  | .node _ _ _, .left q, i, mv, ch, T => see_pullFam₂ q i mv ch T
  | .node _ _ _, .right q, i, mv, ch, T => see_pullFam₂ q i mv ch T

end SPTerm.Leaf

variable {t : SPTerm ι} {Stmt : Type}

/-- **A causal prover of a composite at the renamed composite**: at each leaf, the prover of the
leaf it comes from on the causal context read at the composite. -/
def CausalProver.relabel (prv : CausalProver (fun j => P' (f j)) t Stmt) :
    CausalProver P' (t.map f) Stmt :=
  fun q => (Leaf.pullFam f (fun j => Prover (P' j) (Stmt × CausalCtx P' q)) q).symm
    ((prv (Leaf.pull f q)).comap fun s => (s.1, CausalCtx.pull f s.2))

/-- **The run of a renamed causal prover at a leaf** is the prover's run at the leaf it comes
from, on the challenges read at the composite. -/
theorem CausalProver.run_relabel_apply (prv : CausalProver (fun j => P' (f j)) t Stmt) (x : Stmt)
    (ch : Chs P' (t.map f)) (q : (t.map f).Leaf) :
    (prv.relabel f).run x ch q =
      (Leaf.pullFam f (fun j => (P' j).Transcript (Fin.last (n' j))) q).symm
        (prv.run x ((Chs.relabel f).symm ch) (Leaf.pull f q)) := by
  suffices H : ∀ m (q : (t.map f).Leaf), q.ctxList.length < m →
      (prv.relabel f).run x ch q =
        (Leaf.pullFam f (fun j => (P' j).Transcript (Fin.last (n' j))) q).symm
          (prv.run x ((Chs.relabel f).symm ch) (Leaf.pull f q)) from
    H _ q (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro q hq; exact absurd hq (Nat.not_lt_zero _)
  | succ m ih =>
    intro q hq
    rw [CausalProver.run_apply, CausalProver.run_apply prv]
    refine (Leaf.run_pullFam_symm f q _ _ _).trans ?_
    rw [Prover.run_comap, ← Chs.relabel_symm_at]
    congr 3
    funext r
    obtain ⟨r, hr⟩ := r
    have hb := (Leaf.push_before_iff f r q).2 hr
    change (Leaf.pushFam f (fun j => (P' j).Transcript (Fin.last (n' j))) r).symm
      ((prv.relabel f).run x ch (Leaf.push f r)) = _
    rw [ih (Leaf.push f r) (by have := Leaf.length_ctxList_lt hb; omega)]
    exact Leaf.pushFam_symm_pullFam_symm f (fun j => (P' j).Transcript (Fin.last (n' j))) r
      fun p => prv.run x ((Chs.relabel f).symm ch) p

/-- **The run of a renamed causal prover, read at the composite**, is the prover's run on the
challenges read at the composite. -/
theorem CausalProver.pull_run_relabel (prv : CausalProver (fun j => P' (f j)) t Stmt) (x : Stmt)
    (ch : Chs P' (t.map f)) :
    FullTr.pull f ((prv.relabel f).run x ch) = prv.run x ((Chs.relabel f).symm ch) := by
  funext p
  change (Leaf.pushFam f (fun j => (P' j).Transcript (Fin.last (n' j))) p).symm
      ((prv.relabel f).run x ch (Leaf.push f p)) = _
  rw [CausalProver.run_relabel_apply]
  exact Leaf.pushFam_symm_pullFam_symm f (fun j => (P' j).Transcript (Fin.last (n' j))) p
      fun p => prv.run x ((Chs.relabel f).symm ch) p

/-- **The message views of a composite at the renamed composite**: at each leaf and prover
round, the view of the leaf it comes from, with the queries read on the challenges at the
composite. -/
def CausalViews.relabel (M : CausalViews (fun j => P' (f j)) t) : CausalViews P' (t.map f) where
  Idx q i := M.Idx (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i)
  Ans q i := M.Ans (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i)
  msg q i := (Leaf.pullFam₂ f (fun j => (P' j).MessageIdx)
      (fun j i' => MessageView ((P' j).Type i'.1) (Chs P' (t.map f))
        (M.Idx (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i))
        (M.Ans (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i))) q i).symm
    ((M.msg (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i)).comap
      (Chs.relabel f).symm)

/-- **What the verifier sees of a message of the renamed composite** is what it sees of the
message at the composite. -/
theorem CausalViews.see_relabel (M : CausalViews (fun j => P' (f j)) t) (q : (t.map f).Leaf)
    (i : (P' q.label).MessageIdx) (ch : Chs P' (t.map f)) (m : (P' q.label).Type i.1) :
    ((M.relabel f).msg q i).see ch m =
      (M.msg (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i)).see
        ((Chs.relabel f).symm ch)
        (Leaf.pullFam₂ f (fun j => (P' j).MessageIdx) (fun j a => (P' j).Type a.1) q i m) :=
  Leaf.pullFam₂_symm_apply_eq f (A := fun j => (P' j).MessageIdx)
    (B := fun j a => MessageView ((P' j).Type a.1) (Chs P' (t.map f))
      (M.Idx (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i))
      (M.Ans (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i)))
    (C := fun j a => (P' j).Type a.1) (fun _ _ mv m => mv.see ch m) q i _ m

/-- **What the verifier queries of a message of the renamed composite** is what it queries of
the message at the composite, at the challenges read at the composite. -/
theorem CausalViews.queries_relabel (M : CausalViews (fun j => P' (f j)) t)
    (q : (t.map f).Leaf) (i : (P' q.label).MessageIdx) (ch : Chs P' (t.map f)) :
    ((M.relabel f).msg q i).queries ch =
      (M.msg (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i)).queries
        ((Chs.relabel f).symm ch) :=
  Leaf.pullFam₂_symm_apply_eq f (A := fun j => (P' j).MessageIdx)
    (B := fun j a => MessageView ((P' j).Type a.1) (Chs P' (t.map f))
      (M.Idx (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i))
      (M.Ans (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i)))
    (C := fun _ _ => PUnit) (fun _ _ mv _ => mv.queries ch) q i _ PUnit.unit

/-- **A view of a composite at the renamed composite**: the challenges renamed, and the entries of
each leaf's messages those of the leaf it comes from. -/
def CausalView.relabel {M : CausalViews (fun j => P' (f j)) t} (v : CausalView M) :
    CausalView (M.relabel f) :=
  ⟨Chs.relabel f v.challenges,
    fun q i => v.entries (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i)⟩

/-- **The view of a renamed run** is the renamed view of the run on the challenges read at the
composite. -/
theorem CausalViews.view_relabel (M : CausalViews (fun j => P' (f j)) t)
    (prv : CausalProver (fun j => P' (f j)) t Stmt) (x : Stmt) (ch : Chs P' (t.map f)) :
    (M.relabel f).view ((prv.relabel f).run x ch) =
      (M.view (prv.run x ((Chs.relabel f).symm ch))).relabel f := by
  ext1
  · change ((prv.relabel f).run x ch).challenges =
      Chs.relabel f ((prv.run x ((Chs.relabel f).symm ch)).challenges)
    rw [CausalProver.challenges_run, CausalProver.challenges_run, Equiv.apply_symm_apply]
  · funext q i
    change ((M.relabel f).msg q i).see ((prv.relabel f).run x ch).challenges
        ((prv.relabel f).run x ch q i.1) =
      (M.msg (Leaf.pull f q) (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i)).see
        (prv.run x ((Chs.relabel f).symm ch)).challenges
        (prv.run x ((Chs.relabel f).symm ch) (Leaf.pull f q)
          (Leaf.pullFam f (fun j => (P' j).MessageIdx) q i).1)
    rw [CausalProver.challenges_run, CausalProver.challenges_run, CausalProver.run_relabel_apply]
    exact Leaf.see_pullFam₂ f q i _ ch _

/-- **A joint simulator of a composite at the renamed composite**: the same coins, the simulated
view renamed.

Running time: one run of `S` (its Running time paragraph) and the renaming of its view, a
selection of entries linear in the view size; polynomial when `S` is. This running time is argued
here, not proved in Lean. -/
def CausalJointSimulator.relabel {M : CausalViews (fun j => P' (f j)) t} {Pub : Type}
    (S : CausalJointSimulator M Pub) : CausalJointSimulator (M.relabel f) Pub where
  Coins := S.Coins
  sim y c := (S.sim y c).relabel f

/-- **The law of a renamed simulator** is the simulator's law, renamed. -/
theorem CausalJointSimulator.law_relabel {M : CausalViews (fun j => P' (f j)) t} {Pub : Type}
    (S : CausalJointSimulator M Pub) (y : Pub) :
    (S.relabel f).law y = (S.law y).map (CausalView.relabel f) := by
  rw [CausalJointSimulator.law, CausalJointSimulator.law, PMF.map_comp]
  rfl

section Properties

variable [∀ j (i : (P' j).ChallengeIdx), Fintype ((P' j).Challenge i)]
  [∀ j (i : (P' j).ChallengeIdx), Nonempty ((P' j).Challenge i)] {Wit : Type}

/-- **Renaming the components keeps completeness**, at the verifier read at the composite, with
the same error. -/
theorem CausalCompleteStmt.relabel {rel : Set (Stmt × Wit)}
    {V : Stmt → FullTr (fun j => P' (f j)) t → Bool}
    {honest : Wit → CausalProver (fun j => P' (f j)) t Stmt} {δ : Stmt → ℝ≥0}
    (h : CausalCompleteStmt rel V honest δ) :
    CausalCompleteStmt rel (fun x g => V x (FullTr.pull f g)) (fun w => (honest w).relabel f)
      δ := by
  intro x w hw
  rw [probUniform_equiv (Chs.relabel f).symm]
  simp only [Equiv.symm_symm, CausalProver.pull_run_relabel, Equiv.symm_apply_apply]
  exact h x w hw

variable {R : Type} [Fintype R] [Nonempty R]

/-- **The honest view of the renamed composite** is the composite's, renamed. -/
theorem CausalViews.honestView_relabel (M : CausalViews (fun j => P' (f j)) t)
    (honest : Wit → R → CausalProver (fun j => P' (f j)) t Stmt) (x : Stmt) (w : Wit) :
    (M.relabel f).honestView (fun w ρ => (honest w ρ).relabel f) x w =
      (M.honestView honest x w).map (CausalView.relabel f) := by
  rw [CausalViews.honestView_eq_map, CausalViews.honestView_eq_map, PMF.map_comp,
    ← PMF.uniformOfFintype_map_equiv ((Chs.relabel f).prodCongr (Equiv.refl R)), PMF.map_comp]
  congr 1
  funext u
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst,
    Prod.map_snd, id_eq, CausalViews.view_relabel, Equiv.symm_apply_apply]

/-- **Renaming the components keeps honest-verifier zero knowledge**, at the renamed views,
provers and simulator, with the same error. -/
theorem CausalHVZKStmt.relabel {M : CausalViews (fun j => P' (f j)) t} {rel : Set (Stmt × Wit)}
    {honest : Wit → R → CausalProver (fun j => P' (f j)) t Stmt} {Pub : Type} {pub : Stmt → Pub}
    {S : CausalJointSimulator M Pub} {δ : Stmt → ℝ≥0}
    (h : CausalHVZKStmt M rel honest pub S δ) :
    CausalHVZKStmt (M.relabel f) rel (fun w ρ => (honest w ρ).relabel f) pub (S.relabel f) δ :=
  fun x w hw => by
    rw [CausalViews.honestView_relabel, CausalJointSimulator.law_relabel]
    exact (PMF.tvDist_map_le _ _ _).trans (h x w hw)

end Properties

end GordieHowe.IOP
