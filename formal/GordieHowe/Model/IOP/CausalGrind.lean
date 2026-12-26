-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.WithGrinding
public import GordieHowe.Model.IOP.CausalHVZK
public import GordieHowe.Model.IOP.CausalRun

/-!
# Composites with grinding

The composite `t` of the components `P` with grinding at the roles `r` is the composite of the
components `withGrindingP P r`: each component with grinding at its own roles. Its leaves and
challenge indices are those of `t` over `P`. This file states the three properties of grinding
once, for any composite and any roles.

* **T1, soundness** (`CausalRBRKnowledgeSound.withGrinding`): causal round-by-round knowledge
  soundness with error `ε c · passProb (r c)`, at the extractor of `P` on the causal past without
  grinding and the state function of `P` with every gate of the leaf's prefix passed. This is
  ethSTARK Documentation v1.2 (ePrint 2021/582) §6.3 Theorem 6 and ArkLib PR #1807's
  `rbrKnowledgeSoundness_withGrinding`, here for series–parallel composites.
* **T2, completeness** (`CausalCompleteStmt.withGrinding`): at the search law the honest prover
  with grinding is rejected with the probability of rejection of `P`'s honest prover at uniform
  challenges.
* **T3, zero knowledge** (`CausalHVZKStmt.withGrinding`): at the search law the honest view with
  grinding is at the same distance `δ` from the simulator of `P` followed by passing words drawn
  uniformly. It is the case of `CausalHVZKStmt.withGrinding_of_wordLaw`, at any law of what grinding
  adds (`grindLaw`) drawn independently of uniform challenges of `P`, with a simulator that draws
  from the same law.

T2 and T3 go beyond ethSTARK (completeness in prose, no zero knowledge) and ArkLib (neither).
-/

@[expose] public section

namespace GordieHowe.IOP

open scoped NNReal ENNReal
open SPTerm

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}

/-- **Grinding roles of a composite's components**: the roles of each component's rounds. -/
abbrev GrindRoles (n : ι → ℕ) : Type 1 := (j : ι) → Fin (n j) → GrindRound

/-- **The components with grinding**. -/
abbrev withGrindingP (P : (j : ι) → ProtocolSpec (n j)) (r : GrindRoles n) :
    (j : ι) → ProtocolSpec (n j) :=
  fun j => (P j).withGrinding (r j)

variable {r : GrindRoles n} {t : SPTerm ι}

instance withGrindingP.challengeFintype
    [hP : ∀ j (i : (P j).ChallengeIdx), Fintype ((P j).Challenge i)] :
    ∀ j (i : (withGrindingP P r j).ChallengeIdx), Fintype ((withGrindingP P r j).Challenge i) :=
  fun j i => @GrindRound.widenFintype (r j i.1) ((P j).Type i.1) (hP j ⟨i.1, i.2⟩)

instance withGrindingP.challengeNonempty
    [hP : ∀ j (i : (P j).ChallengeIdx), Nonempty ((P j).Challenge i)] :
    ∀ j (i : (withGrindingP P r j).ChallengeIdx), Nonempty ((withGrindingP P r j).Challenge i) :=
  fun j i => @GrindRound.widenNonempty (r j i.1) ((P j).Type i.1) (hP j ⟨i.1, i.2⟩)

instance withGrindingP.challengeInhabited
    [hP : ∀ j (i : (P j).ChallengeIdx), Inhabited ((P j).Challenge i)] :
    ∀ j (i : (withGrindingP P r j).ChallengeIdx), Inhabited ((withGrindingP P r j).Challenge i) :=
  fun j i => @GrindRound.widenInhabited (r j i.1) ((P j).Type i.1) (hP j ⟨i.1, i.2⟩)

instance withGrindingP.challengeDecidableEq
    [hP : ∀ j (i : (P j).ChallengeIdx), DecidableEq ((P j).Challenge i)] :
    ∀ j (i : (withGrindingP P r j).ChallengeIdx), DecidableEq ((withGrindingP P r j).Challenge i) :=
  fun j i => @GrindRound.widenDecEq (r j i.1) ((P j).Type i.1) (hP j ⟨i.1, i.2⟩)

/-- At no grinding the components are `P`. -/
theorem withGrindingP_off (P : (j : ι) → ProtocolSpec (n j)) :
    withGrindingP P (fun _ _ => .off) = P := rfl

/-- **The challenge index without grinding**: the same leaf and round. -/
def ChIdx.dropGrinding (c : ChIdx (withGrindingP P r) t) : ChIdx P t := ⟨c.leaf, c.idx⟩

/-- **The role of a composite challenge**. -/
abbrev ChIdx.role (r : GrindRoles n) (c : ChIdx P t) : GrindRound := r c.leaf.label c.idx.1

/-- **The challenge index with grinding**: the same leaf and round. -/
def ChIdx.withGrinding (r : GrindRoles n) (c : ChIdx P t) : ChIdx (withGrindingP P r) t :=
  ⟨c.leaf, c.idx⟩

@[simp] theorem ChIdx.dropGrinding_withGrinding (c : ChIdx P t) :
    (c.withGrinding r).dropGrinding = c := rfl

@[simp] theorem ChIdx.withGrinding_dropGrinding (c : ChIdx (withGrindingP P r) t) :
    c.dropGrinding.withGrinding r = c := rfl

/-- **A composite transcript without grinding**. -/
def FullTr.dropGrinding (f : FullTr (withGrindingP P r) t) : FullTr P t :=
  fun p => (f p).dropGrinding

/-- **A causal context without grinding**. -/
def CausalCtx.dropGrinding {p : t.Leaf} (ctx : CausalCtx (withGrindingP P r) p) : CausalCtx P p :=
  fun q => (ctx q).dropGrinding

/-- **A causal past without grinding**. -/
def CausalPast.dropGrinding {c : ChIdx (withGrindingP P r) t}
    (past : CausalPast (withGrindingP P r) c) : CausalPast P c.dropGrinding :=
  ⟨past.ctx.dropGrinding, past.own.dropGrinding⟩

/-- **Composite challenges without grinding**. -/
def Chs.dropGrinding (ch : Chs (withGrindingP P r) t) : Chs P t :=
  fun c => (c.role r).drop (ch ⟨c.leaf, c.idx⟩)

/-- **Every gate of a composite transcript passes**. -/
def FullTr.GrindPasses (f : FullTr (withGrindingP P r) t) : Prop :=
  ∀ p, (f p).GrindPasses

instance (f : FullTr (withGrindingP P r) t) : Decidable f.GrindPasses :=
  @Fintype.decidableForallFintype _ _ (fun p => inferInstanceAs (Decidable (f p).GrindPasses)) _

/-- The causal context of a transcript without grinding is the context without grinding. -/
theorem FullTr.ctx_dropGrinding (f : FullTr (withGrindingP P r) t) (p : t.Leaf) :
    f.dropGrinding.ctx p = (f.ctx p).dropGrinding := rfl

/-- The causal past of a transcript without grinding is the past without grinding. -/
theorem FullTr.past_dropGrinding (f : FullTr (withGrindingP P r) t) (c : ChIdx P t) :
    f.dropGrinding.past c = (f.past (c.withGrinding r)).dropGrinding := rfl

/-- The challenges of a transcript without grinding are the challenges without grinding. -/
theorem FullTr.challenges_dropGrinding (f : FullTr (withGrindingP P r) t) :
    f.dropGrinding.challenges = f.challenges.dropGrinding := rfl

variable {Stmt Wit : Type}

/-- **The composite verifier with grinding** (ArkLib `Verifier.withGrinding`, PR #1807): every
gate passes and `V` accepts the composite transcript without grinding. -/
def withGrindingV (V : Stmt → FullTr P t → Bool) (r : GrindRoles n) :
    Stmt → FullTr (withGrindingP P r) t → Bool :=
  fun x f => decide f.GrindPasses && V x f.dropGrinding

/-- **The extractor of `P` on the causal past without grinding**.

Running time: one drop per message of the causal past, then one run of `E` (polynomial by its own
Running time paragraph). This running time is argued here, not proved in Lean. -/
def CausalExtractor.dropGrinding (E : CausalExtractor P t Stmt Wit) (r : GrindRoles n) :
    CausalExtractor (withGrindingP P r) t Stmt Wit :=
  ⟨fun c x past => E c.dropGrinding x past.dropGrinding⟩

/-- **The state function with grinding** (ethSTARK v1.2 Theorem 6, `state′`): the state of `P` on
the prefix without grinding, and every gate of the leaf's own prefix passes. -/
def CausalStateFn.withGrinding (S : CausalStateFn P t Stmt) (r : GrindRoles n) :
    CausalStateFn (withGrindingP P r) t Stmt :=
  fun p k x ctx tr => S p k x ctx.dropGrinding tr.dropGrinding ∧ tr.GrindPasses

/-- **The honest prover with grinding** of the interactive composite: each leaf's prover with
grinding (`Prover.withGrinding`) on the causal context without grinding. -/
def CausalProver.withGrinding (prv : CausalProver P t Stmt) (r : GrindRoles n) :
    CausalProver (withGrindingP P r) t Stmt :=
  fun p => ((prv p).withGrinding (r p.label)).comap fun s => (s.1, s.2.dropGrinding)

/-- **The run of the prover with grinding, without grinding**, is the run of `prv` on the
challenges without grinding. -/
theorem CausalProver.dropGrinding_run_withGrinding (prv : CausalProver P t Stmt)
    (r : GrindRoles n) (x : Stmt) (ch : Chs (withGrindingP P r) t) :
    ((prv.withGrinding r).run x ch).dropGrinding = prv.run x ch.dropGrinding := by
  suffices H : ∀ m (p : t.Leaf), p.ctxList.length < m →
      (((prv.withGrinding r).run x ch) p).dropGrinding = prv.run x ch.dropGrinding p from
    funext fun p => H _ p (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => exact fun p hp => absurd hp (Nat.not_lt_zero _)
  | succ m ih =>
    intro p hp
    have hctx : (((prv.withGrinding r).run x ch).ctx p).dropGrinding =
        (prv.run x ch.dropGrinding).ctx p := by
      funext q
      obtain ⟨q, hq⟩ := q
      exact ih q (by have := SPTerm.Leaf.length_ctxList_lt hq; omega)
    rw [CausalProver.run_apply (prv.withGrinding r), CausalProver.run_apply prv]
    refine (congrArg ProtocolSpec.Transcript.dropGrinding (Prover.run_comap _ _ _ _)).trans ?_
    rw [Prover.dropGrinding_run_withGrinding, hctx]
    rfl

/-- **A prover message of the composite run with grinding** is the lifted message of the run
without grinding. -/
theorem CausalProver.run_withGrinding_message (prv : CausalProver P t Stmt) (r : GrindRoles n)
    (x : Stmt) (ch : Chs (withGrindingP P r) t) (p : t.Leaf) (i : (P p.label).MessageIdx) :
    (prv.withGrinding r).run x ch p i.1 =
      (r p.label i.1).lift (prv.run x ch.dropGrinding p i.1) := by
  rw [CausalProver.run_apply (prv.withGrinding r), CausalProver.run_apply prv]
  refine (congrFun (Prover.run_comap _ _ _ _) i.1).trans ?_
  rw [Prover.run_withGrinding_message, ← FullTr.ctx_dropGrinding,
    CausalProver.dropGrinding_run_withGrinding]
  rfl

/-- Every gate of the composite run with grinding passes when every challenge passes its gate. -/
theorem CausalProver.grindPasses_run_withGrinding (prv : CausalProver P t Stmt)
    (r : GrindRoles n) (x : Stmt) {ch : Chs (withGrindingP P r) t}
    (hch : ∀ c : ChIdx P t, (c.role r).Passes (X := c.Challenge) (ch (c.withGrinding r))) :
    ((prv.withGrinding r).run x ch).GrindPasses := by
  intro p i hd
  change (r p.label i).Passes ((prv.withGrinding r).run x ch p i)
  have h := CausalProver.run_challenge (prv.withGrinding r) x ch ⟨p, ⟨i, hd⟩⟩
  dsimp only at h
  rw [h]
  exact hch ⟨p, ⟨i, hd⟩⟩

/-! ### What grinding adds to the composite challenges -/

variable (P) in
/-- **What grinding adds to every composite challenge** (`GrindRound.Extra` at its role). -/
abbrev GrindExtras (r : GrindRoles n) (t : SPTerm ι) : Type :=
  (c : ChIdx P t) → (c.role r).Extra

variable (P) in
/-- **What the honest search adds to every composite challenge** (`GrindRound.SearchExtra` at its
role): a passing word at each `check` challenge. -/
abbrev SearchExtras (r : GrindRoles n) (t : SPTerm ι) : Type :=
  (c : ChIdx P t) → (c.role r).SearchExtra

/-- What the honest search adds, as what grinding adds. -/
def SearchExtras.toExtras (e : SearchExtras P r t) : GrindExtras P r t :=
  fun c => (c.role r).ofSearch (e c)

/-- **Composite challenges with grinding** from challenges without grinding and what grinding
adds. -/
def Chs.attach (ch : Chs P t) (e : GrindExtras P r t) : Chs (withGrindingP P r) t :=
  fun c => (c.dropGrinding.role r).attach (ch c.dropGrinding) (e c.dropGrinding)

/-- Dropping grinding from attached challenges gives the challenges. -/
@[simp] theorem Chs.dropGrinding_attach (ch : Chs P t) (e : GrindExtras P r t) :
    (Chs.attach ch e).dropGrinding = ch :=
  funext fun c => GrindRound.drop_attach (c.role r) (ch c) (e c)

section Laws

variable [∀ j (i : (P j).ChallengeIdx), Fintype ((P j).Challenge i)]
  [∀ j (i : (P j).ChallengeIdx), Nonempty ((P j).Challenge i)]

/-- **The search law** of the composite challenges: at each challenge, the round's search law
(`GrindRound.searchLaw`), independently. It is the law of the compiled prover's challenges at a
successful search (`prob_grindPass_snd`). -/
noncomputable def searchLaw (r : GrindRoles n) (t : SPTerm ι) : PMF (Chs (withGrindingP P r) t) :=
  PMF.pi fun c => (c.dropGrinding.role r).searchLaw c.dropGrinding.Challenge

/-- **The law of composite challenges with grinding at a word law**: uniform challenges of `P`,
and what grinding adds read off an independent uniform `u` as `word u`. -/
noncomputable def grindLaw {W : Type} [Fintype W] [Nonempty W] (word : W → GrindExtras P r t) :
    PMF (Chs (withGrindingP P r) t) :=
  (PMF.uniformOfFintype (Chs P t × W)).map fun p => Chs.attach p.1 (word p.2)

/-- The composite challenges with grinding are the pairs of challenges without grinding and what
grinding adds, per challenge. -/
def Chs.equivSearch (r : GrindRoles n) (t : SPTerm ι) :
    ((c : ChIdx (withGrindingP P r) t) →
        c.dropGrinding.Challenge × (c.dropGrinding.role r).SearchExtra) ≃
      Chs P t × SearchExtras P r t where
  toFun f := (fun c => (f (c.withGrinding r)).1, fun c => (f (c.withGrinding r)).2)
  invFun g c := (g.1 c.dropGrinding, g.2 c.dropGrinding)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The search law is uniform challenges of `P` with passing words drawn independently**
(`GrindRound.searchLaw_eq_map_attach` at each challenge). -/
theorem searchLaw_eq_grindLaw (r : GrindRoles n) (t : SPTerm ι) :
    searchLaw (P := P) r t = grindLaw (SearchExtras.toExtras (P := P) (r := r) (t := t)) := by
  rw [searchLaw]
  simp only [GrindRound.searchLaw_eq_map_attach]
  refine (PMF.pi_map (γ := fun c : ChIdx (withGrindingP P r) t => c.Challenge) _ _).symm.trans ?_
  rw [PMF.pi_uniformOfFintype, grindLaw,
    ← PMF.uniformOfFintype_map_equiv (Chs.equivSearch r t), PMF.map_comp]
  rfl

/-- Dropping grinding from the challenges of a word law gives uniform challenges of `P`. -/
theorem grindLaw_map_dropGrinding {W : Type} [Fintype W] [Nonempty W]
    (word : W → GrindExtras P r t) :
    (grindLaw word).map Chs.dropGrinding = PMF.uniformOfFintype (Chs P t) := by
  rw [grindLaw, PMF.map_comp]
  simp only [Function.comp_def, Chs.dropGrinding_attach]
  exact PMF.uniformOfFintype_prod_map_fst

/-- **Message views with grinding**: each view read through `GrindRound.widenView`, its queries
read at the challenges without grinding. -/
def CausalViews.withGrinding (M : CausalViews P t) (r : GrindRoles n) :
    CausalViews (withGrindingP P r) t where
  Idx p i := (r p.label i.1).widenIdx (M.Idx p ⟨i.1, i.2⟩)
  Ans p i := (r p.label i.1).widenAns (M.Ans p ⟨i.1, i.2⟩)
  msg p i := ((r p.label i.1).widenView (M.msg p ⟨i.1, i.2⟩)).comap Chs.dropGrinding

/-- **A view with grinding** from a view without grinding and what grinding adds: the challenges
with what grinding adds, and every message's seen entries with the nonce `0` or the named passing
word (`GrindRound.widenSee`), as the prover with grinding writes them. -/
def CausalView.withGrinding {M : CausalViews P t} (v : CausalView M) (e : GrindExtras P r t) :
    CausalView (M.withGrinding r) :=
  ⟨Chs.attach v.challenges e, fun p i => (r p.label i.1).widenSee (v.entries p ⟨i.1, i.2⟩)⟩

/-- **A view without grinding**: the challenges without grinding and the seen entries of every
message without grinding (`GrindRound.dropSee`). -/
def CausalView.dropGrinding {M : CausalViews P t} (v : CausalView (M.withGrinding r)) :
    CausalView M :=
  ⟨v.challenges.dropGrinding, fun p i =>
    (r p.label i.1).dropSee (ι := M.Idx p i) (A := M.Ans p i) (v.entries p ⟨i.1, i.2⟩)⟩

/-- **What grinding adds to every message, read off a view with grinding**
(`GrindRound.extraSee`), when every extra entry is seen. -/
def CausalView.extras {M : CausalViews P t} (v : CausalView (M.withGrinding r)) :
    Option (∀ (p : t.Leaf) (i : (withGrindingP P r p.label).MessageIdx), (r p.label i.1).Extra) :=
  if h : ∀ (p : t.Leaf) (i : (withGrindingP P r p.label).MessageIdx), ((r p.label i.1).extraSee (ι := M.Idx p ⟨i.1, i.2⟩) (A := M.Ans p ⟨i.1, i.2⟩)
      (v.entries p i)).isSome then
    some fun (p : t.Leaf) (i : (withGrindingP P r p.label).MessageIdx) => ((r p.label i.1).extraSee (ι := M.Idx p ⟨i.1, i.2⟩) (A := M.Ans p ⟨i.1, i.2⟩)
      (v.entries p i)).get (h p i)
  else none

omit [∀ j (i : (P j).ChallengeIdx), Fintype ((P j).Challenge i)]
  [∀ j (i : (P j).ChallengeIdx), Nonempty ((P j).Challenge i)] in
/-- **The view of a transcript without grinding** is the view with grinding without grinding
(`GrindRound.dropSee_see_widenView`). -/
theorem CausalViews.view_dropGrinding (M : CausalViews P t) (f : FullTr (withGrindingP P r) t) :
    ((M.withGrinding r).view f).dropGrinding = M.view f.dropGrinding := by
  ext1
  · rfl
  · funext p i
    exact GrindRound.dropSee_see_widenView (r p.label i.1) (M.msg p ⟨i.1, i.2⟩)
      f.challenges.dropGrinding (f p i.1)

omit [∀ j (i : (P j).ChallengeIdx), Fintype ((P j).Challenge i)]
  [∀ j (i : (P j).ChallengeIdx), Nonempty ((P j).Challenge i)] in
/-- **The view of a transcript shows what grinding adds to every message**
(`GrindRound.extraSee_see_widenView`). -/
theorem CausalViews.extras_view (M : CausalViews P t) (f : FullTr (withGrindingP P r) t) :
    ((M.withGrinding r).view f).extras = some fun (p : t.Leaf) (i : (withGrindingP P r p.label).MessageIdx) =>
      (r p.label i.1).extraOf (Y := (P p.label).Type i.1) (f p i.1) := by
  have hs : ∀ (p : t.Leaf) (i : (withGrindingP P r p.label).MessageIdx),
      (r p.label i.1).extraSee (ι := M.Idx p ⟨i.1, i.2⟩) (A := M.Ans p ⟨i.1, i.2⟩)
        (((M.withGrinding r).view f).entries p i) =
        some ((r p.label i.1).extraOf (Y := (P p.label).Type i.1) (f p i.1)) := fun p i =>
    GrindRound.extraSee_see_widenView (r p.label i.1) (M.msg p ⟨i.1, i.2⟩)
      f.challenges.dropGrinding (f p i.1)
  unfold CausalView.extras
  rw [dite_eq_left fun p i => by rw [hs p i]; rfl]
  congr 1
  funext p i
  simp only [hs p i, Option.get_some]

omit [∀ j (i : (P j).ChallengeIdx), Fintype ((P j).Challenge i)]
  [∀ j (i : (P j).ChallengeIdx), Nonempty ((P j).Challenge i)] in
/-- **The view of the run with grinding** at attached challenges is the view of the run without
grinding, with grinding. -/
theorem CausalViews.view_withGrinding_run (M : CausalViews P t) (prv : CausalProver P t Stmt)
    (x : Stmt) (ch : Chs P t) (e : GrindExtras P r t) :
    (M.withGrinding r).view ((prv.withGrinding r).run x (Chs.attach ch e)) =
      (M.view (prv.run x ch)).withGrinding e := by
  have hch := CausalProver.challenges_run (prv.withGrinding r) x (Chs.attach ch e)
  have hch₀ := CausalProver.challenges_run prv x ch
  ext1
  · exact hch.trans (by rw [CausalView.withGrinding, CausalViews.view, hch₀])
  · funext p i
    change ((r p.label i.1).widenView (M.msg p ⟨i.1, i.2⟩)).see
        (((prv.withGrinding r).run x (Chs.attach ch e)).challenges.dropGrinding)
        ((prv.withGrinding r).run x (Chs.attach ch e) p i.1) =
      (r p.label i.1).widenSee ((M.msg p ⟨i.1, i.2⟩).see (prv.run x ch).challenges
        (prv.run x ch p i.1))
    rw [hch, hch₀, Chs.dropGrinding_attach,
      CausalProver.run_withGrinding_message prv r x _ p ⟨i.1, i.2⟩, Chs.dropGrinding_attach,
      GrindRound.see_widenView_lift]

/-- **The simulator with grinding at a word law**: the simulator of `P`, then what grinding adds
read off an independent uniform `u` as `word u`, with the nonce `0` and the named passing words in
the message views (`CausalView.withGrinding`).

Running time: one run of `S` (polynomial by its own Running time paragraph), one uniform draw of
`u` and one evaluation of `word`, assumed polynomial. This running time is argued here, not proved
in Lean. -/
def CausalJointSimulator.withGrindingFrom {M : CausalViews P t} {Pub : Type}
    (S : CausalJointSimulator M Pub) (r : GrindRoles n) {W : Type} [Fintype W] [Nonempty W]
    (word : W → GrindExtras P r t) : CausalJointSimulator (M.withGrinding r) Pub where
  Coins := S.Coins × W
  sim y s := (S.sim y s.1).withGrinding (word s.2)

/-- **The simulator with grinding**: the simulator of `P`, then at each `check` challenge a word
uniform on the passing words, with the nonce `0` and the words in the message views.

Running time: one run of `S` (polynomial by its own Running time paragraph) and one uniform draw
per challenge. This running time is argued here, not proved in Lean. -/
def CausalJointSimulator.withGrinding {M : CausalViews P t} {Pub : Type}
    (S : CausalJointSimulator M Pub) (r : GrindRoles n) :
    CausalJointSimulator (M.withGrinding r) Pub :=
  S.withGrindingFrom r SearchExtras.toExtras

omit [∀ j (i : (P j).ChallengeIdx), Fintype ((P j).Challenge i)]
  [∀ j (i : (P j).ChallengeIdx), Nonempty ((P j).Challenge i)] in
/-- The law of the simulator with grinding is the law of `S`, then what grinding adds. -/
theorem CausalJointSimulator.law_withGrindingFrom {M : CausalViews P t} {Pub : Type}
    (S : CausalJointSimulator M Pub) (r : GrindRoles n) {W : Type} [Fintype W] [Nonempty W]
    (word : W → GrindExtras P r t) (y : Pub) :
    (S.withGrindingFrom r word).law y =
      (S.law y).bind fun v => (PMF.uniformOfFintype W).map fun u => v.withGrinding (word u) := by
  change (PMF.uniformOfFintype (S.Coins × W)).map
      (fun s => (S.sim y s.1).withGrinding (word s.2)) = _
  rw [CausalJointSimulator.law, PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind, PMF.bind_map]
  congr 1
  funext s
  rw [PMF.map_comp]
  rfl

/-- **The honest view with grinding at a word law** is the honest view of `P`, then what grinding
adds. -/
theorem CausalViews.honestViewAt_grindLaw {R : Type} [Fintype R] [Nonempty R]
    (M : CausalViews P t) (honest : Wit → R → CausalProver P t Stmt) (x : Stmt) (w : Wit)
    {W : Type} [Fintype W] [Nonempty W] (word : W → GrindExtras P r t) :
    (M.withGrinding r).honestViewAt (grindLaw word) (fun w ρ => (honest w ρ).withGrinding r) x w =
      (M.honestView honest x w).bind fun v =>
        (PMF.uniformOfFintype W).map fun u => v.withGrinding (word u) := by
  rw [CausalViews.honestViewAt, grindLaw, PMF.bind_map, CausalViews.honestView,
    CausalViews.honestViewAt, PMF.bind_bind, PMF.uniformOfFintype_prod_eq_bind, PMF.bind_bind]
  congr 1
  funext ch
  rw [PMF.bind_map]
  simp only [Function.comp_def, CausalViews.view_withGrinding_run]
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  rw [PMF.bind_comm]
  rfl

/-- **The errors with grinding** (ethSTARK v1.2 §6.3 Theorem 6; ArkLib PR #1807,
`rbrKnowledgeSoundness_withGrinding`): at a challenge, the error `ε` of `P` there times the pass
probability of its round. -/
def errWithGrinding (r : GrindRoles n) (ε : ChIdx P t → ℝ≥0) :
    ChIdx (withGrindingP P r) t → ℝ≥0 :=
  fun c => ε c.dropGrinding * (c.dropGrinding.role r).passProb

/-- **The errors with grinding at errors of the statement** (`errWithGrinding` at each
statement). -/
def errWithGrindingStmt (r : GrindRoles n) (ε : Stmt → ChIdx P t → ℝ≥0) :
    Stmt → ChIdx (withGrindingP P r) t → ℝ≥0 :=
  fun x => errWithGrinding r (ε x)

/-- **T1, round-by-round knowledge soundness with grinding** (ethSTARK v1.2 §6.3 Theorem 6;
ArkLib PR #1807, `rbrKnowledgeSoundness_withGrinding`; here causal): the error at a challenge is
`ε` there times the pass probability of its round. -/
theorem CausalRBRKnowledgeSoundStmt.withGrinding {rel : Set (Stmt × Wit)}
    {V : Stmt → FullTr P t → Bool} {E : CausalExtractor P t Stmt Wit} {S : CausalStateFn P t Stmt}
    {ε : Stmt → ChIdx P t → ℝ≥0} (h : CausalRBRKnowledgeSoundStmt rel V E S ε) (r : GrindRoles n) :
    CausalRBRKnowledgeSoundStmt rel (withGrindingV V r) (E.dropGrinding r) (S.withGrinding r)
      (errWithGrindingStmt r ε) := by
  refine ⟨fun x f hacc _ hE => ?_, fun c x past => ?_⟩
  · simp only [withGrindingV, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hpass, hV⟩ := hacc
    obtain ⟨c, hflip⟩ := h.exists_flip x f.dropGrinding hV id fun c => hE (c.withGrinding r)
    refine ⟨c.withGrinding r, ?_, ?_⟩
    · exact fun hS => hflip.1 hS.1
    · refine ⟨?_, ?_⟩
      · change S c.leaf c.idx.after x (f.ctx c.leaf).dropGrinding
          (ProtocolSpec.Transcript.dropGrinding (r := r c.leaf.label)
            (((P c.leaf.label).withGrinding (r c.leaf.label)).concat
              ((f c.leaf).take c.idx.before (Fin.le_last _)) (f c.leaf c.idx.1)))
        rw [ProtocolSpec.Transcript.dropGrinding_concat]
        exact hflip.2
      · exact (ProtocolSpec.Transcript.grindPasses_concat (P := P c.leaf.label) (r := r c.leaf.label) c.idx.2
        _ _).2
          ⟨(hpass c.leaf).take _ _, hpass c.leaf c.idx.1 c.idx.2⟩
  · refine (probUniform_mono fun y hy => ?_).trans
      ((GrindRound.prob_passes_and_le (c.dropGrinding.role r) _ (h.rbr c.dropGrinding x
        past.dropGrinding)).trans ?_)
    · obtain ⟨hext, hnot, hS, hgates⟩ := hy
      have hg := (ProtocolSpec.Transcript.grindPasses_concat (P := P c.leaf.label) (r := r c.leaf.label) c.idx.2
        _ _).1 hgates
      refine ⟨hg.2, hext, fun hS₀ => hnot ⟨hS₀, hg.1⟩, ?_⟩
      have h' := hS
      rw [ProtocolSpec.Transcript.dropGrinding_concat] at h'
      exact h'
    · rw [errWithGrindingStmt, errWithGrinding, ENNReal.coe_mul, mul_comm]

/-- **Round-by-round knowledge soundness with grinding at errors independent of the statement**
(T1 at constant errors): the error at a challenge is `ε` there times the pass probability of its
round. -/
theorem CausalRBRKnowledgeSound.withGrinding {rel : Set (Stmt × Wit)}
    {V : Stmt → FullTr P t → Bool} {E : CausalExtractor P t Stmt Wit} {S : CausalStateFn P t Stmt}
    {ε : ChIdx P t → ℝ≥0} (h : CausalRBRKnowledgeSound rel V E S ε) (r : GrindRoles n) :
    CausalRBRKnowledgeSound rel (withGrindingV V r) (E.dropGrinding r) (S.withGrinding r)
      (errWithGrinding r ε) :=
  CausalRBRKnowledgeSoundStmt.withGrinding h r

/-- **Rejection with grinding at the search law is no likelier than rejection without**: the
verifier with grinding rejects the run of the prover with grinding at the search law with at most
the probability that `V` rejects the run of `prv` at uniform challenges. Every gate passes on the
support of the search law, and its challenges without grinding are uniform. -/
theorem CausalProver.searchLaw_reject_le (prv : CausalProver P t Stmt)
    (V : Stmt → FullTr P t → Bool) (r : GrindRoles n) (x : Stmt) :
    (searchLaw r t).toOuterMeasure
        {ch | withGrindingV V r x ((prv.withGrinding r).run x ch) ≠ true} ≤
      Pr[ch ← Chs P t : V x (prv.run x ch) ≠ true] := by
  rw [searchLaw_eq_grindLaw, grindLaw, PMF.toOuterMeasure_map_apply]
  calc (PMF.uniformOfFintype (Chs P t × SearchExtras P r t)).toOuterMeasure _
      ≤ (PMF.uniformOfFintype (Chs P t × SearchExtras P r t)).toOuterMeasure
          (Prod.fst ⁻¹' {ch | V x (prv.run x ch) ≠ true}) := by
        refine MeasureTheory.OuterMeasure.mono _ fun p hp hV => hp ?_
        have hpass := CausalProver.grindPasses_run_withGrinding prv r x
          (ch := Chs.attach p.1 (SearchExtras.toExtras p.2))
          fun c => GrindRound.passes_attach_ofSearch (c.role r) (p.1 c) (p.2 c)
        simp only [withGrindingV, CausalProver.dropGrinding_run_withGrinding,
          Chs.dropGrinding_attach, decide_eq_true hpass, Bool.true_and]
        exact hV
    _ = Pr[ch ← Chs P t : V x (prv.run x ch) ≠ true] := by
        rw [← PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_prod_map_fst]
        rfl

/-- **T2, completeness at the search law**: the honest prover with grinding is rejected at the
search law with the probability that `honest` is rejected at uniform challenges. -/
theorem CausalCompleteStmt.withGrinding {rel : Set (Stmt × Wit)} {V : Stmt → FullTr P t → Bool}
    {honest : Wit → CausalProver P t Stmt} {δ : Stmt → ℝ≥0}
    (h : CausalCompleteStmt rel V honest δ) (r : GrindRoles n) :
    ∀ x w, (x, w) ∈ rel →
      (searchLaw r t).toOuterMeasure
        {ch | withGrindingV V r x (((honest w).withGrinding r).run x ch) ≠ true} ≤ δ x :=
  fun x w hxw => ((honest w).searchLaw_reject_le V r x).trans (h x w hxw)

/-- **Rejection with grinding at the search law, with prover coins**: with uniform coins `ω` and
the search law drawn independently, the verifier with grinding rejects the run of `prv ω` with
grinding with at most the probability that `V` rejects the run of `prv ω` at uniform coins and
challenges (`CausalProver.searchLaw_reject_le` at each coin). -/
theorem CausalProver.coins_searchLaw_reject_le {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (prv : Ω → CausalProver P t Stmt) (V : Stmt → FullTr P t → Bool) (r : GrindRoles n)
    (x : Stmt) :
    ((PMF.uniformOfFintype Ω).bind fun ω => (searchLaw r t).map (ω, ·)).toOuterMeasure
        {u | withGrindingV V r x (((prv u.1).withGrinding r).run x u.2) ≠ true} ≤
      Pr[q ← Ω × Chs P t : V x ((prv q.1).run x q.2) ≠ true] := by
  rw [probUniform, PMF.uniformOfFintype_prod_eq_bind, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_bind_apply]
  refine ENNReal.tsum_le_tsum fun ω => ?_
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  gcongr
  exact (prv ω).searchLaw_reject_le V r x

/-- **T2 with prover coins, at the search law**: with uniform coins `ω` and the search law drawn
independently, the honest prover with grinding is rejected with at most the completeness error of
`honest` at uniform coins and challenges (`CausalProver.coins_searchLaw_reject_le`). -/
theorem CausalCompletenessError.withGrinding {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {rel : Set (Stmt × Wit)} {V : Stmt → FullTr P t → Bool}
    {honest : Wit → Ω → CausalProver P t Stmt} {ε : ℝ≥0∞}
    (h : CausalCompletenessError rel V honest ε) (r : GrindRoles n) :
    ∀ x w, (x, w) ∈ rel →
      ((PMF.uniformOfFintype Ω).bind fun ω => (searchLaw r t).map (ω, ·)).toOuterMeasure
        {u | withGrindingV V r x (((honest w u.1).withGrinding r).run x u.2) ≠ true} ≤ ε :=
  fun x w hxw => (CausalProver.coins_searchLaw_reject_le (honest w) V r x).trans (h x w hxw)

/-- **Honest-verifier zero knowledge with independent coins after the view**: for any kernel `K`
reading a view and an independent uniform `u`, the honest view then `K` is at distance at most `δ`
from the simulator then `K`: the total variation distance does not grow under a kernel
(`PMF.tvDist_bind_right_le`). Grinding draws what it adds this way (`withGrinding_of_wordLaw`);
the compiled simulator also reads the attempts behind it. -/
theorem CausalHVZKStmt.tvDist_bind_uniform_le {R : Type} [Fintype R] [Nonempty R]
    {M : CausalViews P t} {rel : Set (Stmt × Wit)} {honest : Wit → R → CausalProver P t Stmt}
    {Pub : Type} {pub : Stmt → Pub} {S : CausalJointSimulator M Pub} {δ : Stmt → ℝ≥0}
    (h : CausalHVZKStmt M rel honest pub S δ) {W β : Type} [Fintype W] [Nonempty W]
    (K : CausalView M → W → PMF β) :
    ∀ x w, (x, w) ∈ rel →
      PMF.tvDist ((M.honestView honest x w).bind fun v => (PMF.uniformOfFintype W).bind (K v))
        ((S.law (pub x)).bind fun v => (PMF.uniformOfFintype W).bind (K v)) ≤ δ x :=
  fun x w hxw => (PMF.tvDist_bind_right_le _ _ _).trans (h x w hxw)

/-- **Honest-verifier zero knowledge with grinding at a word law**: when what grinding adds is
drawn as `word u` for an independent uniform `u`, the honest view with grinding is at distance at
most `δ` from the simulator with grinding at the same word law (`tvDist_bind_uniform_le` at the
kernel attaching `word u`). -/
theorem CausalHVZKStmt.withGrinding_of_wordLaw {R : Type} [Fintype R] [Nonempty R]
    {M : CausalViews P t} {rel : Set (Stmt × Wit)} {honest : Wit → R → CausalProver P t Stmt}
    {Pub : Type} {pub : Stmt → Pub} {S : CausalJointSimulator M Pub} {δ : Stmt → ℝ≥0}
    (h : CausalHVZKStmt M rel honest pub S δ) (r : GrindRoles n) {W : Type} [Fintype W]
    [Nonempty W] (word : W → GrindExtras P r t) :
    ∀ x w, (x, w) ∈ rel →
      PMF.tvDist ((M.withGrinding r).honestViewAt (grindLaw word)
          (fun w ρ => (honest w ρ).withGrinding r) x w)
        ((S.withGrindingFrom r word).law (pub x)) ≤ δ x := by
  intro x w hxw
  rw [CausalViews.honestViewAt_grindLaw, CausalJointSimulator.law_withGrindingFrom]
  simp only [← PMF.bind_pure_comp]
  exact h.tvDist_bind_uniform_le (fun v u => PMF.pure (v.withGrinding (word u))) x w hxw

/-- **T3, honest-verifier zero knowledge at the search law**: the honest view with grinding at the
search law is at distance at most `δ` from the simulator with grinding. -/
theorem CausalHVZKStmt.withGrinding {R : Type} [Fintype R] [Nonempty R] {M : CausalViews P t}
    {rel : Set (Stmt × Wit)} {honest : Wit → R → CausalProver P t Stmt} {Pub : Type}
    {pub : Stmt → Pub} {S : CausalJointSimulator M Pub} {δ : Stmt → ℝ≥0}
    (h : CausalHVZKStmt M rel honest pub S δ) (r : GrindRoles n) :
    ∀ x w, (x, w) ∈ rel →
      PMF.tvDist ((M.withGrinding r).honestViewAt (searchLaw r t)
          (fun w ρ => (honest w ρ).withGrinding r) x w)
        ((S.withGrinding r).law (pub x)) ≤ δ x := by
  rw [searchLaw_eq_grindLaw]
  exact h.withGrinding_of_wordLaw r SearchExtras.toExtras

end Laws

end GordieHowe.IOP
