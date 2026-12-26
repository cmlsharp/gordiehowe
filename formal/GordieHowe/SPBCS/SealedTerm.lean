-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.OneMove
public import GordieHowe.Model.IOP.CausalGrind
public import GordieHowe.Model.IOP.PartCharges
public import GordieHowe.Model.IOP.Relabel
public import GordieHowe.SPBCS.SealedIso
public import GordieHowe.SPBCS.TermIso
public import GordieHowe.Model.IOP.SPIOP
public import GordieHowe.Model.IOP.ProverLeaf
public import GordieHowe.Model.IOP.RelabelHonest
public import GordieHowe.Model.IOP.RelabelPos
public import GordieHowe.Model.IOP.SPIOPExtend
public import GordieHowe.SPBCS.Format.ChainBytes
public import GordieHowe.SPBCS.Extraction.IOP

@[expose] public section

/-!
# The components and the term of a sealed composite

A sealed composite is a composite followed by the seal leaf: one prover round whose message
carries nothing. Its components are indexed by `SealIdx ι`, a component of the composite or the
seal (`sealRounds`, `sealP`), and its term is the composite's term with the components renamed,
followed by the seal leaf (`sealTerm`).

The merges of a sealed term are read off a term with merges whose causal order is the sealed
term's (`sealMTerm`: the first leaf, then the domains as the branches of one merge whose part is
the seal leaf), along an isomorphism of causal orders that keeps the labels
(`LeafIso.KeepsLabels`). A seal leaf carries over along such an isomorphism (`SealLeaf.comap`).

`SealIdx ι` is `ι ⊕ Unit`, and `sealRounds`, `sealP` and the instances of the challenge types are
defined by cases on the sum (`sealP` is `IOP.sumSpec` with the seal component at the added
label): `sealP P (.inl j)` reduces to `P j` at a variable `j`, so the components at the
composite's leaves are `P` up to eta.
-/

namespace GordieHowe.SPBCS

open GordieHowe.IOP IOP.SPTerm

/-- **The components of a sealed composite**: a component of the composite (`Sum.inl`), or the
seal (`Sum.inr ()`). -/
abbrev SealIdx (ι : Type) : Type := ι ⊕ Unit

/-- **The seal component**: one prover round with a message that carries nothing. -/
abbrev sealSpec : ProtocolSpec 1 := IOP.one .P_to_V Unit

variable {ι : Type}

/-- **The rounds of a sealed composite's components**: the composite's, and one for the seal. -/
def sealRounds (n : ι → ℕ) (j : SealIdx ι) : ℕ :=
  Sum.elim n (fun _ => 1) j

/-- **The components of a sealed composite**: the composite's, and the seal component. -/
def sealP {n : ι → ℕ} (P : (j : ι) → ProtocolSpec (n j)) (j : SealIdx ι) :
    ProtocolSpec (sealRounds n j) :=
  sumSpec P (fun _ => sealSpec) j

/-- **The grinding roles of a sealed composite**: the components keep their roles `ρ`, and the
seal leaf has no grinding (its one round is a prover round with nothing to grind). Defined by cases
on the sum, as `sealP`, so `sealRoles ρ (.inl j)` reduces to `ρ j` at a variable `j`. -/
def sealRoles {n : ι → ℕ} (ρ : GrindRoles n) : GrindRoles (sealRounds n) := fun j =>
  Sum.casesOn (motive := fun j => Fin (sealRounds n j) → GrindRound) j ρ fun _ _ => .off

/-- **The roles of a sealed composite are well formed** when the composite's are: the seal leaf
has no grinding. -/
theorem sealRoles_wf {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)} {ρ : GrindRoles n}
    (h : ∀ j, GrindRoles.WF (P j) (ρ j)) : ∀ j, GrindRoles.WF (sealP P j) (sealRoles ρ j)
  | .inl j => h j
  | .inr () =>
    { check_dir := fun _ _ h => nomatch h
      check_after_nonce := fun _ _ h => nomatch h
      nonce_before_check := fun _ _ h => nomatch h }

/-- **The sealed components with grinding are the components with grinding, sealed**, at every
label (by cases: `sealP` and `sealRoles` reduce at `Sum.inl` and `Sum.inr`). -/
theorem withGrindingP_sealP_apply {n : ι → ℕ} (P : (j : ι) → ProtocolSpec (n j)) (ρ : GrindRoles n)
    (j : SealIdx ι) : withGrindingP (sealP P) (sealRoles ρ) j = sealP (withGrindingP P ρ) j := by
  cases j <;> rfl

/-- **The sealed components with grinding are the components with grinding, sealed**
(`withGrindingP_sealP_apply`). -/
theorem withGrindingP_sealP {n : ι → ℕ} (P : (j : ι) → ProtocolSpec (n j)) (ρ : GrindRoles n) :
    withGrindingP (sealP P) (sealRoles ρ) = sealP (withGrindingP P ρ) :=
  funext (withGrindingP_sealP_apply P ρ)

variable {n : ι → ℕ} (P : (j : ι) → ProtocolSpec (n j))

/-- **The seal leaf of a sealed composite has no challenge round.** -/
theorem isEmpty_challengeIdx_sealP : IsEmpty (sealP P (.inr ())).ChallengeIdx :=
  PartCharges.isEmpty_prover Unit

/-- The sealed components' challenge sets are finite: the composite's, and none at the seal (by
cases, as `sealP`). -/
instance instFintypeSealP [hF : ∀ j (i : (P j).ChallengeIdx), Fintype ((P j).Challenge i)]
    (j : SealIdx ι) : ∀ i, Fintype ((sealP P j).Challenge i) :=
  Sum.casesOn (motive := fun j => ∀ i, Fintype ((sealP P j).Challenge i)) j hF
    fun _ i => ((PartCharges.isEmpty_prover Unit).false i).elim

/-- The sealed components' challenges have decidable equality (by cases). -/
instance instDecEqSealP [hD : ∀ j (i : (P j).ChallengeIdx), DecidableEq ((P j).Challenge i)]
    (j : SealIdx ι) : ∀ i, DecidableEq ((sealP P j).Challenge i) :=
  Sum.casesOn (motive := fun j => ∀ i, DecidableEq ((sealP P j).Challenge i)) j hD
    fun _ i => ((PartCharges.isEmpty_prover Unit).false i).elim

/-- The sealed components' challenge sets are nonempty (by cases). -/
instance instNonemptySealP [hN : ∀ j (i : (P j).ChallengeIdx), Nonempty ((P j).Challenge i)]
    (j : SealIdx ι) : ∀ i, Nonempty ((sealP P j).Challenge i) :=
  Sum.casesOn (motive := fun j => ∀ i, Nonempty ((sealP P j).Challenge i)) j hN
    fun _ i => ((PartCharges.isEmpty_prover Unit).false i).elim

/-- The sealed components' default challenges (by cases). -/
instance instInhabitedSealP [hI : ∀ j (i : (P j).ChallengeIdx), Inhabited ((P j).Challenge i)]
    (j : SealIdx ι) : ∀ i, Inhabited ((sealP P j).Challenge i) :=
  Sum.casesOn (motive := fun j => ∀ i, Inhabited ((sealP P j).Challenge i)) j hI
    fun _ i => ((PartCharges.isEmpty_prover Unit).false i).elim

/-- **The seal leaf's prover**: it sends the one message, which carries nothing. -/
def sealProver (Stmt : Type) : Prover (sealP P (Sum.inr ())) Stmt := fun _ _ _ => ()

/-- **The view of the seal leaf**: no challenge, and its one message, which carries nothing. -/
def sealView : CausalView (CausalViews.plain (sealP P) (leaf (Sum.inr ()))) where
  challenges c := match c with
    | { leaf := .here _, idx := i } => ((PartCharges.isEmpty_prover Unit).false i).elim
  entries p := match p with
    | .here _ => fun _ _ => some ()

/-- **The simulator of the seal leaf**: its view, with no coins.

Running time: a constant. This running time is argued here, not proved in Lean. -/
def sealSim (Pub : Type) :
    CausalJointSimulator (CausalViews.plain (sealP P) (leaf (Sum.inr ()))) Pub where
  Coins := Unit
  sim _ _ := sealView P

/-- **The seal leaf's honest view is its simulator's law**: both are the one view `sealView`. -/
theorem honestView_sealProver [∀ j (i : (P j).ChallengeIdx), Fintype ((P j).Challenge i)]
    [∀ j (i : (P j).ChallengeIdx), Nonempty ((P j).Challenge i)] {Stmt Wit Pub : Type}
    (x : Stmt) (w : Wit) (y : Pub) :
    (CausalViews.plain (sealP P) (leaf (Sum.inr ()))).honestView
        (fun _ (_ : Unit) => CausalProver.ofLeaf (sealProver P Stmt)) x w =
      (sealSim P Pub).law y := by
  have hv : ∀ ch, (CausalViews.plain (sealP P) (leaf (Sum.inr ()))).view
      ((CausalProver.ofLeaf (sealProver P Stmt)).run x ch) = sealView P := by
    intro ch
    ext1
    · funext c
      obtain ⟨⟨⟩, i⟩ := c
      exact ((PartCharges.isEmpty_prover Unit).false i).elim
    · funext p
      cases p
      funext i o
      simp only [CausalViews.view, CausalViews.plain, MessageView.see_plain]
      rfl
  rw [CausalViews.honestView_eq_map, CausalJointSimulator.law]
  simp only [hv]
  exact (PMF.map_const _ _).trans (PMF.map_const _ _).symm

/-- **The sealed term of a term**: the term at the sealed components, then the seal leaf. -/
abbrev sealTerm (t : SPTerm ι) : SPTerm (SealIdx ι) :=
  seq (t.map .inl) (leaf (.inr ()))

/-- **A sealed term has a full transcript** when the term has one: the term's, at the sealed
components (`FullTr.nonempty_map`), then the seal leaf's one message. -/
theorem nonempty_fullTr_sealTerm {t : SPTerm ι} [h : Nonempty (FullTr P t)] :
    Nonempty (FullTr (sealP P) (sealTerm t)) := by
  have : Nonempty (FullTr (fun j => sealP P (Sum.inl j)) t) := h
  obtain ⟨l⟩ := FullTr.nonempty_map (P' := sealP P) Sum.inl (t := t)
  exact ⟨FullTr.join l fun | .here _ => fun _ => ()⟩

/-- **The seal leaf of a sealed term.** -/
abbrev sealLeafOf (t : SPTerm ι) : (sealTerm t).Leaf := .right (.here (Sum.inr ()))

/-- **A sum of a function of the label over the leaves of a sealed term**: the term's leaves at
their labels, then the seal leaf. -/
theorem sum_label_sealTerm {M : Type*} [AddCommMonoid M] (t : SPTerm ι) (G : SealIdx ι → M) :
    ∑ q : (sealTerm t).Leaf, G q.label = ∑ p : t.Leaf, G (.inl p.label) + G (.inr ()) := by
  rw [Fintype.sum_equiv Leaf.equivNode _ (Sum.elim (fun x => G x.label) fun y => G y.label)
      fun q => by cases q <;> rfl,
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Leaf.sum_label_map,
    Fintype.sum_eq_single (Leaf.here (Sum.inr ())) fun y hy => absurd (by cases y; rfl) hy]
  rfl

/-! ### The sealed term with merges -/

/-- **The sealed term with merges**: the first leaf, then the domains as the branches of one
merge whose part is the seal leaf. -/
def sealMTerm (pre sl : ι) (D : ℕ) (dom : Fin D → MTerm ι) : MTerm ι :=
  .node .seq (.leaf pre) (.merge D dom (.leaf sl))

/-- **The seal leaf of the sealed term with merges.** -/
abbrev sealMLeafOf (pre sl : ι) (D : ℕ) (dom : Fin D → MTerm ι) :
    (sealMTerm pre sl D dom).toSP.Leaf :=
  .right (.right (.here sl))

/-- **The outer site of domain `d`**: its branch is the whole domain, its part the seal leaf. -/
abbrev domainSite (pre sl : ι) (D : ℕ) (dom : Fin D → MTerm ι) (d : Fin D) :
    (sealMTerm pre sl D dom).merges.Site :=
  MTerm.Site.right (MTerm.Site.top d)

variable (pre sl : ι) (D : ℕ) (dom : Fin D → MTerm ι)

/-- **Every challenge round of the sealed term with merges reaches the seal input**: a round of
the first leaf through the seal leaf's own chain input, which reads the first leaf in full; a
round of domain `d` through the final digest of the outer site of `d`, whose sink reads the whole
domain in full and which the seal leaf's first input holds. A round of the seal leaf is excluded
by its prover rounds. -/
theorem sealReaches_sealMTerm (hz : 0 < n sl)
    (hprov : ∀ r : Fin (n sl), (P sl).dir r = .P_to_V)
    (p : (sealMTerm pre sl D dom).toSP.Leaf) (r : ℕ) (hc : IsChallengeRound P p r) :
    SealReaches (sealMTerm pre sl D dom).merges P (sealMLeafOf pre sl D dom) (.point p r) := by
  rcases p with _ | q | p'
  · refine SealReaches.point_leaf hc (q := sealMLeafOf pre sl D dom) (r' := 0) ⟨rfl, ?_⟩ hz
      SealReaches.sealInput
    intro s _ hm
    rcases s with s' | s'
    · exact nomatch s'
    · exact hm
  · rcases MTerm.Site.leaf_cases p' with ⟨d, x, rfl⟩ | ⟨x, rfl⟩
    · refine SealReaches.point_sink hc (s := domainSite pre sl D dom d)
        (Merges.visible_sink_of_mem ((MTerm.Site.mem_top_brLeaf).2 rfl)) ?_
      exact SealReaches.final_leaf (q := sealMLeafOf pre sl D dom) (r := 0) trivial hz
        SealReaches.sealInput
    · rcases x with _ | _ | _
      obtain ⟨hr, hd⟩ := hc
      have h1 : (P sl).dir ⟨r, hr⟩ = .P_to_V := hprov ⟨r, hr⟩
      have h2 : (P sl).dir ⟨r, hr⟩ = .V_to_P := hd
      rw [h1] at h2
      exact absurd h2 (by decide)

/-- **The seal leaf of the sealed term with merges is a seal leaf**, for a seal component with at
least one round, all prover rounds. -/
theorem sealLeaf_sealMTerm (hz : 0 < n sl) (hprov : ∀ r : Fin (n sl), (P sl).dir r = .P_to_V) :
    SealLeaf (sealMTerm pre sl D dom).merges P (sealMLeafOf pre sl D dom) :=
  ⟨hz, hprov, fun c =>
    sealReaches_sealMTerm P pre sl D dom hz hprov c.leaf c.idx.1.1 ⟨c.idx.1.2, c.idx.2⟩⟩

/-- **The sites of the sealed term with merges**: one outer site per domain and the domains' own. -/
theorem card_site_sealMTerm :
    Fintype.card (MTerm.Site (sealMTerm pre sl D dom)) =
      D + ∑ d, Fintype.card (MTerm.Site (dom d)) := by
  rw [sealMTerm, MTerm.card_site_node, MTerm.card_site_leaf, MTerm.card_site_merge,
    MTerm.card_site_leaf]
  omega

/-- **The hidden-branch count of the sealed term with merges**: the larger of the domains' and
`D`. -/
theorem nJ_sealMTerm :
    (sealMTerm pre sl D dom).nJ = max (Finset.univ.sup fun d => (dom d).nJ) D := by
  simp [sealMTerm, MTerm.nJ]

/-- **The write of the seal message**: the empty byte string (`WriteCodec.bstr 0`), serialized as
the 9 bytes `TAG_BSTR ‖ u64le(0)` (`length_ser_sealWrite`). The seal message carries nothing and
has no tree, so its write has one value (`Write.instSubsingleton`): it is a component of the
proof (`NIProof.writes` at the seal leaf) that carries no information, and every function of a
proof is constant in it. The seal input, the seal leaf's first chain input, holds none of the
seal leaf's own items: its chain at round `0` has length `0` (`ComponentModel.length_chainWith`). -/
def sealWrite (k : ℕ) : WriteCodec (Write Unit 0 k) :=
  ((WriteCodec.bstr 0).mapEquiv (Equiv.ofUnique Unit (Fin 0 → QROM.Byte))).mapEquiv
    (Write.nonOracleEquiv Unit k)

/-- **The seal message's write is serialized as 9 bytes**, `TAG_BSTR ‖ u64le(0)`. -/
theorem length_ser_sealWrite (k : ℕ) (w : Write Unit 0 k) : ((sealWrite k).ser w).length = 9 :=
  rfl

/-- The seal message's write fits in a write of at most `2^20` bytes. -/
theorem sealWrite_B_le (k : ℕ) : (sealWrite k).B ≤ 2 ^ 20 :=
  Nat.le_of_ble_eq_true rfl

end GordieHowe.SPBCS

namespace GordieHowe.IOP.SPTerm.Leaf

universe u v

variable {ι ι' : Type} (f : ι → ι')

/-- **A leaf of a renamed term has the path bytes of the leaf it comes from.** -/
theorem pathBytes_pull : {t : SPTerm ι} → (q : (t.map f).Leaf) →
    (pull f q).pathBytes = q.pathBytes
  | .nil, q => nomatch q
  | .leaf _, here _ => rfl
  | .node _ _ _, left q => congrArg (0 :: ·) (pathBytes_pull q)
  | .node _ _ _, right q => congrArg (1 :: ·) (pathBytes_pull q)

/-- **A function of the label and a label-indexed value, read at the leaf a leaf of the renamed
term comes from** (`pullFam`), takes the same value. -/
theorem apply_pullFam {F : ι' → Sort u} {M : Sort v} (G : (j : ι') → F j → M) :
    {t : SPTerm ι} → (q : (t.map f).Leaf) → (a : F q.label) →
      G (f (pull f q).label) (pullFam f F q a) = G q.label a
  | .nil, q, _ => nomatch q
  | .leaf _, here _, _ => rfl
  | .node _ _ _, left q, a => apply_pullFam G q a
  | .node _ _ _, right q, a => apply_pullFam G q a

end GordieHowe.IOP.SPTerm.Leaf

namespace GordieHowe.IOP

variable {ι ι' : Type} (f : ι → ι') {n' : ι' → ℕ} {P' : (j : ι') → ProtocolSpec (n' j)}
  [∀ j i, Fintype ((P' j).Challenge i)]

/-- **The challenges without grinding of a renamed composite, read at the composite**, are the
challenges of the renamed composite read at the composite, without grinding at the renamed roles
(by induction on the term, as `Chs.relabel`). -/
theorem Chs.dropGrinding_relabel_symm (r' : GrindRoles n') :
    {t : SPTerm ι} → (ch : Chs (withGrindingP P' r') (t.map f)) →
      Chs.dropGrinding (P := fun j => P' (f j)) (r := fun j => r' (f j))
          ((Chs.relabel (P' := withGrindingP P' r') f).symm ch) =
        (Chs.relabel (P' := P') f).symm (Chs.dropGrinding (r := r') ch)
  | .nil, _ => funext fun c => nomatch c.leaf
  | .leaf _, _ => funext fun ⟨.here _, _⟩ => rfl
  | .node _ _ _, ch => funext fun
    | ⟨.left q, i⟩ => congrFun (Chs.dropGrinding_relabel_symm r' ch.left) ⟨q, i⟩
    | ⟨.right q, i⟩ => congrFun (Chs.dropGrinding_relabel_symm r' ch.right) ⟨q, i⟩

end GordieHowe.IOP
