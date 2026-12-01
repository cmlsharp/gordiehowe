-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.ProverLeaf
public import GordieHowe.ProofSystem.Program.ForkJoin
public import GordieHowe.ProofSystem.Program.ForkJoinMerge
public import GordieHowe.ProofSystem.Program.ForkJoinZK
public import GordieHowe.SPBCS.SealedTerm
public import GordieHowe.SPBCS.Setting

@[expose] public section

/-!
# The sealed composite of a multi-circuit IOP with forked domains

The sealed composite is the composite with its components renamed into `SealIdx`, followed by the
seal leaf (`sealedTerm`). Its verifier is the composite's on the composite's part
(`sealedVerifier`), its extractor, state function and errors are the composite's at the
composite's leaves and trivial at the seal leaf, which has no challenge.

`Sound.causal_rbr_sealed`: causal round-by-round knowledge soundness of the sealed composite, from
the composite's (`Sound.causal_rbr`) renamed (`CausalRBRStmt.relabel`) and followed by the seal
leaf (`CausalRBRKnowledgeSoundStmt.thenNoChallenge`). The composite's statement is about `C.P`,
which is `fun j => sealP C.P (.inl j)` up to unfolding, instances included.

The merges of the sealed term (`sealedMerges`) are those of the sealed term with merges
(`sealedMTerm`: the prefix, then the domains as the branches of one merge into the seal leaf)
along an isomorphism of causal orders that keeps the labels (`sealedLeafIso`), and the seal leaf
is a seal leaf of them (`sealLeaf_sealLeaf`).

The honest side: the sealed honest prover (`sealedHonest`) is the composite's renamed, then the
seal leaf's prover; the sealed views (`sealedViews`) are the composite's renamed, then the seal
message read in full; the sealed simulator (`sealedSimulator`) is the composite's renamed, then the
seal leaf's view. `completeness_sealed` and `hvzk_sealed` are the composite's statements renamed
(`CausalCompleteStmt.relabel`, `CausalHVZKStmt.relabel`) and followed by the seal leaf
(`CausalCompleteStmt.thenUnread`, `CausalHVZKStmt.thenDetermined`), at the composite's errors.
-/

namespace GordieHowe

open IOP IOP.SPTerm SPBCS QROM
open scoped NNReal

namespace RealizedProgram.ProofSystem.IOP

variable {Stmt W : Type} {rel : Set (Stmt × W)} (C : IOP Stmt W rel)

/-- **The sealed term of the composite**: the composite's term at the sealed components, then the
seal leaf. -/
abbrev sealedTerm : SPTerm (SealIdx C.shape.Idx) := sealTerm C.term

/-- **The seal leaf of the sealed composite.** -/
abbrev sealLeaf : C.sealedTerm.Leaf := sealLeafOf C.term

/-- **The verifier of the sealed composite**: the composite's verifier on the transcripts of the
composite's leaves. It does not read the seal leaf. -/
def sealedVerifier (x : Stmt) (f : FullTr (sealP C.P) C.sealedTerm) : Bool :=
  C.verifier x (FullTr.pull (P' := sealP C.P) Sum.inl f.left)

/-! ### The sealed composite as a composite IOP -/

/-- **The message structure of the sealed components**: the composite's, and the seal message
read in full (`SPIOP.extendComp`). -/
abbrev sealedComp : (j : SealIdx C.shape.Idx) → CompIOP (sealP C.P j) :=
  C.toCausalIOP.extendComp fun _ => CompIOP.plain sealSpec

/-- **The sealed composite as a composite IOP with oracles**: the composite extended to the
sealed components (`SPIOP.extend`, the seal message read in full), followed by the seal leaf,
which the verifier does not read (`SPIOP.appendUnread`). Its verifier is `sealedVerifier`, its
query positions are the composite's, and its query locality is the composite's
(`SPIOP.extend_reads`, `SPIOP.appendUnread_reads`). The views of the sealed argument are the view
encoder's, `sealedViews` (`sealedViewEncoder`); at the composite's leaves they query the
positions the views of this object query (`sealedCausalIOP_queries_iff`). -/
def sealedCausalIOP : SPIOP (sealP C.P) C.sealedTerm Stmt :=
  (C.toCausalIOP.extend fun _ => CompIOP.plain sealSpec).appendUnread .seq (leaf (.inr ()))

/-- **Domain `d` at the sealed components, as a term with merges**: the merge of its branches into
its join part. -/
abbrev sealedDomainMTerm (d : Fin C.m) : MTerm (SealIdx C.shape.Idx) :=
  .merge (C.shape.nb d) (fun b => .leaf (.inl (.br d b))) (.leaf (.inl (.jn d)))

/-- **The sealed term with merges**: the prefix, then the domains as the branches of one merge
whose part is the seal leaf. -/
abbrev sealedMTerm : MTerm (SealIdx C.shape.Idx) :=
  sealMTerm (.inl .pre) (.inr ()) C.m C.sealedDomainMTerm

/-- The renamed domains and the domains of the sealed term with merges have isomorphic causal
orders. -/
def sealedDomainsIso :
    LeafIso ((SPTerm.parN C.m fun d => seq (parN (C.shape.nb d) fun b => leaf (.br d b))
        (leaf (.jn d))).map Sum.inl)
      (SPTerm.parN C.m fun d => (C.sealedDomainMTerm d).toSP) :=
  (LeafIso.mapNodeN Sum.inl .par C.m _).trans
    (LeafIso.nodeN .par C.m fun _ => LeafIso.node (LeafIso.mapNodeN Sum.inl .par _ _)
      (RelIso.refl _))

/-- **The sealed term and the sealed term with merges have isomorphic causal orders.** -/
def sealedLeafIso : LeafIso C.sealedTerm C.sealedMTerm.toSP :=
  (LeafIso.seqAssoc _ _ _).trans
    (LeafIso.node (RelIso.refl _) (LeafIso.node C.sealedDomainsIso (RelIso.refl _)))

theorem keepsLabels_sealedLeafIso : C.sealedLeafIso.KeepsLabels :=
  (LeafIso.keepsLabels_seqAssoc _ _ _).trans
    (LeafIso.KeepsLabels.node (LeafIso.keepsLabels_refl _)
      (LeafIso.KeepsLabels.node
        ((LeafIso.keepsLabels_mapNodeN _ _ _ _).trans (LeafIso.KeepsLabels.nodeN _ _ fun _ =>
          LeafIso.KeepsLabels.node (LeafIso.keepsLabels_mapNodeN _ _ _ _)
            (LeafIso.keepsLabels_refl _)))
        (LeafIso.keepsLabels_refl _)))

/-- **The merges of the sealed term**: those of `sealedMTerm` along `sealedLeafIso`. -/
def sealedMerges : Merges C.sealedTerm := C.sealedMTerm.merges.comap C.sealedLeafIso

/-- **The site layout of the sealed merges** (`MTerm.siteLayout` along `sealedLeafIso`). -/
def sealedSiteLayout : SiteLayout C.sealedMerges := C.sealedMTerm.siteLayout.comap C.sealedLeafIso

/-- **The rounds of the sealed composite**: the composite's and the seal leaf's one round. -/
theorem size_sealedTerm : C.sealedTerm.size (sealRounds C.rounds) = C.term.size C.rounds + 1 := by
  rw [sealedTerm, sealTerm, SPTerm.size_node, SPTerm.size_map, SPTerm.size_leaf]
  rfl

/-- **The sites of the sealed merges**: one outer site per domain and one per branch. -/
theorem card_site_sealed : Fintype.card C.sealedMerges.Site = C.m + ∑ d, C.shape.nb d := by
  change Fintype.card (MTerm.Site C.sealedMTerm) = _
  rw [sealedMTerm, card_site_sealMTerm]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MTerm.card_site_merge, MTerm.card_site_leaf]
  simp [MTerm.card_site_leaf]

/-- **The largest number of branches hidden from one leaf of the sealed merges**: the larger of
the largest branch count of a domain and the number of domains. -/
theorem nJ_sealedMerges : C.sealedMerges.nJ = max (Finset.univ.sup C.shape.nb) C.m := by
  rw [sealedMerges, Merges.nJ_comap, MTerm.nJ_merges, sealedMTerm, nJ_sealMTerm]
  simp [MTerm.nJ]

/-- **The seal leaf is a seal leaf** of the sealed merges and components. -/
theorem sealLeaf_sealLeaf : SealLeaf C.sealedMerges (sealP C.P) C.sealLeaf :=
  SealLeaf.comap C.keepsLabels_sealedLeafIso
    (sealLeaf_sealMTerm (sealP C.P) (.inl .pre) (.inr ()) C.m C.sealedDomainMTerm Nat.one_pos
      fun _ => rfl)

/-- **The seal leaf has one round.** -/
theorem sealRounds_sealLeaf_pos : 0 < sealRounds C.rounds C.sealLeaf.label := Nat.one_pos

/-- **The label of an observer of the sealed merges** (`MergeBytes.label`: a tag byte, then a
leaf's path bytes or a site's code) has at most `m + N + 6` bytes for branch counts at most `N`:
a leaf's path is one step into the composite or the seal leaf, then the composite's path; a site's
code is one step into the domains, then the merge of the `m` domains, then a domain's. -/
theorem length_sealedLabel_le {N : ℕ} (hN : ∀ d, C.shape.nb d ≤ N) (o : C.sealedMerges.Obs) :
    (MergeBytes.label C.sealedSiteLayout o).length ≤ C.m + N + 6 := by
  cases o with
  | leaf p =>
    cases p with
    | left q =>
      have h := C.length_pathBytes_le hN (Leaf.pull Sum.inl q)
      rw [Leaf.pathBytes_pull] at h
      simp only [MergeBytes.label, Leaf.pathBytes, List.length_cons]
      omega
    | right q =>
      cases q
      simp [MergeBytes.label, Leaf.pathBytes]
  | sink s =>
    have h1 : (C.sealedSiteLayout.code s).length ≤ C.sealedMTerm.codeLen :=
      MTerm.Site.length_code_le (t := C.sealedMTerm) s
    have h3 : (Finset.univ.sup fun d => (C.sealedDomainMTerm d).codeLen) ≤ N + 2 :=
      Finset.sup_le fun d _ => by
        have h0 : (Finset.univ.sup fun _ : Fin (C.shape.nb d) => (0 : ℕ)) = 0 :=
          Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
        change C.shape.nb d + 2 + max (Finset.univ.sup fun _ : Fin (C.shape.nb d) => (0 : ℕ)) 0 ≤
          N + 2
        rw [h0, Nat.max_self]
        have := hN d
        omega
    have h5 : C.sealedMTerm.codeLen =
        1 + max 0 (C.m + 2 + max (Finset.univ.sup fun d => (C.sealedDomainMTerm d).codeLen) 0) :=
      rfl
    rw [Nat.zero_max, Nat.max_zero] at h5
    simp only [MergeBytes.label, List.length_cons]
    omega

/-- The sealed composite has the composite's query positions. -/
theorem length_pos_sealedCausalIOP (ch : Chs (sealP C.P) C.sealedTerm) :
    (C.sealedCausalIOP.pos ch).length =
      (C.queryList ((Chs.relabel (P' := sealP C.P) Sum.inl).symm ch.left)).length :=
  (List.length_map _).trans (List.length_map _)

section Sound

variable [Inhabited W]

/-- **The extractor of the sealed composite**: the composite's extractor at the composite's
challenges. The seal leaf has no challenge, so the value at it is never read.

Running time: one call of `extractor` (its paragraph) on the causal past read at the composite
(`CausalExtractor.relabel`), a selection of entries linear in the number of leaves and the
transcript lengths; polynomial. This running time is argued here, not proved in Lean. -/
def sealedExtractor : CausalExtractor (sealP C.P) C.sealedTerm Stmt W :=
  (C.extractor.relabel (P' := sealP C.P) Sum.inl).par ⟨fun _ _ _ => default⟩

variable {C} (S : C.Sound)

/-- **The state function of the sealed composite**: the composite's at its leaves, false at the
seal leaf. Not required to be efficient. -/
def Sound.sealedStateFn : CausalStateFn (sealP C.P) C.sealedTerm Stmt :=
  (S.stateFn.relabel (P' := sealP C.P) Sum.inl).par fun _ _ _ _ _ => False

/-- **The errors of the sealed composite**: the composite's at its challenges. The seal leaf has
none. -/
def Sound.sealedError : ChIdx (sealP C.P) C.sealedTerm → ℝ≥0 :=
  errNode (fun c => S.error (ChIdx.pull (P' := sealP C.P) Sum.inl c)) fun _ => 0

omit [Inhabited W] in
/-- **A bound on every round's error of the composite bounds every round's error of the sealed
composite**: the seal leaf has no challenge. -/
theorem Sound.sealedError_le {δ : ℝ≥0} (h : ∀ c, S.error c ≤ δ) : ∀ c, S.sealedError c ≤ δ
  | ⟨.left _, _⟩ => h _
  | ⟨.right _, _⟩ => zero_le

omit [Inhabited W] in
/-- **The errors of the sealed composite sum to the composite's** (`ChIdx.relabel`: the
challenges of the composite's part are the composite's; the seal leaf has none). -/
theorem Sound.sum_sealedError : ∑ c, S.sealedError c = ∑ c, S.error c := by
  rw [← (ChIdx.nodeEquiv (P := sealP C.P) (k := .seq) (a := C.term.map Sum.inl)
    (b := leaf (Sum.inr ()))).sum_comp, Fintype.sum_sum_type]
  have h0 : ∀ c, S.sealedError (ChIdx.nodeEquiv (P := sealP C.P) (k := .seq)
      (a := C.term.map Sum.inl) (b := leaf (Sum.inr ())) (Sum.inr c)) = 0 := fun _ => rfl
  have h1 : ∀ c, S.sealedError (ChIdx.nodeEquiv (P := sealP C.P) (k := .seq)
      (a := C.term.map Sum.inl) (b := leaf (Sum.inr ())) (Sum.inl c)) =
      S.error (ChIdx.pull (P' := sealP C.P) Sum.inl c) := fun _ => rfl
  simp only [h0, h1, Finset.sum_const_zero, add_zero]
  exact (ChIdx.relabel (P' := sealP C.P) Sum.inl).symm.sum_comp S.error

/-- **Causal round-by-round knowledge soundness of the sealed composite**: at the sealed verifier,
the sealed extractor, the sealed state function and the sealed errors. Every challenge of the
composite keeps its error, and the seal leaf has no challenge. -/
theorem Sound.causal_rbr_sealed :
    CausalRBRKnowledgeSound rel C.sealedVerifier C.sealedExtractor S.sealedStateFn
      S.sealedError :=
  CausalRBRKnowledgeSoundStmt.thenNoChallenge (isEmpty_challengeIdx_sealP C.P)
    (S.causal_rbr.relabel (P' := sealP C.P) Sum.inl) _ _

end Sound

/-! ### The honest side -/

variable {C} {SD : C.SimData} {I : Type} {relI : Set (Stmt × I)}

/-- **The honest prover of the sealed composite**: the composite's honest prover at the
composite's leaves, and the seal leaf's prover. -/
noncomputable def sealedHonest (Hc : C.Honest SD I relI) (y : I) (c : Hc.Coins) :
    CausalProver (sealP C.P) C.sealedTerm Stmt :=
  ((honest Hc y c).relabel (P' := sealP C.P) Sum.inl).par
    (CausalProver.ofLeaf (sealProver C.P Stmt))

variable (C) in
/-- **The message views of the sealed composite**: the composite's at the composite's leaves, and
the seal message read in full. -/
def sealedViews : CausalViews (sealP C.P) C.sealedTerm :=
  CausalViews.node (C.toCausalIOP.views.relabel (P' := sealP C.P) Sum.inl)
    (CausalViews.plain (sealP C.P) (leaf (Sum.inr ())))

/-- **The positions the sealed composite's own views query are those of `sealedViews`**: at a
leaf of the composite's part, a leaf of a tree is queried by `sealedCausalIOP.views` exactly when
the same leaf, read at the composite, is queried by `sealedViews` (`SPIOP.appendUnread_queries_left`
and `SPIOP.extend_queries_iff`). -/
theorem sealedCausalIOP_queries_iff (ch : Chs (sealP C.P) C.sealedTerm)
    (x : (C.term.map Sum.inl).Leaf)
    (a : Position (sealP C.P x.label) (C.sealedComp x.label).nTrees
      (C.sealedComp x.label).nLeaves) :
    Entry.leaf a.tree a.leaf ∈ (C.sealedCausalIOP.views.msg (.left x) a.msg).queries ch ↔
      Entry.leaf (a.pull Sum.inl C.sealedComp x).tree
          (a.pull Sum.inl C.sealedComp x).leaf ∈
        (C.sealedViews.msg (.left x) a.msg).queries ch := by
  have h := SPIOP.appendUnread_queries_left (C.toCausalIOP.extend fun _ => CompIOP.plain sealSpec)
    .seq (leaf (.inr ())) ch x a.msg
  have h' := SPIOP.extend_queries_iff C.toCausalIOP (fun _ => CompIOP.plain sealSpec)
    (Chs.left ch) x a
  rw [← h] at h'
  exact h'

/-- **The simulator of the sealed composite**: the composite's simulator renamed, and the seal
leaf's view.

Running time: one run of `simulator SD` (its paragraph), the renaming of its view and the seal
leaf's constant view; polynomial. This running time is argued here, not proved in Lean. -/
def sealedSimulator (SD : C.SimData) : CausalJointSimulator C.sealedViews Stmt :=
  ((simulator SD).relabel (P' := sealP C.P) Sum.inl).par (sealSim C.P Stmt)

/-- **Completeness of the sealed composite at the completeness error `e`**: at every value `c` of
the honest coins, the sealed verifier rejects the sealed honest run with probability at most the
composite's error. -/
theorem completeness_sealed (Hc : C.Honest SD I relI) {e : Stmt → ℝ≥0}
    (hE : Hc.app.ErrorBound e) (c : Hc.Coins) :
    CausalCompleteStmt relI C.sealedVerifier (fun y => sealedHonest Hc y c) e :=
  (CausalCompleteStmt.relabel (P' := sealP C.P) Sum.inl
    (fun x y hy => completeness_of_errorBound Hc hE c x y hy)).thenUnread
      fun _ => CausalProver.ofLeaf (sealProver C.P Stmt)

/-- **Honest-verifier zero knowledge of the sealed composite at the completeness error `e`**: at
the sealed views, the sealed honest prover and the sealed simulator, with the composite's
error. -/
theorem hvzk_sealed (Hc : C.Honest SD I relI) {e : Stmt → ℝ≥0} (hE : Hc.app.ErrorBound e) :
    CausalHVZKStmt C.sealedViews relI (sealedHonest Hc) id (sealedSimulator SD) e :=
  (CausalHVZKStmt.relabel (P' := sealP C.P) Sum.inl (hvzk_of_errorBound Hc hE)).thenDetermined
    (fun _ => CausalProver.ofLeaf (sealProver C.P Stmt)) (sealSim C.P Stmt)
    fun x y _ => honestView_sealProver C.P x y x

/-! ### The view encoder of a sealed setting -/

variable (C) in
/-- **The non-oracle part of every prover message read off a view of the sealed composite**: at
the composite's leaves the composite's non-oracle entry, carried to the sealed component; at the
seal leaf its message, read in full. -/
def sealedNonOracle (o : CausalView C.sealedViews) :
    (p : C.sealedTerm.Leaf) → (i : (sealP C.P p.label).MessageIdx) →
      Option ((C.sealedComp p.label).NonOracle i)
  | .left q, i => (Setting.nonOracleOfEntry (o.entries (.left q) i Entry.nonOracle)).map
      (Leaf.pullFam₂ Sum.inl (fun j => (sealP C.P j).MessageIdx)
        (fun j i => (C.sealedComp j).NonOracle i) q i).symm
  | .right (.here _), i => o.entries (.right (.here _)) i ()

variable {kMin : ℕ} (F : Setting C.sealedCausalIOP C.sealedMerges kMin)

/-- **The writes read off a view of the sealed composite**, as functions of the roots: each
message's non-oracle part (`sealedNonOracle`) with the given roots; `none` if some message's view
has no non-oracle part.

Running time: one lookup and one transport per prover message of each leaf. This running time is
argued here, not proved in Lean. -/
def sealedWritesOfView (o : CausalView C.sealedViews) : Option F.model.RootWriteFn :=
  if h : ∀ (p : C.sealedTerm.Leaf) (i : (sealP C.P p.label).MessageIdx),
      (C.sealedNonOracle o p i).isSome then
    some fun p i rts => ⟨(C.sealedNonOracle o p i).get (h p i), rts⟩
  else none

/-- **The column bytes of a position of the composite's part read off a view of the sealed
composite**: the serialization of the leaf the composite's view shows at the position read at the
composite; the empty string if it shows none.

Running time: one lookup and one serialization of at most `L` bytes. This running time is argued
here, not proved in Lean. -/
def sealedColAt (o : CausalView C.sealedViews) (x : (C.term.map Sum.inl).Leaf)
    (a : Position (sealP C.P x.label) (C.sealedComp x.label).nTrees
      (C.sealedComp x.label).nLeaves) : Bytes F.L :=
  match Setting.entryLeaf (o.entries (.left x) a.msg (Entry.leaf
      ((a.pull Sum.inl C.sealedComp x).tree)
      ((a.pull Sum.inl C.sealedComp x).leaf))) with
  | some ⟨τ', v⟩ => Bytes.ofList ((F.leaf (Sum.inl (Leaf.pull Sum.inl x).label)
      ((a.pull Sum.inl C.sealedComp x).msg) τ').ser v)
  | none => default

/-- **The column bytes of a position of the sealed composite read off a view**: at a position of
the composite's part, the serialization of the leaf the composite's view shows at the position
read at the composite (`sealedColAt`); the empty string at the seal leaf, which has no position.

Running time: one lookup and one serialization of at most `L` bytes. This running time is argued
here, not proved in Lean. -/
def sealedColOfView (o : CausalView C.sealedViews) : F.model.Pos → Bytes F.L
  | { leaf := .left x, pos := a } => C.sealedColAt F o x a
  | { leaf := .right _, .. } => default

/-- **The non-oracle parts read off the view of a transcript** are the transcript's. -/
theorem sealedNonOracle_view (tr : FullTr (sealP C.P) C.sealedTerm) :
    (p : C.sealedTerm.Leaf) → (i : (sealP C.P p.label).MessageIdx) →
    C.sealedNonOracle (C.sealedViews.view tr) p i =
      some ((C.sealedComp p.label).parts i (tr p i.1)).nonOracle
  | .left q, i => by
    have h2 := CausalViews.see_relabel Sum.inl C.toCausalIOP.views q i
      (Chs.left tr.challenges) (tr (.left q) i.1)
    have hm : Entry.nonOracle ∈ (C.toCausalIOP.views.msg (Leaf.pull Sum.inl q)
        (Leaf.pullFam Sum.inl (fun j => (sealP C.P j).MessageIdx) q i)).queries
          ((Chs.relabel (P' := sealP C.P) Sum.inl).symm (Chs.left tr.challenges)) :=
      CausalIOPViews.nonOracle_mem_queries C.toCausalIOP _ _ _
    have h3 := (congrFun h2 Entry.nonOracle).trans (MessageView.see_of_mem _ hm _)
    change (Setting.nonOracleOfEntry
      (((C.toCausalIOP.views.relabel (P' := sealP C.P) Sum.inl).msg q i).see
        (Chs.left tr.challenges) (tr (.left q) i.1) Entry.nonOracle)).map _ = _
    erw [h3]
    exact congrArg some (Leaf.pullFam₂_symm_natural Sum.inl
      (C := fun j a => (sealP C.P j).Type a.1) (D := fun j i => (C.sealedComp j).NonOracle i)
      (fun j a m => ((C.sealedComp j).parts a m).nonOracle) q i (tr (.left q) i.1))
  | .right (.here _), i => by
    simp only [sealedNonOracle, sealedViews, CausalViews.view, CausalViews.node,
      CausalViews.plain]
    rfl

/-- **The column bytes read off a view at a position of the composite's part**, when the view
shows a leaf there. -/
theorem sealedColOfView_left {o : CausalView C.sealedViews} {x : (C.term.map Sum.inl).Leaf}
    {a : Position (sealP C.P x.label) (C.sealedComp x.label).nTrees (C.sealedComp x.label).nLeaves}
    {τ' : Fin ((C.comp (Leaf.pull Sum.inl x).label).nTrees
      ((a.pull Sum.inl C.sealedComp x).msg))}
    {v : (C.comp (Leaf.pull Sum.inl x).label).Leaf
      ((a.pull Sum.inl C.sealedComp x).msg) τ'}
    (h : o.entries (.left x) a.msg (Entry.leaf
        ((a.pull Sum.inl C.sealedComp x).tree)
        ((a.pull Sum.inl C.sealedComp x).leaf)) =
      some (EntryValue.leaf τ' v)) :
    C.sealedColAt F o x a =
      Bytes.ofList ((F.leaf (Sum.inl (Leaf.pull Sum.inl x).label)
        ((a.pull Sum.inl C.sealedComp x).msg) τ').ser v) := by
  unfold sealedColAt
  rw [h]
  rfl

/-- **The column bytes read off the view of a transcript at a queried position of the composite's
part** are the transcript's. -/
theorem sealedColAt_view (tr : FullTr (sealP C.P) C.sealedTerm)
    (x : (C.term.map Sum.inl).Leaf)
    (a : Position (sealP C.P x.label) (C.sealedComp x.label).nTrees (C.sealedComp x.label).nLeaves)
    (hq : CausalPos.pull Sum.inl C.sealedComp ⟨x, a⟩ ∈
      C.queryList ((Chs.relabel (P' := sealP C.P) Sum.inl).symm (Chs.left tr.challenges))) :
    C.sealedColAt F (C.sealedViews.view tr) x a =
      (F.encoder x.label).cols a.msg (tr (.left x) a.msg.1) a.tree a.leaf := by
  have h2 := CausalViews.see_relabel Sum.inl C.toCausalIOP.views x a.msg
    (Chs.left tr.challenges) (tr (.left x) a.msg.1)
  have hm := CausalIOPViews.leaf_mem_queries C.toCausalIOP hq
  have h3 := (congrFun h2 (Entry.leaf (a.pull Sum.inl C.sealedComp x).tree
    (a.pull Sum.inl C.sealedComp x).leaf)).trans
      (MessageView.see_of_mem (C.toCausalIOP.views.msg (Leaf.pull Sum.inl x)
        (a.pull Sum.inl C.sealedComp x).msg) hm _)
  refine (C.sealedColOfView_left F h3).trans ?_
  exact (Leaf.pullFam_apply_eq₄ Sum.inl (A := fun j => (sealP C.P j).MessageIdx)
    (B := fun j i => Fin ((C.sealedComp j).nTrees i))
    (C := fun j i τ => Fin ((C.sealedComp j).nLeaves i τ))
    (D := fun j a => (sealP C.P j).Type a.1)
    (fun j a b c d => Bytes.ofList ((F.leaf j a b).ser (((C.sealedComp j).parts a d).leaves b c)))
    x a.msg a.tree a.leaf (tr (.left x) a.msg.1)).symm

/-- **The opened columns read off the view of a transcript** are the transcript's. -/
theorem sealedColOfView_obs (x : Stmt) (chs : (p : C.sealedTerm.Leaf) → F.model.Items p)
    (ρ : Chs (sealP C.P) C.sealedTerm) (tr : FullTr (sealP C.P) C.sealedTerm)
    (hf : tr.challenges = ρ) (q : F.model.Pos) (hq : q ∈ (F.queries x).pos chs ρ) :
    C.sealedColOfView F (C.sealedViews.view tr) q =
      (F.encoder q.leaf.label).cols q.pos.msg (tr q.leaf q.pos.msg.1) q.pos.tree q.pos.leaf := by
  change q ∈ List.map F.toPos (C.sealedCausalIOP.pos ρ) at hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq'
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq₁
  rw [← hf] at hq₀
  exact C.sealedColAt_view F tr _ _ ((congrArg (· ∈ C.queryList
    ((Chs.relabel (P' := sealP C.P) Sum.inl).symm (Chs.left tr.challenges)))
    (CausalPos.pull_push Sum.inl C.sealedComp q₀)).mpr hq₀)

/-- **The view encoder of a sealed setting** (`SPBCS.ViewEncoder`): the views `sealedViews`, the
writes and the opened columns read off them, and the sealed composite's query positions. -/
@[reducible] def sealedViewEncoder : SPBCS.ViewEncoder (M := F.model) F.encoder F.queries where
  MV := C.sealedViews
  writesOf _ _ o := C.sealedWritesOfView F o
  colOf _ _ o q := C.sealedColOfView F o q
  writesOf_obs x ρ tr := by
    have hs : ∀ (p : C.sealedTerm.Leaf) (i : (sealP C.P p.label).MessageIdx),
        (C.sealedNonOracle (C.sealedViews.view tr) p i).isSome :=
      fun p i => by rw [C.sealedNonOracle_view]; rfl
    unfold sealedWritesOfView
    split_ifs
    congr 1
    funext p i rts
    exact Write.ext (Option.some_injective _ ((Option.some_get _).trans
      (C.sealedNonOracle_view tr p i))) rfl
  colOf_obs x chs ρ tr hf q hq := C.sealedColOfView_obs F x chs ρ tr hf q hq
  posC _ ch := (C.sealedCausalIOP.pos ch).map F.toPos
  pos_eq _ _ _ _ := rfl

end RealizedProgram.ProofSystem.IOP

end GordieHowe
