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
seal leaf (`sealedTerm`). As the composite is the composite without grinding with grinding at the
roles `C.grind` (`toCausalIOP`), the sealed composite is the sealed composite without grinding
(`baseSealedCausalIOP`, at the components `sealP C.base`) with grinding at the roles
`sealedGrind = sealRoles C.grind`: the composite's roles at its components, none at the seal leaf
(`sealedCausalIOP`, at the components `sealedP`). At a component of the composite, `sealedP` and
`sealedGrind` are `C.P` and `C.grind` by unfolding.

Each object of the sealed composite is built without grinding and carried to grinding as the
composite's are. Without grinding: the verifier is the composite's on the composite's part
(`baseSealedVerifier`), the extractor, state function and errors are the composite's at the
composite's leaves and trivial at the seal leaf, which has no challenge. With grinding:
`sealedVerifier` (`withGrindingV`), `sealedExtractor`, `Sound.sealedStateFn`, `Sound.sealedError`.

`Sound.causal_rbr_sealed`: causal round-by-round knowledge soundness of the sealed composite, from
the composite's without grinding (`Sound.base_causal_rbr`) renamed (`CausalRBRStmt.relabel`),
followed by the seal leaf (`CausalRBRKnowledgeSoundStmt.thenNoChallenge`), with grinding
(`CausalRBRKnowledgeSound.withGrinding`).

The merges of the sealed term (`sealedMerges`) are those of the sealed term with merges
(`sealedMTerm`: the prefix, then the domains as the branches of one merge into the seal leaf)
along an isomorphism of causal orders that keeps the labels (`sealedLeafIso`), and the seal leaf
is a seal leaf of them (`sealLeaf_sealLeaf`).

The honest side, without grinding: the sealed honest prover (`baseSealedHonest`) is the
composite's renamed, then the seal leaf's prover; the sealed views (`baseSealedViews`) are the
composite's renamed, then the seal message read in full, and they determine the sealed
composite's own views (`baseSealedViewMap`); the sealed simulator (`sealedSimulator`) is the
composite's renamed, then the seal leaf's view, read through that map. `completeness_sealed` and
`hvzk_sealed` are the composite's statements renamed (`CausalCompleteStmt.relabel`,
`CausalHVZKStmt.relabel`) and followed by the seal leaf (`CausalCompleteStmt.thenUnread`,
`CausalHVZKStmt.thenDetermined`), at the composite's errors; `hvzk_sealed` is read through
`baseSealedViewMap` (`CausalHVZKStmt.map`). With grinding: the honest prover `sealedHonest` runs
`baseSealedHonest` with search.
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

/-- **The grinding roles of the sealed composite** (`sealRoles`): the composite's roles `C.grind`
at its components, none at the seal leaf. -/
abbrev sealedGrind : GrindRoles (sealRounds C.rounds) := sealRoles C.grind

/-- **The components of the sealed composite**: the sealed components without grinding
(`sealP C.base`) with grinding at `sealedGrind`. At a component of the composite they are the
composite's components `C.P`, at the seal leaf the seal component, both by unfolding. -/
abbrev sealedP : (j : SealIdx C.shape.Idx) → ProtocolSpec (sealRounds C.rounds j) :=
  withGrindingP (sealP C.base) C.sealedGrind

/-- **The verifier of the sealed composite without grinding**: the composite's verifier without
grinding (`baseVerifier`) on the transcripts of the composite's leaves. It does not read the seal
leaf. -/
def baseSealedVerifier (x : Stmt) (f : FullTr (sealP C.base) C.sealedTerm) : Bool :=
  C.baseVerifier x (FullTr.pull (P' := sealP C.base) Sum.inl f.left)

/-- **The verifier of the sealed composite** (with grinding at the roles `sealedGrind`,
`withGrindingV`): every grinding check passes and `baseSealedVerifier` accepts the transcript
without grinding. -/
def sealedVerifier : Stmt → FullTr C.sealedP C.sealedTerm → Bool :=
  withGrindingV C.baseSealedVerifier C.sealedGrind

/-! ### The sealed composite as a composite IOP -/

/-- **The message structure of the sealed components**: the composite's, and the seal message
read in full (`SPIOP.extendComp`). -/
abbrev sealedComp (j : SealIdx C.shape.Idx) : CompIOP (C.sealedP j) :=
  (C.baseCausalIOP.extendComp (fun _ => CompIOP.plain sealSpec) j).withGrinding (C.sealedGrind j)

/-- **The sealed composite without grinding as a composite IOP with oracles**: the composite
without grinding extended to the sealed components (`SPIOP.extend`, the seal message read in
full), followed by the seal leaf, which the verifier does not read (`SPIOP.appendUnread`). Its
verifier is `baseSealedVerifier`, its query positions are the composite's, and its query locality
is the composite's (`SPIOP.extend_reads`, `SPIOP.appendUnread_reads`). -/
def baseSealedCausalIOP : SPIOP (sealP C.base) C.sealedTerm Stmt :=
  (C.baseCausalIOP.extend fun _ => CompIOP.plain sealSpec).appendUnread .seq (leaf (.inr ()))

/-- **The sealed composite as a composite IOP with oracles**: `baseSealedCausalIOP` with grinding
at the roles `sealedGrind` (`SPIOP.withGrinding`), as the composite is `baseCausalIOP` with
grinding. Its verifier is `sealedVerifier`. A sealed setting reads its views, as any setting
reads its composite's (`Setting.viewEncoder`). -/
def sealedCausalIOP : SPIOP C.sealedP C.sealedTerm Stmt :=
  C.baseSealedCausalIOP.withGrinding C.sealedGrind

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
theorem sealLeaf_sealLeaf : SealLeaf C.sealedMerges C.sealedP C.sealLeaf :=
  SealLeaf.comap C.keepsLabels_sealedLeafIso
    (sealLeaf_sealMTerm C.sealedP (.inl .pre) (.inr ()) C.m C.sealedDomainMTerm Nat.one_pos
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

/-- The sealed composite without grinding has the composite's query positions. -/
theorem length_pos_baseSealedCausalIOP (ch : Chs (sealP C.base) C.sealedTerm) :
    (C.baseSealedCausalIOP.pos ch).length =
      (C.queryList ((Chs.relabel (P' := sealP C.base) Sum.inl).symm ch.left)).length :=
  (List.length_map _).trans (List.length_map _)

section Sound

variable [Inhabited W]

/-- **The extractor of the sealed composite without grinding**: the composite's extractor without
grinding (`baseExtractor`) at the composite's challenges. The seal leaf has no challenge, so the
value at it is never read.

Running time: one call of `baseExtractor` (its paragraph) on the causal past read at the composite
(`CausalExtractor.relabel`), a selection of entries linear in the number of leaves and the
transcript lengths; polynomial. This running time is argued here, not proved in Lean. -/
def baseSealedExtractor : CausalExtractor (sealP C.base) C.sealedTerm Stmt W :=
  (C.baseExtractor.relabel (P' := sealP C.base) Sum.inl).par ⟨fun _ _ _ => default⟩

/-- **The extractor of the sealed composite** (with grinding at the roles `sealedGrind`):
`baseSealedExtractor` on the causal past without grinding (`CausalExtractor.dropGrinding`).

Running time: one drop per message of the causal past and one call of `baseSealedExtractor` (its
paragraph); polynomial. This running time is argued here, not proved in Lean. -/
def sealedExtractor : CausalExtractor C.sealedP C.sealedTerm Stmt W :=
  C.baseSealedExtractor.dropGrinding C.sealedGrind

variable {C} (S : C.Sound)

/-- **The state function of the sealed composite without grinding**: the composite's without
grinding at its leaves, false at the seal leaf. Not required to be efficient. -/
def Sound.baseSealedStateFn : CausalStateFn (sealP C.base) C.sealedTerm Stmt :=
  (S.baseStateFn.relabel (P' := sealP C.base) Sum.inl).par fun _ _ _ _ _ => False

/-- **The state function of the sealed composite** (with grinding at the roles `sealedGrind`,
`CausalStateFn.withGrinding`). Not required to be efficient. -/
def Sound.sealedStateFn : CausalStateFn C.sealedP C.sealedTerm Stmt :=
  S.baseSealedStateFn.withGrinding C.sealedGrind

/-- **The errors of the sealed composite without grinding**: the composite's without grinding at
its challenges. The seal leaf has none. -/
def Sound.baseSealedError : ChIdx (sealP C.base) C.sealedTerm → ℝ≥0 :=
  errNode (fun c => S.baseError (ChIdx.pull (P' := sealP C.base) Sum.inl c)) fun _ => 0

/-- **The errors of the sealed composite** (with grinding at the roles `sealedGrind`,
`errWithGrinding`): each challenge's error `baseSealedError` times its round's pass probability. At
the composite's challenges they are the composite's errors `S.error`. -/
def Sound.sealedError : ChIdx C.sealedP C.sealedTerm → ℝ≥0 :=
  errWithGrinding C.sealedGrind S.baseSealedError

omit [Inhabited W] in
/-- **At a challenge of the composite's part the sealed error is the composite's error** (the
sealed roles there are the composite's, `Leaf.apply_pullFam`). -/
theorem Sound.sealedError_left (c : ChIdx C.sealedP (C.term.map Sum.inl)) :
    S.sealedError ⟨.left c.leaf, c.idx⟩ = S.error (ChIdx.pull (P' := C.sealedP) Sum.inl c) :=
  congrArg (S.baseError (ChIdx.pull (P' := sealP C.base) Sum.inl c.dropGrinding) * ·)
    (congrArg GrindRound.passProb (Leaf.apply_pullFam Sum.inl
      (F := fun j => (C.sealedP j).ChallengeIdx) (fun j i => C.sealedGrind j i.1) c.leaf
      c.idx)).symm

omit [Inhabited W] in
/-- **A bound on every round's error of the composite bounds every round's error of the sealed
composite**: the seal leaf has no challenge. -/
theorem Sound.sealedError_le {δ : ℝ≥0} (h : ∀ c, S.error c ≤ δ) : ∀ c, S.sealedError c ≤ δ
  | ⟨.left q, i⟩ => (S.sealedError_left ⟨q, i⟩).trans_le (h _)
  | ⟨.right _, _⟩ => by
    change (0 : ℝ≥0) * _ ≤ δ
    rw [zero_mul]
    exact zero_le

omit [Inhabited W] in
/-- **The errors of the sealed composite sum to the composite's** (`ChIdx.relabel`: the
challenges of the composite's part are the composite's; the seal leaf has none). -/
theorem Sound.sum_sealedError : ∑ c, S.sealedError c = ∑ c, S.error c := by
  rw [← (ChIdx.nodeEquiv (P := C.sealedP) (k := .seq) (a := C.term.map Sum.inl)
    (b := leaf (Sum.inr ()))).sum_comp, Fintype.sum_sum_type]
  have h0 : ∀ c, S.sealedError (ChIdx.nodeEquiv (P := C.sealedP) (k := .seq)
      (a := C.term.map Sum.inl) (b := leaf (Sum.inr ())) (Sum.inr c)) = 0 := fun _ => zero_mul _
  have h1 : ∀ c, S.sealedError (ChIdx.nodeEquiv (P := C.sealedP) (k := .seq)
      (a := C.term.map Sum.inl) (b := leaf (Sum.inr ())) (Sum.inl c)) =
      S.error (ChIdx.pull (P' := C.sealedP) Sum.inl c) := fun c => S.sealedError_left c
  simp only [h0, h1, Finset.sum_const_zero, add_zero]
  exact (ChIdx.relabel (P' := C.sealedP) Sum.inl).symm.sum_comp S.error

/-- **Causal round-by-round knowledge soundness of the sealed composite without grinding**: at
`baseSealedVerifier`, the extractor, state function and errors without grinding. Every challenge
of the composite keeps its error, and the seal leaf has no challenge. -/
theorem Sound.base_causal_rbr_sealed :
    CausalRBRKnowledgeSound rel C.baseSealedVerifier C.baseSealedExtractor S.baseSealedStateFn
      S.baseSealedError :=
  CausalRBRKnowledgeSoundStmt.thenNoChallenge (isEmpty_challengeIdx_sealP C.base)
    (S.base_causal_rbr.relabel (P' := sealP C.base) Sum.inl) _ _

/-- **Causal round-by-round knowledge soundness of the sealed composite**: at the sealed verifier,
the sealed extractor, the sealed state function and the sealed errors
(`CausalRBRKnowledgeSound.withGrinding` at `sealedGrind`, from `Sound.base_causal_rbr_sealed`). -/
theorem Sound.causal_rbr_sealed :
    CausalRBRKnowledgeSound rel C.sealedVerifier C.sealedExtractor S.sealedStateFn
      S.sealedError :=
  CausalRBRKnowledgeSound.withGrinding S.base_causal_rbr_sealed C.sealedGrind

end Sound

/-! ### The honest side -/

variable {C} {SD : C.SimData} {I : Type} {relI : Set (Stmt × I)}

/-- **The honest prover of the sealed composite without grinding**: the composite's honest prover
without grinding (`honest`) at the composite's leaves, and the seal leaf's prover. -/
def baseSealedHonest (Hc : C.Honest SD I relI) (y : I) (c : Hc.Coins) :
    CausalProver (sealP C.base) C.sealedTerm Stmt :=
  ((honest Hc y c).relabel (P' := sealP C.base) Sum.inl).par
    (CausalProver.ofLeaf (sealProver C.base Stmt))

/-- **The honest prover of the sealed composite**: `baseSealedHonest`, each ground point's nonce
found by the prover's search (`CausalProver.withGrinding` at `sealedGrind`; the C++ grinds before
the point, `lib/random/transcript.h:157-184`). -/
def sealedHonest (Hc : C.Honest SD I relI) (y : I) (c : Hc.Coins) :
    CausalProver C.sealedP C.sealedTerm Stmt :=
  (baseSealedHonest Hc y c).withGrinding C.sealedGrind

variable (C) in
/-- **The message views of the sealed composite without grinding**: the composite's without
grinding at the composite's leaves, and the seal message read in full. -/
def baseSealedViews : CausalViews (sealP C.base) C.sealedTerm :=
  CausalViews.node (C.baseCausalIOP.views.relabel (P' := sealP C.base) Sum.inl)
    (CausalViews.plain (sealP C.base) (leaf (Sum.inr ())))

variable (C) in
/-- **The entries of a message at a composite's leaf of the sealed composite without grinding,
read off a view at `baseSealedViews`**: the entry read at the leaf it comes from
(`Entry.pull`), its value carried back (`Leaf.pullFam₂`).

Running time: one entry lookup and the renaming of its position and value, linear in the depth
of the term. This running time is argued here, not proved in Lean. -/
def baseSealedEntries (v : CausalView C.baseSealedViews) (x : (C.term.map Sum.inl).Leaf)
    (i : (sealP C.base x.label).MessageIdx)
    (o : Entry ((C.baseSealedCausalIOP.comp x.label).nTrees i)
      ((C.baseSealedCausalIOP.comp x.label).nLeaves i)) :
    Option (EntryValue ((C.baseSealedCausalIOP.comp x.label).NonOracle i)
      ((C.baseSealedCausalIOP.comp x.label).nTrees i)
      ((C.baseSealedCausalIOP.comp x.label).Leaf i)) :=
  (v.entries (.left x) i (Entry.pull Sum.inl C.baseSealedCausalIOP.comp x i o)).map
    (Leaf.pullFam₂ Sum.inl (fun j => (sealP C.base j).MessageIdx)
      (fun j a => EntryValue ((C.baseSealedCausalIOP.comp j).NonOracle a)
        ((C.baseSealedCausalIOP.comp j).nTrees a) ((C.baseSealedCausalIOP.comp j).Leaf a))
      x i).symm

variable (C) in
/-- **The entries of the seal message read off a view at `baseSealedViews`**: its non-oracle
part is the message. It has no tree.

Running time: one entry lookup. This running time is argued here, not proved in Lean. -/
def sealEntries (v : CausalView C.baseSealedViews) (i : (sealP C.base (.inr ())).MessageIdx)
    (o : Entry ((C.baseSealedCausalIOP.comp (.inr ())).nTrees i)
      ((C.baseSealedCausalIOP.comp (.inr ())).nLeaves i)) :
    Option (EntryValue ((C.baseSealedCausalIOP.comp (.inr ())).NonOracle i)
      ((C.baseSealedCausalIOP.comp (.inr ())).nTrees i)
      ((C.baseSealedCausalIOP.comp (.inr ())).Leaf i)) :=
  match o with
  | .nonOracle => (v.entries C.sealLeaf i ()).map .nonOracle
  | .leaf τ _ => τ.elim0

/-- **The sealed composite without grinding queries, at a composite's leaf, the entries its views
`baseSealedViews` query there** (`SPIOP.appendUnread_queries_left`, `SPIOP.extend_queries_iff`,
`CausalViews.queries_relabel`). -/
theorem baseSealedCausalIOP_queries_iff (ch : Chs (sealP C.base) C.sealedTerm)
    (x : (C.term.map Sum.inl).Leaf) (i : (sealP C.base x.label).MessageIdx)
    (o : Entry ((C.baseSealedCausalIOP.comp x.label).nTrees i)
      ((C.baseSealedCausalIOP.comp x.label).nLeaves i)) :
    o ∈ (C.baseSealedCausalIOP.views.msg (.left x) i).queries ch ↔
      Entry.pull Sum.inl C.baseSealedCausalIOP.comp x i o ∈
        (C.baseCausalIOP.views.msg (Leaf.pull Sum.inl x)
          (Leaf.pullFam Sum.inl (fun j => (sealP C.base j).MessageIdx) x i)).queries
          ((Chs.relabel (P' := sealP C.base) Sum.inl).symm ch.left) := by
  rcases o with _ | ⟨τ, l⟩
  · rw [Entry.pull_nonOracle]
    exact iff_of_true (CausalIOPViews.nonOracle_mem_queries _ _ _ _)
      (CausalIOPViews.nonOracle_mem_queries _ _ _ _)
  · have h1 := SPIOP.appendUnread_queries_left
      (C.baseCausalIOP.extend fun _ => CompIOP.plain sealSpec) .seq (leaf (.inr ())) ch x i
    have h2 := SPIOP.extend_queries_iff C.baseCausalIOP (fun _ => CompIOP.plain sealSpec)
      ch.left x ⟨i, τ, l⟩
    have h3 := CausalViews.queries_relabel (P' := sealP C.base) Sum.inl C.baseCausalIOP.views x i
      ch.left
    have h4 := Entry.pull_leaf Sum.inl C.baseSealedCausalIOP.comp x ⟨i, τ, l⟩
    exact (Iff.of_eq (congrArg (fun s => Entry.leaf τ l ∈ s) h1)).trans
      (h2.trans (Iff.of_eq (congrArg₂ (· ∈ ·) h4.symm h3)))

/-- **What the views `baseSealedViews` see at a composite's leaf, read through
`baseSealedEntries`**, is what the sealed composite's own views see there. -/
theorem baseSealedEntries_view (tr : FullTr (sealP C.base) C.sealedTerm)
    (x : (C.term.map Sum.inl).Leaf) (i : (sealP C.base x.label).MessageIdx)
    (o : Entry ((C.baseSealedCausalIOP.comp x.label).nTrees i)
      ((C.baseSealedCausalIOP.comp x.label).nLeaves i)) :
    C.baseSealedEntries (C.baseSealedViews.view tr) x i o =
      (C.baseSealedCausalIOP.views.msg (.left x) i).see tr.challenges (tr (.left x) i.1) o := by
  have hs := congrFun (CausalViews.see_relabel (P' := sealP C.base) Sum.inl C.baseCausalIOP.views
    x i (Chs.left tr.challenges) (tr (.left x) i.1))
    (Entry.pull Sum.inl C.baseSealedCausalIOP.comp x i o)
  refine (congrArg (Option.map _) hs).trans ?_
  by_cases h : o ∈ (C.baseSealedCausalIOP.views.msg (.left x) i).queries tr.challenges
  · refine (congrArg (Option.map _)
      (MessageView.see_of_mem _ ((C.baseSealedCausalIOP_queries_iff _ x i o).1 h) _)).trans
      (Eq.trans ?_ (MessageView.see_of_mem _ h _).symm)
    exact congrArg some (Leaf.pullFam₂_symm_natural₂ Sum.inl
      (A := fun j => (sealP C.base j).MessageIdx) (C := fun j a => (sealP C.base j).Type a.1)
      (D := fun j a => Entry ((C.baseSealedCausalIOP.comp j).nTrees a)
        ((C.baseSealedCausalIOP.comp j).nLeaves a))
      (E := fun j a => EntryValue ((C.baseSealedCausalIOP.comp j).NonOracle a)
        ((C.baseSealedCausalIOP.comp j).nTrees a) ((C.baseSealedCausalIOP.comp j).Leaf a))
      (fun j a m o => (((C.baseSealedCausalIOP.comp j).parts a) m).entry o) x i _ o)
  · exact (congrArg (Option.map _) (MessageView.see_of_not_mem _
      (mt (C.baseSealedCausalIOP_queries_iff _ x i o).2 h) _)).trans
      (MessageView.see_of_not_mem _ h _).symm

variable (C) in
/-- **The sealed composite's own views read off its views `baseSealedViews`**
(`CausalViews.Map`): at the composite's leaves `baseSealedEntries`, at the seal leaf
`sealEntries`.

Running time: one run of `baseSealedEntries` or `sealEntries` per entry; polynomial. This running
time is argued here, not proved in Lean. -/
def baseSealedViewMap : C.baseSealedViews.Map C.baseSealedCausalIOP.views where
  map v := ⟨v.challenges, fun p => match p with
    | .left x => C.baseSealedEntries v x
    | .right (.here _) => C.sealEntries v⟩
  map_view tr := by
    refine CausalView.ext rfl ?_
    funext p i o
    match p with
    | .left x => exact C.baseSealedEntries_view tr x i o
    | .right (.here _) =>
      match o with
      | .nonOracle => rfl
      | .leaf τ _ => exact τ.elim0

/-- **The simulator of the sealed composite without grinding**, at its own views: the
composite's simulator (`simulator`) renamed, beside the seal leaf's view, read through
`baseSealedViewMap`.

Running time: one run of `simulator SD` (its paragraph), the renaming of its view, the seal
leaf's constant view and one run of `baseSealedViewMap`; polynomial. This running time is argued
here, not proved in Lean. -/
def sealedSimulator (SD : C.SimData) : CausalJointSimulator C.baseSealedCausalIOP.views Stmt :=
  (((simulator SD).relabel (P' := sealP C.base) Sum.inl).par (sealSim C.base Stmt)).map
    C.baseSealedViewMap

/-- **Completeness of the sealed composite without grinding**: the composite's completeness
without grinding (`completeness_of_errorBound`) renamed (`CausalCompleteStmt.relabel`), the seal
leaf unread (`CausalCompleteStmt.thenUnread`). -/
theorem completeness_sealed (Hc : C.Honest SD I relI) {e : Stmt → ℝ≥0}
    (hE : Hc.app.ErrorBound e) (c : Hc.Coins) :
    CausalCompleteStmt relI C.baseSealedVerifier (fun y => baseSealedHonest Hc y c) e :=
  (CausalCompleteStmt.relabel (P' := sealP C.base) Sum.inl
    (fun x y hy => completeness_of_errorBound Hc hE c x y hy)).thenUnread
      fun _ => CausalProver.ofLeaf (sealProver C.base Stmt)

/-- **Honest-verifier zero knowledge of the sealed composite without grinding at the
completeness error `e`**: at the views of the sealed composite without grinding, the sealed
honest prover without grinding and the sealed simulator, with the composite's error
(`hvzk_of_errorBound` renamed, `CausalHVZKStmt.relabel`; the seal leaf,
`CausalHVZKStmt.thenDetermined`; read through `baseSealedViewMap`, `CausalHVZKStmt.map`). -/
theorem hvzk_sealed (Hc : C.Honest SD I relI) {e : Stmt → ℝ≥0} (hE : Hc.app.ErrorBound e) :
    CausalHVZKStmt C.baseSealedCausalIOP.views relI (baseSealedHonest Hc) id (sealedSimulator SD)
      e :=
  ((CausalHVZKStmt.relabel (P' := sealP C.base) Sum.inl (hvzk_of_errorBound Hc hE)).thenDetermined
    (fun _ => CausalProver.ofLeaf (sealProver C.base Stmt)) (sealSim C.base Stmt)
    fun x y _ => honestView_sealProver C.base x y x).map C.baseSealedViewMap

end RealizedProgram.ProofSystem.IOP

end GordieHowe
