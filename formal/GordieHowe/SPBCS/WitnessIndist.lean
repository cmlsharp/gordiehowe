-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.ZeroKnowledge
public import GordieHowe.Headline
public import GordieHowe.Model.IOP.FiatShamirLaw
public import GordieHowe.Model.NARG.WitnessIndist
public import GordieHowe.SPBCS.Merkle.LeafHidingAdaptive
public import GordieHowe.Foundations.ToMathlib.PMFTVJoint
public import GordieHowe.SPBCS.CompleteAdaptive
public import GordieHowe.SPBCS.Merkle.LeafHidingCausal
public import GordieHowe.SPBCS.GrindFixedPoint

@[expose] public section

/-!
# Unconditional witness indistinguishability of the spBCS compiler

Adaptive, multi-theorem, everlasting (statistical) witness indistinguishability (CY24 Definition
33.1.1, p. 426, at unbounded queries) of the spBCS compiler with grinding
(`GordieHowe/SPBCS/Basic.lean`, `withGrindingP`) against a distinguisher that receives the whole
random oracle, for the prover with grinding of an honest prover family without grinding
(`CausalProver.withGrinding`). The argument, per proof query at a fixed oracle:

1. *Leaf equivocation* (`close_realLaw_idealLaw`): the honest proof is a function of its leaf
   (Merkle salt, digest) pairs and its search run (`prove_eq_proofTr`); replacing the pairs by
   uniform digests with Merkle salts drawn from their preimages costs at most `|Pos| · leafDist h`.
   A column is that of a message at the challenges derived from the digests, which read only the
   digests of earlier global rounds (`rankCausal_colD`), and the columns ignore the nonce
   (`ColsIgnoreNonce`), so the replacement goes tree by tree in global round order
   (`tvDist_leafPairs_causal_le`).
2. *The fixed-point laws* (`close_idealLaw`): in the ideal law the proof is a kernel applied to the
   view without grinding, the digests and the attempt streams, which are the unique self-consistent
   attempts (`fsD_eq_iff`; uniqueness is `attsW_answersW_congr`, by induction along the global
   round order). The compiled view of the search run is read off the view without grinding
   (`view_searchRun_joinView`).
3. *The salt bound* (`expect_sup'_fpDist_le`): the salt slices of the oracle are independent given
   its salt-free part; on each slice the attempts are dominated by uniform ones up to
   `keyCollisionBound` (`prob_attsW_answersW_mem_le`), and the challenges without grinding of
   uniform attempts are uniform up to `overrun` (`expect_dropGrinding_chOfStreams_le`).
4. *The leaf term* and *the hybrid* over the `Q` proof queries (`wiAdvantageWith_le_of`).

The theorem (`wiAdvantage_le`): `wiAdvantage ≤ Q · wiError δ |choices|`, `wiError δ c =
2 · leafTerm + 2δ + overrun + keyCollisionBound + saltTerm kS c`, from the views without grinding
of two witnesses being at average distance at most `2δ` (`ObsClose`), which honest-verifier zero
knowledge of the composite without grinding at error `δ` gives (`obsClose_of_causalHVZK`). The C++
grinds after committing the columns and keeps the nonce out of the Merkle leaves
(`lib/ligero/ligero_prover.h:587-598`, `lib/random/transcript.h:400-440`).
-/

section

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open GordieHowe.NARG (WIChoice WIAdversaryOf wiStep wiRun wiGameWith wiAdvantageWith
  close_wiGameWith postHist postHistStep wiAdvantageWith_post wiRun_post)
open scoped ENNReal NNReal BigOperators

variable {k kN kS L e : ℕ}

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X W : Type}
  {M : SPBCS Mg P X k kN kS L e}

/-! ### Positions in global round order, and what the proof reveals -/

/-- **The global round of a position**: the global round of its message, its leaf's offset plus
the message's round. -/
def Pos.gIdx (q : M.Pos) : ℕ := q.leaf.off n + q.pos.msg.1.1

section Reveal

variable {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr P t → Bool}
  {Qs : ∀ x, M.IOPQueries V x}

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The view determines every write**, at any roots. -/
theorem Reveal.write_congr {MV : CausalViews P t} (Rv : M.Reveal E Qs MV) (x : X) (ρ : Chs P t) {tr tr' : FullTr P t}
    (h : MV.view tr = MV.view tr') (p : t.Leaf) (i : (P p.label).MessageIdx)
    (rts : Fin ((M.comp p.label).nTrees i) → Digest k) :
    (E p.label).write i (tr p i.1) rts = (E p.label).write i (tr' p i.1) rts := by
  have e := (Rv.writesOf_obs x ρ tr).symm.trans (h ▸ Rv.writesOf_obs x ρ tr')
  exact congrFun (congrFun (congrFun (Option.some_injective _ e) p) i) rts

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The view determines the column of every opened leaf.** -/
theorem Reveal.col_congr {MV : CausalViews P t} (Rv : M.Reveal E Qs MV) (x : X) (chs : (p : t.Leaf) → M.Items p)
    (ρ : Chs P t) {tr tr' : FullTr P t} (hρ : tr.challenges = ρ)
    (h : MV.view tr = MV.view tr') (q : M.Pos) (hq : q ∈ (Qs x).pos chs ρ) :
    (E q.leaf.label).cols q.pos.msg (tr q.leaf q.pos.msg.1) q.pos.tree q.pos.leaf =
      (E q.leaf.label).cols q.pos.msg (tr' q.leaf q.pos.msg.1) q.pos.tree q.pos.leaf := by
  have hρ' : tr'.challenges = ρ := by
    have := congrArg CausalView.challenges h
    simp only [CausalViews.view] at this
    rw [← this, hρ]
  rw [← Rv.colOf_obs x chs ρ tr hρ q hq, h, Rv.colOf_obs x chs ρ tr' hρ' q hq]

/-- **The law of the view** in the views `MV` of the run of `prv` on `x` at the challenges `ρ`,
under uniform prover coins. -/
noncomputable def obsLaw (MV : CausalViews P t) (x : X) {R : Type} [Fintype R] [Nonempty R]
    (prv : R → CausalProver P t X) (ρ : Chs P t) : PMF (CausalView MV) :=
  (PMF.uniformOfFintype R).map fun r => MV.view ((prv r).run x ρ)

/-- **The views of two witnesses are close** at `2δ` in the views `MV`: for every statement and
two witnesses with it in the relation, the average over uniform challenges `ρ` of the distance
between the two laws of the view (`obsLaw`) is at most `2δ`. It is the hypothesis of the
witness-indistinguishability theorem (`wiAdvantage_le`, at the views without grinding);
honest-verifier zero knowledge of the composite at error `δ` gives it (`obsClose_of_causalHVZK`). -/
def ObsClose (MV : CausalViews P t) (rel : Set (X × W)) {R : Type} [Fintype R] [Nonempty R]
    (prv : W → R → CausalProver P t X) (δ : ℝ≥0) : Prop :=
  ∀ x w w', (x, w) ∈ rel → (x, w') ∈ rel →
    𝔼 ρ : Chs P t, PMF.tvDist (obsLaw MV x (prv w) ρ) (obsLaw MV x (prv w') ρ) ≤ 2 * δ

end Reveal

/-! ### Two witnesses under honest-verifier zero knowledge -/

section HVZK

variable {MV : CausalViews P t}

/-- A composite view as its challenges and its seen entries. -/
def _root_.GordieHowe.IOP.CausalView.equivProd :
    CausalView MV ≃ Chs P t × (∀ p (i : (P p.label).MessageIdx), MV.Idx p i → Option (MV.Ans p i)) where
  toFun v := (v.challenges, v.entries)
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pairing with a fixed first component keeps the distance of two laws. -/
theorem _root_.PMF.tvDist_map_prodMk {α β : Type*} (a : α) (p q : PMF β) :
    PMF.tvDist (p.map (Prod.mk a)) (q.map (Prod.mk a)) = PMF.tvDist p q := by
  refine le_antisymm (PMF.tvDist_map_le _ _ _) ?_
  have h := PMF.tvDist_map_le (p.map (Prod.mk a)) (q.map (Prod.mk a)) Prod.snd
  rwa [PMF.map_comp, PMF.map_comp, show (Prod.snd ∘ Prod.mk a : β → β) = id from rfl, PMF.map_id,
    PMF.map_id] at h

omit [∀ j i, DecidableEq ((P j).Challenge i)] in
/-- **The honest views of two witnesses are at the average distance of the views at the
challenges**: both honest views draw uniform challenges, which the view records. -/
theorem tvDist_honestView {R : Type} [Fintype R] [Nonempty R] (honest : W → R → CausalProver P t X)
    (x : X) (w w' : W) :
    PMF.tvDist (MV.honestView honest x w) (MV.honestView honest x w') =
      𝔼 ρ : Chs P t, PMF.tvDist ((PMF.uniformOfFintype R).map fun r => MV.view ((honest w r).run x ρ))
        ((PMF.uniformOfFintype R).map fun r => MV.view ((honest w' r).run x ρ)) := by
  have hview : ∀ (v : W) ρ, ((PMF.uniformOfFintype R).map fun r => MV.view ((honest v r).run x ρ)).map
      CausalView.equivProd = ((PMF.uniformOfFintype R).map fun r =>
        (MV.view ((honest v r).run x ρ)).entries).map (Prod.mk ρ) := fun v ρ => by
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext r
    simp only [Function.comp_apply, CausalView.equivProd, Equiv.coe_fn_mk, CausalViews.view,
      CausalProver.challenges_run]
  have hhv : ∀ v : W, (MV.honestView honest x v).map CausalView.equivProd =
      (PMF.uniformOfFintype (Chs P t)).bind fun ρ => ((PMF.uniformOfFintype R).map fun r =>
        (MV.view ((honest v r).run x ρ)).entries).map (Prod.mk ρ) := fun v => by
    rw [CausalViews.honestView, PMF.map_bind]
    exact congrArg _ (funext fun ρ => hview v ρ)
  rw [← PMF.tvDist_map_equiv CausalView.equivProd, hhv, hhv,
    PMF.tvDist_uniformOfFintype_bind_map_prodMk]
  refine Finset.expect_congr rfl fun ρ _ => ?_
  rw [← PMF.tvDist_map_equiv CausalView.equivProd, hview, hview, PMF.tvDist_map_prodMk]

end HVZK

variable {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr P t → Bool}
  {Qs : ∀ x, M.IOPQueries V x}

omit [∀ j i, DecidableEq ((P j).Challenge i)] in
/-- **Honest-verifier zero knowledge of the composite makes the views of two witnesses close**: for
two witnesses of a statement the average over uniform challenges of the distance between their
view laws is the distance of the two honest views, at most `2δ` when both are within `δ` of the
simulated law (CY24 Definition 23.1.8 for composites, `CausalHVZK`). -/
theorem obsClose_of_causalHVZK {MV : CausalViews P t} {rel : Set (X × W)} {R : Type} [Fintype R]
    [Nonempty R] {honest : W → R → CausalProver P t X} {Pub : Type} {pub : X → Pub}
    {S : CausalJointSimulator MV Pub} {δ : ℝ≥0} (h : CausalHVZK MV rel honest pub S δ) :
    ObsClose MV rel honest δ := fun x w w' hw hw' => by
  show 𝔼 ρ : Chs P t,
    PMF.tvDist ((PMF.uniformOfFintype R).map fun r => MV.view ((honest w r).run x ρ))
    ((PMF.uniformOfFintype R).map fun r => MV.view ((honest w' r).run x ρ)) ≤ 2 * δ
  rw [← tvDist_honestView]
  calc PMF.tvDist (MV.honestView honest x w) (MV.honestView honest x w')
      ≤ PMF.tvDist (MV.honestView honest x w) (S.law (pub x)) +
          PMF.tvDist (S.law (pub x)) (MV.honestView honest x w') := PMF.tvDist_triangle _ _ _
    _ ≤ δ + δ := add_le_add (h x w hw) ((PMF.tvDist_comm _ _).trans_le (h x w' hw'))
    _ = 2 * δ := (two_mul _).symm

/-- **What the ideal proof reveals** at the challenges `ρ`, for prover coins and leaf digests `c`:
the view in `MV` of the run at `ρ` and the leaf digests. -/
def obsD (MV : CausalViews P t) (x : X) {R D : Type} (prv : R → CausalProver P t X) (c : R × D)
    (ρ : Chs P t) : CausalView MV × D :=
  (MV.view ((prv c.1).run x ρ), c.2)

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The revealed data with uniform leaf digests** are as close as the views: the leaf digests
are uniform and independent of the view. -/
theorem tvDist_obsD_le (MV : CausalViews P t) (x : X) {R D : Type} [Fintype R] [Nonempty R]
    [Fintype D] [Nonempty D] (prv prv' : R → CausalProver P t X) (ρ : Chs P t) :
    PMF.tvDist ((PMF.uniformOfFintype (R × D)).map (obsD MV x prv · ρ))
        ((PMF.uniformOfFintype (R × D)).map (obsD MV x prv' · ρ)) ≤
      PMF.tvDist (obsLaw MV x prv ρ) (obsLaw MV x prv' ρ) := by
  have hbind : ∀ q : R → CausalProver P t X,
      (PMF.uniformOfFintype (R × D)).map (obsD MV x q · ρ) =
        (obsLaw MV x q ρ).bind fun o => (PMF.uniformOfFintype D).map fun d => (o, d) := fun q => by
    rw [PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind, obsLaw, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [PMF.map_comp]
    rfl
  rw [hbind, hbind]
  exact PMF.tvDist_bind_right_le _ _ _

/-! ### The proof read from what it reveals -/

section Observation

variable (E) (Qs) (h : Query k kN kS L → Out k e) (x : X) (σ : FiatShamirSalt kS)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem map_fst_openedIn (f g : M.Pos → MerkleLeaf kN L) (τ : M.Tree) (ps : List M.Pos) :
    (M.openedIn τ ps (ps.map f)).map Prod.fst = (M.openedIn τ ps (ps.map g)).map Prod.fst := by
  rw [openedIn_map, openedIn_map, List.map_map, List.map_map]
  rfl

end Observation

variable (M) in
/-- **An adaptive multi-theorem witness-indistinguishability adversary** of the composite with
`Q` proof queries (`NARG.WIAdversaryOf` at the oracle `Query → Out` and the composite's proofs). -/
abbrev WIAdversary (rel : Set (X × W)) (Q : ℕ) : Type :=
  WIAdversaryOf (Query k kN kS L → Out k e) M.NIProof rel Q

/-! ### Unconditional witness indistinguishability -/

variable (M) in
/-- **The leaf term** of one proof: `U · leafBound k kN L` for the `U = |Pos|` leaves (CY24 Claim
3.4.2 at salt length `8kN` and digest length `8k` bits). -/
noncomputable def leafTerm : ℝ := Fintype.card M.Pos * SPBCS.leafBound k kN L

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem leafTerm_nonneg : 0 ≤ M.leafTerm :=
  mul_nonneg (Nat.cast_nonneg _) SPBCS.leafBound_nonneg

end

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X W : Type}
  {M : SPBCS Mg P X k kN kS L e}

variable {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr P t → Bool}
  {Qs : ∀ x, M.IOPQueries V x}

/-! ### The prover at given leaf digests -/

section Digests

variable (E) (prv : CausalProver P t X) (x : X) (σ : FiatShamirSalt kS)
  (h : Query k kN kS L → Out k e)

/-- The write function at the roots over the leaf digests `d`. -/
def writeD (d : M.Pos → Digest k) : M.WriteFn :=
  fun p i m => (E p.label).write i m (M.rootsOf h d p i)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The write function at the roots over given leaf digests reads the oracle only at `leaf` and
`node` queries.** -/
theorem writeD_congr_leaf_node {h h' : Query k kN kS L → Out k e}
    (hleaf : ∀ a b, h (.leaf a b) = h' (.leaf a b)) (hnode : ∀ l r, h (.node l r) = h' (.node l r))
    (d : M.Pos → Digest k) : writeD E h d = writeD E h' d := by
  funext p i m
  unfold writeD
  rw [M.rootsOf_congr hleaf hnode]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The writes at given leaf digests read only the digests of their round**: digest vectors that
agree at the positions before global round `m` give the same write function at every prover round
before `m` (`rootsOf_congr_ld`). -/
theorem writeD_congr_digests {d d' : M.Pos → Digest k} {m : ℕ}
    (hd : ∀ q : M.Pos, q.gIdx < m → d q = d' q) (p : t.Leaf) (i : (P p.label).MessageIdx)
    (hi : p.off n + i.1.1 < m) : writeD E h d p i = writeD E h d' p i := by
  funext msg
  unfold writeD
  rw [rootsOf_congr_ld h p i fun τ j => hd _ hi]

end Digests

/-! ### The proof read from what it reveals -/

section Observation

variable (E) (Qs) (h : Query k kN kS L → Out k e) (x : X) (σ : FiatShamirSalt kS)

/-- The writes of a composite transcript `tr` at the leaf digests `d`: the write of every prover
message at the roots over `d`. -/
def skeletonTr (d : M.Pos → Digest k) (tr : FullTr P t) : M.Writes :=
  fun p i => (E p.label).write i (tr p i.1) (M.rootsOf h d p i)

/-- The opened leaf of position `q` of the transcript `tr` at the Merkle salts `ν`. -/
def leafTr (tr : FullTr P t) (ν : M.Pos → MerkleSalt kN) (q : M.Pos) : MerkleLeaf kN L :=
  MerkleLeaf.mk (ν q) ((E q.leaf.label).cols q.pos.msg (tr q.leaf q.pos.msg.1) q.pos.tree q.pos.leaf)

/-- The positions the spBCS verifier opens on the writes of `tr` at the challenges `ρ`. -/
def posTr (d : M.Pos → Digest k) (ρ : Chs P t) (tr : FullTr P t) : List M.Pos :=
  (Qs x).pos (M.chains h ⟨σ, x⟩ (skeletonTr E h d tr)) ρ

/-- **The merge proof read from a transcript**: at the challenges `ρ`, the leaf digests `d` and
the Merkle salts `ν`, the writes of the messages of `tr`, the opened leaves (Merkle salt and column
of `tr`) at the positions the spBCS verifier recomputes, and the multiproofs over `d`. -/
def proofTr (d : M.Pos → Digest k) (ρ : Chs P t) (tr : FullTr P t)
    (ν : M.Pos → MerkleSalt kN) : M.NIProof where
  salt := σ
  writes := skeletonTr E h d tr
  leaves := (posTr E Qs h x σ d ρ tr).map (leafTr E tr ν)
  paths τ := (M.opening.sibs ((M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree)
    ((M.openedIn τ (posTr E Qs h x σ d ρ tr)
      ((posTr E Qs h x σ d ρ tr).map (leafTr E tr ν))).map Prod.fst)).map
        (MerkleTree.nodeDigest h ((M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree)
          (M.leafDigestsOf h d τ.leaf τ.tree.msg τ.tree.tree))

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The proof read from a transcript reads the Merkle salts only at the opened positions. -/
theorem proofTr_congr_merkleSalt (d : M.Pos → Digest k) (ρ : Chs P t) (tr : FullTr P t)
    {ν ν' : M.Pos → MerkleSalt kN} (hν : ∀ q ∈ posTr E Qs h x σ d ρ tr, ν q = ν' q) :
    proofTr E Qs h x σ d ρ tr ν = proofTr E Qs h x σ d ρ tr ν' := by
  unfold proofTr
  congr 1
  · exact List.map_congr_left fun q hq => by rw [leafTr, leafTr, hν q hq]
  · funext τ
    rw [SPBCS.map_fst_openedIn _ (leafTr E tr ν')]

variable {E Qs} {MV : CausalViews P t} (Rv : M.Reveal E Qs MV)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
include x Rv in
/-- Transcripts with the same view have the same writes. -/
theorem skeletonTr_congr (d : M.Pos → Digest k) {tr tr' : FullTr P t}
    (ho : MV.view tr = MV.view tr') :
    skeletonTr E h d tr = skeletonTr E h d tr' := by
  funext p i
  exact Rv.write_congr x tr.challenges ho p i _

omit [∀ j i, Nonempty ((P j).Challenge i)] in
include Rv in
/-- **Transcripts with the same view give the same merge proof**, at their challenges. -/
theorem proofTr_congr (d : M.Pos → Digest k) {ρ : Chs P t} {tr tr' : FullTr P t}
    (hρ : tr.challenges = ρ) (ho : MV.view tr = MV.view tr') (ν : M.Pos → MerkleSalt kN) :
    proofTr E Qs h x σ d ρ tr ν = proofTr E Qs h x σ d ρ tr' ν := by
  have hsk := SPBCS.skeletonTr_congr h x Rv d ho
  have hpos : posTr E Qs h x σ d ρ tr = posTr E Qs h x σ d ρ tr' := by
    unfold posTr
    rw [hsk]
  have hleaves : (posTr E Qs h x σ d ρ tr).map (leafTr E tr ν) =
      (posTr E Qs h x σ d ρ tr').map (leafTr E tr' ν) := by
    rw [hpos]
    exact List.map_congr_left fun q hq => by
      rw [leafTr, leafTr, Rv.col_congr x _ ρ hρ ho q hq]
  unfold proofTr
  congr 1
  · funext τ
    rw [hleaves, hpos, SPBCS.map_fst_openedIn _ (leafTr E tr' ν)]

end Observation

/-! ### One proof query at a fixed oracle and salt -/

section OneProof

variable (E) (Qs) (h : Query k kN kS L → Out k e) (x : X)
  (σ : FiatShamirSalt kS) {R : Type} [Fintype R] [Nonempty R]

/-- The Merkle salts drawn from the preimages of the digests `d` at the columns `cols`
(`invert`). -/
noncomputable def merkleSaltLaw (h : Query k kN kS L → Out k e) (cols : M.Pos → Bytes L)
    (d : M.Pos → Digest k) : PMF (M.Pos → MerkleSalt kN) :=
  PMF.pi fun q => invert (SPBCS.digestOf h) (SPBCS.leafEnc (cols q)) (d q)

end OneProof

end

end GordieHowe.SPBCS

end

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open GordieHowe.NARG (WIChoice WIAdversaryOf wiStep wiRun wiGameWith wiAdvantageWith
  close_wiGameWith postHist postHistStep wiAdvantageWith_post wiRun_post)
open GordieHowe.QROM (replaceSlice)
open scoped ENNReal NNReal BigOperators

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

section

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {γ : GrindRoles n} {X W : Type}
  {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e}

/-! ### The error -/

variable (M) in
/-- **The witness-indistinguishability error of one proof query**: twice the leaf term (once per
witness), `2δ` for the two witnesses' views at statistical HVZK error `δ`, the overrun and
key-collision terms of the ideal attempts, and the salt term for `c` choices of the
adversary. -/
noncomputable def wiError (δ : ℝ≥0) (c : ℕ) : ℝ :=
  2 * M.leafTerm + 2 * δ + M.overrun.toReal + M.keyCollisionBound.toReal + SPBCS.saltTerm kS c

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem wiError_nonneg (δ : ℝ≥0) (c : ℕ) : 0 ≤ M.wiError δ c := by
  have := leafTerm_nonneg (M := M)
  have := SPBCS.saltTerm_nonneg kS c
  unfold wiError
  positivity

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The error grows with the number of choices. -/
theorem wiError_mono (δ : ℝ≥0) {c c' : ℕ} (h : c ≤ c') : M.wiError δ c ≤ M.wiError δ c' := by
  unfold wiError
  gcongr
  exact SPBCS.saltTerm_mono kS h

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The expected error of one proof query**, maximized over the choices: twice the leaf term,
and a per-choice distance `F` whose expected maximum is bounded by the salt bound (`hF`). -/
theorem expect_sup'_errors_le_of {δ : ℝ≥0} {choices : Finset (WIChoice X W)}
    (hne : choices.Nonempty) (F : (Query k kN kS L → Out k e) → WIChoice X W → ℝ)
    (hF : 𝔼 h : Query k kN kS L → Out k e, choices.sup' hne (F h) ≤
      min 1 (2 * δ + M.overrun.toReal + M.keyCollisionBound.toReal) +
        SPBCS.saltTerm kS choices.card) :
    𝔼[h ← (Query k kN kS L → Out k e) : choices.sup' hne (fun c =>
        2 * (Fintype.card M.Pos * SPBCS.leafDist h) + F h c)] ≤
      M.wiError δ choices.card := by
  have hsup : ∀ h, choices.sup' hne (fun c =>
      2 * (Fintype.card M.Pos * SPBCS.leafDist h) + F h c) ≤
      2 * (Fintype.card M.Pos * SPBCS.leafDist h) + choices.sup' hne (F h) := fun h =>
    Finset.sup'_le _ _ fun c hc => add_le_add le_rfl (Finset.le_sup' (F h) hc)
  have hleaf : 𝔼 h : Query k kN kS L → Out k e,
      2 * (Fintype.card M.Pos * SPBCS.leafDist h) ≤ 2 * M.leafTerm := by
    rw [← Finset.mul_expect, ← Finset.mul_expect, leafTerm]
    have := SPBCS.expect_leafDist_le (k := k) (kN := kN) (kS := kS) (L := L) (e := e)
    gcongr
  calc _ ≤ 𝔼 h : Query k kN kS L → Out k e,
          (2 * (Fintype.card M.Pos * SPBCS.leafDist h) + choices.sup' hne (F h)) :=
        Finset.expect_le_expect fun h _ => hsup h
    _ = 𝔼 h : Query k kN kS L → Out k e, 2 * (Fintype.card M.Pos * SPBCS.leafDist h) +
          𝔼 h, choices.sup' hne (F h) := Finset.expect_add_distrib _ _ _
    _ ≤ 2 * M.leafTerm + (min 1 (2 * δ + M.overrun.toReal + M.keyCollisionBound.toReal) +
          SPBCS.saltTerm kS choices.card) := add_le_add hleaf hF
    _ ≤ _ := by
        have := min_le_right (1 : ℝ) (2 * δ + M.overrun.toReal + M.keyCollisionBound.toReal)
        unfold wiError
        linarith

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Witness indistinguishability from one proof query** (the hybrid over the proof queries): for
proof laws `law` whose laws at the two witnesses of every choice are within twice the leaf term
plus a nonnegative per-choice distance `F h c` at every oracle `h` (`hlaw`), with the expected
maximum of `F` over the choices bounded by the salt bound (`hF`), the advantage of every
distinguisher is at most `Q · wiError δ |choices|`. -/
theorem wiAdvantageWith_le_of {law : (Query k kN kS L → Out k e) → X → W → PMF M.NIProof}
    {rel : Set (X × W)} {δ : ℝ≥0} {Q : ℕ}
    (A : M.WIAdversary rel Q) (F : (Query k kN kS L → Out k e) → WIChoice X W → ℝ)
    (hF0 : ∀ h c, 0 ≤ F h c)
    (hlaw : ∀ h, ∀ c ∈ A.choices, law h c.stmt c.wit₀ ≈[2 * (Fintype.card M.Pos *
      SPBCS.leafDist h) + F h c] law h c.stmt c.wit₁)
    (hF : ∀ hne : A.choices.Nonempty, 𝔼 h : Query k kN kS L → Out k e, A.choices.sup' hne (F h) ≤
      min 1 (2 * δ + M.overrun.toReal + M.keyCollisionBound.toReal) +
        SPBCS.saltTerm kS A.choices.card)
    (D : (Query k kN kS L → Out k e) → (Fin Q → M.NIProof) → Prop) :
    wiAdvantageWith law A D ≤ Q * M.wiError δ A.choices.card := by
  classical
  have hadv : wiAdvantageWith law A D ≤
      PMF.tvDist (wiGameWith law A false) (wiGameWith law A true) :=
    PMF.abs_toOuterMeasure_sub_le_tvDist _ _ _
  rcases A.choices.eq_empty_or_nonempty with hempty | hne
  · -- no choices: no proof query can be made
    have hQ : Q = 0 := by
      by_contra hQ
      have := A.choose_mem ⟨0, Nat.pos_of_ne_zero hQ⟩ (fun _ => Classical.arbitrary _) Fin.elim0
      simp [hempty] at this
    subst hQ
    have : wiGameWith law A false = wiGameWith law A true := rfl
    rw [this, PMF.tvDist_self] at hadv
    have := wiError_nonneg (M := M) δ A.choices.card
    simpa using hadv
  let ε : (Query k kN kS L → Out k e) → ℝ := fun h => A.choices.sup' hne fun c =>
    2 * (Fintype.card M.Pos * SPBCS.leafDist h) + F h c
  have hε0 : ∀ h, 0 ≤ ε h := fun h => by
    obtain ⟨c, hc⟩ := hne
    refine le_trans ?_ (Finset.le_sup' _ hc)
    have := SPBCS.leafDist_nonneg (k := k) (kN := kN) (kS := kS) (L := L) (e := e) h
    have := hF0 h c
    positivity
  have hgame := close_wiGameWith law A hε0 fun h c hc =>
    (hlaw h c hc).trans (Finset.le_sup' (fun c =>
      2 * (Fintype.card M.Pos * SPBCS.leafDist h) + F h c) hc)
  have hE := expect_sup'_errors_le_of hne F (hF hne)
  calc wiAdvantageWith law A D ≤ Q * 𝔼[h ← (Query k kN kS L → Out k e) : ε h] :=
        hadv.trans hgame
    _ ≤ Q * M.wiError δ A.choices.card := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)

/-! ### The prover's answers at a fixed write function -/

section WriteCongr

variable (G : Internal.GrindSearch M) (prv : CausalProver (withGrindingP P γ) t X) (x : X)
  (σ : FiatShamirSalt kS)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The answers read the write functions only at the oracle they answer.** -/
theorem answersW_const (wrOf : (Query k kN kS L → Out k e) → M.WriteFn)
    (h : Query k kN kS L → Out k e) :
    answersW G prv x σ wrOf h = answersW G prv x σ (fun _ => wrOf h) h := by
  unfold answersW
  exact ansList_congr_fun (strategy G prv x σ wrOf) h (q' := strategy G prv x σ fun _ => wrOf h)
    (fun _ _ => rfl) _

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The answers at a fixed write function read the oracle only on the salt's slice.** -/
theorem answersW_congr_slice (wr : M.WriteFn) {h h' : Query k kN kS L → Out k e}
    (hh : ∀ q, M.querySalt q = some σ → h q = h' q) :
    answersW G prv x σ (fun _ => wr) h = answersW G prv x σ (fun _ => wr) h' := by
  unfold answersW
  exact ansList_congr_oracle _ _ (Dom := fun a => M.querySalt a = some σ)
    (fun i _ l => querySalt_strategy G prv x σ _ i l _) (fun _ _ => rfl) hh

end WriteCongr

/-! ### The prover at given leaf digests -/

section Digests

variable (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
  (prv : CausalProver (withGrindingP P γ) t X) (x : X) (σ : FiatShamirSalt kS)
  (h : Query k kN kS L → Out k e)

/-- The answers of the prover at the leaf digests `d`, with the writes at the roots over `d`. -/
noncomputable def ansD (d : M.Pos → Digest k) : List (Out k e) :=
  answersW G prv x σ (fun _ => writeD E h d) h

/-- The challenges of the prover at the leaf digests `d`. -/
noncomputable def chD (d : M.Pos → Digest k) : Chs (withGrindingP P γ) t :=
  chOfW G (ansD G E prv x σ h d)

/-- The counters the search of the prover takes at the leaf digests `d`. -/
noncomputable def cntD (d : M.Pos → Digest k) : ChIdx (withGrindingP P γ) t → ℕ :=
  cntW G (ansD G E prv x σ h d)

/-- The column of position `q` at the leaf digests `d`: the column of its message at the
challenges `chD d`. -/
noncomputable def colD (d : M.Pos → Digest k) (q : M.Pos) : Bytes L :=
  (E q.leaf.label).cols q.pos.msg (prv.run x (chD G E prv x σ h d) q.leaf q.pos.msg.1) q.pos.tree
    q.pos.leaf

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The attempts at given leaf digests read the digests in global round order**: digest
vectors that agree at the positions before global round `m` give the same attempts up to global
round `m` (`attW_answersW_congr_of_le`). -/
theorem attW_ansD_congr {d d' : M.Pos → Digest k} {m : ℕ}
    (hd : ∀ q : M.Pos, q.gIdx < m → d q = d' q) (c : ChIdx (withGrindingP P γ) t)
    (hc : SPBCS.gIdx c ≤ m) :
    M.attW (ansD G E prv x σ h d) c = M.attW (ansD G E prv x σ h d') c :=
  attW_answersW_congr_of_le G prv prv x σ _ _ h (fun p i hi _ => by
    rw [SPBCS.writeD_congr_digests E h hd p i hi]) c hc

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The challenges at given leaf digests read the digests in global round order**
(`attW_ansD_congr`). -/
theorem chD_congr {d d' : M.Pos → Digest k} {m : ℕ} (hd : ∀ q : M.Pos, q.gIdx < m → d q = d' q)
    (c : ChIdx (withGrindingP P γ) t) (hc : SPBCS.gIdx c ≤ m) :
    chD G E prv x σ h d c = chD G E prv x σ h d' c :=
  chOfW_congr G (attW_ansD_congr G E prv x σ h hd c hc)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **A column reads only the digests of earlier global rounds**: the column of position `q` at
the leaf digests `d` depends only on the digests of positions whose global round is below that of
`q`. Its message reads only the challenges before it (`CausalProver.run_message_congr`), and those
read only the digests of earlier rounds (`chD_congr`). -/
theorem rankCausal_colD : PMF.RankCausal SPBCS.Pos.gIdx (colD G E prv x σ h) :=
  fun d d' q hd => by
  unfold colD
  rw [CausalProver.run_message_congr prv x q.leaf q.pos.msg (fun c hc => ?_) fun j hj => ?_]
  · refine chD_congr G E prv x σ h hd c ?_
    have h1 := Leaf.Before.off_add_le n hc
    have h2 := c.idx.1.2
    unfold SPBCS.gIdx SPBCS.Pos.gIdx
    omega
  · refine chD_congr G E prv x σ h hd _ ?_
    have : j.1.1 < q.pos.msg.1.1 := hj
    unfold SPBCS.gIdx SPBCS.Pos.gIdx
    simp only
    omega

omit [∀ j i, Nonempty ((P j).Challenge i)] in
include G in
/-- **The write at given leaf digests carries the nonce** (`Internal.GrindSearch.nonce_msg`): the message
read back from it and the honest views of any message is that message
(`ComponentModel.Encoder.msg_write`). -/
theorem writeD_writesNonce (d : M.Pos → Digest k) : WritesNonce (writeD E h d) := by
  classical
  intro p i m m' he
  let ν : M.Pos → MerkleSalt kN := fun _ => Classical.arbitrary _
  have hmsg : ∀ m₀, (M.comp p.label).msg i (writeD E h d p i m₀) (honestViews E ν p i m₀) = m₀ :=
    fun m₀ => (E p.label).msg_write _ _ _ _ fun τ j =>
      ⟨ν ⟨p, ⟨i, τ, j⟩⟩, by simp [honestViews, leafFn_val]⟩
  have h1 := hmsg m
  rw [he] at h1
  have hs := G.nonce_msg p.label i (writeD E h d p i m') (honestViews E ν p i m)
    (honestViews E ν p i m')
  rwa [h1, hmsg m'] at hs

end Digests

/-! ### The honest prover factors through its leaf digests -/

section Factor

variable (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
  (prv : CausalProver (withGrindingP P γ) t X) (x : X) (ν : M.Pos → MerkleSalt kN)
  (σ : FiatShamirSalt kS) (h : Query k kN kS L → Out k e)

/-- **The honest leaf digests**: the digest of the Merkle salt `ν q` and the column of position `q`
of the run at the honest challenges. -/
noncomputable def honestD (q : M.Pos) : Digest k :=
  MerkleTree.leafDigest h ⟨ν q, (E q.leaf.label).cols q.pos.msg
    (prv.run x (honestCh G prv x σ E ν h) q.leaf q.pos.msg.1) q.pos.tree q.pos.leaf⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- At the honest challenges, the digests of the leaves of the run are the honest leaf
digests. -/
theorem leafDigest_leafFn_run (p : t.Leaf) (i : (withGrindingP P γ p.label).MessageIdx)
    (τ : Fin ((M.comp p.label).nTrees i)) (j : ℕ) :
    MerkleTree.leafDigest h
        (SPBCS.leafFn E ν p i (prv.run x (honestCh G prv x σ E ν h) p i.1) τ j) =
      M.leafDigestsOf h (honestD G E prv x ν σ h) p i τ j := by
  unfold SPBCS.leafFn SPBCS.leafDigestsOf honestD
  split_ifs <;> rfl

variable {E}

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **At the honest challenges, the honest write is the write at the honest leaf digests**, at
every counter vector `J`: the columns ignore the nonce (`hc`). -/
theorem honestWrite_eq_writeD (hc : ColsIgnoreNonce E) (J : ChIdx (withGrindingP P γ) t → ℕ)
    (p : t.Leaf) (i : (withGrindingP P γ p.label).MessageIdx) :
    SPBCS.honestWrite E ν h p i (M.honestMsg prv x (honestCh G prv x σ E ν h) J p i) =
      writeD E h (honestD G E prv x ν σ h) p i
        (M.honestMsg prv x (honestCh G prv x σ E ν h) J p i) := by
  unfold SPBCS.honestWrite writeD SPBCS.rootsOf
  congr 1
  funext τ
  unfold MerkleTree.root MerkleTree.treeDigest
  congr 1
  funext j
  rw [leafFn_honestMsg hc]
  exact leafDigest_leafFn_run G E prv x ν σ h p i τ j

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The attempts at the honest leaf digests are the honest attempts**: the writes agree at
every message of the run at the honest challenges (`honestWrite_eq_writeD`,
`attW_answersW_congr_of_le`). -/
theorem attW_ansD_honestD (hc : ColsIgnoreNonce E) (c : ChIdx (withGrindingP P γ) t) :
    M.attW (ansD G E prv x σ h (honestD G E prv x ν σ h)) c =
      M.attW (answers G prv x σ E ν h) c := by
  have hans : answers G prv x σ E ν h =
      answersW G prv x σ (fun _ => SPBCS.honestWrite E ν h) h :=
    answersW_const G prv x σ _ h
  rw [hans]
  refine (attW_answersW_congr_of_le G prv prv x σ _ _ h (m := t.size n) (fun p i _ J => ?_) c
    (SPBCS.gIdx_lt_size c).le).symm
  rw [← hans]
  exact honestWrite_eq_writeD G prv x ν σ h hc J p i

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The challenges at the honest leaf digests are the honest challenges**
(`attW_ansD_honestD`). -/
theorem chD_honestD (hc : ColsIgnoreNonce E) :
    chD G E prv x σ h (honestD G E prv x ν σ h) = honestCh G prv x σ E ν h :=
  funext fun c => chOfW_congr G (attW_ansD_honestD G prv x ν σ h hc c)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The counters at the honest leaf digests are the honest counters**
(`attW_ansD_honestD`). -/
theorem cntD_honestD (hc : ColsIgnoreNonce E) :
    cntD G E prv x σ h (honestD G E prv x ν σ h) = honestCnt G prv x σ E ν h :=
  funext fun c => cntW_congr G (attW_ansD_honestD G prv x ν σ h hc c)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The honest leaf digests solve the leaf equations**: the digest of position `q` is that of
its Merkle salt and its column at the honest leaf digests (`chD_honestD`). -/
theorem honestD_eq (hc : ColsIgnoreNonce E) (q : M.Pos) :
    honestD G E prv x ν σ h q = SPBCS.digestOf h
      (SPBCS.leafEnc (colD G E prv x σ h (honestD G E prv x ν σ h) q) (ν q)) := by
  rw [colD, chD_honestD G prv x ν σ h hc]
  rfl

end Factor

/-! ### The honest proof read from its search run -/

section Observation

variable {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr (withGrindingP P γ) t → Bool}
  (G : Internal.GrindSearch M) (Qs : ∀ x, M.IOPQueries V x) (h : Query k kN kS L → Out k e) (x : X)
  (σ : FiatShamirSalt kS)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The honest spBCS prover is read from its search run**: the honest proof is `proofTr` of the
search run (`searchRun`) at the honest challenges and counters, at the honest leaf digests
(`honestD`) and the Merkle salts `ν`. -/
theorem prove_eq_proofTr (hc : ColsIgnoreNonce E) (prv : CausalProver (withGrindingP P γ) t X)
    (ν : M.Pos → MerkleSalt kN) :
    Internal.prove G prv x σ E ν h (Qs x) =
      proofTr E Qs h x σ (honestD G E prv x ν σ h) (honestCh G prv x σ E ν h)
        (M.searchRun prv x (honestCh G prv x σ E ν h) (honestCnt G prv x σ E ν h)) ν := by
  set ρ := honestCh G prv x σ E ν h with hρ
  set J := honestCnt G prv x σ E ν h with hJ
  have hwrites : (Internal.prove G prv x σ E ν h (Qs x)).writes =
      skeletonTr E h (honestD G E prv x ν σ h) (M.searchRun prv x ρ J) := by
    funext p i
    change SPBCS.honestWrite E ν h p i (M.honestMsg prv x ρ J p i) =
      (E p.label).write i (M.searchRun prv x ρ J p i.1) (M.rootsOf h (honestD G E prv x ν σ h) p i)
    rw [M.searchRun_message]
    exact honestWrite_eq_writeD G prv x ν σ h hc J p i
  have hpos : honestPos G prv x σ E ν h (Qs x) =
      posTr E Qs h x σ (honestD G E prv x ν σ h) ρ (M.searchRun prv x ρ J) := by
    unfold honestPos posTr
    rw [← chains_prove G prv x σ E ν h (Qs x), hwrites]
  have hleaves : honestLeaves G prv x σ E ν h (Qs x) =
      (posTr E Qs h x σ (honestD G E prv x ν σ h) ρ (M.searchRun prv x ρ J)).map
        (leafTr E (M.searchRun prv x ρ J) ν) := by
    unfold honestLeaves
    rw [hpos]
    exact List.map_congr_left fun q _ => by
      rw [SPBCS.leafFn_val, leafTr, M.searchRun_message]
      rfl
  unfold Internal.prove proofTr
  congr 1
  funext τ
  unfold MerkleFormat.path MerkleTree.treeDigest
  rw [hleaves, hpos]
  congr 1
  funext j
  congr 1
  funext j'
  rw [honestMessage, leafFn_honestMsg hc]
  exact leafDigest_leafFn_run G E prv x ν σ h _ τ.tree.msg τ.tree.tree j'

end Observation

/-! ### One proof query at a fixed oracle and salt -/

section OneProof

variable {V : X → FullTr (withGrindingP P γ) t → Bool}
variable (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
  (Qs : ∀ x, M.IOPQueries V x) (h : Query k kN kS L → Out k e) (x : X) (σ : FiatShamirSalt kS)
  {R : Type} [Fintype R] [Nonempty R]

/-- The real law of the spBCS proof at the salt `σ`: causal prover coins and Merkle salts
uniform. -/
noncomputable def realLaw (prv : R → CausalProver (withGrindingP P γ) t X) : PMF M.NIProof :=
  (PMF.uniformOfFintype R).bind fun r =>
    (PMF.uniformOfFintype (M.Pos → MerkleSalt kN)).map fun ν => Internal.prove G (prv r) x σ E ν h (Qs x)

/-- The ideal law of the spBCS proof at the salt `σ`: causal prover coins and leaf digests
uniform, Merkle salts drawn from the preimages of the digests at the columns of the run at the
challenges derived from them (`colD`), and the proof read from the search run at those challenges
and counters (`proofTr`). -/
noncomputable def idealLaw (prv : R → CausalProver (withGrindingP P γ) t X) : PMF M.NIProof :=
  (PMF.uniformOfFintype (R × (M.Pos → Digest k))).bind fun c =>
    (merkleSaltLaw h (colD G E (prv c.1) x σ h c.2) c.2).map
      (proofTr E Qs h x σ c.2 (chD G E (prv c.1) x σ h c.2)
        (M.searchRun (prv c.1) x (chD G E (prv c.1) x σ h c.2) (cntD G E (prv c.1) x σ h c.2)))

omit [∀ j i, Nonempty ((P j).Challenge i)] in
variable {E} in
/-- **Leaf equivocation for the spBCS proof**: the real and the ideal law are within
`|Pos| · leafDist h` in total variation. The honest proof is a function of its (Merkle salt,
digest) pairs (`prove_eq_proofTr`), and the pairs are replaced tree by tree in global round order
(`tvDist_leafPairs_causal_le`, with `rankCausal_colD`). -/
theorem close_realLaw_idealLaw (hc : ColsIgnoreNonce E)
    (prv : R → CausalProver (withGrindingP P γ) t X) :
    realLaw G E Qs h x σ prv ≈[Fintype.card M.Pos * SPBCS.leafDist h]
      idealLaw G E Qs h x σ prv := by
  classical
  let Ψ : R → (M.Pos → MerkleSalt kN) × (M.Pos → Digest k) → M.NIProof := fun r a =>
    proofTr E Qs h x σ a.2 (chD G E (prv r) x σ h a.2)
      (M.searchRun (prv r) x (chD G E (prv r) x σ h a.2) (cntD G E (prv r) x σ h a.2)) a.1
  let realPair : R → PMF ((M.Pos → MerkleSalt kN) × (M.Pos → Digest k)) := fun r =>
    (PMF.uniformOfFintype (M.Pos → MerkleSalt kN)).map fun ν =>
      (ν, honestD G E (prv r) x ν σ h)
  let idealPair : R → PMF ((M.Pos → MerkleSalt kN) × (M.Pos → Digest k)) := fun r =>
    (PMF.uniformOfFintype (M.Pos → Digest k)).bind fun d =>
      (merkleSaltLaw h (colD G E (prv r) x σ h d) d).map fun ν => (ν, d)
  have hreal : realLaw G E Qs h x σ prv =
      (PMF.uniformOfFintype R).bind fun r => (realPair r).map (Ψ r) := by
    unfold realLaw
    congr 1
    funext r
    rw [PMF.map_comp]
    congr 1
    funext ν
    simp only [Function.comp_apply, Ψ]
    rw [chD_honestD G (prv r) x ν σ h hc, cntD_honestD G (prv r) x ν σ h hc]
    exact prove_eq_proofTr G Qs h x σ hc (prv r) ν
  have hideal : idealLaw G E Qs h x σ prv =
      (PMF.uniformOfFintype R).bind fun r => (idealPair r).map (Ψ r) := by
    unfold idealLaw
    rw [PMF.uniformOfFintype_prod_eq_bind, PMF.bind_bind]
    congr 1
    funext r
    rw [PMF.bind_map, PMF.map_bind]
    congr 1
    funext d
    rw [PMF.map_comp]
    rfl
  have hdist : ∀ r, PMF.tvDist (realPair r) (idealPair r) ≤
      Fintype.card M.Pos * SPBCS.leafDist h := fun r =>
    tvDist_leafPairs_causal_le (SPBCS.digestOf h) SPBCS.leafEnc SPBCS.Pos.gIdx
      (rankCausal_colD G E (prv r) x σ h) (fun ν q => honestD_eq G (prv r) x ν σ h hc q) fun c =>
        Finset.le_sup' (fun c : Bytes L =>
          PMF.tvDist (digestLaw (SPBCS.digestOf h) (SPBCS.leafEnc c))
            (PMF.uniformOfFintype (Digest k))) (Finset.mem_univ c)
  rw [hreal, hideal]
  refine (PMF.tvDist_bind_left_le _ _ _).trans ?_
  calc ∑ r, (PMF.uniformOfFintype R r).toReal *
        PMF.tvDist ((realPair r).map (Ψ r)) ((idealPair r).map (Ψ r))
      ≤ ∑ r, (PMF.uniformOfFintype R r).toReal * (Fintype.card M.Pos * SPBCS.leafDist h) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          ((PMF.tvDist_map_le _ _ _).trans (hdist r)) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

end OneProof

/-! ### Two witnesses in the ideal law: the fixed-point laws over the attempts -/

section Coupling

variable (G : Internal.GrindSearch M) {E : (j : ι) → (M.comp j).Encoder}
  {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
  {MV₀ : CausalViews P t} (Rv : M.Reveal E Qs (MV₀.withGrinding γ))
  (h : Query k kN kS L → Out k e) (x : X) (σ : FiatShamirSalt kS) {R : Type} [Fintype R]
  [Nonempty R]

variable (M) in
/-- **The compiled view read off a view without grinding**: the view `v` with what grinding adds
to the challenges `ρ` (`CausalView.withGrinding`, `Chs.extrasOf`), the nonces of the counters `J`
set (`CausalView.setNonces`). -/
def joinView (v : CausalView MV₀) (ρ : Chs (withGrindingP P γ) t)
    (J : ChIdx (withGrindingP P γ) t → ℕ) : CausalView (MV₀.withGrinding γ) :=
  (v.withGrinding (Chs.extrasOf ρ)).setNonces (M.nonceCounter J)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The compiled view of the search run of a prover with grinding** is read off the view of the
run of the prover without grinding at the challenges without grinding (`view_searchRun`,
`view_withGrinding_run`). -/
theorem view_searchRun_joinView (prv₀ : CausalProver P t X) (ρ : Chs (withGrindingP P γ) t)
    (J : ChIdx (withGrindingP P γ) t → ℕ) :
    (MV₀.withGrinding γ).view (M.searchRun (prv₀.withGrinding γ) x ρ J) =
      M.joinView (MV₀.view (prv₀.run x ρ.dropGrinding)) ρ J := by
  have hrun := MV₀.view_withGrinding_run prv₀ x ρ.dropGrinding (Chs.extrasOf ρ)
  rw [Chs.attach_dropGrinding_extrasOf] at hrun
  rw [M.view_searchRun, hrun]
  rfl

variable (E) in
/-- **The attempts of the prover `prv₀ r` with grinding at the leaf digests `d`**, for
`c = (r, d)` (`attsW`). -/
noncomputable def fsD (prv₀ : R → CausalProver P t X) (c : R × (M.Pos → Digest k)) :
    M.Att → Out k e :=
  M.attsW (ansD G E ((prv₀ c.1).withGrinding γ) x σ h c.2)

variable (MV₀ E) in
/-- **The attempts `s` are self-consistent for the revealed data `od`** at the oracle `h`: some
prover without grinding with the view `od.1` at the challenges of `s` without grinding has, with
grinding and at the leaf digests `od.2`, the attempts `s`. -/
def Consistent (s : M.Att → Out k e) (od : CausalView MV₀ × (M.Pos → Digest k)) : Prop :=
  ∃ A₀ : CausalProver P t X,
    MV₀.view (A₀.run x (M.chOfStreams (attStreams G s)).dropGrinding) = od.1 ∧
      M.attsW (ansD G E (A₀.withGrinding γ) x σ h od.2) = s

omit [Fintype R] [Nonempty R] [∀ j i, Nonempty ((P j).Challenge i)] in
include Rv in
/-- **The attempts are the self-consistent ones**: the attempts of `prv₀ c.1` at the leaf digests
`c.2` are `s` exactly when `s` is self-consistent for what the ideal proof reveals at the
challenges of `s`. Two provers with the same view have the same compiled views of their search
runs (`view_searchRun_joinView`), so the same writes (`Reveal.write_congr`), so the same attempts
(`attsW_answersW_congr`). -/
theorem fsD_eq_iff (prv₀ : R → CausalProver P t X) (c : R × (M.Pos → Digest k))
    (s : M.Att → Out k e) :
    fsD G E h x σ prv₀ c = s ↔
      Consistent G E MV₀ h x σ s
        (obsD MV₀ x prv₀ c (M.chOfStreams (attStreams G s)).dropGrinding) := by
  constructor
  · exact fun hs => ⟨prv₀ c.1, rfl, hs⟩
  · rintro ⟨A₀, hv, hs⟩
    change MV₀.view (A₀.run x _) = MV₀.view ((prv₀ c.1).run x _) at hv
    change M.attsW (ansD G E (A₀.withGrinding γ) x σ h c.2) = s at hs
    rw [← hs]
    unfold fsD ansD
    symm
    refine attsW_answersW_congr G _ _ x σ _ _ h fun p i J => ?_
    have hch : chOfW G (answersW G (A₀.withGrinding γ) x σ (fun _ => writeD E h c.2) h) =
        M.chOfStreams (attStreams G s) := by
      rw [chOfW_eq_chOfStreams G]
      exact congrArg (fun s => M.chOfStreams (attStreams G s)) hs
    rw [hch, ← M.searchRun_message (A₀.withGrinding γ) x, ← M.searchRun_message]
    unfold writeD
    refine Rv.write_congr x (M.chOfStreams (attStreams G s)) ?_ p i _
    rw [view_searchRun_joinView x, view_searchRun_joinView x, hv]

variable (MV₀ E) in
/-- **The fixed-point law** of the ideal spBCS proof at the salt `σ`: causal prover coins and
leaf digests uniform, what the proof reveals at the challenges of its attempts, with the
attempts. -/
noncomputable def fpLaw (prv₀ : R → CausalProver P t X) :
    PMF ((CausalView MV₀ × (M.Pos → Digest k)) × (M.Att → Out k e)) :=
  (PMF.uniformOfFintype (R × (M.Pos → Digest k))).map fun c =>
    (obsD MV₀ x prv₀ c (M.chOfStreams (attStreams G (fsD G E h x σ prv₀ c))).dropGrinding,
      fsD G E h x σ prv₀ c)

variable (E Qs) in
open Classical in
/-- **The spBCS proof given what it reveals and the attempts**: for a transcript with the
compiled view read off the revealed view (`joinView`) at the challenges and counters of the
attempts, Merkle salts from the preimages of the digests at its columns, then `proofTr` (the
fallback `π₀` is never reached on revealed data). -/
noncomputable def proofKernel (π₀ : M.NIProof)
    (a : (CausalView MV₀ × (M.Pos → Digest k)) × (M.Att → Out k e)) : PMF M.NIProof :=
  if hex : ∃ tr : FullTr (withGrindingP P γ) t,
      (MV₀.withGrinding γ).view tr = M.joinView a.1.1 (M.chOfStreams (attStreams G a.2)) (attCounters G a.2) ∧
        tr.challenges = M.chOfStreams (attStreams G a.2) then
    (merkleSaltLaw h (fun q => (E q.leaf.label).cols q.pos.msg
      ((Classical.choose hex) q.leaf q.pos.msg.1) q.pos.tree q.pos.leaf) a.1.2).map
      (proofTr E Qs h x σ a.1.2 (M.chOfStreams (attStreams G a.2)) (Classical.choose hex))
  else PMF.pure π₀

omit [∀ j i, Nonempty ((P j).Challenge i)] in
include Rv in
/-- **The kernel at a transcript with the revealed view**: the Merkle salts drawn at the columns
of any transcript with the compiled view read off the revealed view, then `proofTr` of it. The
opened columns are determined by the view (`Reveal.col_congr`), and the proof reads the Merkle
salts only there (`proofTr_congr_merkleSalt`). -/
theorem proofKernel_eq (π₀ : M.NIProof)
    (a : (CausalView MV₀ × (M.Pos → Digest k)) × (M.Att → Out k e))
    (tr : FullTr (withGrindingP P γ) t)
    (hv : (MV₀.withGrinding γ).view tr = M.joinView a.1.1 (M.chOfStreams (attStreams G a.2)) (attCounters G a.2))
    (hch : tr.challenges = M.chOfStreams (attStreams G a.2)) :
    proofKernel G E Qs h x σ π₀ a =
      (merkleSaltLaw h (fun q => (E q.leaf.label).cols q.pos.msg (tr q.leaf q.pos.msg.1)
        q.pos.tree q.pos.leaf) a.1.2).map
        (proofTr E Qs h x σ a.1.2 (M.chOfStreams (attStreams G a.2)) tr) := by
  classical
  have hex : ∃ tr' : FullTr (withGrindingP P γ) t,
      (MV₀.withGrinding γ).view tr' = M.joinView a.1.1 (M.chOfStreams (attStreams G a.2)) (attCounters G a.2) ∧
        tr'.challenges = M.chOfStreams (attStreams G a.2) := ⟨tr, hv, hch⟩
  have hc1 : (MV₀.withGrinding γ).view tr = (MV₀.withGrinding γ).view (Classical.choose hex) :=
    hv.trans (Classical.choose_spec hex).1.symm
  unfold proofKernel
  rw [dite_eq_left_of_eq_true (eq_true hex),
    show proofTr E Qs h x σ a.1.2 (M.chOfStreams (attStreams G a.2)) (Classical.choose hex) =
      proofTr E Qs h x σ a.1.2 (M.chOfStreams (attStreams G a.2)) tr from
    funext fun ν => (proofTr_congr h x σ Rv a.1.2 hch hc1 ν).symm]
  refine PMF.pi_map_eq_of_eqOn _ _
    (posTr E Qs h x σ a.1.2 (M.chOfStreams (attStreams G a.2)) tr).toFinset
    (fun q hq => ?_) _ fun ν ν' hν => proofTr_congr_merkleSalt E Qs h x σ _ _ _ fun q hq =>
      hν q (List.mem_toFinset.2 hq)
  show invert (SPBCS.digestOf h) (SPBCS.leafEnc ((E q.leaf.label).cols q.pos.msg
      ((Classical.choose hex) q.leaf q.pos.msg.1) q.pos.tree q.pos.leaf)) (a.1.2 q) =
    invert (SPBCS.digestOf h) (SPBCS.leafEnc ((E q.leaf.label).cols q.pos.msg
      (tr q.leaf q.pos.msg.1) q.pos.tree q.pos.leaf)) (a.1.2 q)
  rw [Rv.col_congr x (M.chains h ⟨σ, x⟩ (skeletonTr E h a.1.2 tr)) _ hch hc1 q
    (List.mem_toFinset.1 hq)]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
include Rv in
/-- **The ideal law through what the proof reveals**: the fixed-point law of the revealed data
and the attempts, followed by `proofKernel`. The challenges and counters of the attempts are those
at the digests (`chOfW_eq_chOfStreams`, `attCounters_attsW`), and the compiled view of the search
run is read off the revealed view (`view_searchRun_joinView`). -/
theorem idealLaw_eq_bind (hc : ColsIgnoreNonce E) (prv₀ : R → CausalProver P t X)
    (π₀ : M.NIProof) :
    idealLaw G E Qs h x σ (fun r => (prv₀ r).withGrinding γ) =
      (fpLaw G E MV₀ h x σ prv₀).bind (proofKernel G E Qs h x σ π₀) := by
  classical
  rw [fpLaw, PMF.bind_map, idealLaw]
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  have hρ : M.chOfStreams (attStreams G (fsD G E h x σ prv₀ c)) =
      chD G E ((prv₀ c.1).withGrinding γ) x σ h c.2 :=
    (chOfW_eq_chOfStreams G _).symm
  have hJ : attCounters G (fsD G E h x σ prv₀ c) =
      cntD G E ((prv₀ c.1).withGrinding γ) x σ h c.2 :=
    attCounters_attsW G _
  have hv : (MV₀.withGrinding γ).view (M.searchRun ((prv₀ c.1).withGrinding γ) x
      (chD G E ((prv₀ c.1).withGrinding γ) x σ h c.2)
      (cntD G E ((prv₀ c.1).withGrinding γ) x σ h c.2)) =
      M.joinView (obsD MV₀ x prv₀ c (M.chOfStreams (attStreams G
        (fsD G E h x σ prv₀ c))).dropGrinding).1
        (M.chOfStreams (attStreams G (fsD G E h x σ prv₀ c)))
        (attCounters G (fsD G E h x σ prv₀ c)) := by
    rw [hρ, hJ]
    exact view_searchRun_joinView x (prv₀ c.1) _ _
  have hch : (M.searchRun ((prv₀ c.1).withGrinding γ) x
      (chD G E ((prv₀ c.1).withGrinding γ) x σ h c.2)
      (cntD G E ((prv₀ c.1).withGrinding γ) x σ h c.2)).challenges =
      M.chOfStreams (attStreams G (fsD G E h x σ prv₀ c)) :=
    (M.challengesAre_searchRun _ x _ _).trans hρ.symm
  change _ = proofKernel G E Qs h x σ π₀ (obsD MV₀ x prv₀ c (M.chOfStreams (attStreams G
    (fsD G E h x σ prv₀ c))).dropGrinding, fsD G E h x σ prv₀ c)
  rw [proofKernel_eq G Rv h x σ π₀ (obsD MV₀ x prv₀ c (M.chOfStreams (attStreams G
    (fsD G E h x σ prv₀ c))).dropGrinding, fsD G E h x σ prv₀ c) _ hv hch, hρ]
  congr 2
  funext q
  rw [M.searchRun_message, cols_honestMsg hc]
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
include Rv in
/-- **The ideal laws are as close as their fixed-point laws**: the proof is a kernel applied to
what it reveals and its attempts (`idealLaw_eq_bind`). -/
theorem close_idealLaw (hc : ColsIgnoreNonce E) (prv₀ prv₀' : R → CausalProver P t X) :
    idealLaw G E Qs h x σ (fun r => (prv₀ r).withGrinding γ) ≈[PMF.tvDist
      (fpLaw G E MV₀ h x σ prv₀) (fpLaw G E MV₀ h x σ prv₀')]
      idealLaw G E Qs h x σ (fun r => (prv₀' r).withGrinding γ) := by
  classical
  let π₀ : M.NIProof := Internal.prove G ((prv₀ (Classical.arbitrary R)).withGrinding γ) x σ E
    (fun _ => Classical.arbitrary _) h (Qs x)
  rw [idealLaw_eq_bind G Rv h x σ hc prv₀ π₀, idealLaw_eq_bind G Rv h x σ hc prv₀' π₀]
  exact PMF.tvDist_bind_right_le _ _ _

end Coupling

/-! ### One proof query at a fixed oracle -/

section Request

variable (G : Internal.GrindSearch M) {E : (j : ι) → (M.comp j).Encoder}
  {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
variable (MV₀ : CausalViews P t) (h : Query k kN kS L → Out k e) (x : X)
  {R : Type} [Fintype R] [Nonempty R]

variable (E) in
/-- **The fixed-point distance** of two prover families at the oracle `h`: the average over
uniform salts of the distance between their fixed-point laws (`fpLaw`). -/
noncomputable def fpDist (prv₀ prv₀' : R → CausalProver P t X) : ℝ :=
  𝔼 σ : FiatShamirSalt kS, PMF.tvDist (fpLaw G E MV₀ h x σ prv₀) (fpLaw G E MV₀ h x σ prv₀')

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem fpDist_nonneg (prv₀ prv₀' : R → CausalProver P t X) :
    0 ≤ fpDist G E MV₀ h x prv₀ prv₀' :=
  Finset.expect_nonneg fun _ _ => PMF.tvDist_nonneg _ _

variable (E Qs) in
/-- The law of the spBCS proof at the oracle `h` for the prover family `prv` (coins uniform):
salt, causal prover coins and Merkle salts uniform. -/
noncomputable def proofLaw (prv : R → CausalProver (withGrindingP P γ) t X) : PMF M.NIProof :=
  (PMF.uniformOfFintype (FiatShamirSalt kS × R × (M.Pos → MerkleSalt kN))).map fun c =>
    Internal.prove G (prv c.2.1) x c.1 E c.2.2 h (Qs x)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem proofLaw_eq_bind (prv : R → CausalProver (withGrindingP P γ) t X) :
    proofLaw G E Qs h x prv =
      (PMF.uniformOfFintype (FiatShamirSalt kS)).bind fun σ => realLaw G E Qs h x σ prv := by
  unfold proofLaw realLaw
  rw [PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun σ => ?_)
  rw [PMF.map_comp, PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [PMF.map_comp]
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
variable {MV₀} in
/-- **One spBCS proof query at a fixed oracle**: the laws of the proofs of two prover families
with grinding are within `2 · |Pos| · leafDist h` plus their fixed-point distance (`fpDist`). -/
theorem close_proofLaw (Rv : M.Reveal E Qs (MV₀.withGrinding γ)) (hc : ColsIgnoreNonce E)
    (prv₀ prv₀' : R → CausalProver P t X) :
    proofLaw G E Qs h x (fun r => (prv₀ r).withGrinding γ) ≈[2 * (Fintype.card M.Pos *
      SPBCS.leafDist h) + fpDist G E MV₀ h x prv₀ prv₀']
      proofLaw G E Qs h x (fun r => (prv₀' r).withGrinding γ) := by
  rw [proofLaw_eq_bind, proofLaw_eq_bind]
  set a := Fintype.card M.Pos * SPBCS.leafDist h
  set β : FiatShamirSalt kS → ℝ := fun σ =>
    PMF.tvDist (fpLaw G E MV₀ h x σ prv₀) (fpLaw G E MV₀ h x σ prv₀')
  have hstep : ∀ σ, PMF.tvDist (realLaw G E Qs h x σ (fun r => (prv₀ r).withGrinding γ))
      (realLaw G E Qs h x σ (fun r => (prv₀' r).withGrinding γ)) ≤ 2 * a + β σ := fun σ => by
    have h₁ := close_realLaw_idealLaw G Qs h x σ hc (fun r => (prv₀ r).withGrinding γ)
    have h₂ := close_idealLaw G Rv h x σ hc prv₀ prv₀'
    have h₃ := close_realLaw_idealLaw G Qs h x σ hc (fun r => (prv₀' r).withGrinding γ)
    rw [PMF.tvDist_comm] at h₃
    linarith [PMF.tvDist_triangle (realLaw G E Qs h x σ (fun r => (prv₀ r).withGrinding γ))
      (idealLaw G E Qs h x σ (fun r => (prv₀ r).withGrinding γ))
      (realLaw G E Qs h x σ (fun r => (prv₀' r).withGrinding γ)),
      PMF.tvDist_triangle (idealLaw G E Qs h x σ (fun r => (prv₀ r).withGrinding γ))
      (idealLaw G E Qs h x σ (fun r => (prv₀' r).withGrinding γ))
      (realLaw G E Qs h x σ (fun r => (prv₀' r).withGrinding γ))]
  refine (PMF.tvDist_bind_left_le _ _ _).trans ?_
  calc ∑ σ, (PMF.uniformOfFintype (FiatShamirSalt kS) σ).toReal *
        PMF.tvDist (realLaw G E Qs h x σ (fun r => (prv₀ r).withGrinding γ))
          (realLaw G E Qs h x σ (fun r => (prv₀' r).withGrinding γ))
      ≤ ∑ σ, (PMF.uniformOfFintype (FiatShamirSalt kS) σ).toReal * (2 * a + β σ) :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hstep σ) ENNReal.toReal_nonneg
    _ = 2 * a + 𝔼 σ : FiatShamirSalt kS, β σ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul,
          PMF.toReal_uniformOfFintype_apply, Fintype.expect_eq_sum_div_card, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun σ _ => by rw [inv_mul_eq_div]

end Request

/-! ### The salt bound -/

section Salt

variable {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr (withGrindingP P γ) t → Bool}
  {Qs : ∀ x, M.IOPQueries V x}
variable (G : Internal.GrindSearch M) (x : X) (σ : FiatShamirSalt kS) {R : Type} [Fintype R] [Nonempty R]

omit [Fintype R] [Nonempty R] [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Locality of the attempts**: the attempts at the salt `σ` read the oracle only at the queries
labeled `σ` and at the salt-free ones. -/
theorem fsD_congr (prv₀ : R → CausalProver P t X) {h h' : Query k kN kS L → Out k e}
    (hh : ∀ q, M.querySalt q = some σ ∨ M.querySalt q = none → h q = h' q)
    (c : R × (M.Pos → Digest k)) : fsD G E h x σ prv₀ c = fsD G E h' x σ prv₀ c := by
  unfold fsD ansD
  rw [SPBCS.writeD_congr_leaf_node E
    (fun a b => hh _ (Or.inr (M.querySalt_of_not_isChainQuery (q := .leaf a b) id)))
    (fun l r => hh _ (Or.inr (M.querySalt_of_not_isChainQuery (q := .node l r) id))) c.2,
    answersW_congr_slice G _ x σ _ fun q hq => hh q (Or.inl hq)]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The attempts over one salt's slice are dominated by uniform ones**: for any values `f` off
the slice of `σ`, the probability over the slice that the attempts at `σ` fall in `B` is at most
`Pr[B] + keyCollisionBound` (`prob_attsW_answersW_mem_le`; the roots read only salt-free queries,
so they are fixed). -/
theorem prob_attsW_ansD_mem_le (prv : CausalProver (withGrindingP P γ) t X)
    (B : Set (M.Att → Out k e)) (f : Query k kN kS L → Out k e) (d : M.Pos → Digest k) :
    Pr[g ← (Query k kN kS L → Out k e) :
        M.attsW (ansD G E prv x σ (fun q => if M.querySalt q = some σ then g q else f q) d) ∈ B] ≤
      Pr[s ← (M.Att → Out k e) : s ∈ B] + M.keyCollisionBound := by
  classical
  have heq : ∀ g : Query k kN kS L → Out k e,
      ansD G E prv x σ (fun q => if M.querySalt q = some σ then g q else f q) d =
        answersW G prv x σ (fun _ => writeD E f d) g := fun g => by
    unfold ansD
    rw [show (fun q => if M.querySalt q = some σ then g q else f q) =
      replaceSlice M.querySalt σ f g from rfl,
      SPBCS.writeD_congr_leaf_node (h := replaceSlice M.querySalt σ f g) (h' := f) E
        (fun a b => rfl) (fun l r => rfl) d]
    exact answersW_congr_slice G prv x σ _ fun q hq => by simp [replaceSlice, hq]
  simp_rw [heq]
  exact prob_attsW_answersW_mem_le G prv x σ (writeLaws_const (writeD_writesNonce G E f d)) B

/-- **The mean over one salt's slice of the fixed-point distance**: for any values `f` off the
slice of `σ`, the average over the slice of the distance between the fixed-point laws of two
prover families at `σ` is at most the average over uniform challenges of the distance between
their view laws, plus `overrun + keyCollisionBound`. The fixed point is over the attempts
(`expect_tvDist_map_fixedPoint_le`, `prob_attsW_ansD_mem_le`), and the challenges without grinding
of uniform attempts are uniform up to the overrun (`expect_dropGrinding_chOfStreams_le`). -/
theorem expect_tvDist_fpLaw_le {MV₀ : CausalViews P t}
    (Rv : M.Reveal E Qs (MV₀.withGrinding γ)) (prv₀ prv₀' : R → CausalProver P t X)
    (f : Query k kN kS L → Out k e) :
    𝔼 g : Query k kN kS L → Out k e,
        PMF.tvDist (fpLaw G E MV₀ (fun q => if M.querySalt q = some σ then g q else f q) x σ prv₀)
          (fpLaw G E MV₀ (fun q => if M.querySalt q = some σ then g q else f q) x σ prv₀') ≤
      𝔼 ρ : Chs P t, PMF.tvDist (obsLaw MV₀ x prv₀ ρ) (obsLaw MV₀ x prv₀' ρ) +
        M.overrun.toReal + M.keyCollisionBound.toReal := by
  have hη : M.keyCollisionBound ≠ ⊤ := SPBCS.keyCollision_ne_top _ k
  have h := expect_tvDist_map_fixedPoint_le (G := Query k kN kS L → Out k e)
    (Cn := R × (M.Pos → Digest k)) (C := M.Att → Out k e)
    (O := CausalView MV₀ × (M.Pos → Digest k))
    (fun c s => obsD MV₀ x prv₀ c (M.chOfStreams (attStreams G s)).dropGrinding)
    (fun c s => obsD MV₀ x prv₀' c (M.chOfStreams (attStreams G s)).dropGrinding)
    (fun g => fsD G E (fun q => if M.querySalt q = some σ then g q else f q) x σ prv₀)
    (fun g => fsD G E (fun q => if M.querySalt q = some σ then g q else f q) x σ prv₀')
    (fun g => Consistent G E MV₀ (fun q => if M.querySalt q = some σ then g q else f q) x σ)
    (fun g c s => fsD_eq_iff G Rv _ x σ prv₀ c s) (fun g c s => fsD_eq_iff G Rv _ x σ prv₀' c s)
    hη fun c B => prob_attsW_ansD_mem_le G x σ _ B f c.2
  refine h.trans ?_
  have hobs : 𝔼 s : M.Att → Out k e,
      PMF.tvDist ((PMF.uniformOfFintype (R × (M.Pos → Digest k))).map
          (obsD MV₀ x prv₀ · (M.chOfStreams (attStreams G s)).dropGrinding))
        ((PMF.uniformOfFintype (R × (M.Pos → Digest k))).map
          (obsD MV₀ x prv₀' · (M.chOfStreams (attStreams G s)).dropGrinding)) ≤
      𝔼 s : M.Att → Out k e, PMF.tvDist (obsLaw MV₀ x prv₀
          (M.chOfStreams (attStreams G s)).dropGrinding)
        (obsLaw MV₀ x prv₀' (M.chOfStreams (attStreams G s)).dropGrinding) :=
    Finset.expect_le_expect fun s _ => tvDist_obsD_le MV₀ x prv₀ prv₀' _
  have hdrop := expect_dropGrinding_chOfStreams_le G
    (φ := fun ρ => PMF.tvDist (obsLaw MV₀ x prv₀ ρ) (obsLaw MV₀ x prv₀' ρ))
    (fun _ => PMF.tvDist_nonneg _ _) fun _ => PMF.tvDist_le_one _ _
  linarith

/-- **The salt bound of the spBCS compiler** (step 3). For finitely many choices `m` of a
statement and two prover families whose view laws are at average distance at most `β` over
uniform challenges, the expected maximum over the choices of the fixed-point distance is at most
`min 1 (β + overrun + keyCollisionBound) + √(log |C| / (2 · 2^(8k)))`: the salt slices of the
oracle are independent given its salt-free part (`expect_sup'_le_of_fibers`), and on each slice
the mean is bounded by `expect_tvDist_fpLaw_le`. -/
theorem expect_sup'_fpDist_le {MV₀ : CausalViews P t}
    (Rv : M.Reveal E Qs (MV₀.withGrinding γ)) {C : Type} [Fintype C] [Nonempty C] (xc : C → X)
    (pc pc' : C → R → CausalProver P t X) {β : ℝ}
    (hβ : ∀ m, 𝔼 ρ : Chs P t, PMF.tvDist (obsLaw MV₀ (xc m) (pc m) ρ)
      (obsLaw MV₀ (xc m) (pc' m) ρ) ≤ β) :
    𝔼[h ← (Query k kN kS L → Out k e) : Finset.univ.sup' Finset.univ_nonempty
        (fun m => fpDist G E MV₀ h (xc m) (pc m) (pc' m))] ≤
      min 1 (β + M.overrun.toReal + M.keyCollisionBound.toReal) +
        SPBCS.saltTerm kS (Fintype.card C) := by
  classical
  have hcard : (Fintype.card (FiatShamirSalt kS) : ℝ) = 2 ^ (8 * kS) := by
    rw [show Fintype.card (FiatShamirSalt kS) = 2 ^ (8 * kS) from Out.card_digest]
    push_cast
    ring
  have h := expect_sup'_le_of_fibers M.querySalt
    (fun m σ h => PMF.tvDist (fpLaw G E MV₀ h (xc m) σ (pc m)) (fpLaw G E MV₀ h (xc m) σ (pc' m)))
    (fun m σ h => ⟨PMF.tvDist_nonneg _ _, PMF.tvDist_le_one _ _⟩)
    (fun m σ h h' hh => by
      unfold fpLaw
      simp_rw [fsD_congr G (xc m) σ (pc m) hh, fsD_congr G (xc m) σ (pc' m) hh])
    (p := min 1 (β + M.overrun.toReal + M.keyCollisionBound.toReal))
    fun m σ f =>
      le_min ((Finset.expect_le_expect fun g _ => PMF.tvDist_le_one _ _).trans_eq
        (Fintype.expect_const _))
        ((expect_tvDist_fpLaw_le G (xc m) σ Rv (pc m) (pc' m) f).trans (by linarith [hβ m]))
  rwa [hcard] at h

end Salt

/-! ### Unconditional witness indistinguishability -/

variable (M) in
/-- **A distinguisher of the witness-indistinguishability game**: a predicate of the whole oracle
and the `Q` proofs. -/
abbrev WIDistinguisher (Q : ℕ) : Type := (Query k kN kS L → Out k e) → (Fin Q → M.NIProof) → Prop

section Game

variable (G : Internal.GrindSearch M) {E : (j : ι) → (M.comp j).Encoder}
  {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}

variable (E Qs) {R : Type} [Fintype R] [Nonempty R]
  (prv : W → R → CausalProver (withGrindingP P γ) t X) {rel : Set (X × W)} {Q : ℕ}
  (A : M.WIAdversary rel Q)

/-- **The witness-indistinguishability experiment of the spBCS compiler** `D_b`
(`NARG.wiGameWith` at the proof laws `proofLaw`). -/
noncomputable def wiGame (b : Bool) :
    PMF ((Query k kN kS L → Out k e) × (Fin Q → M.NIProof)) :=
  NARG.wiGameWith (fun h x w => proofLaw G E Qs h x (prv w)) A b

/-- **The advantage of a distinguisher** `D` against the spBCS compiler, given the whole oracle
and the proofs (`NARG.wiAdvantageWith` at the proof laws `proofLaw`). -/
noncomputable def wiAdvantage (D : (Query k kN kS L → Out k e) → (Fin Q → M.NIProof) → Prop) : ℝ :=
  NARG.wiAdvantageWith (fun h x w => proofLaw G E Qs h x (prv w)) A D

end Game

/-- **Unconditional witness indistinguishability of the spBCS compiler** (CY24 Definition
33.1.1, p. 426, at query bound `t = ∞`, for `Q` adaptively chosen proof queries): for every
adversary `A` choosing, in each of `Q` rounds, a statement and two valid witnesses from its finite
choice set as a function of the whole oracle and the earlier proofs, and every distinguisher `D`
given the whole oracle and the proofs, the advantage of `D` between answering every proof query with
the first witness and answering with the second, by the prover with grinding of the honest prover
family `prv` (`CausalProver.withGrinding`), is at most `Q · wiError δ |choices|`.

Hypotheses: `Rv` (what the compiled proof writes and opens is determined by the composite view);
`hc` (the columns ignore the nonce, `ColsIgnoreNonce`); `hz` (the views
without grinding of two witnesses of a statement are at average distance at most `2δ`,
`SPBCS.ObsClose`; honest-verifier zero knowledge of the composite without grinding at error `δ`
gives it, `SPBCS.obsClose_of_causalHVZK`).

The proof device that the headline `wiAdvantage_le` at a grinding instantiates. -/
theorem Internal.wiAdvantage_le {E : (j : ι) → (M.comp j).Encoder}
    {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {MV₀ : CausalViews P t} (Rv : M.Reveal E Qs (MV₀.withGrinding γ)) (G : Internal.GrindSearch M)
    (hc : ColsIgnoreNonce E) {rel : Set (X × W)} {R : Type} [Fintype R] [Nonempty R]
    {prv : W → R → CausalProver P t X} {δ : ℝ≥0} (hz : ObsClose MV₀ rel prv δ) {Q : ℕ}
    (A : M.WIAdversary rel Q) (D : (Query k kN kS L → Out k e) → (Fin Q → M.NIProof) → Prop) :
    wiAdvantage G E Qs (fun w r => (prv w r).withGrinding γ) A D ≤
      Q * M.wiError δ A.choices.card := by
  have hlaw : ∀ h, ∀ c ∈ A.choices,
      proofLaw G E Qs h c.stmt (fun r => (prv c.wit₀ r).withGrinding γ) ≈[2 *
        (Fintype.card M.Pos * SPBCS.leafDist h) +
          fpDist G E MV₀ h c.stmt (prv c.wit₀) (prv c.wit₁)]
      proofLaw G E Qs h c.stmt (fun r => (prv c.wit₁ r).withGrinding γ) :=
    fun h c _ => close_proofLaw G h c.stmt Rv hc (prv c.wit₀) (prv c.wit₁)
  have hF : ∀ hne : A.choices.Nonempty, 𝔼 h : Query k kN kS L → Out k e,
      A.choices.sup' hne (fun c => fpDist G E MV₀ h c.stmt (prv c.wit₀) (prv c.wit₁)) ≤
        min 1 (2 * δ + M.overrun.toReal + M.keyCollisionBound.toReal) +
          SPBCS.saltTerm kS A.choices.card := fun hne => by
    have : Nonempty A.choices := hne.to_subtype
    have hbound := expect_sup'_fpDist_le G Rv (fun m : A.choices => m.1.stmt)
      (fun m => prv m.1.wit₀) (fun m => prv m.1.wit₁) (β := 2 * δ) fun m =>
        hz m.1.stmt m.1.wit₀ m.1.wit₁ (A.admissible m.1 m.2).1 (A.admissible m.1 m.2).2
    rw [Fintype.card_coe] at hbound
    have hsup : ∀ h : Query k kN kS L → Out k e,
        A.choices.sup' hne (fun c => fpDist G E MV₀ h c.stmt (prv c.wit₀) (prv c.wit₁)) ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun m : A.choices => fpDist G E MV₀ h m.1.stmt (prv m.1.wit₀) (prv m.1.wit₁)) :=
      fun h => Finset.sup'_le _ _ fun c hc => by
        have := Finset.le_sup' (fun m : A.choices => fpDist G E MV₀ h m.1.stmt (prv m.1.wit₀)
          (prv m.1.wit₁)) (Finset.mem_univ ⟨c, hc⟩)
        exact this
    exact (Finset.expect_le_expect fun h _ => hsup h).trans hbound
  exact SPBCS.wiAdvantageWith_le_of
    (law := fun h x w => proofLaw G E Qs h x (fun r => (prv w r).withGrinding γ)) A
    (fun h c => fpDist G E MV₀ h c.stmt (prv c.wit₀) (prv c.wit₁))
    (fun h c => fpDist_nonneg G MV₀ h c.stmt _ _) hlaw hF D

variable (M) in
/-- **Unconditional witness indistinguishability of the spBCS compiler** (CY24 Definition 33.1.1,
p. 426, at unbounded queries) with `Q` proof queries and at most `C` choices, at advantage `ε`: against
every adversary making `Q` proof queries with at most `C` choices of a statement and two
witnesses of `rel`, each chosen as a function of the whole oracle and the earlier proofs, every
distinguisher of the oracle and the proofs has advantage at most `ε` against the prover family
`prv` (`wiAdvantage`). -/
def WitnessIndistinguishable (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    {V : X → FullTr (withGrindingP P γ) t → Bool} (Qs : ∀ x, M.IOPQueries V x)
    (rel : Set (X × W)) {R : Type} [Fintype R] [Nonempty R]
    (prv : W → R → CausalProver (withGrindingP P γ) t X) (Q C : ℕ) (ε : ℝ) : Prop :=
  ∀ A : M.WIAdversary rel Q, A.choices.card ≤ C →
    ∀ D : (Query k kN kS L → Out k e) → (Fin Q → M.NIProof) → Prop,
      wiAdvantage G E Qs prv A D ≤ ε

/-- **Unconditional witness indistinguishability of the spBCS compiler** at `Q · wiError δ C`,
for the prover with grinding of the honest prover family (`wiAdvantage_le`,
`SPBCS.wiError_mono`). -/
theorem witnessIndistinguishable {E : (j : ι) → (M.comp j).Encoder}
    {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {MV₀ : CausalViews P t} (Rv : M.Reveal E Qs (MV₀.withGrinding γ)) (G : Internal.GrindSearch M)
    (hc : ColsIgnoreNonce E) {rel : Set (X × W)} {R : Type} [Fintype R] [Nonempty R]
    {prv : W → R → CausalProver P t X} {δ : ℝ≥0} (hz : ObsClose MV₀ rel prv δ) (Q C : ℕ) :
    M.WitnessIndistinguishable G E Qs rel (fun w r => (prv w r).withGrinding γ) Q C
      (Q * M.wiError δ C) := fun A hA D =>
  (Internal.wiAdvantage_le Rv G hc hz A D).trans
    (mul_le_mul_of_nonneg_left (SPBCS.wiError_mono δ hA) (Nat.cast_nonneg _))

end

/-- **The witness-indistinguishability error of a grinding**: `wiError` of its compiled model `S.model`. -/
noncomputable abbrev Grinding.wiError {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
    [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
    [∀ j i, Nonempty ((P j).Challenge i)]
    {t : SPTerm ι} {Mg : Merges t} {X : Type} {M : SPBCS Mg P X k kN kS L e} {ρ : GrindRoles n}
    (S : M.Grinding ρ) (δ : ℝ≥0) (c : ℕ) : ℝ :=
  S.model.wiError δ c

section GrindingWI

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X W : Type}
  {M : SPBCS Mg P X k kN kS L e} {ρ : GrindRoles n} (S : M.Grinding ρ)
  (E : (j : ι) → (M.comp j).Encoder) {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x)
  {R : Type} [Fintype R] [Nonempty R]

/-- **The advantage of a distinguisher at a grinding** (`wiAdvantage`): the advantage against the
compiled grinding prover of `S.model = M.withGrinding ρ S` (ethSTARK v1.2 §6.3; ArkLib PR #1807,
`withGrinding`) over the honest prover family `prv`, at the encoders and query phases with
grinding. -/
noncomputable abbrev Grinding.wiAdvantage (prv : W → R → CausalProver P t X)
    {rel : Set (X × W)} {Q : ℕ} (A : S.model.WIAdversary rel Q)
    (D : (Query k kN kS L → Out k e) → (Fin Q → S.model.NIProof) → Prop) : ℝ :=
  SPBCS.wiAdvantage (M.grindSearch ρ S) (M.encodersWithGrinding ρ S E)
    (S.queries Qs) (fun w r => (prv w r).withGrinding ρ) A D

variable {E Qs}

/-- **Unconditional witness indistinguishability of the spBCS compiler** (CY24 Definition
33.1.1, p. 426, at query bound `t = ∞`, for `Q` adaptively chosen proof queries): for every
adversary `A` choosing, in each of `Q` rounds, a statement and two valid witnesses from its finite
choice set as a function of the whole oracle and the earlier proofs, and every distinguisher `D`
given the whole oracle and the proofs, the advantage of `D` between answering every proof query
with the first witness and answering with the second, by the compiled grinding prover of
`S.model = M.withGrinding ρ S` (ethSTARK v1.2 §6.3; ArkLib PR #1807, `withGrinding`) over the
honest prover family `prv`, is at most `Q · S.wiError δ |choices|`.

Hypotheses: `Rv` (what the compiled proof writes and opens is determined by the composite view
`MV`); `hz` (the views of two witnesses of a statement are at average distance at most `2δ`,
`SPBCS.ObsClose`; honest-verifier zero knowledge of the composite at error `δ` gives it,
`SPBCS.obsClose_of_causalHVZK`). -/
@[headline]
theorem wiAdvantage_le {MV : CausalViews P t} (Rv : M.Reveal E Qs MV) {rel : Set (X × W)}
    {prv : W → R → CausalProver P t X} {δ : ℝ≥0} (hz : ObsClose MV rel prv δ) {Q : ℕ}
    (A : S.model.WIAdversary rel Q)
    (D : (Query k kN kS L → Out k e) → (Fin Q → S.model.NIProof) → Prop) :
    S.wiAdvantage E Qs prv A D ≤ Q * S.wiError δ A.choices.card :=
  Internal.wiAdvantage_le (Rv.withGrinding ρ S) (M.grindSearch ρ S)
    (M.colsIgnoreNonce_withGrinding ρ S E) hz A D

end GrindingWI

end GordieHowe.SPBCS
