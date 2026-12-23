-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldForkFree
public import GordieHowe.ProofSystem.Program.FieldForkSizes
public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Codecs

@[expose] public section

/-!
# GordieHowe: the codecs, challenge readers and sizes of the product-free domain, forked

The write codecs, challenge readers and transcript numbers of the forked product-free domain `d`
(`GordieHowe.RealizedProgram.fieldForkFree`), the arm of a domain with the Frobenius response:

* **the branches** (`GordieHowe.RealizedProgram.forkBranchWritesFree`,
  `GordieHowe.RealizedProgram.forkBranchReadersFree`): the tree domain's branch codecs at the free
  edges (`FieldReady.rsFree`);
* **the join** (`GordieHowe.RealizedProgram.forkJoinWritesFree`,
  `GordieHowe.RealizedProgram.forkJoinReadersFree`): the free tree's run (`PEdge.runWrites`), then
  the Frobenius response (`Frobenius.writes`, `Frobenius.readers`: the point's `n` elements on a
  stream granted `forkFrobGrant`, the response one field element), then the opening test's proof
  phase; its commit rounds and leaves;
* **the sizes**: the join's two commit rounds, its leaves and queries, its rounds (two per stage,
  the response's two and the opening test's), its witness rows within `forkWBound` and its
  prepared rows within `forkLinBound + 3 · forkQBound` (the response's two rows in `forkFrobRows`);
* **the loads and the grants**: every reader within the domain's load figure (`FieldReady.loadFig`)
  under `ForkLoadSizesLe`, the join's largest grant `forkJoinGrant`, the point's and the opening
  test's.
-/

namespace GordieHowe.RealizedProgram

open Export PEdge IOP GordieHowe.QROM GordieHowe.SPBCS SPBCS.Configurations

section

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)
  (h : R.FrobOk)

/-! ## The free edges read through their plans -/

/-- **The claims of the free edges read the ready data's nodes** (`claimReads_congr`). -/
theorem claimReads_free : claimReads R.rsFree = claimReads R.rs :=
  claimReads_congr (map_plan_free R.rs)

/-- **`laterBound` at the free edges is the ready data's** (`laterBound_congr`). -/
theorem laterBound_free : laterBound R.rsFree = laterBound R.rs :=
  laterBound_congr (map_plan_free R.rs)

/-- **The free edges' shapes are the ready data's** (`edgeShapes_congr`). -/
theorem edgeShapes_free : edgeShapes R.rsFree = edgeShapes R.rs :=
  edgeShapes_congr (map_plan_free R.rs)

/-- **The masked reduction at the free edges has the ready data's linear rows.** -/
theorem card_fieldMaskedReduction_free_Lin :
    Fintype.card (ir.fieldMaskedReduction src R.forms R.rsFree).Lin =
      Fintype.card (ir.fieldMaskedReduction src R.forms R.rs).Lin := by
  rw [card_fieldMaskedReduction_Lin, card_fieldMaskedReduction_Lin]

/-- **The masked reduction at the free edges has the ready data's products.** -/
theorem card_fieldMaskedReduction_free_Q :
    Fintype.card (ir.fieldMaskedReduction src R.forms R.rsFree).Q =
      Fintype.card (ir.fieldMaskedReduction src R.forms R.rs).Q := by
  rw [card_fieldMaskedReduction_Q, card_fieldMaskedReduction_Q]
  rfl

variable {src R} in
/-- **Every free stage's measurements fit** (`ForkSizesLe.stages` at the plan edges). -/
theorem stages_fit_free {fb B Mx : ℕ} (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx) :
    ∀ e ∈ ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk), 9 + e.d * fb ≤ B := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_mapIdx.1 he
  have ha' : a < R.rs.length := by simpa using ha
  have hd : (R.rsFree[a]'ha).plan.degree = (R.rs[a]'ha').plan.degree := by
    simp only [FieldReady.rsFree, List.getElem_map, REdge.plan_free]
  exact fits_of_le hMx (hd.trans_le (hs.stages _ (List.getElem_mem ha')))

/-! ## The codecs and challenge readers -/

/-- **The codecs of the product-free domain's branches** (`branchWrites` at the free edges). -/
def forkBranchWritesFree {fb B Mx : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx) (hgkr : 9 + 2 * fb ≤ B)
    (b : Fin (ir.fieldForkFree src R h).nb) :
    SpecWrites ((ir.fieldForkFree src R h).branch b).spec B :=
  branchWrites src R R.rsFree FB hMx hs hgkr (ir.branchEquiv d R.Pk b)

/-- **The challenge readers of the product-free domain's branches** (`branchReaders` at the free
edges). -/
def forkBranchReadersFree (fb : ℕ) (r : FieldProof.FieldReaders (I (ir.domainField d)).K)
    (b : Fin (ir.fieldForkFree src R h).nb) :
    SpecReaders ((ir.fieldForkFree src R h).branch b).spec :=
  branchReaders src R R.rsFree fb r (ir.branchEquiv d R.Pk b)

/-- **The join's closed reduction of the product-free domain**: the free tree's run followed by
the Frobenius response, closed (`Tree.closeFrob`). -/
def forkJoinIpFree :=
  (treeOn src R R.rsFree R.claimOk_free).path.closeFrob
    (ir.fieldJoinMaskedReductionOn src R R.rsFree) (fieldFrobCells src R h)

/-- **The codecs of the product-free domain's join**: the free tree's run (`PEdge.runWrites`),
the Frobenius response (`Frobenius.writes`: the point no codec, the response one field element),
then the opening test's proof phase (`FieldProof.OpeningTest.Transcript.writes`). -/
def forkJoinWritesFree {fb B Mx : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx) (hr : 1 + fb ≤ B)
    (hw : R.cert.fig.writeBytes fb ≤ B) :
    SpecWrites (ir.fieldForkShapeFree src R h).join B :=
  (runWrites FB (ir.spareCell d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) 0
      (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))
      (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rsFree)
      (ir.fieldJoinMaskedReductionOn src R R.rsFree)
      (SpecWrites.ofNone (P := FieldProof.MaskedRowReduction.noRounds) fun i => i.elim0)
      (stages_fit_free hMx hs) ++
    Frobenius.writes FB hr) ++
  (ir.fieldForkFree src R h).join.domain.cpData.transcript.writes FB
    ((R.writeBytes_numbers (R.frobJoinFree src h) fb).trans_le hw)

/-- **The challenge readers of the product-free domain's join**: every stage's combination
challenge (`PEdge.runReaders`), the Frobenius response's point granted `forkFrobGrant`
(`Frobenius.readers`), then the opening test's proof phase, its first challenge granted
`g.linear`. -/
def forkJoinReadersFree (rd : CReader (I (ir.domainField d)).K) (g : ForkGrants) :
    SpecReaders (ir.fieldForkShapeFree src R h).join :=
  (runReaders rd g.stage (ir.spareCell d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) 0
      (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))
      (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rsFree)
      (ir.fieldJoinMaskedReductionOn src R R.rsFree) (fun i => i.1.elim0) ++
    Frobenius.readers rd (forkFrobGrant R)) ++
  (ir.fieldForkFree src R h).join.domain.cpData.transcript.readers rd g.linear

/-- **The codecs of the product-free domain's commit rounds**
(`FieldProof.OpeningTest.Transcript.commitWrites`). -/
def forkCommitWritesFree {fb B : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hc : R.cert.fig.commitWriteBytes fb ≤ B) :
    SpecWrites (ir.fieldForkShapeFree src R h).commitRounds B :=
  (ir.fieldForkFree src R h).join.domain.cpData.transcript.commitWrites FB
    ((R.commitWriteBytes_numbers (R.frobJoinFree src h) fb).trans_le hc)

/-- **The challenge readers of the product-free domain's commit rounds**
(`FieldProof.OpeningTest.Transcript.commitReaders`). -/
def forkCommitReadersFree (rd : CReader (I (ir.domainField d)).K) :
    SpecReaders (ir.fieldForkShapeFree src R h).commitRounds :=
  (ir.fieldForkFree src R h).join.domain.cpData.transcript.commitReaders rd

/-- **The leaf codec of the product-free domain's join**
(`FieldProof.OpeningTest.Transcript.leafCodec`). -/
def forkLeafCodecFree {fb : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb) :
    Codec (ir.fieldForkOracleFree src R h).Leaf :=
  (ir.fieldForkFree src R h).join.domain.cpData.transcript.leafCodec FB

/-- A serialized leaf has at most the opening test's bytes per leaf. -/
theorem length_ser_forkLeafCodecFree_le {fb : ℕ}
    (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (c : (ir.fieldForkOracleFree src R h).Leaf) :
    ((forkLeafCodecFree src R h FB).ser c).length ≤
      (ir.fieldForkFree src R h).join.domain.cpData.transcript.leafBytes fb :=
  (ir.fieldForkFree src R h).join.domain.cpData.laws.length_ser_leafCodec_le FB c

/-! ## The sizes -/

/-- The product-free domain's join has two commit rounds. -/
theorem forkJoinFree_nc : (ir.fieldForkShapeFree src R h).nc = 2 :=
  (ir.fieldForkFree src R h).join.domain.cpData.laws.nc_eq.trans
    (OpeningNumbers.nCommit_data (R.frobJoinFree src h))

/-- The product-free domain's join's tree has the numbers' leaves (`OpeningFig.leaves`). -/
theorem forkJoinFree_nLeaves :
    (ir.fieldForkOracleFree src R h).nLeaves = R.cert.fig.leaves :=
  (ir.fieldForkFree src R h).join.domain.cpData.laws.nLeaves_eq.trans
    (R.leaves_numbers (R.frobJoinFree src h))

/-- The product-free domain's join's opening queries the numbers' columns
(`OpeningFig.queries`). -/
theorem forkJoinFree_card_queries
    (ch : (ir.fieldForkSoundFree src R h).joinProof.cp.spec.Challenges) :
    ((ir.fieldForkSoundFree src R h).joinProof.cp.queries ch).card = R.cert.fig.queries :=
  ((ir.fieldForkFree src R h).join.domain.cpData.laws.card_queries ch).trans
    (R.queries_numbers (R.frobJoinFree src h))

/-- **The product-free domain's join has at most two rounds per stage, the Frobenius response's two
and the opening test's proof-phase rounds** (`OpeningFig.nProof`). -/
theorem forkJoinFree_n_le :
    (ir.fieldForkShapeFree src R h).jn ≤ 2 * (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src
        R.forms R.Pk)).length + 2 + R.cert.fig.nProof := by
  have hp := (ir.fieldForkFree src R h).join.domain.cpData.laws.n_eq.trans
    (R.nProof_numbers (R.frobJoinFree src h))
  change (forkJoinIpFree src R h).n + (ir.fieldForkFree src R h).join.domain.cp.commitProve.n ≤ _
  rw [hp]
  have hr := run_n_le (ir.spareCell d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) 0
    (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))
    (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rsFree)
    (ir.fieldJoinMaskedReductionOn src R R.rsFree)
  change ((PEdge.path (ir.spareCell d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) 0
      (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))
      (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rsFree)).run
        (ir.fieldJoinMaskedReductionOn src R R.rsFree)).n + (1 + 1) + R.cert.fig.nProof ≤ _
  change _ ≤ 0 + _ at hr
  omega

/-- **The witness rows of the product-free domain's layout** at its opening test's numbers
(`OpeningNumbers.witnessRows`). -/
def forkWitnessRowsFree : ℕ :=
  R.numbers.witnessRows (npOf R.Pk R.rsFree) (ir.nwOf d (R.rsFree.map REdge.plan))
    (ir.RootOwn d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))

/-- **The prepared rows of the product-free domain's closed reduction**: its linear rows, the
Frobenius response's two included, and its product triples' rows. -/
def forkPreparedRowsFree : ℕ :=
  Fintype.card (Ligero.Routing.PreparedRow (forkJoinIpFree src R h).Lin
    (forkJoinIpFree src R h).Q)

/-- **The linear rows of the product-free domain's closed reduction**: the masked reduction's, the
Frobenius response's two and the tree's output claims. -/
theorem card_forkJoinIpFree_Lin :
    Fintype.card (forkJoinIpFree src R h).Lin =
      Fintype.card (ir.fieldMaskedReduction src R.forms R.rsFree).Lin + 2 +
        (PEdge.path (ir.spareCell d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) 0
          (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))
          (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rsFree)).outClaims := by
  change Fintype.card ((((PEdge.path (ir.spareCell d R.Pk R.rsFree (ir.ClaimPads d src R.forms
      R.Pk)) 0 (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))
      (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rsFree)).run
        (ir.fieldJoinMaskedReductionOn src R R.rsFree)).Lin ⊕ Fin 2) ⊕ Fin (_ + 0)) = _
  rw [Fintype.card_sum, Fintype.card_sum, run_card_Lin, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- **The products of the product-free domain's closed reduction**: the masked reduction's and at
most the free edges' own cells (the Frobenius response has none). -/
theorem card_forkJoinIpFree_Q_le :
    Fintype.card (forkJoinIpFree src R h).Q ≤
      Fintype.card (ir.fieldMaskedReduction src R.forms R.rsFree).Q +
        (R.rsFree.map fun r => r.kit.masks.nOwn).sum := by
  change Fintype.card (((PEdge.path (ir.spareCell d R.Pk R.rsFree (ir.ClaimPads d src R.forms
      R.Pk)) 0 (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))
      (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rsFree)).run
        (ir.fieldJoinMaskedReductionOn src R R.rsFree)).Q ⊕ Empty) ≤ _
  rw [Fintype.card_sum, Fintype.card_empty, add_zero]
  have hq := run_card_Q_le (ir.spareCell d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) 0
    (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))
    (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rsFree)
    (ir.fieldJoinMaskedReductionOn src R R.rsFree)
  rw [sum_nOwn_fieldEdges R R.rsFree] at hq
  exact hq

/-- **The product-free domain's products are at most `forkQBound`** at bounds `gt` on the circuits'
tails' depths (`card_forkJoinIpFree_Q_le`, `card_maskedQ_le`). -/
theorem card_forkJoinIpFree_Q_le_forkQBound {gt : Fin (ir.circs d).length → ℕ}
    (ht : ∀ i, (ir.circSource d src i).tail.depth + 1 ≤ gt i) :
    Fintype.card (forkJoinIpFree src R h).Q ≤ forkQBound R gt := by
  have hq := card_forkJoinIpFree_Q_le src R h
  rw [card_fieldMaskedReduction_free_Q, ← forkOwnSum_of_true h.frob] at hq
  exact hq.trans (card_maskedQ_le src R ht)

/-- **The product-free domain's prepared rows are at most `forkLinBound + 3 · forkQBound`** at
bounds `gt` on the circuits' tails' depths, the Frobenius response's two rows in `forkFrobRows`
(`card_forkJoinIpFree_Lin`, `card_maskedLin_le`). -/
theorem forkPreparedRowsFree_le {gt : Fin (ir.circs d).length → ℕ}
    (ht : ∀ i, (ir.circSource d src i).tail.depth + 1 ≤ gt i) :
    forkPreparedRowsFree src R h ≤ forkLinBound R gt + forkQBound R gt * 3 := by
  have hQ := card_forkJoinIpFree_Q_le_forkQBound src R h ht
  have hL := card_maskedLin_le src R ht
  rw [forkFrobRows_of_true h.frob] at hL
  have ho := outClaims_le_laterBound src R R.rsFree
  rw [laterBound_free] at ho
  change Fintype.card (Ligero.Routing.PreparedRow _ _) ≤ _
  rw [Fintype.card_congr Ligero.Routing.PreparedRow.equivSum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, card_forkJoinIpFree_Lin, card_fieldMaskedReduction_free_Lin]
  omega

include h in
/-- **The product-free domain's witness rows are at most `forkWBound`** at bounds `gp` on the
circuits' pads: the free edges have at most the edges' prefix cells (`npOf_map_free_le`), the
cells at the root are the plan's and the own cells are the free edges' (`forkOwnSum`). -/
theorem forkWitnessRowsFree_le {gp : Fin (ir.circs d).length → ℕ}
    (hp : ∀ i, Fintype.card ((ir.circSource d src i).PadsAt R.forms.gkr) ≤ gp i) :
    forkWitnessRowsFree src R ≤ forkWBound R gp := by
  have hgp : ∑ i, Fintype.card ((ir.circSource d src i).PadsAt R.forms.gkr) ≤ ∑ i, gp i :=
    Finset.sum_le_sum fun i _ => hp i
  have hO : Fintype.card (ir.RootOwn d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) ≤
      1 + ((ir.cellKeys d).filter fun k => (ir.cellNode (R.rs.map REdge.plan) k).isNone).length +
        forkOwnSum R + (forkPadsOf R + ∑ i, gp i) := by
    rw [card_rootOwn R R.rsFree, card_maskOwn R R.rsFree, card_claimPads,
      forkOwnSum_of_true h.frob]
    have hc : Fintype.card (ir.RootCell d (R.rsFree.map REdge.plan)) ≤
        ((ir.cellKeys d).filter fun k => (ir.cellNode (R.rs.map REdge.plan) k).isNone).length :=
      (card_rootCell_le (ir := ir) (d := d) (R.rsFree.map REdge.plan)).trans_eq
        (by rw [map_plan_free])
    omega
  show R.numbers.witnessRows (npOf R.Pk R.rsFree) (ir.nwOf d (R.rsFree.map REdge.plan))
      (ir.RootOwn d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) ≤ forkWBound R gp
  rw [R.witnessRows_numbers, map_plan_free]
  exact (FigCheck.OpeningFig.witnessRows_mono_np _ (npOf_map_free_le R.rs) _).trans
    (FigCheck.OpeningFig.witnessRows_mono _ _ (Nat.add_le_add_left hO _))

variable {src} in
/-- **The product-free domain's opening test reads at most `forkElemsFig`**, given the circuits'
correspondence `T` (`FieldReady.elems_numbers_le`, `forkWitnessRowsFree_le`,
`forkPreparedRowsFree_le`). -/
theorem forkElemsFree_le (T : ir.CircuitsEnforce I src) :
    (ir.fieldForkFree src R h).join.domain.cpData.transcript.commitElems +
      (ir.fieldForkFree src R h).join.domain.cpData.transcript.testElems ≤ forkElemsFig R :=
  (R.elems_numbers_le (R.frobJoinFree src h)).trans
    (FigCheck.OpeningFig.loadElems_mono _
      (forkWitnessRowsFree_le src R h fun i => card_gkrPads_le T i _)
      (forkPreparedRowsFree_le src R h fun i => (shape_circAt T i).tail_depth)
      (card_forkJoinIpFree_Q_le_forkQBound src R h fun i => (shape_circAt T i).tail_depth))

/-- **The product-free domain's bytes per leaf are at most the numbers'**
(`OpeningFig.leafBytesWithin`) when the opening test's figure is at most `Lmax`, under
`OpeningFig.leafOk`, given the circuits' correspondence `T`. -/
theorem forkLeafBytesFree_le (T : ir.CircuitsEnforce I src) {Lmax fb : ℕ}
    (hL : forkElemsFig R ≤ Lmax) (hn : R.cert.fig.leafOk = true) :
    (ir.fieldForkFree src R h).join.domain.cpData.transcript.leafBytes fb ≤
      R.cert.fig.leafBytesWithin fb Lmax :=
  R.leafBytes_numbers_le (R.frobJoinFree src h) hn ((forkElemsFree_le R h T).trans hL)

/-! ## The loads -/

/-- **The loads of the product-free domain's opening test's proof-phase readers** are within the
domain's load figure, given the circuits' correspondence `T` (`FieldReady.loadBound_numbers_le`,
`forkElemsFree_le`). -/
theorem forkLigeroReadersFree_allLoads (T : ir.CircuitsEnforce I src) (gl : ℕ) {Lmax : ℕ}
    (hL : forkElemsFig R ≤ Lmax) :
    ((ir.fieldForkFree src R h).join.domain.cpData.transcript.readers R.cod.rd gl).AllLoads
      (· ≤ R.loadFig Lmax) :=
  ((ir.fieldForkFree src R h).join.domain.cpData.laws.readers_allLoads R.cod.rd gl).mono
    fun _ h' => h'.trans ((R.loadBound_numbers_le (R.frobJoinFree src h)).trans (R.loadFig_mono
      (le_trans (Nat.le_add_left _ _) ((forkElemsFree_le R h T).trans hL))))

/-- **The Frobenius response's point reads within the domain's load figure** when its elements
(`forkFrobRels`) are at most `Lmax`. -/
theorem frobReaders_allLoads {Lmax : ℕ} (hL : forkFrobRels R ≤ Lmax) :
    (Frobenius.readers (n := ∑ k : Fin h.deg, h.child * (k : ℕ)) R.cod.rd (forkFrobGrant R)).AllLoads
      (· ≤ R.loadFig Lmax) :=
  (Frobenius.readers_allLoads R.cod.rd _).mono fun _ h' =>
    h'.trans (R.nsmul_le_loadFig ((forkFrobRels_eq h).symm.trans_le hL))

/-- **The loads of the product-free domain's join's readers** are within the domain's load figure,
given the circuits' correspondence `T`. -/
theorem forkJoinReadersFree_allLoads (T : ir.CircuitsEnforce I src) (g : ForkGrants) {Lmax : ℕ}
    (hL : ForkLoadSizesLe src R Lmax) :
    (forkJoinReadersFree src R h R.cod.rd g).AllLoads (· ≤ R.loadFig Lmax) :=
  SpecReaders.append_allLoads
    (SpecReaders.append_allLoads
      (runReaders_allLoads R.cod.rd _ _ 0 _ _ _ _ _ (fun i => i.1.elim0)
        (stages_le_loadFig R.rsFree hL.2.2.2.2.1
          ((laterBound_free R).trans_le hL.rest.2.2.2.2.1)))
      (frobReaders_allLoads R h hL.rest.2.2.2.2.2.2))
    (forkLigeroReadersFree_allLoads src R h T _ hL.rest.2.2.2.2.2.1)

/-- **The product-free domain's join's readers at their grants**: a predicate `good` that larger
grants keep holds at every round when it holds at grant `0` within the domain's load figure at the
rest sizes, and at the first combination's grant for at most `claimCount` elements. -/
theorem forkJoinReadersFree_allGranted (T : ir.CircuitsEnforce I src) (g : ForkGrants) {Lmax : ℕ}
    (hL : ForkRestSizesLe src R Lmax) {good : ℕ → Load → Prop}
    (hg : ∀ g L, good 0 L → good g L) (hrest : ∀ L, L ≤ R.loadFig Lmax → good 0 L)
    (hstage : ∀ n ≤ ir.claimCount (d := d) (Pk := R.Pk),
      good ((CReader.pi n R.cod.rd).extend (g.stage 0)).grant (R.cod.rd.load.nsmul n)) :
    (forkJoinReadersFree src R h R.cod.rd g).AllGranted good :=
  SpecReaders.AllGranted.append
    (SpecReaders.AllGranted.append
      (runReaders_allGranted R.cod.rd _ _ hg 0 _ _ _ _ _ (fun i => i.1.elim0)
        (stagesOk_of_bound _ 0 _ _ _ hstage fun _ n hn => hg _ _ (hrest _
          (R.nsmul_le_loadFig (le_trans (by
            rw [routeAt_np, map_d_fieldEdges] at hn
            exact (hn.trans (card_passing_le R.rsFree)).trans_eq (laterBound_free R))
            hL.2.2.2.2.1)))))
      (SpecReaders.AllGranted.of_allLoads hg
        ((frobReaders_allLoads R h hL.2.2.2.2.2.2).mono hrest)))
    (SpecReaders.AllGranted.of_allLoads hg
      ((forkLigeroReadersFree_allLoads src R h T _ hL.2.2.2.2.2.1).mono hrest))

/-- **The loads of the product-free domain's commit-round readers** are within the domain's load
figure, given the circuits' correspondence `T`. -/
theorem forkCommitReadersFree_allLoads (T : ir.CircuitsEnforce I src) {Lmax : ℕ}
    (hL : ForkRestSizesLe src R Lmax) :
    (forkCommitReadersFree src R h R.cod.rd).AllLoads (· ≤ R.loadFig Lmax) :=
  ((ir.fieldForkFree src R h).join.domain.cpData.laws.commitReaders_allLoads R.cod.rd).mono
    fun _ h' => h'.trans (R.nsmul_le_loadFig (le_trans (Nat.le_add_right _ _)
      ((forkElemsFree_le R h T).trans hL.2.2.2.2.2.1)))

/-! ## The grants -/

/-- **The product-free domain's commit rounds' largest grant is the numbers'**
(`OpeningFig.commitGrant`) when the field reader grants nothing. -/
theorem maxGrant_forkCommitReadersFree {rd : CReader (I (ir.domainField d)).K}
    (hrd : rd.grant = 0) :
    (forkCommitReadersFree src R h rd).maxGrant =
      R.cert.fig.commitGrant (forkWitnessRowsFree src R) R.cod.fb :=
  ((ir.fieldForkFree src R h).join.domain.cpData.laws.maxGrant_commitReaders hrd).trans
    (R.commitGrant_numbers (R.frobJoinFree src h))

/-- **The product-free domain's join's largest grant** is `forkJoinGrant`, the Frobenius response's
point's (`forkFrobGrant`) or the opening test's proof grant when the field reader grants
nothing. -/
theorem maxGrant_forkJoinReadersFree {rd : CReader (I (ir.domainField d)).K} (hrd : rd.grant = 0)
    (g : ForkGrants) :
    (forkJoinReadersFree src R h rd g).maxGrant = max (forkJoinGrant R g) (max (forkFrobGrant R)
      (R.cert.fig.proofGrant (forkWitnessRowsFree src R) (forkPreparedRowsFree src R h)
        R.cod.fb)) := by
  have h1 : (runReaders rd g.stage (ir.spareCell d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))
      0 (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk))
      (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rsFree)
      (ir.fieldJoinMaskedReductionOn src R R.rsFree) (fun i => i.1.elim0)).maxGrant =
      runGrant g.stage 0 (edgeShapes R.rs) (ir.claimCount (d := d) (Pk := R.Pk))
        (claimReads R.rs) := by
    refine (runReaders_maxGrant rd hrd _ _ _ _ _ _ _ _).trans ?_
    rw [map_shape_fieldEdges, edgeShapes_free, claimReads_free]
    refine max_eq_right ?_
    exact (SpecReaders.Ungranted.maxGrant_eq fun i => i.1.elim0).le.trans (Nat.zero_le _)
  have h2 := Frobenius.maxGrant_readers (n := ∑ k : Fin h.deg, h.child * (k : ℕ)) hrd (forkFrobGrant R)
  have h3 := (ir.fieldForkFree src R h).join.domain.cpData.laws.maxGrant_readers hrd g.linear
  have h4 : (ir.fieldForkFree src R h).join.domain.cpData.transcript.proofGrant =
      R.cert.fig.proofGrant (forkWitnessRowsFree src R) (forkPreparedRowsFree src R h) R.cod.fb :=
    R.proofGrant_numbers (R.frobJoinFree src h)
  rw [h4] at h3
  unfold forkJoinReadersFree forkJoinGrant
  refine ((SpecReaders.maxGrant_append _ _).trans
    (congrArg₂ max (SpecReaders.maxGrant_append _ _) rfl)).trans ?_
  rw [h1, h2, h3]
  omega

variable {src} in
/-- **The product-free domain's opening test's grants are at most `forkOpeningGrant`**, given the circuits' correspondence `T` (`forkWitnessRowsFree_le`,
`forkPreparedRowsFree_le`). -/
theorem forkOpeningGrantFree_le (T : ir.CircuitsEnforce I src) :
    max (R.cert.fig.commitGrant (forkWitnessRowsFree src R) R.cod.fb)
      (R.cert.fig.proofGrant (forkWitnessRowsFree src R) (forkPreparedRowsFree src R h)
        R.cod.fb) ≤ forkOpeningGrant R := by
  have hW := forkWitnessRowsFree_le src R h fun i => card_gkrPads_le T i R.forms.gkr
  have hP := forkPreparedRowsFree_le src R h fun i => (shape_circAt T i).tail_depth
  exact max_le_max (FigCheck.OpeningFig.commitGrant_mono _ hW _)
    (FigCheck.OpeningFig.proofGrant_mono _ hW hP _)

end

end GordieHowe.RealizedProgram
