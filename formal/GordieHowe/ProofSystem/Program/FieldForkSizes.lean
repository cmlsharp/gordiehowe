-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldForkCodecs
public import GordieHowe.Foundations.ToMathlib.FinGetElem
public import GordieHowe.ProofSystem.Program.Transcript.ReaderLoads
public import GordieHowe.ProofSystem.Program.CommitFree

@[expose] public section

/-!
# GordieHowe: the sizes of any domain's forked proof

The sizes that bound the loads of domain `d`'s forked proof (`GordieHowe.RealizedProgram.ForkLoadSizesLe`):

* **the masked reduction** (`GordieHowe.RealizedProgram.card_fieldMaskedReduction_Lin`, `GordieHowe.RealizedProgram.card_fieldMaskedReduction_Q`): one linear row
  per covered batch and `depth + 1` per circuit; every batch's pad products, `depth + 1` per
  circuit and the quadratic triples;
* **the join's masked row reduction** (`GordieHowe.RealizedProgram.card_forkJoinIp_Lin`, `GordieHowe.RealizedProgram.card_forkJoinIp_Q_le`): the
  masked reduction's rows and the tree's output claims; the masked reduction's products and at most the masks' own
  cells;
* **the opening test's sizes**: the prepared rows (`GordieHowe.RealizedProgram.card_forkPreparedRows`), the root own
  cells (`GordieHowe.RealizedProgram.card_rootOwn`, `GordieHowe.RealizedProgram.card_maskOwn`, `GordieHowe.RealizedProgram.card_claimPads`), and the
  elements it reads at a bound on its witness rows (`GordieHowe.RealizedProgram.forkWBound`,
  `GordieHowe.RealizedProgram.forkElems_le`, at the certificate's `OpeningFig.loadElems`, either opening test);
* **the Frobenius response's numbers** (`GordieHowe.RealizedProgram.forkFrobRels`,
  `GordieHowe.RealizedProgram.forkFrobRows`, `GordieHowe.RealizedProgram.forkOwnSum`): its point's
  elements, its rows and moves, and the own cells of the free edges, stated outside the dispatch
  on the response;
* **the load numbers** (`GordieHowe.RealizedProgram.ForkLoadNumbers`, decidable): the sizes from the program, the
  certificate and bounds `gp` on the circuits' pads and `gt` on their tails' depths; they give
  `ForkLoadSizesLe` (`GordieHowe.RealizedProgram.forkLoadSizesLe_of`);
* **the loads** (`GordieHowe.RealizedProgram.ForkLoadSizesLe`, the opening test's reads at its
  figure `GordieHowe.RealizedProgram.forkElemsFig`): every reader's load within the domain's load
  figure (`FieldReady.loadFig`; `GordieHowe.RealizedProgram.branchReaders_allLoads`,
  `GordieHowe.RealizedProgram.forkJoinReaders_allLoads`,
  `GordieHowe.RealizedProgram.forkCommitReaders_allLoads`).
-/

namespace GordieHowe.RealizedProgram

open scoped GordieHowe.FinGetElem

open Export PEdge IOP GordieHowe.QROM GordieHowe.SPBCS SPBCS.Configurations

section

section Claim

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c)
  (F : ir.FitForms d) {Pk : (I (ir.domainField d)).Packing} (rs : List (REdge (I (ir.domainField d))
      Pk))

/-- **The linear rows of the masked reduction**: one per covered batch and merged batch, each
circuit's at the GKR form (`AffineBatch.sizeAt`, `GKR.LayeredCircuit.sizeAt`). -/
theorem card_fieldMaskedReduction_Lin :
    Fintype.card (ir.fieldMaskedReduction src F rs).Lin =
      (ir.cbatches d Pk).length + (ir.sumBatches d Pk).length +
        (ir.mbatches d Pk).length + (ir.sumMBatches d Pk).length +
        ∑ i, (ir.circSource d src i).linAt F.gkr := by
  change Fintype.card ((FieldProof.MaskedReduction.ofList (ncOf := fun b => ir.branchNc d Pk (ir.branchEquiv d Pk b))
    (fun b => ir.branchIP src F rs (ir.branchEquiv d Pk b)) (List.finRange _)).Lin ⊕ Empty) = _
  rw [Fintype.card_sum, ofList_card_Lin,
    sum_branch (f := fun j => Fintype.card (ir.branchIP src F rs j).Lin)]
  have hg : Fintype.card (ir.branchIP src F rs (.inr ())).Lin =
      ∑ i, (ir.circSource d src i).linAt F.gkr := by
    change Fintype.card (FieldProof.MaskedReduction.ofList (ncOf := fun _ => 1) (ir.gkrIP src F rs)
      (List.finRange _)).Lin = _
    rw [ofList_card_Lin, ← Fin.sum_univ_def]
    exact Finset.sum_congr rfl fun i _ =>
      ((ir.circSource d src i).sizeAt (ir.circNodes d src i) (ir.treeInputForms rs (ir.ClaimPads d
          src F Pk) (ir.circAt d i) (src (ir.circAt d i)).d) F.gkr
        (ir.gkrPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).card_lin
  have hc : ∀ i, Fintype.card (ir.branchIP src F rs (.inl (.inl (.inl i)))).Lin = 1 := fun i =>
    ((ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).sizeAt
      (Pub := ir.DomainPub I) _ (F.fits _) (ir.colsPadCell src F rs i) (ir.treeLevel d rs
          (ir.ClaimPads d src F Pk))).card_lin
  have hsb : ∀ i, Fintype.card (ir.branchIP src F rs (.inl (.inl (.inr i)))).Lin = 1 := fun i =>
    (((ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).sizeAt
      (Pub := ir.DomainPub I) _ (F.fits _) (ir.sumBatchPadCell src F rs i) (ir.treeLevel d rs
          (ir.ClaimPads d src F Pk))).coordSumcheck
      (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i)
        ((ir.sumBatches d Pk)[i]).nodes)).card_lin
  rw [hg, Finset.sum_congr rfl fun i _ => hc i, Finset.sum_congr rfl fun i _ => hsb i]
  simp only [Fintype.card_empty, add_zero]
  change _ + _ + ∑ _i, Fintype.card Unit + ∑ _i, Fintype.card Unit + _ = _
  simp only [Fintype.card_unit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

/-- **The masked reduction's pads under the forms `F`**: every covered batch's at its terminal
(`CBatch.PadAt`), the bit rounds' `8` per covered batch on bits, every merged batch's, and every
circuit's at the GKR form (`GKR.LayeredCircuit.PadsAt`). -/
theorem card_claimPadsOf :
    Fintype.card (ir.ClaimPads d src F Pk) =
      ∑ i : Fin (ir.cbatches d Pk).length,
          Fintype.card ((ir.cbatches d Pk)[i].PadAt (F.batch (ir.cbatches d Pk)[i].idx)) +
        ∑ i : Fin (ir.sumBatches d Pk).length,
          (Fintype.card (((ir.sumBatches d Pk)[i]).cb.PadAt
            (F.batch ((ir.sumBatches d Pk)[i]).cb.idx)) + 8) +
        ∑ i : Fin (ir.mbatches d Pk).length, Fintype.card ((ir.mbatches d Pk)[i]).Pad +
        ∑ i : Fin (ir.sumMBatches d Pk).length,
          (Fintype.card ((ir.sumMBatches d Pk)[i]).mb.Pad + 8) +
        ∑ i, Fintype.card ((ir.circSource d src i).PadsAt F.gkr) +
        Fintype.card (FrobPads (frobB F.commitment Pk.p F.chain)) := by
  unfold ClaimPads
  simp only [Fintype.card_sum, Fintype.card_sigma, SMBatch.Pad, BitPad, Fintype.card_prod,
    Fintype.card_fin]
  ring

end Claim

section Join

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The linear rows of the join's masked row reduction**: the masked reduction's and the tree's output claims. -/
theorem card_forkJoinIp_Lin :
    Fintype.card (forkJoinIp src R).Lin = Fintype.card (ir.fieldMaskedReduction src R.forms
        R.rs).Lin +
      (PEdge.path (ir.spareCell d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) 0
        (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk))
        (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rs)).outClaims := by
  change Fintype.card (((PEdge.path (ir.spareCell d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) 0
      (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk))
      (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rs)).run
        (ir.fieldJoinMaskedReduction src R)).Lin ⊕ Fin _) = _
  rw [Fintype.card_sum, run_card_Lin, Fintype.card_fin]
  rfl

/-- **The masks' own cells of the tree's edges** are the realized edges' kits'. -/
theorem sum_nOwn_fieldEdges (rs : List (REdge (I (ir.domainField d)) R.Pk)) {Pads : Type} [Fintype Pads] :
    ((ir.fieldEdges d R.Pk rs Pads).map fun e => e.kit.masks.nOwn).sum =
      (rs.map fun r => r.kit.masks.nOwn).sum := by
  congr 1
  refine List.ext_getElem (by simp [length_fieldEdges]) fun a h1 h2 => ?_
  simp only [List.getElem_map]
  rw [getElem_fieldEdges]
  rfl

/-- **The product triples of the join's masked row reduction**: the masked reduction's and at most the masks' own
cells. -/
theorem card_forkJoinIp_Q_le :
    Fintype.card (forkJoinIp src R).Q ≤ Fintype.card (ir.fieldMaskedReduction src R.forms R.rs).Q +
      (R.rs.map fun r => r.kit.masks.nOwn).sum := by
  have h := run_card_Q_le (ir.spareCell d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) 0
    (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) (ir.claimCount (d := d) (Pk :=
        R.Pk))
    (claimReads R.rs) (ir.fieldJoinMaskedReduction src R)
  rw [sum_nOwn_fieldEdges R R.rs] at h
  exact h

/-- **The tree's output claims** are at most `laterBound`: the claims that do not read the first
edge's child and `d + 1` per edge (all the claims with no edge). -/
theorem outClaims_le_laterBound (rs : List (REdge (I (ir.domainField d)) R.Pk)) :
    (PEdge.path (ir.spareCell d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) 0
        (ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk))
        (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads rs)).outClaims ≤ laterBound rs := by
  refine le_trans ?_ (card_passing_le rs)
  rw [← map_d_fieldEdges rs (ir.ClaimPads d src R.forms R.Pk)]
  cases h : ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk) with
  | nil =>
    have hr : rs = [] := by
      have hl := congrArg List.length h
      rw [length_fieldEdges] at hl
      exact List.length_eq_zero_iff.1 hl
    have hf : (Finset.univ.filter fun c : Fin (ir.claimCount (d := d) (Pk := R.Pk)) =>
        0 ∉ claimReads rs c) = Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro h0
      have := lt_of_mem_claimReads rs h0
      rw [hr] at this
      exact Nat.not_lt_zero _ this
    rw [hf, Finset.card_univ, Fintype.card_fin]
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact le_rfl
  | cons e es =>
    have := outClaims_cons_le (ir.spareCell d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) 0 e es
      (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads rs)
    rwa [routeAt_np] at this

/-- **The prepared rows of the join's closed reduction**: the masked row reduction's rows and three
rows per product (`Ligero.Routing.PreparedRow`). -/
theorem card_forkPreparedRows :
    forkPreparedRows src R =
      Fintype.card (forkJoinIp src R).Lin + Fintype.card (forkJoinIp src R).Q * 3 := by
  change Fintype.card (Ligero.Routing.PreparedRow _ _) = _
  rw [Fintype.card_congr Ligero.Routing.PreparedRow.equivSum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]

/-- **The root own cells**: the spare cell, the cells at the root, the masks' own cells, the pads. -/
theorem card_rootOwn (rs : List (REdge (I (ir.domainField d)) R.Pk)) (Pads : Type) [Fintype Pads] :
    Fintype.card (ir.RootOwn d R.Pk rs Pads) =
      1 + Fintype.card (ir.RootCell d (rs.map REdge.plan)) + Fintype.card (MaskOwn R.Pk rs) +
        Fintype.card Pads := by
  change @Fintype.card _ (Fintype.ofEquiv _ _) = _
  rw [Fintype.ofEquiv_card]
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

/-- **The masks' own cells**: every realized edge's kit's. -/
theorem card_maskOwn (rs : List (REdge (I (ir.domainField d)) R.Pk)) :
    Fintype.card (MaskOwn R.Pk rs) = (rs.map fun r => r.kit.masks.nOwn).sum := by
  change Fintype.card (Σ a : Fin rs.length, Fin rs[a].kit.masks.nOwn) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Fin.sum_univ_getElem (rs.map fun r => r.kit.masks.nOwn)]
  exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => by simp

/-- **The masked reduction's pads besides the circuits'** at the domain's forms: every covered
batch's at its terminal (`CBatch.PadAt`), the bit rounds' `8` per covered batch on bits, every
merged batch's, and the Frobenius response's (`FrobPads`). -/
def forkPadsOf : ℕ :=
  ∑ i : Fin (ir.cbatches d R.Pk).length,
      Fintype.card ((ir.cbatches d R.Pk)[i].PadAt (R.forms.batch (ir.cbatches d R.Pk)[i].idx)) +
    ∑ i : Fin (ir.sumBatches d R.Pk).length,
      (Fintype.card (((ir.sumBatches d R.Pk)[i]).cb.PadAt
        (R.forms.batch ((ir.sumBatches d R.Pk)[i]).cb.idx)) + 8) +
    ∑ i : Fin (ir.mbatches d R.Pk).length, Fintype.card ((ir.mbatches d R.Pk)[i]).Pad +
    ∑ i : Fin (ir.sumMBatches d R.Pk).length,
      (Fintype.card ((ir.sumMBatches d R.Pk)[i]).mb.Pad + 8) +
    Fintype.card (FrobPads (frobB R.forms.commitment R.Pk.p R.forms.chain))

/-- **The masked reduction's pads**: `forkPadsOf` and every circuit's at the GKR form
(`card_claimPadsOf`). -/
theorem card_claimPads :
    Fintype.card (ir.ClaimPads d src R.forms R.Pk) =
      forkPadsOf R + ∑ i, Fintype.card ((ir.circSource d src i).PadsAt R.forms.gkr) := by
  rw [card_claimPadsOf, forkPadsOf]
  ring

/-- **The cells at the root** are at most the cell keys at no node. -/
theorem card_rootCell_le (es : List PackingEdge) :
    Fintype.card (ir.RootCell d es) ≤
      ((ir.cellKeys d).filter fun k => (ir.cellNode es k).isNone).length := by
  have h := Fintype.card_le_of_injective
    (fun k : ir.RootCell d es =>
      (⟨((ir.cellKeys d).filter fun k => (ir.cellNode es k).isNone).idxOf k.1.1,
        List.idxOf_lt_length_of_mem (List.mem_filter.2 ⟨k.1.2, by simp [k.2]⟩)⟩ :
        Fin ((ir.cellKeys d).filter fun k => (ir.cellNode es k).isNone).length))
    (fun a b hab => by
      have ha : a.1.1 ∈ (ir.cellKeys d).filter fun k => (ir.cellNode es k).isNone :=
        List.mem_filter.2 ⟨a.1.2, by simp [a.2]⟩
      have hb : b.1.1 ∈ (ir.cellKeys d).filter fun k => (ir.cellNode es k).isNone :=
        List.mem_filter.2 ⟨b.1.2, by simp [b.2]⟩
      have := congrArg Fin.val hab
      simp only at this
      exact Subtype.ext (Subtype.ext ((List.idxOf_inj ha).1 this)))
  simpa using h

/-! ## The Frobenius response's numbers

Stated on the ready data, outside the dispatch on whether the domain has the Frobenius response
(`frobB`), so that they read at a domain whose dispatch does not reduce; each is the tree domain's
(or `0`) without the response. -/

/-- **The squaring relations of the Frobenius response**: `D (D − 1) / 2` at a domain with the
response, `D` the relative degree of its squaring-chain edge (`FieldReady.chainIdx`), the elements
of its point (the C++ `layout->nquad`); none without it. -/
def forkFrobRels : ℕ :=
  if frobB R.forms.commitment R.Pk.p R.forms.chain then
    ∑ k : Fin (((R.rsFree[R.chainIdx]?).map fun r => r.plan.degree).getD 0), (k : ℕ)
  else 0

/-- **The Frobenius response's linear rows and its moves**: two each at a domain with the
response (`Frobenius.response`, `Frobenius.rounds`), none without it. -/
def forkFrobRows : ℕ := if frobB R.forms.commitment R.Pk.p R.forms.chain then 2 else 0

/-- **The masks' own cells of the domain's edges**: the free edges' (`FieldReady.rsFree`, the
squaring chain without product rows) at a domain with the Frobenius response, the ready data's
without it. -/
def forkOwnSum : ℕ :=
  if frobB R.forms.commitment R.Pk.p R.forms.chain then (R.rsFree.map fun r => r.kit.masks.nOwn).sum
  else (R.rs.map fun r => r.kit.masks.nOwn).sum

/-- **The stream grant of the Frobenius response's point**: `4 · n · fb` bytes for its `n`
elements (`FieldProof.OpeningTest.elemsGrant`, the C++ `extend_point_budget_for(n)`); none
without the response. -/
def forkFrobGrant : ℕ := FieldProof.OpeningTest.elemsGrant (forkFrobRels R) R.cod.fb

variable {R} in
/-- **At a domain with the Frobenius response the point has the chain's squaring relations.** -/
theorem forkFrobRels_eq (h : R.FrobOk) :
    forkFrobRels R = ∑ k : Fin h.deg, h.child * (k : ℕ) := by
  simp only [forkFrobRels, h.frob, ↓reduceIte, h.child_eq, one_mul]
  rw [List.getElem?_eq_getElem h.chainIdx_lt_free]
  rfl

variable {R} in
/-- **Without the Frobenius response its point has no elements.** -/
theorem forkFrobRels_of_false (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) :
    forkFrobRels R = 0 := by
  rw [forkFrobRels, hb]
  rfl

variable {R} in
/-- **Without the Frobenius response its point has no grant.** -/
theorem forkFrobGrant_of_false (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) :
    forkFrobGrant R = 0 := by
  rw [forkFrobGrant, forkFrobRels_of_false hb]
  simp [FieldProof.OpeningTest.elemsGrant]

variable {R} in
/-- **Without the Frobenius response there are no response rows.** -/
theorem forkFrobRows_of_false (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) :
    forkFrobRows R = 0 := by
  rw [forkFrobRows, hb]
  rfl

variable {R} in
/-- **At a domain with the Frobenius response there are its two rows.** -/
theorem forkFrobRows_of_true (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = true) :
    forkFrobRows R = 2 := by
  rw [forkFrobRows, hb]
  rfl

variable {R} in
/-- **Without the Frobenius response the own cells are the ready data's edges'.** -/
theorem forkOwnSum_of_false (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) :
    forkOwnSum R = (R.rs.map fun r => r.kit.masks.nOwn).sum := by
  rw [forkOwnSum, hb]
  rfl

variable {R} in
/-- **At a domain with the Frobenius response the own cells are the free edges'.** -/
theorem forkOwnSum_of_true (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = true) :
    forkOwnSum R = (R.rsFree.map fun r => r.kit.masks.nOwn).sum := by
  rw [forkOwnSum, hb]
  rfl

/-! ## The circuits' shapes -/

variable (ir) in
/-- **The width bound of circuit `i` of domain `d`** (`circuitWidth`). -/
abbrev circW (d : ℕ) (i : Fin (ir.circs d).length) : ℕ := ir.circuitWidth (ir.circAt d i)

variable (ir) in
/-- **The layers of circuit `i` of domain `d`.** -/
abbrev circL (d : ℕ) (i : Fin (ir.circs d).length) : ℕ := (ir.circuit (ir.circAt d i)).layers

variable {src} in
/-- **Circuit `i` of domain `d` has the program's shape** given the circuits'
correspondence `T` (`CircuitsEnforce.shape`). -/
theorem shape_circAt (T : ir.CircuitsEnforce I src) (i : Fin (ir.circs d).length) :
    (ir.circSource d src i).ShapeAtMost (ir.circW d i) (ir.circL d i) :=
  (shapeAtMost_circSource src i).2 (T.shape _)

variable (ir) in
/-- **The pads' bound of circuit `i` of domain `d` at the GKR form `g`** (`GkrForm.padsWithin` at
its width bound and layers): `layers · (4 · width + 3)` at the two-hand form
(`ShapeAtMost.card_padIdx_le`), `layers · (2 · width + 4)` at the single-hand form
(`ShapeAtMost.shPads_le`). -/
def gkrPadBound (d : ℕ) (i : Fin (ir.circs d).length) (g : GkrForm) : ℕ :=
  g.padsWithin (ir.circW d i) (ir.circL d i)

variable {src} in
/-- **Circuit `i`'s pads at every GKR form are at most `gkrPadBound`** given the circuits'
correspondence `T` (`ShapeAtMost.card_padIdx_le`, `ShapeAtMost.shPads_le`). -/
theorem card_gkrPads_le (T : ir.CircuitsEnforce I src) (i : Fin (ir.circs d).length) :
    ∀ g, Fintype.card ((ir.circSource d src i).PadsAt g) ≤ ir.gkrPadBound d i g
  | .twoHand => (shape_circAt T i).card_padIdx_le
  | .singleHand => (Fintype.card_fin _).trans_le (shape_circAt T i).shPads_le

variable {src R} in
/-- **Circuit `i`'s weights points at the domain's GKR form are within `GkrForm.weightsWithin`**
given the circuits' correspondence `T` (`ShapeAtMost.weightsAt_le`, `handOk_circSource`:
one assertion term per gate at the single-hand form). -/
theorem weightsAt_circAt_le (T : ir.CircuitsEnforce I src) (i : Fin (ir.circs d).length) :
    (ir.circSource d src i).weightsAt R.forms.gkr ≤ R.forms.gkr.weightsWithin (ir.circW d i) :=
  (shape_circAt T i).weightsAt_le
    (ir.handOk_circSource src T.uniqueSingleHand R.formsOk.domain i)

/-! ## The load numbers -/

/-- **The product triples' bound** of the join's masked row reduction at the circuits' tail bounds `gt`. -/
def forkQBound (gt : Fin (ir.circs d).length → ℕ) : ℕ :=
  ∑ i : Fin (ir.cbatches d R.Pk).length, (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).m +
    ∑ i : Fin (ir.sumBatches d R.Pk).length,
      (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).m +
    ∑ i : Fin (ir.mbatches d R.Pk).length, (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).m +
    ∑ i : Fin (ir.sumMBatches d R.Pk).length,
      (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).m +
    ∑ i, gt i + Fintype.card (ir.QuadIdx d) + forkOwnSum R

/-- **The linear rows' bound** of the join's closed reduction at the circuits' tail bounds `gt`, the
Frobenius response's rows included (`forkFrobRows`). -/
def forkLinBound (gt : Fin (ir.circs d).length → ℕ) : ℕ :=
  (ir.cbatches d R.Pk).length + (ir.sumBatches d R.Pk).length + (ir.mbatches d R.Pk).length +
    (ir.sumMBatches d R.Pk).length +
    ∑ i, gt i +
    laterBound R.rs + forkFrobRows R

/-- **The witness rows' bound** of the join's layout at the circuits' pad bounds `gp`: the opening
test's witness rows (`OpeningFig.witnessRows`) of the prefix cells and at most the words and the
root's own cells (`card_rootOwn`). -/
def forkWBound (gp : Fin (ir.circs d).length → ℕ) : ℕ :=
  R.cert.fig.witnessRows (npOf R.Pk R.rs)
    (ir.nwOf d (R.rs.map REdge.plan) +
      (1 + ((ir.cellKeys d).filter fun k => (ir.cellNode (R.rs.map REdge.plan) k).isNone).length +
        forkOwnSum R + (forkPadsOf R + ∑ i, gp i)))

/-- **The load numbers of domain `d`'s forked proof** at the circuits' pad bounds `gp` and tail
bounds `gt` (decidable): the batches', every circuit's GKR reads at its width (`circuitWidth`), the
combinations', the opening test's reads (`OpeningFig.loadElems`) and the Frobenius response's
point (`forkFrobRels`) at most `Lmax` elements. The single-hand GKR's weights points are tested on
their own streams (`ProgramFigures.Check.branchGood`). -/
def ForkLoadNumbers (gp gt : Fin (ir.circs d).length → ℕ) (Lmax : ℕ) : Prop :=
  (∀ i : Fin (ir.cbatches d R.Pk).length,
      max (max (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).n
        (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).k) 3 ≤ Lmax) ∧
  (∀ i : Fin (ir.sumBatches d R.Pk).length,
      max (max (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).n
        (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).k) 3 ≤ Lmax) ∧
  ((∀ i : Fin (ir.mbatches d R.Pk).length,
      max (max ((ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).n + 1)
        (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).k) 3 ≤ Lmax) ∧
    ∀ i : Fin (ir.sumMBatches d R.Pk).length,
      max (max ((ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).n + 1)
        (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).k) 3 ≤ Lmax) ∧
  (∀ i : Fin (ir.circs d).length, max (ir.circuitWidth (ir.circAt d i)) 2 ≤ Lmax) ∧
  ir.claimCount (d := d) (Pk := R.Pk) ≤ Lmax ∧ laterBound R.rs ≤ Lmax ∧
  R.cert.fig.loadElems (forkWBound R gp) (forkLinBound R gt + forkQBound R gt * 3)
    (forkQBound R gt) ≤ Lmax ∧ forkFrobRels R ≤ Lmax

instance (gp gt : Fin (ir.circs d).length → ℕ) (Lmax : ℕ) :
    Decidable (ForkLoadNumbers R gp gt Lmax) := by
  unfold ForkLoadNumbers
  infer_instance

/-- **The load numbers of domain `d`'s forked proof other than the first combination's**
(`ForkLoadNumbers` without the first combination's `nc`; decidable). -/
def ForkRestNumbers (gp gt : Fin (ir.circs d).length → ℕ) (Lmax : ℕ) : Prop :=
  (∀ i : Fin (ir.cbatches d R.Pk).length,
      max (max (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).n
        (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).k) 3 ≤ Lmax) ∧
  (∀ i : Fin (ir.sumBatches d R.Pk).length,
      max (max (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).n
        (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).k) 3 ≤ Lmax) ∧
  ((∀ i : Fin (ir.mbatches d R.Pk).length,
      max (max ((ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).n + 1)
        (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).k) 3 ≤ Lmax) ∧
    ∀ i : Fin (ir.sumMBatches d R.Pk).length,
      max (max ((ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).n + 1)
        (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).k) 3 ≤ Lmax) ∧
  (∀ i : Fin (ir.circs d).length, max (ir.circuitWidth (ir.circAt d i)) 2 ≤ Lmax) ∧
  laterBound R.rs ≤ Lmax ∧
  R.cert.fig.loadElems (forkWBound R gp) (forkLinBound R gt + forkQBound R gt * 3)
    (forkQBound R gt) ≤ Lmax ∧ forkFrobRels R ≤ Lmax

instance (gp gt : Fin (ir.circs d).length → ℕ) (Lmax : ℕ) :
    Decidable (ForkRestNumbers R gp gt Lmax) := by
  unfold ForkRestNumbers
  infer_instance

/-- **The join's witness rows are at most `forkWBound`** without the Frobenius response, at bounds
`gp` on the circuits' pads (`card_rootOwn`, `OpeningFig.witnessRows_mono`). -/
theorem forkWitnessRows_le (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false)
    {gp : Fin (ir.circs d).length → ℕ}
    (hp : ∀ i, Fintype.card ((ir.circSource d src i).PadsAt R.forms.gkr) ≤ gp i) :
    forkWitnessRows src R ≤ forkWBound R gp := by
  have hgp : ∑ i, Fintype.card ((ir.circSource d src i).PadsAt R.forms.gkr) ≤ ∑ i, gp i :=
    Finset.sum_le_sum fun i _ => hp i
  have hO : Fintype.card (ir.RootOwn d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) ≤
      1 + ((ir.cellKeys d).filter fun k => (ir.cellNode (R.rs.map REdge.plan) k).isNone).length +
        forkOwnSum R + (forkPadsOf R + ∑ i, gp i) := by
    rw [card_rootOwn R R.rs, card_maskOwn R R.rs, card_claimPads, forkOwnSum_of_false hb]
    have := card_rootCell_le (ir := ir) (d := d) (R.rs.map REdge.plan)
    omega
  show R.numbers.witnessRows (npOf R.Pk R.rs) (ir.nwOf d (R.rs.map REdge.plan))
      (ir.RootOwn d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) ≤ forkWBound R gp
  rw [R.witnessRows_numbers]
  exact FigCheck.OpeningFig.witnessRows_mono _ _ (Nat.add_le_add_left hO _)

/-- **The masked reduction's products and the domain's own cells are at most `forkQBound`** at
bounds `gt` on the circuits' tails' depths (`card_fieldMaskedReduction_Q`). -/
theorem card_maskedQ_le {gt : Fin (ir.circs d).length → ℕ}
    (ht : ∀ i, (ir.circSource d src i).tail.depth + 1 ≤ gt i) :
    Fintype.card (ir.fieldMaskedReduction src R.forms R.rs).Q + forkOwnSum R ≤ forkQBound R gt := by
  have hgt : ∑ i, ((ir.circSource d src i).tail.depth + 1) ≤ ∑ i, gt i :=
    Finset.sum_le_sum fun i _ => ht i
  rw [card_fieldMaskedReduction_Q]
  have hq : ∑ i, (ir.circSource d src i).quadsAt R.forms.gkr ≤
      ∑ i, ((ir.circSource d src i).tail.depth + 1) :=
    Finset.sum_le_sum fun i _ => (ir.circSource d src i).quadsAt_le _
  have hc : ∑ i : Fin (ir.cbatches d R.Pk).length,
      BatchedZerocheck.quadsAt (R.forms.batch (ir.cbatches d R.Pk)[i].idx)
        (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).m ≤
      ∑ i : Fin (ir.cbatches d R.Pk).length, (ir.colsBatchAt R.rs Unit (ir.cbatches d
          R.Pk)[i]).m :=
    Finset.sum_le_sum fun i _ => BatchedZerocheck.quadsAt_le _ _
  have hs : ∑ i : Fin (ir.sumBatches d R.Pk).length,
      BatchedZerocheck.quadsAt (R.forms.batch (ir.sumBatches d R.Pk)[i].cb.idx)
        (ir.bitsBatchAt R.rs Unit (ir.sumBatches d R.Pk)[i].cb).m ≤
      ∑ i : Fin (ir.sumBatches d R.Pk).length,
        (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).m :=
    Finset.sum_le_sum fun i _ => BatchedZerocheck.quadsAt_le _ _
  unfold forkQBound
  omega

/-- **The join's products are at most `forkQBound`** without the Frobenius response, at bounds `gt`
on the circuits' tails' depths (`card_forkJoinIp_Q_le`, `card_maskedQ_le`). -/
theorem card_forkJoinIp_Q_le_forkQBound (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false)
    {gt : Fin (ir.circs d).length → ℕ}
    (ht : ∀ i, (ir.circSource d src i).tail.depth + 1 ≤ gt i) :
    Fintype.card (forkJoinIp src R).Q ≤ forkQBound R gt :=
  (card_forkJoinIp_Q_le src R).trans
    (le_of_eq_of_le (by rw [forkOwnSum_of_false hb]) (card_maskedQ_le src R ht))

/-- **The masked reduction's linear rows, `laterBound` and the Frobenius response's rows are at
most `forkLinBound`** at bounds `gt` on the circuits' tails' depths
(`card_fieldMaskedReduction_Lin`). -/
theorem card_maskedLin_le {gt : Fin (ir.circs d).length → ℕ}
    (ht : ∀ i, (ir.circSource d src i).tail.depth + 1 ≤ gt i) :
    Fintype.card (ir.fieldMaskedReduction src R.forms R.rs).Lin + laterBound R.rs + forkFrobRows R ≤
      forkLinBound R gt := by
  have hgt : ∑ i, ((ir.circSource d src i).tail.depth + 1) ≤ ∑ i, gt i :=
    Finset.sum_le_sum fun i _ => ht i
  rw [card_fieldMaskedReduction_Lin]
  simp only [GKR.LayeredCircuit.linAt_eq]
  unfold forkLinBound
  omega

/-- **The join's prepared rows are at most `forkLinBound + 3 · forkQBound`** without the Frobenius
response, at bounds `gt` on the circuits' tails' depths (`card_forkPreparedRows`,
`card_forkJoinIp_Lin`). -/
theorem forkPreparedRows_le (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false)
    {gt : Fin (ir.circs d).length → ℕ}
    (ht : ∀ i, (ir.circSource d src i).tail.depth + 1 ≤ gt i) :
    forkPreparedRows src R ≤ forkLinBound R gt + forkQBound R gt * 3 := by
  have hQ := card_forkJoinIp_Q_le_forkQBound src R hb ht
  have hL := card_maskedLin_le src R ht
  have ho := outClaims_le_laterBound src R R.rs
  rw [card_forkPreparedRows, card_forkJoinIp_Lin]
  omega

/-- **The opening test's reads at the circuits' shapes**: `OpeningFig.loadElems` at the witness
rows' bound (`forkWBound` at the pads' bound of the domain's GKR form, `gkrPadBound`), the prepared
rows' bound and the products' bound at the circuits' layers (`forkLinBound`, `forkQBound`). -/
def forkElemsFig : ℕ :=
  R.cert.fig.loadElems (forkWBound R fun i => ir.gkrPadBound d i R.forms.gkr)
    (forkLinBound R (ir.circL d) + forkQBound R (ir.circL d) * 3) (forkQBound R (ir.circL d))

variable {src} in
/-- **The opening test's reads are at most `forkElemsFig`** without the Frobenius response, given
the circuits' correspondence `T` (`FieldReady.elems_numbers_le`, `forkWitnessRows_le`,
`forkPreparedRows_le`, `card_gkrPads_le`). -/
theorem forkElems_le (T : ir.CircuitsEnforce I src)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) :
    (ir.fieldFork src R hb).join.domain.cpData.transcript.commitElems +
      (ir.fieldFork src R hb).join.domain.cpData.transcript.testElems ≤ forkElemsFig R := by
  show (ir.fieldForkJoin src R hb).cpData.transcript.commitElems +
    (ir.fieldForkJoin src R hb).cpData.transcript.testElems ≤ forkElemsFig R
  exact (R.elems_numbers_le (R.joinFree src hb)).trans
    (FigCheck.OpeningFig.loadElems_mono _
      (forkWitnessRows_le src R hb fun i => card_gkrPads_le T i _)
      (forkPreparedRows_le src R hb fun i => (shape_circAt T i).tail_depth)
      (card_forkJoinIp_Q_le_forkQBound src R hb fun i => (shape_circAt T i).tail_depth))

/-- **`forkWBound` grows with the pads' bounds.** -/
theorem forkWBound_mono {gp gp' : Fin (ir.circs d).length → ℕ} (h : ∀ i, gp i ≤ gp' i) :
    forkWBound R gp ≤ forkWBound R gp' := by
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  unfold forkWBound
  exact FigCheck.OpeningFig.witnessRows_mono _ _ (by omega)

/-- **`forkQBound` grows with the tails' bounds.** -/
theorem forkQBound_mono {gt gt' : Fin (ir.circs d).length → ℕ} (h : ∀ i, gt i ≤ gt' i) :
    forkQBound R gt ≤ forkQBound R gt' := by
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  unfold forkQBound
  omega

/-- **`forkLinBound` grows with the tails' bounds.** -/
theorem forkLinBound_mono {gt gt' : Fin (ir.circs d).length → ℕ} (h : ∀ i, gt i ≤ gt' i) :
    forkLinBound R gt ≤ forkLinBound R gt' := by
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  unfold forkLinBound
  omega

/-- **`forkElemsFig` is at most the reads at larger bounds** `gp` on the circuits' pads and `gt`
on their layers (`OpeningFig.loadElems_mono`). -/
theorem forkElemsFig_le {gp gt : Fin (ir.circs d).length → ℕ}
    (hgp : ∀ i, ir.gkrPadBound d i R.forms.gkr ≤ gp i) (hgt : ∀ i, ir.circL d i ≤ gt i) :
    forkElemsFig R ≤
      R.cert.fig.loadElems (forkWBound R gp) (forkLinBound R gt + forkQBound R gt * 3)
        (forkQBound R gt) :=
  have hL := forkLinBound_mono R hgt
  have hQ := forkQBound_mono R hgt
  FigCheck.OpeningFig.loadElems_mono _ (forkWBound_mono R hgp) (by omega) hQ

/-! ## The opening test's grant -/

/-- **The opening test's largest grant of domain `d`'s join at the circuits' shapes**: its commit
rounds' and its proof phase's (`OpeningFig.commitGrant`, `OpeningFig.proofGrant`) at the witness
rows' bound `forkWBound` at the pads' bound of the domain's GKR form (`gkrPadBound`) and the
prepared rows' bound at the circuits' layers; none at Ligero. -/
def forkOpeningGrant : ℕ :=
  max (R.cert.fig.commitGrant (forkWBound R fun i => ir.gkrPadBound d i R.forms.gkr) R.cod.fb)
    (R.cert.fig.proofGrant (forkWBound R fun i => ir.gkrPadBound d i R.forms.gkr)
      (forkLinBound R (ir.circL d) + forkQBound R (ir.circL d) * 3) R.cod.fb)

variable {src R} in
/-- **The opening test's grants are at most `forkOpeningGrant`** without the Frobenius response,
given the circuits' correspondence `T` (`CircuitsEnforce`; `forkWitnessRows_le`,
`forkPreparedRows_le`, `card_gkrPads_le`). -/
theorem forkOpeningGrant_le (T : ir.CircuitsEnforce I src)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) :
    max (R.cert.fig.commitGrant (forkWitnessRows src R) R.cod.fb)
      (R.cert.fig.proofGrant (forkWitnessRows src R) (forkPreparedRows src R) R.cod.fb) ≤
      forkOpeningGrant R := by
  have hW := forkWitnessRows_le src R hb fun i => card_gkrPads_le T i R.forms.gkr
  have hP := forkPreparedRows_le src R hb fun i => (shape_circAt T i).tail_depth
  exact max_le_max (FigCheck.OpeningFig.commitGrant_mono _ hW _)
    (FigCheck.OpeningFig.proofGrant_mono _ hW hP _)

/-! ## The branches' grant -/

/-- **The branches' largest grant of domain `d` at the circuits' shapes**: the GKR weights points'
at the domain's GKR form and widest circuit (`GkrForm.grantWithin` at `gkrWidth`); the batch phases
grant nothing at every terminal. -/
def forkBranchGrant : ℕ := R.forms.gkr.grantWithin (ir.gkrWidth d) R.cod.fb

variable {src R} in
/-- **Every branch's largest grant is within the GKR form's grant at the widest circuit** when
neither field reader grants, given the circuits' correspondence `T`: the batch phases grant
nothing (`AffineBatch.grant_codecAt`), GKR's readers its codec's grant (`GKR.LayeredCircuit.grantAt`,
`ShapeAtMost.grantAt_le`, `circuitWidth_le_gkrWidth`). -/
theorem branchReaders_maxGrant_le (T : ir.CircuitsEnforce I src)
    (rs : List (REdge (I (ir.domainField d)) R.Pk)) (fb : ℕ)
    {r : FieldProof.FieldReaders (I (ir.domainField d)).K} (hr : r.Ungranted) :
    (j : ir.BranchIdx d R.Pk) →
      (branchReaders src R rs fb r j).maxGrant ≤ R.forms.gkr.grantWithin (ir.gkrWidth d) fb
  | .inl (.inl (.inl i)) => (SpecReaders.Ungranted.maxGrant_eq
      (rd := branchReaders src R rs fb r (.inl (.inl (.inl i))))
      (FieldProof.Part.Codec.readers_ungranted _ fb hr rfl)).trans_le (Nat.zero_le _)
  | .inl (.inl (.inr i)) => (SpecReaders.Ungranted.maxGrant_eq
      (rd := branchReaders src R rs fb r (.inl (.inl (.inr i))))
      (SpecReaders.AllGranted.append (FieldProof.Part.Codec.readers_ungranted _ fb hr rfl)
        (BatchedZerocheck.roundReaders_ungranted hr.elem 2 4))).trans_le (Nat.zero_le _)
  | .inl (.inr (.inl i)) => (SpecReaders.Ungranted.maxGrant_eq
      (rd := branchReaders src R rs fb r (.inl (.inr (.inl i))))
      (BatchedZerocheck.fusedReaders_ungranted hr.elem _ _ _ _)).trans_le (Nat.zero_le _)
  | .inl (.inr (.inr i)) => (SpecReaders.Ungranted.maxGrant_eq
      (rd := branchReaders src R rs fb r (.inl (.inr (.inr i))))
      (SpecReaders.AllGranted.append (BatchedZerocheck.fusedReaders_ungranted hr.elem _ _ _ _)
        (BatchedZerocheck.roundReaders_ungranted hr.elem 2 4))).trans_le (Nat.zero_le _)
  | .inr _ => SpecReaders.maxGrant_le_iff.2 (FieldProof.Part.Codec.ofList_readers_allGranted _ fb r
      (fun i => SpecReaders.maxGrant_le_iff.1
        ((FieldProof.Part.Codec.maxGrant_readers _ fb hr).trans_le
          (((shape_circAt T i).grantAt_le fb
              (ir.handOk_circSource src T.uniqueSingleHand R.formsOk.domain i)).trans
            (GkrForm.grantWithin_mono (ir.circuitWidth_le_gkrWidth i) fb _))))
      (List.finRange _))

/-! ## The loads -/

/-- **The challenge reads of domain `d`'s forked proof have at most `Lmax` elements**: every
batch's `max (max n k) 3` (`max (max (n + 1) k) 3` merged, `γ` read with `ρ`), every circuit's
GKR `max outDim 2`, the first combination's `nc`, every later stage's at most `laterBound`, the
opening test's at its figure (`forkElemsFig`) and the Frobenius response's point
(`forkFrobRels`); the single-hand GKR's weights points are bounded on their own
(`branchReaders_allGranted`). Stated on the ready data, outside the dispatch on the Frobenius
response. -/
def ForkLoadSizesLe (Lmax : ℕ) : Prop :=
  (∀ i : Fin (ir.cbatches d R.Pk).length, max (max (ir.colsBatchAt R.rs (ir.ClaimPads d src
      R.forms R.Pk) (ir.cbatches d R.Pk)[i]).n
      (ir.colsBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) (ir.cbatches d R.Pk)[i]).k) 3 ≤ Lmax) ∧
  (∀ i : Fin (ir.sumBatches d R.Pk).length,
      max (max (ir.bitsBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumBatches d
          R.Pk)[i]).cb).n
        (ir.bitsBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumBatches d R.Pk)[i]).cb).k)
            3 ≤ Lmax) ∧
  ((∀ i : Fin (ir.mbatches d R.Pk).length, max (max ((ir.mergedBatchAt R.rs (ir.ClaimPads d src
      R.forms R.Pk) (ir.mbatches d R.Pk)[i]).n + 1)
      (ir.mergedBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) (ir.mbatches d R.Pk)[i]).k) 3 ≤
          Lmax) ∧
    ∀ i : Fin (ir.sumMBatches d R.Pk).length,
      max (max ((ir.mergedBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumMBatches d
          R.Pk)[i]).mb).n + 1)
        (ir.mergedBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumMBatches d
            R.Pk)[i]).mb).k) 3 ≤ Lmax) ∧
  (∀ i : Fin (ir.circs d).length, max (ir.circSource d src i).outDim 2 ≤ Lmax) ∧
  ir.claimCount (d := d) (Pk := R.Pk) ≤ Lmax ∧ laterBound R.rs ≤ Lmax ∧
  forkElemsFig R ≤ Lmax ∧ forkFrobRels R ≤ Lmax

/-- **The challenge reads of domain `d`'s forked proof other than the first combination have at
most `Lmax` elements** (`ForkLoadSizesLe` without the first combination's `nc`). -/
def ForkRestSizesLe (Lmax : ℕ) : Prop :=
  (∀ i : Fin (ir.cbatches d R.Pk).length, max (max (ir.colsBatchAt R.rs (ir.ClaimPads d src
      R.forms R.Pk) (ir.cbatches d R.Pk)[i]).n
      (ir.colsBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) (ir.cbatches d R.Pk)[i]).k) 3 ≤ Lmax) ∧
  (∀ i : Fin (ir.sumBatches d R.Pk).length,
      max (max (ir.bitsBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumBatches d
          R.Pk)[i]).cb).n
        (ir.bitsBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumBatches d R.Pk)[i]).cb).k)
            3 ≤ Lmax) ∧
  ((∀ i : Fin (ir.mbatches d R.Pk).length, max (max ((ir.mergedBatchAt R.rs (ir.ClaimPads d src
      R.forms R.Pk) (ir.mbatches d R.Pk)[i]).n + 1)
      (ir.mergedBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) (ir.mbatches d R.Pk)[i]).k) 3 ≤
          Lmax) ∧
    ∀ i : Fin (ir.sumMBatches d R.Pk).length,
      max (max ((ir.mergedBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumMBatches d
          R.Pk)[i]).mb).n + 1)
        (ir.mergedBatchAt R.rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumMBatches d
            R.Pk)[i]).mb).k) 3 ≤ Lmax) ∧
  (∀ i : Fin (ir.circs d).length, max (ir.circSource d src i).outDim 2 ≤ Lmax) ∧
  laterBound R.rs ≤ Lmax ∧ forkElemsFig R ≤ Lmax ∧ forkFrobRels R ≤ Lmax

/-- **The load numbers give the load sizes** at bounds `gp` on the circuits' pads and `gt` on their
layers at least the shapes' (`forkElemsFig_le`). -/
theorem forkLoadSizesLe_of {gp gt : Fin (ir.circs d).length → ℕ} {Lmax : ℕ}
    (hgp : ∀ i, ir.gkrPadBound d i R.forms.gkr ≤ gp i) (hgt : ∀ i, ir.circL d i ≤ gt i)
    (ho : ∀ i, (ir.circSource d src i).outDim ≤ ir.circuitWidth (ir.circAt d i))
    (h : ForkLoadNumbers R gp gt Lmax) : ForkLoadSizesLe src R Lmax := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, fun i => (max_le_max (ho i) le_rfl).trans (h4 i), h5, h6,
    (forkElemsFig_le R hgp hgt).trans h7, h8⟩

/-- **The rest numbers give the rest sizes** (`forkElemsFig_le`). -/
theorem forkRestSizesLe_of {gp gt : Fin (ir.circs d).length → ℕ} {Lmax : ℕ}
    (hgp : ∀ i, ir.gkrPadBound d i R.forms.gkr ≤ gp i) (hgt : ∀ i, ir.circL d i ≤ gt i)
    (ho : ∀ i, (ir.circSource d src i).outDim ≤ ir.circuitWidth (ir.circAt d i))
    (h : ForkRestNumbers R gp gt Lmax) : ForkRestSizesLe src R Lmax := by
  obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, fun i => (max_le_max (ho i) le_rfl).trans (h4 i), h6,
    (forkElemsFig_le R hgp hgt).trans h7, h8⟩

variable {src R}

/-- The reads other than the first combination's are within the load sizes' `Lmax`. -/
theorem ForkLoadSizesLe.rest {Lmax : ℕ} (h : ForkLoadSizesLe src R Lmax) :
    ForkRestSizesLe src R Lmax :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- **The loads of the batch branches' readers** are at most `Lmax` elements at the field element
reader or the nonzero reader's load: every batch phase within its codec's load bound at its
terminal (`AffineBatch.loadBound`: `max (max n k) 3` elements and the nonzero reader, which the
linear terminal reads). -/
theorem batchReaders_allLoads (rs : List (REdge (I (ir.domainField d)) R.Pk)) (fb : ℕ)
    (r : FieldProof.FieldReaders (I (ir.domainField d)).K)
    {Lmax : ℕ} (hL : ForkRestSizesLe src R Lmax) :
    ∀ j, (branchReaders src R rs fb r (.inl j)).AllLoads (· ≤ (r.elem.load.nsmul Lmax).max
      r.nonzero.load)
  | .inl (.inl i) => (FieldProof.Part.Codec.readers_allLoads _ fb r).mono fun _ h =>
      h.trans ⟨max_le_max (Load.nsmul_le_nsmul _ (hL.1 i)).draws le_rfl,
        max_le_max (Load.nsmul_le_nsmul _ (hL.1 i)).bytes le_rfl⟩
  | .inl (.inr i) => SpecReaders.append_allLoads
      ((FieldProof.Part.Codec.readers_allLoads _ fb r).mono fun _ h =>
        h.trans ⟨max_le_max (Load.nsmul_le_nsmul _ (hL.2.1 i)).draws le_rfl,
          max_le_max (Load.nsmul_le_nsmul _ (hL.2.1 i)).bytes le_rfl⟩)
      (BatchedZerocheck.roundReaders_allLoads r.elem 2 _ (((show r.elem.load ≤
        r.elem.load.nsmul 1 from ⟨by simp [Load.nsmul], by simp [Load.nsmul]⟩).trans
        (Load.nsmul_le_nsmul _ (le_trans (by omega) (hL.2.1 i)))).trans
          (Load.le_max_left _ _)) 4)
  | .inr (.inl i) => (BatchedZerocheck.fusedReaders_allLoads r.elem).mono fun _ h =>
      (h.trans (Load.nsmul_le_nsmul _ (hL.2.2.1.1 i))).trans (Load.le_max_left _ _)
  | .inr (.inr i) => SpecReaders.append_allLoads
      ((BatchedZerocheck.fusedReaders_allLoads r.elem).mono fun _ h =>
        (h.trans (Load.nsmul_le_nsmul _ (hL.2.2.1.2 i))).trans (Load.le_max_left _ _))
      (BatchedZerocheck.roundReaders_allLoads r.elem 2 _ (((show r.elem.load ≤
        r.elem.load.nsmul 1 from ⟨by simp [Load.nsmul], by simp [Load.nsmul]⟩).trans
        (Load.nsmul_le_nsmul _ (le_trans (by omega) (hL.2.2.1.2 i)))).trans
          (Load.le_max_left _ _)) 4)

/-- **The loads of the branches' readers** are at most `Lmax` elements at the field element reader
or the nonzero reader's load, at every form, when every circuit's weights points at the GKR form
draw at most `Lmax` elements: the batch branches' (`batchReaders_allLoads`), GKR's readers within
`max outDim 2` elements and the weights points', and the nonzero reader, which the single-hand form
reads (`LayeredCircuit.readers_codecAt_allLoads`). -/
theorem branchReaders_allLoads (rs : List (REdge (I (ir.domainField d)) R.Pk)) (fb : ℕ)
    (r : FieldProof.FieldReaders (I (ir.domainField d)).K)
    {Lmax : ℕ} (hL : ForkRestSizesLe src R Lmax)
    (hw : ∀ i, (ir.circSource d src i).weightsAt R.forms.gkr ≤ Lmax) :
    ∀ j, (branchReaders src R rs fb r j).AllLoads (· ≤ (r.elem.load.nsmul Lmax).max
      r.nonzero.load)
  | .inl j => batchReaders_allLoads rs fb r hL j
  | .inr _ => FieldProof.Part.Codec.ofList_readers_allLoads _ fb r (fun i =>
      ((ir.circSource d src i).readers_codecAt_allLoads (ir.circNodes d src i)
          (ir.treeInputForms rs (ir.ClaimPads d src R.forms R.Pk) (ir.circAt d i)
            (src (ir.circAt d i)).d) fb r _ _ _).mono fun _ h =>
        h.trans ⟨max_le_max (Load.nsmul_le_nsmul _ (max_le (hL.2.2.2.1 i) (hw i))).draws le_rfl,
          max_le_max (Load.nsmul_le_nsmul _ (max_le (hL.2.2.2.1 i) (hw i))).bytes le_rfl⟩) _

/-- **The loads of the branches' readers where no reader reads the nonzero reader**
(`FieldReady.readsNonzeroB`) are at most `Lmax` elements at the field element reader: every
covered batch at the product terminal (`BatchedZerocheck.readers_allLoads`), the merged batches,
and the two-hand GKR (`SpecReaders.sourceInteraction_allLoads`). -/
theorem branchReaders_allLoads_elem (hn : R.readsNonzeroB = false)
    (rs : List (REdge (I (ir.domainField d)) R.Pk)) (fb : ℕ)
    (r : FieldProof.FieldReaders (I (ir.domainField d)).K)
    {Lmax : ℕ} (hL : ForkRestSizesLe src R Lmax) :
    ∀ j, (branchReaders src R rs fb r j).AllLoads (· ≤ r.elem.load.nsmul Lmax)
  | .inl (.inl (.inl i)) =>
    (ir.colsBatchAt rs (ir.ClaimPads d src R.forms R.Pk) (ir.cbatches d
        R.Pk)[i]).readers_codecAt_of (Pub := ir.DomainPub I) fb r
      (Q := fun rs' => rs'.AllLoads (· ≤ r.elem.load.nsmul Lmax))
      ((BatchedZerocheck.readers_allLoads r.elem).mono fun _ h =>
        h.trans (Load.nsmul_le_nsmul _ (hL.1 i))) _ _ _ _
      (R.cbatch_of_readsNonzeroB hn (List.getElem_mem _))
  | .inl (.inl (.inr i)) => SpecReaders.append_allLoads
      ((ir.bitsBatchAt rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumBatches d
          R.Pk)[i]).cb).readers_codecAt_of (Pub := ir.DomainPub I) fb r
        (Q := fun rs' => rs'.AllLoads (· ≤ r.elem.load.nsmul Lmax))
        ((BatchedZerocheck.readers_allLoads r.elem).mono fun _ h =>
          h.trans (Load.nsmul_le_nsmul _ (hL.2.1 i))) _ _ _ _
        (R.sumBatch_of_readsNonzeroB hn (List.getElem_mem _)))
      (BatchedZerocheck.roundReaders_allLoads r.elem 2 _ ((show r.elem.load ≤
        r.elem.load.nsmul 1 from ⟨by simp [Load.nsmul], by simp [Load.nsmul]⟩).trans
        (Load.nsmul_le_nsmul _ (le_trans (by omega) (hL.2.1 i)))) 4)
  | .inl (.inr (.inl i)) => (BatchedZerocheck.fusedReaders_allLoads r.elem).mono fun _ h =>
      h.trans (Load.nsmul_le_nsmul _ (hL.2.2.1.1 i))
  | .inl (.inr (.inr i)) => SpecReaders.append_allLoads
      ((BatchedZerocheck.fusedReaders_allLoads r.elem).mono fun _ h =>
        h.trans (Load.nsmul_le_nsmul _ (hL.2.2.1.2 i)))
      (BatchedZerocheck.roundReaders_allLoads r.elem 2 _ ((show r.elem.load ≤
        r.elem.load.nsmul 1 from ⟨by simp [Load.nsmul], by simp [Load.nsmul]⟩).trans
        (Load.nsmul_le_nsmul _ (le_trans (by omega) (hL.2.2.1.2 i)))) 4)
  | .inr _ => FieldProof.Part.Codec.ofList_readers_allLoads _ fb r (fun i =>
      (ir.circSource d src i).readers_codecAt_of (ir.circNodes d src i) (ir.treeInputForms rs
          (ir.ClaimPads d src R.forms R.Pk) (ir.circAt d i) (src (ir.circAt d i)).d) fb r
        (Q := fun rs' => rs'.AllLoads (· ≤ r.elem.load.nsmul Lmax))
        ((SpecReaders.sourceInteraction_allLoads r.elem _ _).mono fun _ h =>
          h.trans (Load.nsmul_le_nsmul _ (hL.2.2.2.1 i))) _ _ _
        (R.gkr_of_readsNonzeroB hn)) _

/-- **The loads of the branches' readers are within the domain's load figure**
(`FieldReady.loadFig`): at most `Lmax` elements at the field element reader, and the nonzero
reader's load where some reader reads it (`branchReaders_allLoads`,
`FieldReady.branchLoad_le_loadFig`; `branchReaders_allLoads_elem` elsewhere), when every circuit's
weights points at the GKR form draw at most `Lmax` elements. -/
theorem branchReaders_allLoads_loadFig (rs : List (REdge (I (ir.domainField d)) R.Pk)) (fb : ℕ)
    {Lmax : ℕ} (hL : ForkRestSizesLe src R Lmax)
    (hw : ∀ i, (ir.circSource d src i).weightsAt R.forms.gkr ≤ Lmax) (j : ir.BranchIdx d R.Pk) :
    (branchReaders src R rs fb R.cod.readers j).AllLoads (· ≤ R.loadFig Lmax) := by
  cases hn : R.readsNonzeroB
  · exact (branchReaders_allLoads_elem hn rs fb R.cod.readers hL j).mono
      fun _ h => h.trans (R.nsmul_le_loadFig le_rfl)
  · exact (branchReaders_allLoads rs fb R.cod.readers hL hw j).mono
      fun _ h => h.trans (R.branchLoad_le_loadFig hn Lmax)

/-- **Circuit `i`'s weights points at the domain's GKR form are within `GkrForm.weightsWithin` at
the domain's GKR width** (`weightsAt_circAt_le`, `circuitWidth_le_gkrWidth`), given the circuits'
correspondence `T`. -/
theorem weightsAt_le_gkrWidth (T : ir.CircuitsEnforce I src) (i : Fin (ir.circs d).length) :
    (ir.circSource d src i).weightsAt R.forms.gkr ≤ R.forms.gkr.weightsWithin (ir.gkrWidth d) :=
  (weightsAt_circAt_le T i).trans
    (GkrForm.weightsWithin_mono (ir.circuitWidth_le_gkrWidth i) _)

/-- **The branches' loads at their grants satisfy `good`**, a predicate larger grants keep, when
every load within the domain's load figure (`FieldReady.loadFig`) at `Lmax` reads passes at grant
`0`, and every GKR weights point of `m` elements, at most `weightsWithin` at the domain's GKR width,
passes at every grant from `elemsGrant m` and every load within `m` field elements', given the
circuits' correspondence `T`: the batch branches and the two-hand GKR by their loads
(`batchReaders_allLoads`, `branchReaders_allLoads_elem`), the single-hand GKR's weights points at
their own grants (`LayeredCircuit.readers_codecAt_allGranted`). -/
theorem branchReaders_allGranted (T : ir.CircuitsEnforce I src)
    (rs : List (REdge (I (ir.domainField d)) R.Pk)) (fb : ℕ) {Lmax : ℕ}
    (hL : ForkRestSizesLe src R Lmax) {good : ℕ → Load → Prop} (hg : ∀ g L, good 0 L → good g L)
    (hrest : ∀ L, L ≤ R.loadFig Lmax → good 0 L)
    (hw : ∀ m ≤ R.forms.gkr.weightsWithin (ir.gkrWidth d), ∀ g L,
      FieldProof.OpeningTest.elemsGrant m fb ≤ g → L ≤ R.cod.rd.load.nsmul m → good g L)
    (j : ir.BranchIdx d R.Pk) : (branchReaders src R rs fb R.cod.readers j).AllGranted good := by
  cases hn : R.readsNonzeroB
  · exact SpecReaders.AllGranted.of_allLoads hg
      ((branchReaders_allLoads_elem hn rs fb R.cod.readers hL j).mono
        fun _ h => hrest _ (h.trans (R.nsmul_le_loadFig le_rfl)))
  · have hfig : ∀ L, L ≤ (R.cod.readers.elem.load.nsmul Lmax).max R.cod.readers.nonzero.load →
        good 0 L := fun L h => hrest L (h.trans (R.branchLoad_le_loadFig hn Lmax))
    rcases j with j | _
    · exact SpecReaders.AllGranted.of_allLoads hg
        ((batchReaders_allLoads rs fb R.cod.readers hL j).mono hfig)
    · exact FieldProof.Part.Codec.ofList_readers_allGranted _ fb R.cod.readers
        (fun i => (ir.circSource d src i).readers_codecAt_allGranted (ir.circNodes d src i)
          (ir.treeInputForms rs (ir.ClaimPads d src R.forms R.Pk) (ir.circAt d i)
            (src (ir.circAt d i)).d) fb R.cod.readers_ungranted hg
          (fun L h => hfig L (h.trans ⟨max_le_max (Load.nsmul_le_nsmul _ (hL.2.2.2.1 i)).draws
            le_rfl, max_le_max (Load.nsmul_le_nsmul _ (hL.2.2.2.1 i)).bytes le_rfl⟩))
          R.forms.gkr (fun m hm => hw m (hm.trans (weightsAt_le_gkrWidth T i))) _ _) _

/-- **The loads of the join's opening test's proof-phase readers** without the Frobenius response
are at most the domain's load figure (`FieldReady.loadFig`), given the circuits' correspondence
`T` (`fieldFork_loadBound_le`, `forkElems_le`). -/
theorem forkLigeroReaders_allLoads (T : ir.CircuitsEnforce I src)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) (gl : ℕ) {Lmax : ℕ}
    (hL : forkElemsFig R ≤ Lmax) :
    ((ir.fieldFork src R hb).join.domain.cpData.transcript.readers R.cod.rd gl).AllLoads
      (· ≤ R.loadFig Lmax) :=
  ((ir.fieldFork src R hb).join.domain.cpData.laws.readers_allLoads R.cod.rd gl).mono fun _ h =>
    h.trans ((fieldFork_loadBound_le src R hb).trans (R.loadFig_mono
      (le_trans (Nat.le_add_left _ _) ((forkElems_le R T hb).trans hL))))

/-- **Every stage's touching claims' reads are within the load figure**: the first's at most
`claimCount`, every later one's at most `laterBound`. -/
theorem stages_le_loadFig (rs : List (REdge (I (ir.domainField d)) R.Pk)) {Lmax : ℕ} (hc : ir.claimCount (d := d) (Pk := R.Pk) ≤ Lmax)
    (hL : laterBound rs ≤ Lmax) :
    StagesOk (fun _ n => R.cod.rd.load.nsmul n ≤ R.loadFig Lmax)
      (ir.spareCell d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) 0
      (ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) (ir.claimCount (d := d) (Pk :=
          R.Pk))
      (claimReads rs) :=
  stagesOk_of_bound _ 0 _ _ _ (fun n hn => R.nsmul_le_loadFig (hn.trans hc)) fun _ n hn => by
    refine R.nsmul_le_loadFig (le_trans ?_ hL)
    rw [routeAt_np, map_d_fieldEdges] at hn
    exact hn.trans (card_passing_le rs)

/-- **The loads of the join's readers** without the Frobenius response are at most the domain's
load figure, given the circuits' correspondence `T`. -/
theorem forkJoinReaders_allLoads (T : ir.CircuitsEnforce I src)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) (g : ForkGrants)
    {Lmax : ℕ} (hL : ForkLoadSizesLe src R Lmax) :
    (forkJoinReaders src R hb R.cod.rd g).AllLoads (· ≤ R.loadFig Lmax) :=
  SpecReaders.append_allLoads (runReaders_allLoads R.cod.rd _ _ 0 _ _ _ _ _ (fun i => i.1.elim0)
    (stages_le_loadFig R.rs hL.2.2.2.2.1 hL.rest.2.2.2.2.1))
    (forkLigeroReaders_allLoads T hb _ hL.rest.2.2.2.2.2.1)

/-- **The join's readers at their grants** without the Frobenius response: a predicate `good` that
larger grants keep holds at every round when it holds at grant `0` within the domain's load figure
at the rest sizes, and at the first combination's grant for at most `claimCount` elements. -/
theorem forkJoinReaders_allGranted (T : ir.CircuitsEnforce I src)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) (g : ForkGrants)
    {Lmax : ℕ} (hL : ForkRestSizesLe src R Lmax) {good : ℕ → Load → Prop}
    (hg : ∀ g L, good 0 L → good g L) (hrest : ∀ L, L ≤ R.loadFig Lmax → good 0 L)
    (hstage : ∀ n ≤ ir.claimCount (d := d) (Pk := R.Pk),
      good ((CReader.pi n R.cod.rd).extend (g.stage 0)).grant (R.cod.rd.load.nsmul n)) :
    (forkJoinReaders src R hb R.cod.rd g).AllGranted good :=
  SpecReaders.AllGranted.append
    (runReaders_allGranted R.cod.rd _ _ hg 0 _ _ _ _ _ (fun i => i.1.elim0)
      (stagesOk_of_bound _ 0 _ _ _ hstage fun _ n hn => hg _ _ (hrest _
        (R.nsmul_le_loadFig (le_trans (by
          rw [routeAt_np, map_d_fieldEdges] at hn
          exact hn.trans (card_passing_le R.rs)) hL.2.2.2.2.1)))))
    (SpecReaders.AllGranted.of_allLoads hg
      ((forkLigeroReaders_allLoads T hb _ hL.2.2.2.2.2.1).mono hrest))

/-- **The loads of the join's commit-round readers** (`commitElems` elements) without the Frobenius
response are at most the domain's load figure, given the circuits' correspondence `T`. -/
theorem forkCommitReaders_allLoads (T : ir.CircuitsEnforce I src)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) {Lmax : ℕ}
    (hL : ForkRestSizesLe src R Lmax) :
    (forkCommitReaders src R hb R.cod.rd).AllLoads (· ≤ R.loadFig Lmax) :=
  ((ir.fieldFork src R hb).join.domain.cpData.laws.commitReaders_allLoads R.cod.rd).mono
    fun _ h => h.trans (R.nsmul_le_loadFig (le_trans (Nat.le_add_right _ _)
      ((forkElems_le R T hb).trans hL.2.2.2.2.2.1)))

/-- **The join's bytes per leaf are at most the numbers'** (`OpeningFig.leafBytesWithin`) without
the Frobenius response when the opening test's figure is at most `Lmax`, under
`OpeningFig.leafOk`, given the circuits' correspondence `T` (`FieldReady.leafBytes_numbers_le`). -/
theorem forkLeafBytes_le (T : ir.CircuitsEnforce I src)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false) {Lmax fb : ℕ}
    (hL : forkElemsFig R ≤ Lmax)
    (hn : R.cert.fig.leafOk = true) :
    (ir.fieldFork src R hb).join.domain.cpData.transcript.leafBytes fb ≤
      R.cert.fig.leafBytesWithin fb Lmax :=
  R.leafBytes_numbers_le (R.joinFree src hb) hn ((forkElems_le R T hb).trans hL)

end Join

end

end GordieHowe.RealizedProgram
