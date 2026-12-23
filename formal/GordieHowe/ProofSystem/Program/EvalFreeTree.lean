-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldReady
public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Kit

@[expose] public section

/-!
# The tree domain at the evaluation test has no product triple

The evaluation test admits no product row, so the tree domain (`fieldDomain`) opens with it only
if its closed reduction has no product triple. At a domain declared with the evaluation test and
without the Frobenius response (`frobB` false) the domain's checks give it
(`FieldReady.treeFree`):

* the forms check's clause (`EvalFree`, in `formsOkB`): the single-hand GKR, the product-free
  commitment, every batch of the domain at the linear terminal and unmerged;
* the product-free commitment's check (`commitFreeB`, `CommitFreeOk`): no quadratic predicate, and
  no squaring-chain edge outside characteristic `2`;
* without the Frobenius response the product-free commitment is outside characteristic `2`, so
  every edge has subfield masks, whose kits commit no product triple by the registry's law
  (`FieldInterp.Packing.edge_subfield`).

So the masked reduction has no product triple (`isEmpty_fieldMaskedReduction_Q`, from its count
`card_fieldMaskedReduction_Q`), and neither has any stage of the tree (`productFree_treeOn`).
-/

namespace GordieHowe.RealizedProgram

open Export PEdge IOP

/-- **The product-free commitment fits domain `d`**, as statements, at the packing edges `es` and
the characteristic `p`: no quadratic predicate, and the squaring-chain edges a product-free domain
admits (`ChainShapeOk`). -/
structure CommitFreeOk (ir : RealizedProgram) (d : Nat) (es : List PackingEdge) (p : Nat) :
    Prop where
  /-- No quadratic predicate. -/
  noQuads : IsEmpty (ir.QuadPred d)
  /-- None outside characteristic `2`, one over `GF(2)` in characteristic `2`. -/
  chains : ChainShapeOk p (chainEdges es)

/-- **The walk finds no quadratic predicate exactly when the domain has none**
(`FReader.quadFreeW` at the kernel's reader). -/
theorem quadFreeW_iff {ir : RealizedProgram} {d : Nat} :
    @FReader.quadFreeW ir (FReader.ofProgram ir) d = true ↔ IsEmpty (ir.QuadPred d) := by
  rw [FReader.quadFreeW, allIdx_iff]
  constructor
  · intro h
    refine ⟨fun ⟨⟨q, hq⟩, hquad⟩ => ?_⟩
    have hw := h q hq
    rw [← predicate_eq_getD] at hw
    change (ir.quadLeaves d q).isNone = true at hw
    change (ir.quadLeaves d q).isSome = true at hquad
    rw [Option.isNone_iff_eq_none] at hw
    rw [hw] at hquad
    cases hquad
  · intro h q hq
    rw [← predicate_eq_getD]
    change (ir.quadLeaves d q).isNone = true
    cases hl : ir.quadLeaves d q with
    | none => rfl
    | some t =>
      exact (h.false ⟨⟨q, hq⟩, by change (ir.quadLeaves d q).isSome = true; rw [hl]; rfl⟩).elim

/-- **The product-free commitment's check of domain `d`** (`commitFreeB`), as statements: at a
domain declared with the product-free commitment, the commitment fits it (`CommitFreeOk`) at the
parameters' edges and the declared characteristic of the domain's field. -/
theorem commitFreeB_iff {ir : RealizedProgram} {d : Nat} {P : ProofParams}
    (hd : d < ir.domains.length) :
    ir.commitFreeB d P = true ↔
      (ir.domains[d].commitment = .productFree →
        ir.CommitFreeOk d (P.packingOf d) (ir.field (ir.domainField d)).characteristic) := by
  have hf : ir.domainField d = ir.domains[d].field := by
    simp [domainField, List.getElem?_eq_getElem hd]
  rw [commitFreeB, FReader.commitFreeW, List.getElem?_eq_getElem hd, hf]
  change (ir.domains[d].commitment != .productFree ||
      (@FReader.quadFreeW ir (FReader.ofProgram ir) d &&
        chainShapeOkB (ir.field ir.domains[d].field).characteristic
          (chainEdges (P.packingOf d)))) = true ↔ _
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, quadFreeW_iff,
    chainShapeOkB_iff]
  constructor
  · rintro (h | ⟨hq, hc⟩) hp
    · exact absurd hp h
    · exact ⟨hq, hc⟩
  · intro h
    by_cases hp : ir.domains[d].commitment = .productFree
    · exact .inr ⟨(h hp).noQuads, (h hp).chains⟩
    · exact .inl hp

section Claim

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} (src : ∀ c : Fin ir.circuits.length,
  ir.CircuitSource I c)
  (F : ir.FitForms d) {Pk : (I (ir.domainField d)).Packing} (rs : List (REdge (I (ir.domainField d))
      Pk))

/-- **A sum over the branches** is the sum over the covered batches on columns, on bits, the merged
batches on columns, on bits, and GKR. -/
theorem sum_branch (f : ir.BranchIdx d Pk → ℕ) :
    ((List.finRange (ir.nBranch d Pk)).map fun b => f (ir.branchEquiv d Pk b)).sum =
      ∑ i, f (.inl (.inl (.inl i))) + ∑ i, f (.inl (.inl (.inr i))) +
        ∑ i, f (.inl (.inr (.inl i))) + ∑ i, f (.inl (.inr (.inr i))) + f (.inr ()) := by
  rw [← Fin.sum_univ_def, Fintype.sum_equiv (ir.branchEquiv d Pk) _ f fun _ => rfl]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  ring

/-- **The product triples of the masked reduction**: each covered batch's at its terminal
(`BatchedZerocheck.quadsAt` of its pad products), every merged batch's pad products, each
circuit's at the GKR form, the quadratic triples (`AffineBatch.sizeAt`,
`GKR.LayeredCircuit.sizeAt`). -/
theorem card_fieldMaskedReduction_Q :
    Fintype.card (ir.fieldMaskedReduction src F rs).Q =
      ∑ i : Fin (ir.cbatches d Pk).length,
          BatchedZerocheck.quadsAt (F.batch (ir.cbatches d Pk)[i].idx)
            (ir.colsBatchAt rs Unit (ir.cbatches d Pk)[i]).m +
        ∑ i : Fin (ir.sumBatches d Pk).length,
          BatchedZerocheck.quadsAt (F.batch (ir.sumBatches d Pk)[i].cb.idx)
            (ir.bitsBatchAt rs Unit (ir.sumBatches d Pk)[i].cb).m +
        ∑ i : Fin (ir.mbatches d Pk).length, (ir.mergedBatchAt rs Unit (ir.mbatches d Pk)[i]).m +
        ∑ i : Fin (ir.sumMBatches d Pk).length,
          (ir.mergedBatchAt rs Unit ((ir.sumMBatches d Pk)[i]).mb).m +
        ∑ i, (ir.circSource d src i).quadsAt F.gkr + Fintype.card (ir.QuadIdx d) := by
  change Fintype.card ((FieldProof.MaskedReduction.ofList (ncOf := fun b => ir.branchNc d Pk
    (ir.branchEquiv d Pk b))
    (fun b => ir.branchIP src F rs (ir.branchEquiv d Pk b)) (List.finRange _)).Q ⊕ ir.QuadIdx d) = _
  rw [Fintype.card_sum, ofList_card_Q,
    sum_branch (f := fun j => Fintype.card (ir.branchIP src F rs j).Q)]
  have hg : Fintype.card (ir.branchIP src F rs (.inr ())).Q =
      ∑ i, (ir.circSource d src i).quadsAt F.gkr := by
    change Fintype.card (FieldProof.MaskedReduction.ofList (ncOf := fun _ => 1) (ir.gkrIP src F rs)
      (List.finRange _)).Q = _
    rw [ofList_card_Q, ← Fin.sum_univ_def]
    exact Finset.sum_congr rfl fun i _ =>
      ((ir.circSource d src i).sizeAt (ir.circNodes d src i) (ir.treeInputForms rs (ir.ClaimPads d
          src F Pk) (ir.circAt d i) (src (ir.circAt d i)).d) F.gkr
        (ir.gkrPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).card_quads
  have hc : ∀ i, Fintype.card (ir.branchIP src F rs (.inl (.inl (.inl i)))).Q =
      BatchedZerocheck.quadsAt (F.batch (ir.cbatches d Pk)[i].idx)
        (ir.colsBatchAt rs Unit (ir.cbatches d Pk)[i]).m := fun i =>
    ((ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).sizeAt
      (Pub := ir.DomainPub I) _ (F.fits _) (ir.colsPadCell src F rs i) (ir.treeLevel d rs
          (ir.ClaimPads d src F Pk))).card_quads
  have hsb : ∀ i, Fintype.card (ir.branchIP src F rs (.inl (.inl (.inr i)))).Q =
      BatchedZerocheck.quadsAt (F.batch (ir.sumBatches d Pk)[i].cb.idx)
        (ir.bitsBatchAt rs Unit (ir.sumBatches d Pk)[i].cb).m := fun i =>
    (((ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).sizeAt
      (Pub := ir.DomainPub I) _ (F.fits _) (ir.sumBatchPadCell src F rs i) (ir.treeLevel d rs
          (ir.ClaimPads d src F Pk))).coordSumcheck
      (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i)
        ((ir.sumBatches d Pk)[i]).nodes)).card_quads
  have hm : ∑ i : Fin (ir.mbatches d Pk).length,
      Fintype.card (ir.branchIP src F rs (.inl (.inr (.inl i)))).Q =
      ∑ i : Fin (ir.mbatches d Pk).length,
        (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) (ir.mbatches d Pk)[i]).m :=
    Finset.sum_congr rfl fun i _ => BatchedZerocheck.MergedAffineBatch.card_cell
      (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) (ir.mbatches d Pk)[i])
  have hsm : ∑ i : Fin (ir.sumMBatches d Pk).length,
      Fintype.card (ir.branchIP src F rs (.inl (.inr (.inr i)))).Q =
      ∑ i : Fin (ir.sumMBatches d Pk).length,
        (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumMBatches d Pk)[i]).mb).m :=
    Finset.sum_congr rfl fun i _ => BatchedZerocheck.MergedAffineBatch.card_cell
      (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumMBatches d Pk)[i]).mb)
  rw [hg, Finset.sum_congr rfl fun i _ => hc i, Finset.sum_congr rfl fun i _ => hsb i, hm, hsm]
  rfl

end Claim

section

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

namespace FieldReady

variable {R}

/-- **At the evaluation test the forms check gives what that test needs** (`FormsOk.evalFree`). -/
theorem evalFree (h : R.forms.opening = .eval) :
    ir.EvalFree d (ir.domains[d]'R.formsOk.domain) :=
  R.formsOk.evalFree h

/-- **At the evaluation test the circuits are at the single-hand form.** -/
theorem gkr_of_eval (h : R.forms.opening = .eval) : R.forms.gkr = .singleHand :=
  (evalFree h).singleHand

/-- **At the evaluation test the commitment is product-free.** -/
theorem commitment_of_eval (h : R.forms.opening = .eval) : R.forms.commitment = .productFree :=
  (evalFree h).productFree

/-- **A batch read in range is the program's batch.** -/
theorem batch_eq_getElem (b : Fin ir.batches.length) : ir.batch b = ir.batches[b] := by
  simp [batch]

/-- **At the evaluation test every covered batch is at the linear terminal**, its point in either
form. -/
theorem batch_of_eval (h : R.forms.opening = .eval) {om : OperandMap} (cb : ir.CBatch I d om) :
    (R.forms.batch cb.idx).IsLinear := by
  have hd := cb.batchOk.domain
  rw [batch_eq_getElem] at hd
  exact (evalFree h).linear _ (List.getElem_mem cb.idx.2) hd

/-- **At the evaluation test no batch of the domain passing the batch check is merged.** -/
theorem merged_of_eval (h : R.forms.opening = .eval) (b : Fin ir.batches.length)
    (hb : ir.batchOkB d b = true) : ir.batches[b].merged = false := by
  have hd := ((ir.batchOkB_iff d _).1 hb).domain
  rw [batch_eq_getElem] at hd
  exact (evalFree h).unmerged _ (List.getElem_mem b.2) hd

/-- **At the evaluation test the domain has no covered merged batch on columns.** -/
theorem mbatches_of_eval (h : R.forms.opening = .eval) : ir.mbatches d R.Pk = [] := by
  refine List.filterMap_eq_nil_iff.2 fun b _ => ?_
  split
  · rename_i hc
    exact absurd ((merged_of_eval h b hc.1).symm.trans hc.2.1) Bool.false_ne_true
  · rfl

/-- **At the evaluation test the domain has no covered merged batch on bits.** -/
theorem sumMBatches_of_eval (h : R.forms.opening = .eval) : ir.sumMBatches d R.Pk = [] := by
  refine List.filterMap_eq_nil_iff.2 fun b _ => ?_
  split
  · rename_i hc
    exact absurd ((merged_of_eval h b hc.1).symm.trans hc.2.1) Bool.false_ne_true
  · rfl

/-- **At the evaluation test the product-free commitment fits the domain** (`commitFreeB_iff` at
the product-free commitment), at the packing facts' characteristic (`p_eq`). -/
theorem commitFreeOk_of_eval (h : R.forms.opening = .eval) :
    ir.CommitFreeOk d (P.packingOf d) R.Pk.p := by
  rw [R.p_eq]
  exact (commitFreeB_iff R.formsOk.domain).1 R.commitFreeOk (commitment_of_eval h)

end FieldReady

variable {R}

/-- **At the evaluation test the masked reduction has no product triple**, at any realized edges
`rs`: no covered batch at the product terminal, no merged batch, the single-hand GKR and no
quadratic triple (`card_fieldMaskedReduction_Q`). -/
theorem isEmpty_fieldMaskedReduction_Q (h : R.forms.opening = .eval)
    (rs : List (REdge (I (ir.domainField d)) R.Pk)) :
    IsEmpty (ir.fieldMaskedReduction src R.forms rs).Q := by
  have hm := FieldReady.mbatches_of_eval h
  have hsm := FieldReady.sumMBatches_of_eval h
  have hq : IsEmpty (ir.QuadIdx d) :=
    ⟨fun x => (FieldReady.commitFreeOk_of_eval h).noQuads.false x.1⟩
  refine Fintype.card_eq_zero_iff.1 ?_
  rw [card_fieldMaskedReduction_Q, FieldReady.gkr_of_eval h,
    Fintype.card_eq_zero (α := ir.QuadIdx d)]
  have h1 : ∀ i : Fin (ir.cbatches d R.Pk).length,
      BatchedZerocheck.quadsAt (R.forms.batch (ir.cbatches d R.Pk)[i].idx)
        (ir.colsBatchAt rs Unit (ir.cbatches d R.Pk)[i]).m = 0 := fun i => by
    cases ht : R.forms.batch (ir.cbatches d R.Pk)[i].idx with
    | products => exact absurd ht (FieldReady.batch_of_eval h _).ne_products
    | linear _ => rfl
  have h2 : ∀ i : Fin (ir.sumBatches d R.Pk).length,
      BatchedZerocheck.quadsAt (R.forms.batch (ir.sumBatches d R.Pk)[i].cb.idx)
        (ir.bitsBatchAt rs Unit (ir.sumBatches d R.Pk)[i].cb).m = 0 := fun i => by
    cases ht : R.forms.batch (ir.sumBatches d R.Pk)[i].cb.idx with
    | products => exact absurd ht (FieldReady.batch_of_eval h _).ne_products
    | linear _ => rfl
  have h3 : ∀ i : Fin (ir.mbatches d R.Pk).length,
      (ir.mergedBatchAt rs Unit (ir.mbatches d R.Pk)[i]).m = 0 := fun i =>
    absurd i.2 (by simp [hm])
  have h4 : ∀ i : Fin (ir.sumMBatches d R.Pk).length,
      (ir.mergedBatchAt rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).m = 0 := fun i =>
    absurd i.2 (by simp [hsm])
  simp only [h1, h2, h3, h4, GKR.LayeredCircuit.quadsAt, Finset.sum_const_zero, add_zero]

variable (R)

/-- **The stages of the tree on realized edges whose kits commit no product triple have none**
(`PEdge.productFree_path` at the planned edges, whose kits are the realized edges'). -/
theorem productFree_treeOn (rs : List (REdge (I (ir.domainField d)) R.Pk)) (hok : ir.ClaimOk rs)
    (h : ∀ r ∈ rs, r.kit.masks.ProductFree) : (treeOn src R rs hok).path.ProductFree := by
  change (PEdge.path _ 0 (ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) _
    _).ProductFree
  refine productFree_path _ 0 _ _ _ fun e he => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_mapIdx.1 he
  exact h _ (List.getElem_mem ha)

variable {R}

/-- **Under the product-free commitment's fit, with no squaring-chain edge in characteristic `2`,
every realized edge's kit commits no product triple**: no edge has squaring-chain masks
(`ChainShapeOk`), and the subfield-mask kits commit none (`productFree_realizedEdges`). -/
theorem FieldReady.productFree_rs (hn : R.Pk.p = 2 → chainEdges (P.packingOf d) = [])
    (hc : ir.CommitFreeOk d (P.packingOf d) R.Pk.p) : ∀ r ∈ R.rs, r.kit.masks.ProductFree := by
  intro r hr
  cases hmode : r.plan.mode with
  | subfieldMasks => exact productFree_realizedEdges _ r hr hmode
  | squaringChain =>
    have hmem : r.plan ∈ chainEdges (P.packingOf d) := by
      simp only [chainEdges, List.mem_filter, beq_iff_eq, hmode, and_true]
      rw [← R.rs_plan]
      exact List.mem_map_of_mem hr
    have hch := hc.chains
    generalize chainEdges (P.packingOf d) = l at hch hmem hn
    cases hch with
    | nil => cases hmem
    | single h => cases hn h

/-- **At the evaluation test a domain without the Frobenius response has no squaring-chain edge in
characteristic `2`**: the evaluation test's commitment is product-free (`commitment_of_eval`),
which in characteristic `2` with a squaring-chain stage has the Frobenius response (`frobB`). -/
theorem FieldReady.chainEdges_nil_of_two
    (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false)
    (he : R.forms.opening = .eval) : R.Pk.p = 2 → chainEdges (P.packingOf d) = [] := by
  intro hp
  rw [FieldReady.commitment_of_eval he, hp] at hF
  change frobB .productFree 2 (!(chainEdges (P.packingOf d)).isEmpty) = false at hF
  simpa [frobB] using hF

variable (R) in
/-- **At the evaluation test the tree of a domain without the Frobenius response has no product
triple** (`productFree_treeOn`, `productFree_rs` without a squaring-chain edge in characteristic
`2`). -/
theorem FieldReady.productFree_fieldTreeOf
    (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false) (he : R.forms.opening = .eval) :
    (ir.fieldTreeOf src R).path.ProductFree :=
  productFree_treeOn src R R.rs R.claimOk
    (FieldReady.productFree_rs (FieldReady.chainEdges_nil_of_two hF he)
      (FieldReady.commitFreeOk_of_eval he))

variable (R) in
/-- **Without the Frobenius response the tree domain's closed reduction has no product triple
where its opening test needs none** (`OpeningNumbers.NeedsProductFree`, only at the evaluation
test): the masked reduction has none (`isEmpty_fieldMaskedReduction_Q`), and neither has any
stage of the tree (`productFree_fieldTreeOf`). -/
theorem FieldReady.treeFree (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false)
    (h : R.numbers.NeedsProductFree) :
    IsEmpty ((ir.fieldTreeOf src R).path.close (ir.fieldMaskedReduction src R.forms R.rs)).Q :=
  have he := R.opening_of_needsProductFree h
  (ir.fieldTreeOf src R).path.isEmpty_close_Q (isEmpty_fieldMaskedReduction_Q src he R.rs)
    (R.productFree_fieldTreeOf src hF he)

end

end GordieHowe.RealizedProgram
