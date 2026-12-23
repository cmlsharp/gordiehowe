-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldClaimSupport
public import GordieHowe.ProofSystem.Program.OpeningCert
public import GordieHowe.ProofSystem.Program.FieldCodec
public import GordieHoweNative.ProofSystem.Program.FieldDomain
public import GordieHoweNative.ProofSystem.Program.FieldReader
public import GordieHoweNative.Language.OpeningMatch

@[expose] public section

/-!
# GordieHowe: the ready data of a domain of a valid realized program

The ready data of domain `d` (`GordieHowe.RealizedProgram.FieldReady`): the field's packing facts,
an opening certificate that fits the domain's declared opening test (`openingFitB`) and is the
parameters' opening (`OpeningCert.matchesB`), the codecs of the domain's field, and the checks,
decided per program (`fieldOkB`: the tree, the cells' nodes, the viewed words, every circuit's
input layout, the covered batches, the opening certificate, the forms, the product-free
commitment's check (`commitFreeB`) and the packing's characteristic the declared one). From them:

* the forms of the domain's proof (`FieldReady.forms`);
* the numbers of the domain's opening test on the tree layout (`FieldReady.numbers`), dispatching
  on the certificate: Ligero's numbers or the evaluation test's;
* the packing tree of the domain (`GordieHowe.RealizedProgram.fieldTreeOf`,
  `GordieHowe.RealizedProgram.treeOn`) on the realized edges.
-/

namespace GordieHowe.RealizedProgram

open Export PEdge BatchedZerocheck IOP Ligero.MaskRow
open scoped NNReal

section

variable (ir : RealizedProgram) {I : Interp}

variable (d : ℕ)

/-- **The realized edges of domain `d`**: the parameters' edges with the field's kits. -/
abbrev fieldEdgesOf (P : ProofParams) (Pk : (I (ir.domainField d)).Packing) :
    List (REdge (I (ir.domainField d)) Pk) :=
  realizedEdges Pk (P.packingOf d)

/-- **The checks of domain `d`** (see the module docstring), as a test. -/
def fieldOkB (P : ProofParams) (Pk : (I (ir.domainField d)).Packing) (c : OpeningCert) :
    Bool :=
  (ir.fieldEdgesOf d P Pk).length == (P.packingOf d).length &&
    treeOkB ((ir.fieldEdgesOf d P Pk).map REdge.plan) Pk.n &&
    ir.placeOkB d Pk ((ir.fieldEdgesOf d P Pk).map REdge.plan) &&
    ir.viewsOkB d ((ir.fieldEdgesOf d P Pk).map REdge.plan) &&
    (ir.circs d).all (fun c => ir.inputsTB d c) &&
    ir.batchesOkB d Pk && decide (ir.QuadsOk d) && ir.openingFitB d c Pk.q &&
    (ir.formsOkB d && ir.commitFreeB d P &&
      Pk.p == (ir.field (ir.domainField d)).characteristic && c.matchesB P d)

variable (I) in
/-- **The ready data of domain `d`** (see the module docstring). -/
structure FieldReady (P : ProofParams) where
  /-- The field's packing facts. -/
  Pk : (I (ir.domainField d)).Packing
  /-- The opening test's certificate. -/
  cert : OpeningCert
  /-- The codecs of the domain's field. -/
  cod : FieldCodec (I (ir.domainField d))
  /-- The checks. -/
  ok : ir.fieldOkB d P Pk cert = true
  /-- The program is well formed (`RealizedProgram.WellFormed`, proved per program). -/
  wf : ir.WellFormed
  /-- The program has no link in the exponent (`RealizedProgram.linkSites`): a linked program's
  circuits correspond to its input layout through the link's own proof (design note F1, M2). -/
  noLinks : ir.linkSites = []

variable {ir d} {P : ProofParams}

namespace FieldReady

variable (R : ir.FieldReady I d P)

/-- **The certificate is the parameters' opening at domain `d`** (`OpeningCert.matchesB`). -/
theorem certMatches : R.cert.matchesB P d = true := by
  have h := R.ok
  simp only [fieldOkB, Bool.and_eq_true] at h
  exact h.2.2

/-- **The certificate fits the domain's declared opening test** (`openingFitB`). -/
theorem fit : ir.openingFitB d R.cert R.Pk.q = true := by
  have h := R.ok
  simp only [fieldOkB, Bool.and_eq_true] at h
  exact h.1.2

/-- The realized edges. -/
abbrev rs : List (REdge (I (ir.domainField d)) R.Pk) := ir.fieldEdgesOf d P R.Pk

theorem claimOk : ir.ClaimOk R.rs := by
  have h := R.ok
  simp only [fieldOkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, ht⟩, hp⟩, hv⟩, hc⟩, hb⟩, hq⟩, -⟩, -⟩ := h
  exact ⟨TreeOk.of_treeOkB ht, PlaceOk.of_placeOkB ir hp, ir.realizedOk_realizedEdges _,
    ViewsOk.of_viewsOkB ir d hv, fun c hc' => (ir.inputsTB_iff d R.wf R.noLinks c).1 (hc c hc'),
    BatchesOk.of_batchesOkB hb, hq, R.wf⟩

/-- **The forms check of domain `d` holds** (`formsOkB_iff`). -/
theorem formsOk (R : ir.FieldReady I d P) : ir.FormsOk d := by
  have h := R.ok
  simp only [fieldOkB, Bool.and_eq_true] at h
  exact formsOkB_iff.1 h.2.1.1.1

/-- **The product-free commitment's check of domain `d` holds** (`commitFreeB`). -/
theorem commitFreeOk (R : ir.FieldReady I d P) : ir.commitFreeB d P = true := by
  have h := R.ok
  simp only [fieldOkB, Bool.and_eq_true] at h
  exact h.2.1.1.2

/-- **The packing facts' characteristic is the declared characteristic of the domain's
field.** -/
theorem p_eq (R : ir.FieldReady I d P) :
    R.Pk.p = (ir.field (ir.domainField d)).characteristic := by
  have h := R.ok
  simp only [fieldOkB, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2.1.2

/-- **The forms of the domain's proof**: the program's (`RealizedProgram.domainForms`), with the
squaring-chain stage where the parameters' packing of the domain has a squaring-chain edge
(`chainEdges`), which fit its batches (`FormsOk.fits`). -/
def forms (R : ir.FieldReady I d P) : ir.FitForms d where
  toDomainForms := ir.domainForms d R.formsOk.domain (!(chainEdges (P.packingOf d)).isEmpty)
  fit b hb := by
    have hbb : ir.batch b = ir.batches[b.1] := by simp [batch, List.getD_eq_getElem _ _ b.2]
    rw [hbb] at hb ⊢
    exact R.formsOk.fits _ (List.getElem_mem b.2) hb

/-- **The domain's forms have the squaring-chain stage exactly where the parameters' packing of
the domain has a squaring-chain edge.** -/
theorem forms_chain (R : ir.FieldReady I d P) :
    R.forms.chain = !(chainEdges (P.packingOf d)).isEmpty :=
  rfl

/-- **A batch's terminal in the domain's forms is the program's.** -/
theorem forms_batch (R : ir.FieldReady I d P) (b : Fin ir.batches.length) :
    R.forms.batch b = (ir.batch b).terminal := by
  have hbb : ir.batch b = ir.batches[b.1] := by simp [batch]
  rw [hbb]
  rfl

/-- **A Ligero certificate of the domain has its layout facts** at the field's point domain: the
certificate fits the domain's declared opening test (`fit`, `OpeningCert.validB_of_fitB`). -/
theorem validB_of_cert {l : LigeroCert} (h : R.cert = .ligero l) : l.validB R.Pk.q = true := by
  obtain ⟨k, hk⟩ := exists_fitB_of_openingFitB (show ir.openingFitB d (.ligero l) R.Pk.q = true
    by rw [← h]; exact R.fit)
  exact OpeningCert.validB_of_fitB hk

/-- **Evaluation numbers of the domain fit the field** (`EvalNums.Fits`): the certificate fits the
domain's declared opening test (`fit`, `OpeningCert.fits_of_fitB`). -/
theorem fits_of_cert {n : EvalNums} (h : R.cert = .eval n) : n.Fits R.Pk.q := by
  obtain ⟨k, hk⟩ := exists_fitB_of_openingFitB (show ir.openingFitB d (.eval n) R.Pk.q = true
    by rw [← h]; exact R.fit)
  exact OpeningCert.fits_of_fitB hk

/-- **The numbers of the domain's opening test on the tree layout**, at its certificate: Ligero's
numbers at a Ligero certificate (`Packing.numbers`), or the evaluation test's numbers at evaluation
numbers (`Packing.evalNumbers`) with the reader of its first round's challenges
(`FieldCodec.firstRound`) and the element width of the domain's field. -/
def numbers : OpeningNumbers (I (ir.domainField d)).K R.Pk.S0 :=
  match h : R.cert with
  | .ligero l => .published (R.Pk.numbers l (R.validB_of_cert h))
  | .eval n => .eval (R.Pk.evalNumbers n (R.fits_of_cert h)) (R.cod.firstRound n) R.cod.fb

/-- **At a Ligero certificate the numbers are Ligero's** at that certificate. -/
theorem numbers_ligero {l : LigeroCert} (h : R.cert = .ligero l) :
    R.numbers = .published (R.Pk.numbers l (R.validB_of_cert h)) := by
  unfold numbers
  split
  · rename_i l' h'
    obtain rfl : l' = l := OpeningCert.ligero.inj (h'.symm.trans h)
    rfl
  · rename_i n h'
    exact absurd (h'.symm.trans h) OpeningCert.noConfusion

/-- **At evaluation numbers the numbers are the evaluation test's** at those numbers, with the
reader of the first round's challenges and the field's element width. -/
theorem numbers_eval {n : EvalNums} (h : R.cert = .eval n) :
    R.numbers = .eval (R.Pk.evalNumbers n (R.fits_of_cert h)) (R.cod.firstRound n) R.cod.fb := by
  unfold numbers
  split
  · rename_i l h'
    exact absurd (h'.symm.trans h) OpeningCert.noConfusion
  · rename_i n' h'
    obtain rfl : n' = n := OpeningCert.eval.inj (h'.symm.trans h)
    rfl

/-- **The domain's opening test needs a product-free reduction only at the evaluation test**
declared for the domain: a certificate with evaluation numbers fits only a domain declared with the
evaluation test (`fit`). -/
theorem opening_of_needsProductFree (h : R.numbers.NeedsProductFree) :
    R.forms.opening = .eval := by
  unfold numbers at h
  split at h
  · exact (h : False).elim
  · rename_i n hc
    have hf := R.fit
    rw [hc, openingFitB, List.getElem?_eq_getElem R.formsOk.domain] at hf
    change (OpeningCert.eval n).fitB (ir.domains[d]'R.formsOk.domain).opening R.Pk.q = true at hf
    simp only [OpeningCert.fitB, Bool.and_eq_true, beq_iff_eq] at hf
    exact hf.1.1

end FieldReady

variable (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The packing tree of domain `d`** at the masked reduction's claims and the nodes they read
(`claimReads`). -/
abbrev fieldTreeOf :=
  ir.fieldTree d R.rs (ir.ClaimPads d src R.forms R.Pk) (ir.claimCount (d := d) (Pk := R.Pk))
    (claimReads R.rs) R.claimOk.tree

/-- **The residual condition of domain `d`'s tree holds on all cells**: the packing's kits have the
trivial residual condition (`Packing.edge_residual`). -/
theorem residual_fieldTreeOf (x : ir.FCell src R.forms R.Pk R.rs → (I (ir.domainField d)).K) :
    PEdge.residualOf (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) x :=
  ir.residualOf_fieldEdges d _ (residualFree_realizedEdges _) x

section On

variable (rs : List (REdge (I (ir.domainField d)) R.Pk)) (hok : ir.ClaimOk rs)

/-- **The packing tree of domain `d` at the realized edges `rs`** (`fieldTree`). -/
abbrev treeOn :=
  ir.fieldTree d rs (ir.ClaimPads d src R.forms R.Pk) (ir.claimCount (d := d) (Pk := R.Pk))
    (claimReads rs) hok.tree

/-- **The tree's logical assignment is the tree layout's** (`path_level_eq`). -/
theorem treeOn_view :
    (treeOn src R rs hok).path.level.view =
      (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk)).view :=
  congrArg Level.view (path_level_eq _ 0 _ _ 0 _ Fin.elim0)


end On

/-- **The plan edges of the realized edges** are the plan edges the field realizes. -/
theorem realizedEdges_map_plan {F : FieldInterp} (Pk : F.Packing) (es : List PackingEdge) :
    (realizedEdges Pk es).map REdge.plan =
      es.filter fun e => (Pk.edge e.childDegree e.degree e.mode).isSome := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [realizedEdges, List.filterMap_cons, List.filter_cons] at ih ⊢
    cases h : Pk.edge e.childDegree e.degree e.mode with
    | none => simpa [h] using ih
    | some k => simpa [h] using ih

/-- **Every plan edge is realized** when the realized edges are as many as the plan's. -/
theorem realizedEdges_map_plan_of_length {F : FieldInterp} {Pk : F.Packing}
    {es : List PackingEdge} (h : (realizedEdges Pk es).length = es.length) :
    (realizedEdges Pk es).map REdge.plan = es := by
  rw [realizedEdges_map_plan]
  apply List.filter_eq_self.2
  rw [← List.length_filter_eq_length_iff, ← realizedEdges_map_plan, List.length_map]
  exact h

/-- **The ready data's edges are the plan's.** -/
theorem FieldReady.rs_plan {P : ProofParams} (R : ir.FieldReady I d P) :
    R.rs.map REdge.plan = P.packingOf d := by
  have h := R.ok
  simp only [fieldOkB, Bool.and_eq_true, beq_iff_eq] at h
  exact realizedEdges_map_plan_of_length h.1.1.1.1.1.1.1.1

end

end GordieHowe.RealizedProgram
