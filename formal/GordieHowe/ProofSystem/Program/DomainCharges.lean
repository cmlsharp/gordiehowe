-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.CommitFree
public import GordieHowe.ProofSystem.Program.FieldDomain
public import GordieHowe.ProofSystem.Program.OpeningFigures
public import GordieHowe.Foundations.ToMathlib.NNRealDyadic

@[expose] public section

/-!
# GordieHowe: the round charges of a domain at its dispatch

The round charges of domain `d`'s proof at whether it has the Frobenius response (`frobB`, given
as `b` with its equation), for every form of its parts:

* **the opening test's charges** (`FieldReady.openingChargesOf`): the commit rounds' and the proof
  phase's charges of the tree domain's opening test (`FieldReady.openingSound`) or the product-free
  domain's (`FieldReady.openingSoundFree`). Only this part dispatches. Its values are the
  certificate's fractions at the arm's prefix cells (`FieldReady.npAt`;
  `FieldReady.openingChargesOf_eq`), one statement for both arms and both tests;
* **the parts' charges** (`FieldReady.partChargesOf`): the opening test's, then the covered
  batches' (`batchCharges`), GKR's at its form (`gkrCharges`), the combinations' `|rs|/|K|` and the
  Frobenius response's where the domain has it (`frobChargesAt`), stated outside the dispatch;
* **the bounds read by the forked proof's errors**: every charge for the largest round error at
  most `δ` (`FieldRoundsLeOf`), and the charges for the summed round errors summed
  (`fieldSumBoundOf`), from the fractions (`FieldRoundsLeOf.of_fracs`).
-/

namespace GordieHowe.RealizedProgram

open IOP IOP.PartCharges BatchedZerocheck
open scoped NNReal

section

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The soundness of the product-free domain's opening test** (`TreeSpec.frobSound` at the free
tree, the domain's masked reduction at the free edges and the domain's numbers), as in
`fieldSoundFree`. -/
noncomputable def FieldReady.openingSoundFree (h : R.FrobOk) :
    (fieldDomainFree src R h).cp.Sound :=
  (treeOn src R R.rsFree R.claimOk_free).frobSound R.numbers
    (ir.fieldMaskedReduction src R.forms R.rsFree) (fieldFrobCells src R h)
    (residual_of_chainsAt src R h) (R.frobFree src h)

/-- **The masks' prefix cells of domain `d`** at whether it has the Frobenius response: those of
the ready data's edges or of the free edges (`npOf`). -/
def FieldReady.npAt : Bool → ℕ
  | false => npOf R.Pk R.rs
  | true => npOf R.Pk R.rsFree

/-- **The charges of domain `d`'s opening test** at whether it has the Frobenius response: the
commit rounds' charges of the tree domain's opening test (`FieldReady.openingSound`) or the
product-free domain's (`FieldReady.openingSoundFree`), and the proof phase's charges with grinding
at the arm's prefix cells (`OpeningNumbers.groundCharges`, `npAt`). -/
noncomputable def FieldReady.openingChargesOf :
    (b : Bool) → frobB R.forms.commitment R.Pk.p R.forms.chain = b → List (PartCharges ℝ≥0)
  | false, hb => [(R.openingSound src hb).commitCharges, R.numbers.groundCharges (R.npAt false)]
  | true, hb => [(R.openingSoundFree src (R.frobOk hb)).commitCharges,
      R.numbers.groundCharges (R.npAt true)]

/-- **The charges of domain `d`'s opening test are its certificate's fractions' values**
(`OpeningFig.commitFrac`, `OpeningFig.proofFracs` at the arm's prefix cells `npAt`; Ligero's at
the mask test), on a field of `q` elements, at both arms (`FieldReady.commitCharges_numbers`,
`FieldReady.groundCharges_numbers`). -/
theorem FieldReady.openingChargesOf_eq {q : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q)
    (hs : R.cert.fig.split = true) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      R.openingChargesOf src b hb =
        [.diag [(R.cert.fig.commitFrac q).val], (R.cert.fig.proofFracs q (R.npAt b)).map Frac.val]
  | false, hb => by
    rw [FieldReady.openingChargesOf]
    exact congrArg₂ (fun x y => [x, y]) (R.commitCharges_numbers _ hq)
      (R.groundCharges_numbers hq hs _)
  | true, hb => by
    rw [FieldReady.openingChargesOf, FieldReady.openingSoundFree, TreeSpec.frobSound,
      R.commitCharges_numbers _ hq, R.groundCharges_numbers hq hs]

/-- **The column query's grind bits are the certificate's ground column point's**
(`OpeningCert.columnGrind`). -/
theorem FieldReady.columnBits_of_some {n : EvalNums} (h : R.cert.columnGrind = some n) :
    R.numbers.columnBits = n.w := by
  rcases hc : R.cert with l | n'
  · rw [hc] at h
    cases h
  · rw [hc] at h
    simp only [OpeningCert.columnGrind] at h
    split_ifs at h
    cases h
    rw [R.numbers_eval hc]
    rfl

/-- **Without a ground column point the column query has no grind bits.** -/
theorem FieldReady.columnBits_of_none (h : R.cert.columnGrind = none) : R.numbers.columnBits = 0 := by
  rcases hc : R.cert with l | n
  · rw [R.numbers_ligero hc]
    rfl
  · rw [hc] at h
    simp only [OpeningCert.columnGrind] at h
    split_ifs at h with hw
    rw [R.numbers_eval hc]
    show n.w = 0
    omega

/-! ### The covered batches' phase errors as numerators over the field's size -/

variable (ir) in
/-- **The numerator of a covered batch's phase error** (`cbError`): its rounds, `degree · (width −
1)`, `(degree + 1) · rounds` and `1`. -/
def batchNum (b : ℕ) : ℕ :=
  (ir.batch b).rounds + (ir.batch b).degree * ((ir.batch b).width - 1) +
    ((ir.batch b).degree + 1) * (ir.batch b).rounds + 1

variable (ir) in
/-- **The numerator of a covered merged batch's phase error** (`mbError`): its merging challenge's
`parts − 1` and `batchNum`. -/
def mergedNum (b : ℕ) : ℕ := ((ir.batch b).parts.length - 1) + ir.batchNum b

/-- A covered batch's phase error is `batchNum` over the field's size. -/
theorem cbError_eq {om : OperandMap} (cb : ir.CBatch I d om) :
    ir.cbError cb = (ir.batchNum cb.idx : ℝ≥0) / Fintype.card (I (ir.domainField d)).K := by
  unfold cbError BatchedZerocheck.phaseError batchNum
  push_cast
  simp only [add_div]

/-- A covered merged batch's phase error is `mergedNum` over the field's size. -/
theorem mbError_eq (cb : ir.MBatch I d) :
    ir.mbError cb = (ir.mergedNum cb.idx : ℝ≥0) / Fintype.card (I (ir.domainField d)).K := by
  unfold mbError mergedNum batchNum
  push_cast
  simp only [add_div]

/-- A covered batch on bits has phase error `batchNum + 8` over the field's
size. -/
theorem sbError_eq (sb : ir.SCBatch I d) :
    ir.sbError sb = ((ir.batchNum sb.cb.idx + 2 * 4 : ℕ) : ℝ≥0) /
      Fintype.card (I (ir.domainField d)).K := by
  unfold sbError
  rw [cbError_eq, Nat.cast_add, add_div]

/-- A covered merged batch on bits has phase error `mergedNum + 8` over the field's
size. -/
theorem smbError_eq (sb : ir.SMBatch I d) :
    ir.smbError sb = ((ir.mergedNum sb.mb.idx + 2 * 4 : ℕ) : ℝ≥0) /
      Fintype.card (I (ir.domainField d)).K := by
  unfold smbError
  rw [mbError_eq, Nat.cast_add, add_div]

/-! ### The covered batches' and GKR's charges as fractions -/

variable {F : ir.FitForms d}

/-- **A covered batch's share charged together is `BatchTerminal.num` of `batchNum` over the
field's size.** -/
theorem cbShare_eq {om : OperandMap} (cb : ir.CBatch I d om) :
    ((F.batch cb.idx).share (ir.cbCharges F cb)).1 =
      ((F.batch cb.idx).num (ir.batchNum cb.idx) : ℝ≥0) / Fintype.card (I (ir.domainField d)).K := by
  rw [cbCharges]
  cases F.batch cb.idx with
  | products => exact (PartCharges.sum_pair (ir.cbError cb) (ir.cbError cb)).trans (cbError_eq cb)
  | linear _ => simp [BatchTerminal.share, BatchTerminal.num]

/-- **A covered batch on bits' share charged together is `BatchTerminal.num` of `batchNum + 8`
over the field's size.** -/
theorem sbShare_eq (sb : ir.SCBatch I d) :
    ((F.batch sb.cb.idx).share (ir.sbCharges F sb)).1 =
      ((F.batch sb.cb.idx).num (ir.batchNum sb.cb.idx + 2 * 4) : ℝ≥0) /
        Fintype.card (I (ir.domainField d)).K := by
  rw [sbCharges, cbCharges]
  cases F.batch sb.cb.idx with
  | products =>
    rw [BatchTerminal.num, ← sbError_eq sb]
    simp only [BatchTerminal.share, sbError, cbError, chargesAt,
      PartCharges.append, PartCharges.pair, List.sum_append, List.sum_cons, List.sum_nil,
      add_zero, FieldProof.MaskedReduction.sum_coordSumcheckCharges]
  | linear _ => simp [BatchTerminal.share, BatchTerminal.num]

variable (ir) in
/-- **The numerator of domain `d`'s covered batches charged together** at the forms `F`
(`batchesError`): each covered batch's `BatchTerminal.num` of its phase error's numerator
(`batchNum`, `+ 8` on bits) and every covered merged batch's (`mergedNum`, `+ 8` on bits). -/
def batchesNum (d : ℕ) (F : ir.FitForms d) (Pk : (I (ir.domainField d)).Packing) : ℕ :=
  ((ir.cbatches d Pk).map fun cb => (F.batch cb.idx).num (ir.batchNum cb.idx)).sum +
    ((ir.sumBatches d Pk).map fun sb => (F.batch sb.cb.idx).num (ir.batchNum sb.cb.idx + 2 * 4)).sum +
    ((ir.mbatches d Pk).map fun cb => ir.mergedNum cb.idx).sum +
    ((ir.sumMBatches d Pk).map fun sb => ir.mergedNum sb.mb.idx + 2 * 4).sum

/-- **Domain `d`'s covered batches charged together** are `batchesNum` over the field's size, at
every forms. -/
theorem batchesError_eq (Pk : (I (ir.domainField d)).Packing) :
    ir.batchesError d F Pk =
      (ir.batchesNum d F Pk : ℝ≥0) / Fintype.card (I (ir.domainField d)).K := by
  have key : ∀ {α : Type} (l : List α) (g : α → ℕ) (f : α → ℝ≥0),
      (∀ x, f x = (g x : ℝ≥0) / Fintype.card (I (ir.domainField d)).K) →
      (l.map f).sum = ((l.map g).sum : ℝ≥0) / Fintype.card (I (ir.domainField d)).K := by
    intro α l g f h
    induction l with
    | nil => simp
    | cons a l ih => simp [h, ih, add_div]
  unfold batchesError batchesNum
  rw [key _ _ _ cbShare_eq, key _ _ _ sbShare_eq, key _ _ _ mbError_eq, key _ _ _ smbError_eq]
  push_cast
  simp only [add_div]

variable (ir) in
/-- **A covered batch's fractions at the linear terminal** with its zerocheck point in the form
`pt`, on a field of `q` elements (`BatchedZerocheck.Linear.fracsLin` at its degree, width and
rounds, the terminal challenges nonzero). -/
def cbFracs (q : ℕ) {om : OperandMap} (cb : ir.CBatch I d om) (pt : BatchPoint) :
    PartCharges Frac :=
  BatchedZerocheck.Linear.fracsLin q (q - 1) (ir.batch cb.idx).degree (ir.batch cb.idx).width
    (ir.batch cb.idx).rounds pt

variable (ir) in
/-- **A covered batch on bits' fractions at the linear terminal** with its zerocheck point in the
form `pt`: the batch's (`cbFracs`), then the bit rounds'
(`FieldProof.MaskedReduction.coordSumcheckFracs`). -/
def sbFracs (q : ℕ) (sb : ir.SCBatch I d) (pt : BatchPoint) : PartCharges Frac :=
  (ir.cbFracs q sb.cb pt).append (FieldProof.MaskedReduction.coordSumcheckFracs q 4)

/-- **A field of `q` elements has `q − 1` nonzero challenges.** -/
theorem card_nonzeroCh_eq {q : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q) :
    Fintype.card (FieldProof.NonzeroCh (I (ir.domainField d)).K) = q - 1 := by
  rw [FieldProof.card_nonzeroCh, hq]

/-- **A covered batch's own entries are its fractions' values.** -/
theorem cbShare_fracs {q : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q) {om : OperandMap}
    (cb : ir.CBatch I d om) :
    ((F.batch cb.idx).share (ir.cbCharges F cb)).2 =
      ((F.batch cb.idx).shareFracs (ir.cbFracs q cb)).map (PartCharges.map Frac.val) := by
  rw [cbCharges]
  cases F.batch cb.idx with
  | products => rfl
  | linear _ =>
    simp only [BatchTerminal.share, BatchTerminal.shareFracs, chargesAt, cbFracs, List.map_cons,
      List.map_nil, BatchedZerocheck.Linear.map_fracsLin _ _ _ _ _ _ hq (card_nonzeroCh_eq hq)]

/-- **A covered batch on bits' own entries are its fractions' values.** -/
theorem sbShare_fracs {q : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q) (sb : ir.SCBatch I d) :
    ((F.batch sb.cb.idx).share (ir.sbCharges F sb)).2 =
      ((F.batch sb.cb.idx).shareFracs (ir.sbFracs q sb)).map (PartCharges.map Frac.val) := by
  rw [sbCharges, cbCharges]
  cases F.batch sb.cb.idx with
  | products => rfl
  | linear _ =>
    simp only [BatchTerminal.share, BatchTerminal.shareFracs, chargesAt, sbFracs, cbFracs,
      List.map_cons, List.map_nil, PartCharges.map_append,
      BatchedZerocheck.Linear.map_fracsLin _ _ _ _ _ _ hq (card_nonzeroCh_eq hq),
      FieldProof.MaskedReduction.map_coordSumcheckFracs _ hq]

variable (ir d F) in
/-- **The fractions of the covered batches of domain `d`** at the forms `F` on a field of `q`
elements: the batches charged together (`batchesNum` over `q`), then each covered batch's own
entries at its terminal (`BatchTerminal.shareFracs`). -/
def batchFracsOf (q : ℕ) (Pk : (I (ir.domainField d)).Packing) : List (PartCharges Frac) :=
  .pair ⟨ir.batchesNum d F Pk, q⟩ ⟨ir.batchesNum d F Pk, q⟩ ::
    (((ir.cbatches d Pk).flatMap fun cb => (F.batch cb.idx).shareFracs (ir.cbFracs q cb)) ++
      (ir.sumBatches d Pk).flatMap fun sb => (F.batch sb.cb.idx).shareFracs (ir.sbFracs q sb))

/-- **The covered batches' charges are their fractions' values**, at every forms. -/
theorem batchCharges_eq {q : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q)
    (Pk : (I (ir.domainField d)).Packing) :
    ir.batchCharges d F Pk = (ir.batchFracsOf d F q Pk).map (PartCharges.map Frac.val) := by
  rw [batchCharges, batchFracsOf, List.map_cons, List.map_append, List.map_flatMap,
    List.map_flatMap, batchesError_eq, PartCharges.map_pair]
  refine congrArg₂ List.cons (by subst hq; rfl) (congrArg₂ (· ++ ·) ?_ ?_)
  · congr 1
    funext cb
    exact cbShare_fracs hq cb
  · congr 1
    funext sb
    exact sbShare_fracs hq sb

variable (ir d) in
/-- **The fractions of the two-hand GKR of domain `d`** on a field of `q` elements: a round's
`max 3 (2 · gkrWidth)` and the shape budgets `gkrShapeNum` over `q`. They read no circuit
source. -/
def twoHandFracs (q : ℕ) : PartCharges Frac :=
  .pair ⟨max 3 (2 * ir.gkrWidth d), q⟩ ⟨ir.gkrShapeNum d, q⟩

variable (ir d) in
/-- **The fractions of GKR of domain `d` at the form `g`** on a field of `q` elements: the two-hand
GKR's (`twoHandFracs`); at the single-hand GKR the circuits' fractions at their layers' input
dimensions in order (`GKR.SingleHand.fracsOfDims`, nonzero terminal challenges). -/
def gkrFracsOf (q : ℕ) : GkrForm → PartCharges Frac
  | .twoHand => ir.twoHandFracs d q
  | .singleHand => .join ((List.finRange (ir.circs d).length).map fun i =>
      GKR.SingleHand.fracsOfDims q (q - 1) (GKR.SingleHand.dims (ir.circSource d src i)))

/-- **GKR's charges are its fractions' values**, at both forms
(`gkrSumError_eq`, `GKR.SingleHand.charges_eq`, `GKR.SingleHand.map_fracsOfDims`). -/
theorem gkrCharges_eq {q : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q) :
    ∀ g : GkrForm, ir.gkrCharges I d src g = (ir.gkrFracsOf d src q g).map Frac.val
  | .twoHand => by
    rw [gkrCharges, gkrFracsOf, twoHandFracs, PartCharges.map_pair, gkrSumError_eq, gkrRoundError]
    subst hq
    rfl
  | .singleHand => by
    rw [gkrCharges, gkrFracsOf, PartCharges.map_join, List.map_map]
    refine congrArg PartCharges.join (List.map_congr_left fun i _ => ?_)
    rw [Function.comp_apply, GKR.SingleHand.map_fracsOfDims _ _ hq (card_nonzeroCh_eq hq),
      GKR.SingleHand.charges_eq]

variable (ir d) in
/-- **The fractions of GKR of domain `d` at the form `g` at its circuits' shape bounds** on a field
of `q` elements: the two-hand GKR's (`twoHandFracs`); at the single-hand GKR each circuit's at its
layers, each of input dimension its width bound (`GKR.SingleHand.fracsOfShape` at `circuitWidth`
and the circuit's layers). They read no circuit source. -/
def gkrShapeFracs (q : ℕ) : GkrForm → PartCharges Frac
  | .twoHand => ir.twoHandFracs d q
  | .singleHand => .join ((List.finRange (ir.circs d).length).map fun i =>
      GKR.SingleHand.fracsOfShape q (q - 1) (ir.circuitWidth (ir.circAt d i))
        (ir.circuit (ir.circAt d i)).layers)

/-- **GKR's fractions are within those at its circuits' shape bounds** (`gkrShapeFracs`) at both
forms, under the circuits' correspondence `T` (its shapes, `CircuitsEnforce.shape`). -/
theorem gkrFracsOf_sublist (T : ir.CircuitsEnforce I src) (q : ℕ) :
    ∀ g : GkrForm, (ir.gkrFracsOf d src q g).Sublist (ir.gkrShapeFracs d q g)
  | .twoHand => PartCharges.Sublist.refl _
  | .singleHand => by
    refine PartCharges.Sublist.join (List.forall₂_map_left_iff.2
      (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i _ => ?_)))
    exact GKR.SingleHand.fracsOfDims_dims_sublist
      ((ir.shapeAtMost_circSource src i).2 (T.shape _)) _ _

/-- **The fractions of a domain's Frobenius response** on a field of `q` elements, where the
domain has it: `1 / q` (`Frobenius.fracs`); none otherwise. -/
def frobFracsAt (q : ℕ) : Bool → List (PartCharges Frac)
  | true => [Frobenius.fracs q]
  | false => []

/-- **The Frobenius response's charges are its fractions' values.** -/
theorem frobChargesAt_eq {q : ℕ} {K : Type} [Fintype K] (hq : Fintype.card K = q) :
    ∀ b : Bool, frobChargesAt K b = (frobFracsAt q b).map (PartCharges.map Frac.val)
  | true => by rw [frobChargesAt, frobFracsAt, List.map_cons, List.map_nil, Frobenius.map_fracs K hq]
  | false => rfl

/-! ### The parts' charges -/

/-- **The round charges of the parts of domain `d`'s proof** at whether it has the Frobenius
response, in order: the opening test's (`openingChargesOf`, the only part that dispatches), the
covered batches' (`batchCharges`), GKR's at its form (`gkrCharges`), the combinations' `|rs|/|K|`
(the free edges are as many as the ready data's), and the Frobenius response's where the domain
has it (`frobChargesAt`). -/
noncomputable def FieldReady.partChargesOf (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) :
    List (PartCharges ℝ≥0) :=
  R.openingChargesOf src b hb ++ ir.batchCharges d R.forms R.Pk ++
    [ir.gkrCharges I d src R.forms.gkr,
      .pair ((R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K)
        ((R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K)] ++
    frobChargesAt (I (ir.domainField d)).K b

/-- **The fractions of the parts of domain `d`'s proof with GKR's fractions `g`** on a field of
`q` elements at whether it has the Frobenius response, in the order of
`FieldReady.partChargesOf`: the certificate's commit fraction and proof-phase fractions at the
arm's prefix cells (`OpeningFig.commitFrac`, `OpeningFig.proofFracs`), the covered batches'
(`batchFracsOf`), `g`, the combinations' `|rs|/q` and the Frobenius response's (`frobFracsAt`). -/
def FieldReady.partFracsAt (g : PartCharges Frac) (q : ℕ) (b : Bool) : List (PartCharges Frac) :=
  [.diag [R.cert.fig.commitFrac q], R.cert.fig.proofFracs q (R.npAt b)] ++
    ir.batchFracsOf d R.forms q R.Pk ++ [g, .pair ⟨R.rs.length, q⟩ ⟨R.rs.length, q⟩] ++
    frobFracsAt q b

/-- **The fractions of the parts of domain `d`'s proof** on a field of `q` elements at whether it
has the Frobenius response (`FieldReady.partFracsAt` at GKR's fractions at its form,
`gkrFracsOf`). -/
noncomputable def FieldReady.partFracsOf (q : ℕ) (b : Bool) : List (PartCharges Frac) :=
  R.partFracsAt (ir.gkrFracsOf d src q R.forms.gkr) q b

/-- **The parts' fractions are within those at GKR's shape bounds** (`gkrShapeFracs`), part by
part, under the circuits' correspondence `T` (`gkrFracsOf_sublist`). -/
theorem FieldReady.partFracsOf_sublist (T : ir.CircuitsEnforce I src) (q : ℕ) (b : Bool) :
    List.Forall₂ PartCharges.Sublist (R.partFracsOf src q b)
      (R.partFracsAt (ir.gkrShapeFracs d q R.forms.gkr) q b) := by
  have h := PartCharges.forall₂_sublist_middle
    ([.diag [R.cert.fig.commitFrac q], R.cert.fig.proofFracs q (R.npAt b)] ++
      ir.batchFracsOf d R.forms q R.Pk)
    (.pair ⟨R.rs.length, q⟩ ⟨R.rs.length, q⟩ :: frobFracsAt q b)
    (gkrFracsOf_sublist (d := d) src T q R.forms.gkr)
  simpa only [FieldReady.partFracsOf, FieldReady.partFracsAt, List.append_assoc,
    List.cons_append, List.nil_append] using h

/-- **The parts' charges are their fractions' values** on a field of `q` elements, at both arms
and every forms, Ligero's at the mask test (`FieldReady.openingChargesOf_eq`, `batchCharges_eq`,
`gkrCharges_eq`, `frobChargesAt_eq`). -/
theorem FieldReady.partChargesOf_eq {q : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q)
    (hs : R.cert.fig.split = true) (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) :
    R.partChargesOf src b hb = (R.partFracsOf src q b).map (PartCharges.map Frac.val) := by
  rw [FieldReady.partChargesOf, FieldReady.partFracsOf, FieldReady.partFracsAt,
    R.openingChargesOf_eq src hq hs b hb,
    batchCharges_eq hq, gkrCharges_eq src hq, frobChargesAt_eq hq]
  subst hq
  simp only [List.map_append, List.map_cons, List.map_nil, PartCharges.map_diag,
    PartCharges.map_pair]
  rfl

/-- **Every round charge of domain `d`'s proof is at most `δ`** at whether it has the Frobenius
response: every charge of its parts for the largest round error (`FieldReady.partChargesOf`). -/
def FieldRoundsLeOf (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b)
    (δ : ℝ≥0) : Prop :=
  ∀ c ∈ PartCharges.maxOf (R.partChargesOf src b hb), c ≤ δ

variable (I) in
/-- **The bound on the summed round errors of domain `d`'s proof** at whether it has the Frobenius
response: the sum of its parts' charges for the summed round errors
(`FieldReady.partChargesOf`). -/
noncomputable def fieldSumBoundOf (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) : ℝ≥0 :=
  (PartCharges.sumOf (R.partChargesOf src b hb)).sum

/-- **A fraction within a dyadic**: `num / den ≤ c / 2^e` when `num · 2^e ≤ c · den`. At
denominator `0` the value is `0`. -/
theorem _root_.GordieHowe.IOP.Frac.val_le_dyadic {f : Frac} {c e : ℕ}
    (h : f.num * 2 ^ e ≤ c * f.den) : f.val ≤ (c : ℝ≥0) / 2 ^ e := by
  rcases Nat.eq_zero_or_pos f.den with h0 | h0
  · rw [Frac.val, h0, Nat.cast_zero, div_zero]
    exact zero_le
  · exact ratio_le_dyadic h0 h

/-- **Every round charge of domain `d` within `c / 2^e` from its fractions**: on a field of `q`
elements, Ligero's numbers at the mask test, every fraction of `FieldReady.partFracsOf` for the
largest error within `c / 2^e` (`FieldReady.partChargesOf_eq`, `Frac.val_le_dyadic`). -/
theorem FieldRoundsLeOf.of_fracs {q c e : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q)
    (hs : R.cert.fig.split = true) (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b)
    (h : ∀ f ∈ PartCharges.maxOf (R.partFracsOf src q b), f.num * 2 ^ e ≤ c * f.den) :
    ir.FieldRoundsLeOf src R b hb ((c : ℝ≥0) / 2 ^ e) := by
  intro x hx
  rw [R.partChargesOf_eq src hq hs b hb, PartCharges.maxOf_map] at hx
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  exact Frac.val_le_dyadic (h f hf)

namespace FieldRoundsLeOf

variable {src R} {b : Bool} {hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b} {δ : ℝ≥0}
  (h : ir.FieldRoundsLeOf src R b hb δ)
include h

/-- **A part's charges for the largest error are at most `δ`.** -/
theorem part {c : PartCharges ℝ≥0} (hc : c ∈ R.partChargesOf src b hb) : ∀ x ∈ c.maxList, x ≤ δ :=
  fun _ hx => h _ (PartCharges.mem_maxOf hc hx)

/-- **The opening test's charges for the largest error are at most `δ`.** -/
theorem opening {c : PartCharges ℝ≥0} (hc : c ∈ R.openingChargesOf src b hb) :
    ∀ x ∈ c.maxList, x ≤ δ :=
  h.part (by simp [FieldReady.partChargesOf, hc])

/-- **The covered batches' charges for the largest error are at most `δ`.** -/
theorem batchCharges : ∀ x ∈ PartCharges.maxOf (ir.batchCharges d R.forms R.Pk), x ≤ δ :=
  fun x hx => by
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    exact h.part (by simp [FieldReady.partChargesOf, hc]) x hx

/-- **GKR's charges for the largest error at its form are at most `δ`.** -/
theorem gkrCharges : ∀ x ∈ (ir.gkrCharges I d src R.forms.gkr).maxList, x ≤ δ :=
  h.part (by simp [FieldReady.partChargesOf])

/-- **The combinations' charge `|rs|/|K|` is at most `δ`.** -/
theorem combinations : (R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K ≤ δ :=
  h.part (c := .pair ((R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K)
    ((R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K))
    (by simp [FieldReady.partChargesOf]) _ (List.mem_singleton_self _)

/-- **With the Frobenius response its charge `1/|K|` is at most `δ`.** -/
theorem frob (he : b = true) : 1 / (Fintype.card (I (ir.domainField d)).K : ℝ≥0) ≤ δ := by
  subst he
  exact h.part (c := Frobenius.charges (I (ir.domainField d)).K)
    (by simp [FieldReady.partChargesOf, frobChargesAt]) _ (List.mem_singleton_self _)

end FieldRoundsLeOf

end

end GordieHowe.RealizedProgram
