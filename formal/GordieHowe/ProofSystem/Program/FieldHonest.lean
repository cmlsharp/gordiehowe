-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldHonestTree
public import GordieHowe.ProofSystem.Program.FieldDomain
public import GordieHowe.ProofSystem.GKR.SingleHand.Honest
public import GordieHowe.Foundations.ToMathlib.FinGetElem

@[expose] public section

/-!
# GordieHowe: the honest prover of any domain's circuit proof

The honest prover of domain `d`'s circuit proof (`GordieHowe.RealizedProgram.fieldProof`) under the compiler's
completeness (`CircuitsAccept`):

* **the honest input** (`GordieHowe.RealizedProgram.treeInput_eq_circuitInput`): the input of the logical assignment
  of any committed cells whose filler cells decode to `0` is the circuit's honest input vector at
  the decoded cells (`GordieHowe.RealizedProgram.circuitInput`): a committed or pad input the decoded cell, a view
  input the decoded cell's bit (`wordBit_treeBits`), filler and the batch pads `0`.
-/

namespace GordieHowe.RealizedProgram

open scoped GordieHowe.FinGetElem

open Export PEdge

section

section Input

variable {ir : RealizedProgram} {I : Interp} {c : ℕ}
  {Pk : (I (ir.circField c)).Packing} {rs : List (REdge (I (ir.circField c)) Pk)}
  {Pads : Type} [Fintype Pads]

/-- **The input of the logical assignment is the decoded cells' honest input vector**, when the
filler cells decode to `0`: the public inputs the verifier's; a committed or pad input its decoded
cell (`optVal_keyCoord`); a view input the decoded cell's bit (`optVal_viewCoord`,
`wordBit_treeBits`, `bitValuation_cellBits`); filler and the batch pads `0`; zero past the
layout. -/
theorem treeInput_eq_circuitInput (hc : ir.InputsT (ir.circuit c).domain c)
    (hv : ir.ViewsOk (ir.circuit c).domain (rs.map REdge.plan))
    (ht : TreeOk (rs.map REdge.plan) Pk.n)
    (hp : ir.PlaceOk (ir.circuit c).domain Pk (rs.map REdge.plan))
    (hr : ir.RealizedOk (ir.circuit c).domain rs) {dd : ℕ} (p : ir.DomainPub I)
    (x : ir.TreeCell (ir.circuit c).domain Pk rs Pads → (I (ir.circField c)).K)
    (hfill : ∀ (j : ℕ) (hk : CellKey.filler c j ∈ ir.cellKeys (ir.circuit c).domain),
      ir.treeDecode (ir.circuit c).domain rs Pads x ⟨_, hk⟩ = 0) :
    (ir.treeInputForms rs Pads c dd).input p ((ir.treeLevel (ir.circuit c).domain rs Pads).view x) =
      ir.circuitInput I c p.stmt p.run
        (ir.ofCells I (ir.circuit c).domain (ir.treeDecode (ir.circuit c).domain rs Pads x)) := by
  have hpe : ir.privEnd c ≤ (ir.circuit c).inputCount := Nat.sub_le _ _
  funext q
  rw [treeInputForms_input]
  unfold circuitInput
  by_cases hpq : (q : ℕ) < (ir.circuit c).publicInputs
  · rw [if_pos hpq, if_pos (show (ir.circuit c).IsPublicPos q from hpq), castElt_self]
  · rw [if_neg hpq, if_neg (show ¬ (ir.circuit c).IsPublicPos q from hpq)]
    by_cases hw : (q : ℕ) < (ir.circuit c).inputCount
    · have h1 : 1 ≤ (q : ℕ) := by
        have := hc.one_le
        omega
      obtain ⟨b, hb, hbq⟩ := InputBlock.layoutEnd_cover hc.layout (q := q) h1 hw
      rw [InputBlock.findSome?_eq_of_holds hc.layout hb hbq fun b' => InputBlock.holds_of_privValue?]
      have hbp := hc.blocks b hb
      have hbq' := hbq
      unfold InputBlock.Holds at hbq
      cases b with
      | linked _ _ _ => simp [blockOkT_linked hc.noLinks] at hbp
      | linkPads _ _ _ => simp [blockOkT_linkPads hc.noLinks] at hbp
      | linkShared _ _ _ => simp [blockOkT_linkShared hc.noLinks] at hbp
      | pub u a n =>
        simp only [blockOkT, Bool.and_eq_true, decide_eq_true_eq] at hbp
        simp only [InputBlock.first, InputBlock.len] at hbq
        omega
      | realizationPub rp a n =>
        simp only [blockOkT, Bool.and_eq_true, decide_eq_true_eq] at hbp
        have := ir.one_le_of_realPubPlaceB hbp.1
        simp only [InputBlock.first, InputBlock.len] at hbq
        omega
      | committed u a n =>
        have hpl := blockOkT_committed hc.noLinks hbp
        simp only [InputBlock.first, InputBlock.len] at hbq
        have hk : CellKey.val u (q - a) ∈ ir.cellKeys (ir.circuit c).domain :=
          (ir.mem_cellKeys_val).2 ⟨hpl.1, hpl.2.1, by omega⟩
        rw [if_pos (by omega), ir.inputCoord_eq rs Pads hc hb hbq']
        simp only [blockCoord, if_pos (show a ≤ (q : ℕ) ∧ (q : ℕ) < a + n by omega), Option.bind_some,
          id_eq, InputBlock.privValue?, Option.getD_some, ofCells, dif_pos hk]
        rw [optVal_keyCoord hk, castElt_castElt_of_eq (by rw [ir.isCellValue_valueField hpl.2.1])]
      | pad u a n =>
        have hpl := blockOkT_pad hbp
        simp only [InputBlock.first, InputBlock.len] at hbq
        have hk : CellKey.pad u (q - a) ∈ ir.cellKeys (ir.circuit c).domain :=
          (ir.mem_cellKeys_pad).2 ⟨hpl.1, hpl.2.1, hpl.2.2.1, by omega⟩
        rw [if_pos (by omega), ir.inputCoord_eq rs Pads hc hb hbq']
        simp only [blockCoord, if_pos (show a ≤ (q : ℕ) ∧ (q : ℕ) < a + n by omega), Option.bind_some,
          id_eq, InputBlock.privValue?, Option.getD_some, ofCells, dif_pos hk]
        rw [optVal_keyCoord hk, castElt_castElt_of_eq (by rw [ir.isLateOf_valueField hpl.2.2.1])]
      | view u a n =>
        have hpl := blockOkT_view hbp
        simp only [InputBlock.first, InputBlock.len] at hbq
        obtain ⟨w, sel, hkv, hvd, -, -, -, -⟩ := bitViewOk_spec hpl.1
        have hww := hv u w sel hkv hvd
        rw [if_pos (by omega), ir.inputCoord_eq rs Pads hc hb hbq']
        simp only [blockCoord, if_pos (show a ≤ (q : ℕ) ∧ (q : ℕ) < a + n by omega), Option.bind_some,
          id_eq, InputBlock.privValue?, Option.getD_some]
        rw [optVal_viewCoord Pk.bitsAdditive hkv, wordBit_treeBits ht hp hr x hww]
        change _ = castElt (ir.cellValuation I (ir.circuit c).domain p.stmt p.run
          (ir.treeDecode (ir.circuit c).domain rs Pads x) u (q - a))
        rw [← bitValuation_cellBits (show ir.bitViewOk (ir.circuit c).domain u = true from hpl.1)
          (ir.cellValuation I (ir.circuit c).domain p.stmt p.run
            (ir.treeDecode (ir.circuit c).domain rs Pads x)) p.stmt p.run
          (ir.treeDecode (ir.circuit c).domain rs Pads x)]
        simp only [bitValuation, hkv]
        rw [castElt_castElt_of_eq (by
          rw [ir.valueField_of_allowsField (v := u) (by rw [hkv]; rfl), hvd])]
      | filler a n =>
        simp only [blockOkT, Bool.and_eq_true, decide_eq_true_eq] at hbp
        simp only [InputBlock.first, InputBlock.len] at hbq
        rw [if_pos (by omega), ir.inputCoord_eq rs Pads hc hb hbq']
        simp only [blockCoord, if_pos (show a ≤ (q : ℕ) ∧ (q : ℕ) < a + n by omega), Option.bind_some,
          id_eq, InputBlock.privValue?, Option.getD_some]
        unfold keyCoord
        split_ifs with hk
        · exact hfill q hk
        · rfl
      | batchPads bb a n =>
        simp only [blockOkT, Bool.and_eq_true, decide_eq_true_eq] at hbp
        simp only [InputBlock.first, InputBlock.len] at hbq
        rw [if_neg (by omega)]
        simp only [InputBlock.privValue?, if_pos (show a ≤ (q : ℕ) ∧ (q : ℕ) < a + n by omega),
          Option.getD_some]
    · rw [if_neg (by omega), InputBlock.findSome?_eq_none_of_end_le hc.layout (by omega)
        fun b' => InputBlock.holds_of_privValue?]
      rfl

end Input

/-! ## Filler cells -/

section Filler

variable {ir : RealizedProgram} {I : Interp} {d : ℕ}

/-- **The cells with every filler cell `0`.** -/
def zeroFiller (a : ir.Cell d → (I (ir.domainField d)).K) : ir.Cell d → (I (ir.domainField d)).K :=
  fun k => match k with
    | ⟨.filler _ _, _⟩ => 0
    | k => a k

variable (ir) in
/-- **The filler cells are `0`.** -/
def FillerZero (a : ir.Cell d → (I (ir.domainField d)).K) : Prop :=
  ∀ (c j : ℕ) (hk : CellKey.filler c j ∈ ir.cellKeys d), a ⟨_, hk⟩ = 0

theorem fillerZero_zeroFiller (a : ir.Cell d → (I (ir.domainField d)).K) :
    ir.FillerZero (zeroFiller a) := fun _ _ _ => rfl

/-- **The committed assignment of the cells does not read the filler cells.** -/
theorem ofCells_zeroFiller (a : ir.Cell d → (I (ir.domainField d)).K) :
    ir.ofCells I d (zeroFiller a) = ir.ofCells I d a := rfl

/-- **The domain's predicate does not read the filler cells**: every circuit, row, batch and
quadratic triple reads the cells through their committed assignment (`affineRow_holds_iff`,
`batchRelation_holds_congr`, `bitsBatchRelation_holds_congr`, `viewRow_holds_iff`), and a filler
cell's base is the whole field. -/
theorem holds_zeroFiller {x : ir.Valuation I} {r : (ir.layout I).Run}
    {a : ir.Cell d → (I (ir.domainField d)).K} (h : (ir.domainOf I d).Holds x a r) :
    (ir.domainOf I d).Holds x (zeroFiller a) r where
  base k := by
    obtain ⟨⟨v, i⟩ | ⟨v, i⟩ | ⟨c, j⟩, hk⟩ := k
    · exact h.base _
    · exact h.base _
    · show (0 : (I (ir.domainField d)).K) ∈ ir.cellBase I d ⟨.filler c j, hk⟩
      simp only [cellBase, Set.mem_univ]
  circuit c := h.circuit c
  affine q := (affineRow_holds_iff q x (zeroFiller a) r).2 ((affineRow_holds_iff q x a r).1 (h.affine q))
  quad q := by
    have hq := h.quad q
    change (ir.quadRow I d q).Holds (zeroFiller a)
    change (ir.quadRow I d q).Holds a at hq
    unfold quadRow at hq ⊢
    revert hq
    cases ir.quadLeaves d q.1.1 with
    | none => exact id
    | some t =>
      obtain ⟨a', b', c'⟩ := t
      exact id
  batch b := by
    rcases b with ⟨b, hb⟩ | ⟨b, hb, hadd⟩
    · exact (batchRelation_holds_congr (partsOk_of_cols hb) (a := zeroFiller a) (a' := a)
        (r := r) (r' := r) rfl).2
        (h.batch (.inl ⟨b, hb⟩))
    · exact (bitsBatchRelation_holds_congr hb hadd (a := zeroFiller a) (a' := a) (r := r)
        (r' := r) rfl).2
        (h.batch (.inr ⟨b, hb, hadd⟩))
  viewRow q := (viewRow_holds_iff q x (zeroFiller a) r).2 ((viewRow_holds_iff q x a r).1 (h.viewRow q))

end Filler

/-! ## The honest masked reduction -/

section HonestClaim

variable (ir : RealizedProgram) {I : Interp} {d : ℕ}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (F : ir.FitForms d)
  {Pk : (I (ir.domainField d)).Packing} (rs : List (REdge (I (ir.domainField d)) Pk))

variable (d) in
/-- **The honest domain of domain `d`'s circuit proof**: the domain's predicate on the cells, the
filler cells `0`. -/
def HonestDom (p : ir.DomainPub I) (a : ir.Cell d → (I (ir.domainField d)).K) : Prop :=
  (ir.domainOf I d).Holds p.stmt a p.run ∧ ir.FillerZero a

/-- **The honest logical assignment** of the cells `a`: the logical assignment of the honest
committed cells with zero masks and pads. -/
def fieldHonestLog (a : ir.Cell d → (I (ir.domainField d)).K) :
    ir.FLog src F Pk rs → (I (ir.domainField d)).K :=
  (ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view
    (ir.treeHonestCells d rs (ir.ClaimPads d src F Pk) a 0 0 0)

variable {ir src F rs}

theorem treeCells_fieldHonestLog (hok : ir.ClaimOk rs) {a : ir.Cell d → (I (ir.domainField d)).K}
    (hbase : ∀ k, a k ∈ ir.cellBase I d k) :
    ir.treeCells rs (ir.ClaimPads d src F Pk) (ir.fieldHonestLog src F rs a) = a :=
  treeDecode_treeHonestCells hok.tree hok.place hbase 0 0 0

theorem colsBatchOkB_of (cb : ir.CBatch I d .columns) : ir.colsBatchOkB d cb.idx = true := by
  simp only [colsBatchOkB, cb.ok, cb.operands, Bool.true_and, beq_self_eq_true]

theorem bitsBatchOkB_of (cb : ir.CBatch I d .bits) : ir.bitsBatchOkB d cb.idx = true := by
  simp only [bitsBatchOkB, cb.ok, cb.operands, Bool.true_and, beq_self_eq_true]

/-- **Completeness of the circuits' correspondence on the tree's coordinates**, the circuit's
source read along its domain: where the circuit's meaning holds at the decoded cells and the
filler cells decode to `0`, the source accepts the input of the logical assignment
(`treeInput_eq_circuitInput`, `CircuitsAccept`, whose premise on the pads the cells' assignment
meets by `padsAgreeOff_ofCells`). -/
theorem satisfied_cast_of_accept (TA : ir.CircuitsAccept I src) {c : Fin ir.circuits.length}
    (hcd : (ir.circuit c).domain = d) {Pk : (I (ir.domainField d)).Packing}
    {rs : List (REdge (I (ir.domainField d)) Pk)} {Pads : Type} [Fintype Pads]
    (hc : ir.InputsT d c) (hv : ir.ViewsOk d (rs.map REdge.plan))
    (ht : TreeOk (rs.map REdge.plan) Pk.n) (hp : ir.PlaceOk d Pk (rs.map REdge.plan))
    (hr : ir.RealizedOk d rs) (p : ir.DomainPub I)
    (x : ir.TreeCell d Pk rs Pads → (I (ir.domainField d)).K)
    (hfill : ∀ (j : ℕ) (hk : CellKey.filler c j ∈ ir.cellKeys d), ir.treeDecode d rs Pads x ⟨_, hk⟩ = 0)
    (hcirc : ir.CircuitHolds I c (ir.cellValuation I d p.stmt p.run (ir.treeDecode d rs Pads x))) :
    (cast (congrArg (fun e => GordieHowe.GKR.LayeredCircuit (I (ir.domainField e)).K (src c).d) hcd)
      (src c).S).Satisfied ((ir.treeInputForms rs Pads c (src c).d).input p
        ((ir.treeLevel d rs Pads).view x)) := by
  subst hcd
  rw [treeInput_eq_circuitInput hc hv ht hp hr p x hfill]
  exact TA.accept c p.stmt p.run _ (fun u i h => (padsAgreeOff_ofCells _ _ u i h).symm) hcirc

/-- **The honest circuits' sources accept the honest logical assignment** (`satisfied_cast_of_accept`
at the honest committed cells, which decode to the cells). -/
theorem circSource_satisfied (hok : ir.ClaimOk rs) (TA : ir.CircuitsAccept I src)
    (i : Fin (ir.circs d).length) (p : ir.DomainPub I) {a : ir.Cell d → (I (ir.domainField d)).K}
    (h : ir.HonestDom d p a) :
    (ir.circSource d src i).Satisfied
      ((ir.treeInputForms rs (ir.ClaimPads d src F Pk) (ir.circAt d i) (src (ir.circAt d
          i)).d).input p
        (ir.fieldHonestLog src F rs a)) := by
  have hdec := treeDecode_treeHonestCells (Pads := ir.ClaimPads d src F Pk) hok.tree hok.place
      h.1.base 0 0 0
  refine satisfied_cast_of_accept TA (circAt_domain i) (hok.inputs _ (List.getElem_mem _)) hok.views
    hok.tree hok.place hok.realized p _ (fun j hk => ?_) ?_
  · rw [hdec]
    exact h.2 _ j hk
  · rw [hdec]
    exact h.1.circuit ⟨ir.circAt d i, circAt_domain i⟩

/-! ### The branches' simulators and honest provers

Each branch's simulator, honest prover and commitment are the protocol's at the forms `F`
(`BatchedZerocheck.AffineBatch.simAt`, `honestAt`, `commitsAt`; `GKR.LayeredCircuit.simAt`,
`honestAt`, `commitsAt`), on bits followed by the coordinate sumcheck's. -/

variable (ir src F rs) in
/-- **The simulator of the `i`-th circuit's GKR** at the GKR form (`GKR.LayeredCircuit.simAt`).

Running time: that of `GKR.LayeredCircuit.simAt` at the GKR form, linear in the GKR transcript.
This running time is argued here, not proved in Lean. -/
def gkrSim (i : Fin (ir.circs d).length) : (ir.gkrIP src F rs i).Sim :=
  (ir.circSource d src i).simAt (ir.circNodes d src i) (ir.treeInputForms rs (ir.ClaimPads d src F
      Pk) (ir.circAt d i) (src (ir.circAt d i)).d) F.gkr (ir.gkrPadCell src F rs i)
    (ir.treeLevel d rs (ir.ClaimPads d src F Pk))

variable (ir src F rs) in
/-- **The honest GKR of the `i`-th circuit** at the honest logical assignment, at the GKR form
(`GKR.LayeredCircuit.honestAt`, for sources that have what the form needs, `HandOk`; the honest
assignment satisfies every circuit, `circSource_satisfied`), simulated by `gkrSim`. -/
def gkrHonest (hok : ir.ClaimOk rs) (TA : ir.CircuitsAccept I src)
    (hu : ∀ i, (ir.circSource d src i).HandOk F.gkr) (i : Fin (ir.circs d).length) :
    (ir.gkrIP src F rs i).Honest (ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view
      (ir.Cell d → (I (ir.domainField d)).K) (ir.HonestDom d) (ir.gkrSim src F rs i) :=
  ((ir.circSource d src i).honestAt (ir.circNodes d src i) (ir.treeInputForms rs (ir.ClaimPads d
      src F Pk) (ir.circAt d i) (src (ir.circAt d i)).d) F.gkr (hu i)
      (ir.gkrPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).comap
    (fun _ a => ir.fieldHonestLog src F rs a) fun p _ h => circSource_satisfied hok TA i p h

variable (ir src F rs) in
/-- **The honest covered batch on bits** at its terminal (`BatchedZerocheck.AffineBatch.honestAt`),
then the honest bit rounds at the bit layout's values of the honest logical assignment
(`FieldProof.MaskedReduction.Honest.coordSumcheck`), on assignments where the batch holds. -/
noncomputable def sumHonest (i : Fin (ir.sumBatches d Pk).length) :
    (ir.sumIP src F rs i).Honest (ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view
      (ir.FLog src F Pk rs → (I (ir.domainField d)).K)
      (fun p z =>
        (ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).Holds p z)
      (FieldProof.MaskedReduction.Sim.coordSumcheck
        (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i)
          ((ir.sumBatches d Pk)[i]).nodes)
        ((ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).simAt
          (ir.DomainPub I) (F.batch ((ir.sumBatches d Pk)[i]).cb.idx) (F.fits _)
          (ir.sumBatchPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk)))) :=
  ((ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).honestAt
      (ir.DomainPub I) (F.batch ((ir.sumBatches d Pk)[i]).cb.idx) (F.fits _)
      (ir.sumBatchPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).coordSumcheck
    (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i) ((ir.sumBatches d Pk)[i]).nodes)
    fun _ z _ => (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i)
          ((ir.sumBatches d Pk)[i]).nodes).values z

variable (ir src F rs) in
/-- **How the cells commit the honest covered batch on bits** (`sumHonest`): the batch's
commitment at its terminal (`AffineBatch.commitsAt`), then the bit rounds' at the bit layout's
coordinates, which do not read the batch's pads (`FieldProof.Part.Commits.coordSumcheck`). -/
noncomputable def sumCommits (i : Fin (ir.sumBatches d Pk).length) :
    FieldProof.Part.Commits (ir.sumHonest src F rs i)
      (Sum.elim (ir.sumBatchPadCell src F rs i) fun r : BitPad =>
        (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i)
          ((ir.sumBatches d Pk)[i]).nodes).pad r.1 r.2) :=
  ((ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).commitsAt
      (Pub := ir.DomainPub I) (F.batch ((ir.sumBatches d Pk)[i]).cb.idx) (F.fits _)
      (ir.sumBatchPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).coordSumcheck
    (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i) ((ir.sumBatches d Pk)[i]).nodes) _
    (fun _ z => (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i)
          ((ir.sumBatches d Pk)[i]).nodes).values z) fun _ _ _ => rfl

variable (ir src F rs) in
/-- **The honest covered merged batch on bits**: the honest merged batch with `(γ, ρ)` in one
verifier message (`BatchedZerocheck.MergedAffineBatch.fusedHonest`), then the honest bit rounds at
the bit layout's values of the honest logical assignment
(`FieldProof.MaskedReduction.Honest.coordSumcheck`), on assignments where the batch holds. -/
noncomputable def sumMergedHonest (i : Fin (ir.sumMBatches d Pk).length) :
    (ir.sumMergedIP src F rs i).Honest (ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view
      (ir.FLog src F Pk rs → (I (ir.domainField d)).K)
      (fun p z =>
        (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumMBatches d Pk)[i]).mb).Holds p z)
      (FieldProof.MaskedReduction.Sim.coordSumcheck
        (ir.bitLayoutAt src F rs (fun r => ir.sumMergedPadCell src F rs i (.inr r))
          ((ir.sumMBatches d Pk)[i]).nodes)
        ((ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumMBatches d Pk)[i]).mb).fusedSim
          (ir.DomainPub I) (fun q => ir.sumMergedPadCell src F rs i (.inl q))
          (ir.treeLevel d rs (ir.ClaimPads d src F Pk)))) :=
  ((ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumMBatches d Pk)[i]).mb).fusedHonest
      (ir.DomainPub I) (fun q => ir.sumMergedPadCell src F rs i (.inl q))
      (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).coordSumcheck
    (ir.bitLayoutAt src F rs (fun r => ir.sumMergedPadCell src F rs i (.inr r))
        ((ir.sumMBatches d Pk)[i]).nodes)
    fun _ z _ => (ir.bitLayoutAt src F rs (fun r => ir.sumMergedPadCell src F rs i (.inr r))
          ((ir.sumMBatches d Pk)[i]).nodes).values z

variable (ir src F rs) in
/-- **How the cells commit the honest covered merged batch on bits** (`sumMergedHonest`): the
merged batch's commitment (`MergedAffineBatch.fusedCommits`), then the bit rounds' at the bit
layout's coordinates (`FieldProof.Part.Commits.coordSumcheck`). -/
noncomputable def sumMergedCommits (i : Fin (ir.sumMBatches d Pk).length) :
    FieldProof.Part.Commits (ir.sumMergedHonest src F rs i)
      (Sum.elim (fun q => ir.sumMergedPadCell src F rs i (.inl q)) fun r : BitPad =>
        (ir.bitLayoutAt src F rs (fun r => ir.sumMergedPadCell src F rs i (.inr r))
        ((ir.sumMBatches d Pk)[i]).nodes).pad r.1 r.2) :=
  ((ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumMBatches d Pk)[i]).mb).fusedCommits
      (Pub := ir.DomainPub I) (fun q => ir.sumMergedPadCell src F rs i (.inl q))
      (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).coordSumcheck
    (ir.bitLayoutAt src F rs (fun r => ir.sumMergedPadCell src F rs i (.inr r))
        ((ir.sumMBatches d Pk)[i]).nodes) _
    (fun _ z => (ir.bitLayoutAt src F rs (fun r => ir.sumMergedPadCell src F rs i (.inr r))
          ((ir.sumMBatches d Pk)[i]).nodes).values z) fun _ _ _ => rfl

variable (ir src F rs) in
/-- **The simulator of branch `j`**: the batch's at its terminal
(`BatchedZerocheck.AffineBatch.simAt`, `BatchedZerocheck.MergedAffineBatch.fusedSim`), with the
bit rounds' on bits (`FieldProof.MaskedReduction.Sim.coordSumcheck`), or every circuit's GKR
simulator in order (`gkrSim`).

Running time: one run of the branch's simulators (their docstrings). This running time is argued
here, not proved in Lean. -/
def branchSim : (j : ir.BranchIdx d Pk) → (ir.branchIP src F rs j).Sim
  | .inl (.inl (.inl i)) =>
    (ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).simAt (ir.DomainPub I)
      (F.batch (ir.cbatches d Pk)[i].idx) (F.fits _) (ir.colsPadCell src F rs i) (ir.treeLevel d
          rs (ir.ClaimPads d src F Pk))
  | .inl (.inl (.inr i)) =>
    FieldProof.MaskedReduction.Sim.coordSumcheck
      (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i) ((ir.sumBatches d Pk)[i]).nodes)
      ((ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).simAt
        (ir.DomainPub I) (F.batch ((ir.sumBatches d Pk)[i]).cb.idx) (F.fits _)
        (ir.sumBatchPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk)))
  | .inl (.inr (.inl i)) =>
    (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) (ir.mbatches d Pk)[i]).fusedSim (ir.DomainPub I)
      (ir.mergedPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))
  | .inl (.inr (.inr i)) =>
    FieldProof.MaskedReduction.Sim.coordSumcheck
      (ir.bitLayoutAt src F rs (fun r => ir.sumMergedPadCell src F rs i (.inr r))
        ((ir.sumMBatches d Pk)[i]).nodes)
      ((ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumMBatches d Pk)[i]).mb).fusedSim
        (ir.DomainPub I) (fun q => ir.sumMergedPadCell src F rs i (.inl q))
        (ir.treeLevel d rs (ir.ClaimPads d src F Pk)))
  | .inr _ =>
    FieldProof.MaskedReduction.Sim.ofList (M := ir.gkrIP src F rs) (ncOf := fun _ => 1)
      (ir.gkrSim src F rs) (List.finRange _)

variable (ir src F rs) in
/-- **The honest masked reduction of branch `j`** on the honest domain (`HonestDom`) at the honest logical
assignment (`fieldHonestLog`): the honest batch at its terminal
(`BatchedZerocheck.AffineBatch.honestAt`, `BatchedZerocheck.MergedAffineBatch.fusedHonest`) where
the domain's batched relation holds on the cells (`colsBatchAt_holds_iff`, `bitsBatchAt_holds_iff`,
`mergedBatchAt_holds_iff`, `mergedBatchAt_holds_iff_bits`), with the honest bit rounds on bits
(`sumHonest`, `sumMergedHonest`), or the honest GKR of every circuit at the GKR form (`gkrHonest`)
through `CircuitsAccept`; simulated by `branchSim`. -/
noncomputable def branchHonest (hok : ir.ClaimOk rs) (TA : ir.CircuitsAccept I src)
    (hu : ∀ i, (ir.circSource d src i).HandOk F.gkr) :
    (j : ir.BranchIdx d Pk) → (ir.branchIP src F rs j).Honest
      (ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view (ir.Cell d → (I (ir.domainField d)).K)
      (ir.HonestDom d) (ir.branchSim src F rs j)
  | .inl (.inl (.inl i)) =>
    ((ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).honestAt (ir.DomainPub I)
      (F.batch (ir.cbatches d Pk)[i].idx) (F.fits _) (ir.colsPadCell src F rs i) (ir.treeLevel d
          rs (ir.ClaimPads d src F Pk))).comap
      (fun _ a => ir.fieldHonestLog src F rs a) fun p a h => by
        refine (ir.colsBatchAt_holds_iff rs (ir.ClaimPads d src F Pk) _ p _).2 ?_
        rw [treeCells_fieldHonestLog hok h.1.base]
        exact h.1.batch (.inl ⟨_, colsBatchOkB_of _⟩)
  | .inl (.inl (.inr i)) =>
    (ir.sumHonest src F rs i).comap
      (fun _ a => ir.fieldHonestLog src F rs a) fun p a h => by
        refine (ir.bitsBatchAt_holds_iff rs (ir.ClaimPads d src F Pk) hok.tree hok.place
            hok.realized
          hok.views _ (bitsBatchOkB_of _) p _).2 ?_
        rw [treeDecode_treeHonestCells hok.tree hok.place h.1.base 0 0 0]
        exact h.1.batch (.inr ⟨_, bitsBatchOkB_of _, Pk.bitsAdditive⟩)
  | .inl (.inr (.inl i)) =>
    ((ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) (ir.mbatches d Pk)[i]).fusedHonest
      (ir.DomainPub I) (ir.mergedPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F
          Pk))).comap
      (fun _ a => ir.fieldHonestLog src F rs a) fun p a h => by
        have hom : ((ir.mbatches d Pk)[i]).om = .columns := om_of_mem_mbatches (List.getElem_mem _)
        refine (ir.mergedBatchAt_holds_iff rs (ir.ClaimPads d src F Pk) _ hom p _).2 ?_
        rw [treeCells_fieldHonestLog hok h.1.base]
        exact h.1.batch (.inl ⟨_, MBatch.colsOkB _ hom⟩)
  | .inl (.inr (.inr i)) =>
    (ir.sumMergedHonest src F rs i).comap
      (fun _ a => ir.fieldHonestLog src F rs a) fun p a h => by
        refine (ir.mergedBatchAt_holds_iff_bits rs (ir.ClaimPads d src F Pk) hok.tree hok.place
          hok.realized hok.views _ ((ir.sumMBatches d Pk)[i]).bits p _).2 ?_
        rw [treeDecode_treeHonestCells hok.tree hok.place h.1.base 0 0 0]
        exact h.1.batch (.inr ⟨_, MBatch.bitsOkB _ ((ir.sumMBatches d Pk)[i]).bits, Pk.bitsAdditive⟩)
  | .inr _ => FieldProof.MaskedReduction.Honest.ofList (M := ir.gkrIP src F rs) (ncOf := fun _ => 1)
      (ir.gkrHonest src F rs hok TA hu) (List.finRange _)

variable (ir src F rs) in
/-- **The rows' commitment**: committed cells whose cells are the honest cells and whose bits are
the honest logical assignment's. -/
def RowsCommit (p : ir.DomainPub I) (a : ir.Cell d → (I (ir.domainField d)).K)
    (w : ir.FCell src F Pk rs → (I (ir.domainField d)).K) : Prop :=
  ir.treeCells rs (ir.ClaimPads d src F Pk) ((ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view w)
      = a ∧
    ir.treeCellBits rs (ir.ClaimPads d src F Pk) ((ir.treeLevel d rs (ir.ClaimPads d src F
        Pk)).view w) =
      ir.treeCellBits rs (ir.ClaimPads d src F Pk) (ir.fieldHonestLog src F rs a)

/-- **The honest rows and quadratic triples hold**: committed cells satisfying the rows'
commitment satisfy every affine row (`affineRow`), every row on views (`viewValuation_treeBits` at
the honest committed cells) and every quadratic triple (at the root cells, `treeDecode_root`). -/
theorem rows_of_honest (hok : ir.ClaimOk rs) (p : ir.DomainPub I)
    (a : ir.Cell d → (I (ir.domainField d)).K) (h : ir.HonestDom d p a)
    (w : ir.FCell src F Pk rs → (I (ir.domainField d)).K) (hw : ir.RowsCommit src F rs p a w) :
    (∀ c, (ir.rowClaims src F rs p c).eval ((ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view w)
        = 0) ∧
      Ligero.Routing.SourceProducts (ir.quadProducts src F rs) w := by
  set x0 := ir.treeHonestCells d rs (ir.ClaimPads d src F Pk) a 0 0 0 with hx0
  have hdec : ir.treeDecode d rs (ir.ClaimPads d src F Pk) x0 = a :=
    treeDecode_treeHonestCells hok.tree hok.place h.1.base 0 0 0
  refine ⟨fun c => ?_, fun q => ?_⟩
  · simp only [rowClaims]
    generalize (Encodable.fintypeEquivFin (α := ir.RowIdx d)).symm c = q
    rcases q with q | q
    · simp only [rowForm, eval_affineOn, LinearMap.comp_apply]
      change (ir.affineRow I d q).form p.stmt p.run
        (ir.treeCells rs (ir.ClaimPads d src F Pk) ((ir.treeLevel d rs (ir.ClaimPads d src F
            Pk)).view w)) +
          (ir.affineRow I d q).const p.stmt p.run = 0
      rw [hw.1]
      exact h.1.affine q
    · simp only [rowForm, eval_affineOn, LinearMap.comp_apply]
      change (ir.viewRow I d q).Holds p.stmt
        (Sum.elim (ir.treeCells rs (ir.ClaimPads d src F Pk) ((ir.treeLevel d rs (ir.ClaimPads d
            src F Pk)).view w))
          (ir.treeCellBits rs (ir.ClaimPads d src F Pk) ((ir.treeLevel d rs (ir.ClaimPads d src F
              Pk)).view w)))
        p.run
      rw [hw.1, hw.2]
      change (ir.viewRow I d q).Holds p.stmt
        (Sum.elim a (ir.treeBits d rs (ir.ClaimPads d src F Pk) x0)) p.run
      have h0 := h.1.viewRow q
      change (ir.viewRow I d q).Holds p.stmt (Sum.elim a (ir.cellBits I d a)) p.run at h0
      rw [AffineRow.Holds, viewRow_eval] at h0
      unfold viewDiff at h0
      have hE : ∀ e, ir.viewExprOk d e = true →
          ir.evalWith (ir.viewValuation I d p.stmt p.run
            (Sum.elim (ir.treeDecode d rs (ir.ClaimPads d src F Pk) x0)
              (ir.treeBits d rs (ir.ClaimPads d src F Pk) x0))) d e =
          ir.evalWith (ir.viewValuation I d p.stmt p.run
            (Sum.elim (ir.treeDecode d rs (ir.ClaimPads d src F Pk) x0)
              (ir.cellBits I d (ir.treeDecode d rs (ir.ClaimPads d src F Pk) x0)))) d e :=
        fun e he => evalE_congr fun v hv =>
          ir.viewValuation_treeBits rs (ir.ClaimPads d src F Pk) hok.tree hok.place hok.realized
            hok.views x0 p.stmt p.run (viewValueOk_of_mem he hv)
      have hsd := viewExprOk_sides q.1.2
      rw [AffineRow.Holds, viewRow_eval]
      unfold viewDiff
      rw [← hdec, hE _ hsd.1, hE _ hsd.2, hdec]
      exact h0
  · obtain ⟨⟨⟨pi, hpi⟩, hq⟩, i⟩ := q
    obtain ⟨⟨a', b', c'⟩, hl⟩ := Option.isSome_iff_exists.1 hq
    obtain ⟨-, ha, hb, hc⟩ := quadLeaves_spec hl
    obtain ⟨hka, hkb, hkc⟩ := hok.quads ⟨⟨⟨pi, hpi⟩, hq⟩, i⟩ a' b' c' hl
    have hroot : ∀ v, ir.quadCellB d v = true → ∀ (hk : CellKey.val v i ∈ ir.cellKeys d),
        w (ir.quadCell src F rs (.val v i)) = ir.cellLin I d (.val v i) a := fun v hv hk => by
      have hn : ir.cellNode (rs.map REdge.plan) (CellKey.val v i) = none := by
        simp only [quadCellB, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
        simp only [cellNode, cellName, hv.1.2, Option.map_none, Option.bind_none]
      rw [cellLin_of_mem hk, quadCell, dif_pos ⟨hk, hn⟩, ← hw.1]
      exact (treeDecode_root (ir := ir) (d := d) w (k := ⟨_, hk⟩) hn).symm
    have hquad := h.1.quad ⟨⟨⟨pi, hpi⟩, hq⟩, i⟩
    change (ir.quadRow I d ⟨⟨⟨pi, hpi⟩, hq⟩, i⟩).Holds a at hquad
    simp only [quadRow, hl, QuadRow.Holds] at hquad
    simp only [quadProducts, hl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hroot a' ha hka, hroot b' hb hkb, hroot c' hc hkc]
    exact hquad

variable (ir src F rs) in
/-- **The honest rows and quadratic triples** (`rows_of_honest`). -/
def rowsHonest (hok : ir.ClaimOk rs) :
    (FieldProof.MaskedReduction.staticProducts (cells := id) (ir.rowClaims src F rs)
        (ir.quadProducts src F rs)).Honest
      (ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view (ir.Cell d → (I (ir.domainField d)).K)
      (ir.HonestDom d)
      (FieldProof.MaskedReduction.Sim.staticProducts (ir.rowClaims src F rs) (ir.quadProducts src
          F rs)) :=
  FieldProof.MaskedReduction.Honest.staticProducts (ir.RowsCommit src F rs) fun p a h w hw =>
      rows_of_honest hok p a h w hw

variable (ir src F rs) in
/-- **The simulator of domain `d`'s masked reduction**: every branch's simulator in order
(`branchSim`), then the rows' (no rounds).

Running time: the branches' simulators' and the concatenations. This running time is argued here,
not proved in Lean. -/
def fieldClaimSim : (ir.fieldMaskedReduction src F rs).Sim :=
  (FieldProof.MaskedReduction.Sim.ofList (M := fun b => ir.branchIP src F rs (ir.branchEquiv d Pk
      b))
      (ncOf := fun b => ir.branchNc d Pk (ir.branchEquiv d Pk b))
      (fun b => ir.branchSim src F rs (ir.branchEquiv d Pk b)) (List.finRange _)).append
    (FieldProof.MaskedReduction.Sim.staticProducts (ir.rowClaims src F rs) (ir.quadProducts src F
        rs))

variable (ir src F rs) in
/-- **The honest masked reduction of domain `d`** on the tree's logical assignment: every branch's honest
masked reduction in order (`branchHonest`), then the honest rows (`rowsHonest`); simulated by
`fieldClaimSim`. -/
noncomputable def fieldClaimHonestLv (hok : ir.ClaimOk rs) (TA : ir.CircuitsAccept I src)
    (hu : ∀ i, (ir.circSource d src i).HandOk F.gkr) :
    (ir.fieldMaskedReduction src F rs).Honest (ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view
      (ir.Cell d → (I (ir.domainField d)).K) (ir.HonestDom d) (ir.fieldClaimSim src F rs) :=
  (FieldProof.MaskedReduction.Honest.ofList (M := fun b => ir.branchIP src F rs (ir.branchEquiv d
      Pk b))
      (ncOf := fun b => ir.branchNc d Pk (ir.branchEquiv d Pk b))
      (fun b => ir.branchHonest src F rs hok TA hu (ir.branchEquiv d Pk b)) (List.finRange
          _)).append
    ((ir.rowsHonest src F rs hok).comap (fun _ x => x.input) fun _ _ h => h)

/-! ### The honest committed cells and their commitment -/

/-- **The operands of a covered batch on columns read only the cells.** -/
theorem colsBatchAt_ops_congr {Pads : Type} [Fintype Pads] [DecidableEq Pads] [Encodable Pads]
    (cb : ir.CBatch I d .columns)
    (p : ir.DomainPub I) {z z' : ir.TLog d rs Pads → (I (ir.domainField d)).K}
    (h : ir.treeCells rs Pads z = ir.treeCells rs Pads z') :
    (ir.colsBatchAt rs Pads cb).map.ops p z = (ir.colsBatchAt rs Pads cb).map.ops p z' := by
  funext row c j
  simp only [BatchedZerocheck.AffineBatch.map, BatchedZerocheck.OperandMap.affine, BatchedZerocheck.affineForm]
  split_ifs
  · simp only [colsBatchAt, eval_affineOn, LinearMap.comp_apply]
    change _ + _ = _ + _
    congr 2
  · rfl

/-- **The operands of a covered merged batch at two committed cell vectors with the same decoded
cells agree**: on columns they read the cells (`mergedBatchAt_form_eval`), on bits the variables of
the decoded cells (`mergedBatchAt_form_eval_bits`). -/
theorem mergedBatchAt_ops_congr {Pads : Type} [Fintype Pads] [DecidableEq Pads] [Encodable Pads]
    (hok : ir.ClaimOk rs)
    (cb : ir.MBatch I d) (p : ir.DomainPub I)
    {x x' : ir.TreeCell d Pk rs Pads → (I (ir.domainField d)).K}
    (h : ir.treeDecode d rs Pads x = ir.treeDecode d rs Pads x') :
    (ir.mergedBatchAt rs Pads cb).map.ops p ((ir.treeLevel d rs Pads).view x) =
      (ir.mergedBatchAt rs Pads cb).map.ops p ((ir.treeLevel d rs Pads).view x') := by
  funext row c j
  simp only [BatchedZerocheck.MergedAffineBatch.map, BatchedZerocheck.OperandMap.affine, BatchedZerocheck.affineForm]
  split_ifs with hN
  · cases hom : cb.om
    · rw [ir.mergedBatchAt_form_eval rs Pads cb hom, ir.mergedBatchAt_form_eval rs Pads cb hom]
      exact congrArg (fun a => ∑ p' : Fin (ir.batch cb.idx).parts.length, ir.opValAt I d
        (ir.cellReader I d a) (ir.instOperand (atomAt ir d cb.om) d cb.idx p' j) _) h
    · rw [ir.mergedBatchAt_form_eval_bits rs Pads hok.tree hok.place hok.realized hok.views cb hom,
        ir.mergedBatchAt_form_eval_bits rs Pads hok.tree hok.place hok.realized hok.views cb hom, h]
  · rfl

/-- **The operands of a covered batch on bits at two committed cell vectors with the same decoded
cells agree** (`bitsBatchAt_form_eval`). -/
theorem bitsBatchAt_ops_congr {Pads : Type} [Fintype Pads] [DecidableEq Pads] [Encodable Pads]
    (hok : ir.ClaimOk rs)
    (cb : ir.CBatch I d .bits) (p : ir.DomainPub I)
    {x x' : ir.TreeCell d Pk rs Pads → (I (ir.domainField d)).K}
    (h : ir.treeDecode d rs Pads x = ir.treeDecode d rs Pads x') :
    (ir.bitsBatchAt rs Pads cb).map.ops p ((ir.treeLevel d rs Pads).view x) =
      (ir.bitsBatchAt rs Pads cb).map.ops p ((ir.treeLevel d rs Pads).view x') := by
  funext row c j
  simp only [BatchedZerocheck.AffineBatch.map, BatchedZerocheck.OperandMap.affine, BatchedZerocheck.affineForm]
  split_ifs with hN
  · have e1 := ir.bitsBatchAt_form_eval rs Pads hok.tree hok.place hok.realized hok.views cb
      (bitsBatchOkB_of cb) p x ⟨_, hN⟩ j
    have e2 := ir.bitsBatchAt_form_eval rs Pads hok.tree hok.place hok.realized hok.views cb
      (bitsBatchOkB_of cb) p x' ⟨_, hN⟩ j
    rw [h] at e1
    exact e1.trans e2.symm
  · rfl

/-- **A private input's coordinate** is a cell's or a bit's coordinate. -/
theorem inputCoord_cases {Pads : Type} {c q : ℕ} {o : ir.TLog d rs Pads}
    (h : ir.inputCoord rs Pads c q = some o) :
    (∃ k, o = ir.place d rs Pads k) ∨ ∃ k j, o = ir.viewPlace d rs Pads k j := by
  unfold inputCoord at h
  obtain ⟨oo, hoo, hb⟩ := Option.bind_eq_some_iff.1 h
  cases hb
  obtain ⟨b, -, hbc⟩ := List.exists_of_findSome?_eq_some hoo
  cases b <;> simp only [blockCoord] at hbc
  all_goals
    first
    | (split_ifs at hbc with h'
       · simp only [Option.some.injEq] at hbc
         first
         | (unfold keyCoord at hbc
            split_ifs at hbc
            cases hbc
            exact .inl ⟨_, rfl⟩)
         | (unfold viewCoord at hbc
            split at hbc
            · split_ifs at hbc
              cases hbc
              exact .inr ⟨_, _, rfl⟩
            · cases hbc))
    | cases hbc

/-- **The input of the logical assignment reads only the cells and their bits.** -/
theorem treeInput_congr {Pads : Type} {c dd : ℕ} (p : ir.DomainPub I)
    {z z' : ir.TLog d rs Pads → (I (ir.domainField d)).K}
    (h1 : ir.treeCells rs Pads z = ir.treeCells rs Pads z')
    (h2 : ir.treeCellBits rs Pads z = ir.treeCellBits rs Pads z') :
    (ir.treeInputForms rs Pads c dd).input p z = (ir.treeInputForms rs Pads c dd).input p z' := by
  funext q
  rw [treeInputForms_input, treeInputForms_input]
  split_ifs
  · rfl
  · cases hq : ir.inputCoord rs Pads c q with
    | none => rfl
    | some o =>
      rcases inputCoord_cases hq with ⟨k, rfl⟩ | ⟨k, j, rfl⟩
      · exact congrFun h1 k
      · exact congrFun h2 (k, j)
  · rfl

variable (ir src F rs) in
/-- **The branches' pads.** -/
abbrev BranchPads (hok : ir.ClaimOk rs) (TA : ir.CircuitsAccept I src)
    (hu : ∀ i, (ir.circSource d src i).HandOk F.gkr) : Type :=
  (b : Fin (ir.nBranch d Pk)) → (ir.branchHonest src F rs hok TA hu (ir.branchEquiv d Pk b)).Pads

/-- **The pads of branch `j`** among the branches' pads (`branchEquiv`). -/
def padsOfIdx {hok : ir.ClaimOk rs} {TA : ir.CircuitsAccept I src}
    {hu : ∀ i, (ir.circSource d src i).HandOk F.gkr} (bp : ir.BranchPads src F rs
    hok TA hu)
    (j : ir.BranchIdx d Pk) : (ir.branchHonest src F rs hok TA hu j).Pads :=
  cast (congrArg (fun j => (ir.branchHonest src F rs hok TA hu j).Pads) ((ir.branchEquiv d
      Pk).apply_symm_apply j))
    (bp ((ir.branchEquiv d Pk).symm j))

theorem padsOfIdx_branch {hok : ir.ClaimOk rs} {TA : ir.CircuitsAccept I src}
    {hu : ∀ i, (ir.circSource d src i).HandOk F.gkr}
    (bp : ir.BranchPads src F rs hok TA hu) (b : Fin (ir.nBranch d Pk)) :
    padsOfIdx bp (ir.branchEquiv d Pk b) = bp b := by
  have key : ∀ b' (hb : b' = b)
      (h : (ir.branchHonest src F rs hok TA hu (ir.branchEquiv d Pk b')).Pads =
        (ir.branchHonest src F rs hok TA hu (ir.branchEquiv d Pk b)).Pads),
      cast h (bp b') = bp b := by
    intro b' hb
    subst hb
    intro h
    rfl
  exact key _ ((ir.branchEquiv d Pk).symm_apply_apply b) _

/-- **The honest values of the masked reduction's pad cells**: each batch's pads (`padValue`), each
circuit's (`GKR.LayeredCircuit.padValues`), and `fv` at the Frobenius response's cells. -/
def claimPadVal {hok : ir.ClaimOk rs} {TA : ir.CircuitsAccept I src}
    {hu : ∀ i, (ir.circSource d src i).HandOk F.gkr}
    (bp : ir.BranchPads src F rs hok TA hu)
    (fv : FrobPads (frobB F.commitment Pk.p F.chain) → (I (ir.domainField d)).K) :
    ir.ClaimPads d src F Pk → (I (ir.domainField d)).K
  | .inl (.inl (.inl ⟨i, q⟩)) =>
    ((ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).commitsAt
      (Pub := ir.DomainPub I) (F.batch (ir.cbatches d Pk)[i].idx) (F.fits _)
      (ir.colsPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).padValue
          (padsOfIdx bp (.inl (.inl (.inl i)))) q
  | .inl (.inl (.inr ⟨i, q⟩)) =>
    Sum.elim (((ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).commitsAt
        (Pub := ir.DomainPub I) (F.batch ((ir.sumBatches d Pk)[i]).cb.idx) (F.fits _)
        (ir.sumBatchPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).padValue
          (padsOfIdx bp (.inl (.inl (.inr i)))).1)
      (fun r => (padsOfIdx bp (.inl (.inl (.inr i)))).2 r.1 r.2) q
  | .inl (.inr (.inl ⟨i, q⟩)) =>
    (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) (ir.mbatches d Pk)[i]).padValue
      (padsOfIdx bp (.inl (.inr (.inl i)))) q
  | .inl (.inr (.inr ⟨i, .inl q⟩)) =>
    (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumMBatches d Pk)[i]).mb).padValue
      (padsOfIdx bp (.inl (.inr (.inr i)))).1 q
  | .inl (.inr (.inr ⟨i, .inr r⟩)) => (padsOfIdx bp (.inl (.inr (.inr i)))).2 r.1 r.2
  | .inr (.inl ⟨i, q⟩) =>
    ((ir.circSource d src i).commitsAt (ir.circNodes d src i) (ir.treeInputForms rs (ir.ClaimPads
        d src F Pk) (ir.circAt d i) (src (ir.circAt d i)).d) F.gkr (hu i)
      (ir.gkrPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).padValue
      (FieldProof.MaskedReduction.Honest.ofListPads (M := ir.gkrIP src F rs) (ncOf := fun _ => 1)
          (ir.gkrHonest src F rs hok TA hu) (List.finRange _) (padsOfIdx bp (.inr ())) i
          (List.mem_finRange i)) q
  | .inr (.inr f) => fv f

/-- **The honest committed cells of domain `d`** at the cells `a`, the branches' pads `bp` and the
masks' pads `mp`: the prefix and mask cells hold the masks' values (`maskVal`), the pad cells the
branches' pad values and the Frobenius response's cells `fv` (`claimPadVal`). -/
def fieldHonestCells {hok : ir.ClaimOk rs} {TA : ir.CircuitsAccept I src}
    {hu : ∀ i, (ir.circSource d src i).HandOk F.gkr}
    (a : ir.Cell d → (I (ir.domainField d)).K) (bp : ir.BranchPads src F rs hok TA hu)
    (mp : MaskPads (ir.fieldEdges d Pk rs (ir.ClaimPads d src F Pk)))
    (fv : FrobPads (frobB F.commitment Pk.p F.chain) → (I (ir.domainField d)).K) :
    ir.FCell src F Pk rs → (I (ir.domainField d)).K :=
  ir.treeHonestCells d rs (ir.ClaimPads d src F Pk) a
    (fun j => (maskVal (ir.fieldEdges d Pk rs (ir.ClaimPads d src F Pk)) mp (.inl j)).getD 0)
    (fun o => (maskVal (ir.fieldEdges d Pk rs (ir.ClaimPads d src F Pk)) mp (.inr (.inr (.mask
        o)))).getD 0)
    (claimPadVal bp fv)

/-- **The honest committed cells at a mask cell do not depend on the Frobenius cells' values.** -/
theorem fieldHonestCells_mask {hok : ir.ClaimOk rs} {TA : ir.CircuitsAccept I src}
    {hu : ∀ i, (ir.circSource d src i).HandOk F.gkr}
    (a : ir.Cell d → (I (ir.domainField d)).K) (bp : ir.BranchPads src F rs hok TA hu)
    (mp : MaskPads (ir.fieldEdges d Pk rs (ir.ClaimPads d src F Pk)))
    (fv fv' : FrobPads (frobB F.commitment Pk.p F.chain) → (I (ir.domainField d)).K)
    (o : MaskOwn Pk rs) :
    ir.fieldHonestCells a bp mp fv (.inr (.inr (.mask o))) =
      ir.fieldHonestCells a bp mp fv' (.inr (.inr (.mask o))) :=
  rfl

/-- **The honest committed cells at a pad cell hold the pad's value** (`claimPadVal`). -/
theorem fieldHonestCells_pad {hok : ir.ClaimOk rs} {TA : ir.CircuitsAccept I src}
    {hu : ∀ i, (ir.circSource d src i).HandOk F.gkr}
    (a : ir.Cell d → (I (ir.domainField d)).K) (bp : ir.BranchPads src F rs hok TA hu)
    (mp : MaskPads (ir.fieldEdges d Pk rs (ir.ClaimPads d src F Pk)))
    (fv : FrobPads (frobB F.commitment Pk.p F.chain) → (I (ir.domainField d)).K)
    (q : ir.ClaimPads d src F Pk) :
    ir.fieldHonestCells a bp mp fv (.inr (.inr (.pad q))) = claimPadVal bp fv q := by
  simp only [fieldHonestCells, treeHonestCells]
  rfl

/-- **The honest committed cells' cells and bits are the honest logical assignment's**
(`honestView_place`). -/
theorem fieldHonestCells_place {hok : ir.ClaimOk rs} {TA : ir.CircuitsAccept I src}
    {hu : ∀ i, (ir.circSource d src i).HandOk F.gkr}
    {a : ir.Cell d → (I (ir.domainField d)).K} (hbase : ∀ k, a k ∈ ir.cellBase I d k)
    (bp : ir.BranchPads src F rs hok TA hu)
    (mp : MaskPads (ir.fieldEdges d Pk rs (ir.ClaimPads d src F Pk)))
    {fv : FrobPads (frobB F.commitment Pk.p F.chain) → (I (ir.domainField d)).K} :
    ir.treeCells rs (ir.ClaimPads d src F Pk)
        ((ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view (ir.fieldHonestCells a bp mp fv)) =
      ir.treeCells rs (ir.ClaimPads d src F Pk) (ir.fieldHonestLog src F rs a) ∧
    ir.treeCellBits rs (ir.ClaimPads d src F Pk)
        ((ir.treeLevel d rs (ir.ClaimPads d src F Pk)).view (ir.fieldHonestCells a bp mp fv)) =
      ir.treeCellBits rs (ir.ClaimPads d src F Pk) (ir.fieldHonestLog src F rs a) := by
  obtain ⟨h1, h2⟩ := honestView_place (Pads := ir.ClaimPads d src F Pk) hok.tree hok.place hbase _
      0 _ 0 _ 0
  exact ⟨funext fun k => h1 k, funext fun kj => h2 kj.1 kj.2⟩

/-- **The honest committed cells commit every branch** at its pads: the pad cells hold the pad
values, and the operands and the circuits' inputs read the honest cells and bits
(`colsBatchAt_ops_congr`, `bitsBatchAt_ops_congr`, `mergedBatchAt_ops_congr`, `treeInput_congr`). -/
theorem branch_commits (hok : ir.ClaimOk rs) (TA : ir.CircuitsAccept I src)
    (hu : ∀ i, (ir.circSource d src i).HandOk F.gkr) (p : ir.DomainPub I)
    {a : ir.Cell d → (I (ir.domainField d)).K} (hbase : ∀ k, a k ∈ ir.cellBase I d k)
    (bp : ir.BranchPads src F rs hok TA hu)
    (mp : MaskPads (ir.fieldEdges d Pk rs (ir.ClaimPads d src F Pk)))
    (fv : FrobPads (frobB F.commitment Pk.p F.chain) → (I (ir.domainField d)).K) :
    ∀ j, (ir.branchHonest src F rs hok TA hu j).Commits p a (padsOfIdx bp j) (ir.fieldHonestCells a
        bp mp fv)
  | .inl (.inl (.inl i)) =>
    ((ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).commitsAt
      (Pub := ir.DomainPub I) (F.batch (ir.cbatches d Pk)[i].idx) (F.fits _)
      (ir.colsPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).commits p _ _ _
      (colsBatchAt_ops_congr _ p (fieldHonestCells_place hbase bp mp).1) (funext fun _ => rfl)
  | .inl (.inl (.inr i)) =>
    (ir.sumCommits src F rs i).commits p _ _ _
      ⟨bitsBatchAt_ops_congr hok _ p ((treeDecode_treeHonestCells hok.tree hok.place hbase _ _
          _).trans (treeDecode_treeHonestCells hok.tree hok.place hbase 0 0 0).symm),
        funext fun q => funext fun b =>
          congrFun (fieldHonestCells_place hbase bp mp).2 (ir.bitWord d q, Fin.cast (by norm_num)
              b)⟩
      (funext fun q => by cases q <;> rfl)
  | .inl (.inr (.inl i)) =>
    ((ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) (ir.mbatches d Pk)[i]).fusedCommits
      (Pub := ir.DomainPub I) (ir.mergedPadCell src F rs i)
      (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).commits p _ _ _
      (mergedBatchAt_ops_congr hok _ p ((treeDecode_treeHonestCells hok.tree hok.place hbase _ _
        _).trans (treeDecode_treeHonestCells hok.tree hok.place hbase 0 0 0).symm))
      (funext fun _ => rfl)
  | .inl (.inr (.inr i)) =>
    (ir.sumMergedCommits src F rs i).commits p _ _ _
      ⟨mergedBatchAt_ops_congr hok _ p ((treeDecode_treeHonestCells hok.tree hok.place hbase _ _
          _).trans (treeDecode_treeHonestCells hok.tree hok.place hbase 0 0 0).symm),
        funext fun q => funext fun b =>
          congrFun (fieldHonestCells_place hbase bp mp).2 (ir.bitWord d q, Fin.cast (by norm_num)
              b)⟩
      (funext fun q => by cases q <;> rfl)
  | .inr _ => by
    refine (FieldProof.MaskedReduction.Honest.commits_ofList_iff _ _ (List.nodup_finRange _) p a _ _).2 fun i _ => ?_
    exact ((ir.circSource d src i).commitsAt (ir.circNodes d src i) (ir.treeInputForms rs
        (ir.ClaimPads d src F Pk) (ir.circAt d i) (src (ir.circAt d i)).d) F.gkr (hu i)
      (ir.gkrPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).commits p _ _ _
      (treeInput_congr p (fieldHonestCells_place hbase bp mp).1 (fieldHonestCells_place hbase bp
          mp).2) (funext fun _ => rfl)

end HonestClaim

/-! ## The honest prover of the circuit proof -/

section Proof

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)
  (TA : ir.CircuitsAccept I src)

include TA in
/-- **The circuits' sources have what the honest GKR at the domain's forms needs**: nothing at the
two-hand form; one assertion term per gate at the single-hand form, which the circuits' acceptance
gives (`CircuitsAccept.uniqueSingleHand`, `handOk_circSource`). -/
theorem handOk_forms (i : Fin (ir.circs d).length) : (ir.circSource d src i).HandOk R.forms.gkr :=
  ir.handOk_circSource src TA.uniqueSingleHand R.formsOk.domain i

/-! ### The honest data at any realized edges

The honest masked reduction, the masks and the committed cells of domain `d` at realized edges
`rs` with their checks `hok`: the ready data's (`R.rs`, the tree domain) or the product-free
domain's (`FieldReady.rsFree`). -/

section On

variable (rs : List (REdge (I (ir.domainField d)) R.Pk)) (hok : ir.ClaimOk rs)

/-- **The honest masked reduction of domain `d`** at the realized edges `rs`
(`fieldClaimHonestLv`), its committed cells' words the honest logical assignment's. -/
noncomputable def fieldClaimHonest :
    (ir.fieldMaskedReduction src R.forms rs).Honest (treeOn src R rs hok).path.level.view
      (ir.Cell d → (I (ir.domainField d)).K) (ir.HonestDom d) (ir.fieldClaimSim src R.forms rs) :=
  ((ir.fieldClaimHonestLv src R.forms rs hok TA (handOk_forms src R TA)).withCommits fun _ a _ w =>
    ∀ z, (treeOn src R rs hok).path.IsWord z →
      (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk)).view w z =
        ir.fieldHonestLog src R.forms rs a z).congrView
    (treeOn_view src R rs hok).symm

theorem fieldClaimHonest_val_word : ∀ p a π w, (fieldClaimHonest src R TA rs hok).Commits p a π w →
    ∀ z, (treeOn src R rs hok).path.IsWord z →
      (treeOn src R rs hok).path.level.view w z = ir.fieldHonestLog src R.forms rs a z :=
  fun _p _x _π _w hw z hz => by
    rw [treeOn_view]
    exact hw.2 z hz

/-- **The branches' pads among the masked reduction's pads.** -/
noncomputable def listBranchPads (π : (fieldClaimHonest src R TA rs hok).Pads) :
    ir.BranchPads src R.forms rs hok TA (handOk_forms src R TA) := fun b =>
  FieldProof.MaskedReduction.Honest.ofListPads (M := fun b => ir.branchIP src R.forms rs
      (ir.branchEquiv d R.Pk b))
    (ncOf := fun b => ir.branchNc d R.Pk (ir.branchEquiv d R.Pk b))
    (fun b => ir.branchHonest src R.forms rs hok TA (handOk_forms src R TA) (ir.branchEquiv
        d R.Pk b))
        (List.finRange _) π.1 b
    (List.mem_finRange b)

/-- **The honest committed cells hold the masks' values at the mask cells.** -/
theorem fieldHonestCells_maskVal {a : ir.Cell d → (I (ir.domainField d)).K}
    (bp : ir.BranchPads src R.forms rs hok TA (handOk_forms src R TA))
    (mp : MaskPads (ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)))
    {fv : FrobPads (frobB R.forms.commitment R.Pk.p R.forms.chain) → (I (ir.domainField d)).K} :
    ∀ i v, maskVal (ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) mp i = some v →
      ir.fieldHonestCells a bp mp fv i = v := by
  intro i v hv
  obtain ⟨e, he, -, c, hc, -⟩ := exists_of_maskVal _ mp i v hv
  rcases c with j | o
  · obtain ⟨j', hj'⟩ := fieldEdges_maskPre he j
    have hi : i = .inl j' := hc.symm.trans hj'
    subst hi
    simp only [fieldHonestCells, treeHonestCells, cellVal, treeRootAt, treeBase, hv, Option.getD_some]
  · obtain ⟨o', ho'⟩ := fieldEdges_maskOwn he o
    have hi : i = .inr (.inr (.mask o')) := hc.symm.trans ho'
    subst hi
    simp only [fieldHonestCells, treeHonestCells, cellVal, treeRootAt, treeBase, hv, Option.getD_some]

/-- **The kits' honest masks** of domain `d`'s tree at the realized edges `rs`
(`PEdge.maskHonest`). -/
abbrev masksOn :=
  maskHonest (ir.spareCell d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) 0
    (ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) (ir.claimCount (d := d) (Pk := R.Pk))
    (claimReads rs)

/-- **The honest run's pads split** into the masked reduction's and the masks' (`PEdge.splitPads`). -/
noncomputable abbrev splitOn
    (π : ((treeOn src R rs hok).path.honestRun
      (routes_path _ 0 _ _ _ _ (readsOnly_fieldMaskedReduction src R.forms rs))
      (fieldClaimHonest src R TA rs hok) (masksOn src R rs)
      (fun _ a _ => ir.fieldHonestLog src R.forms rs a)
      (fieldClaimHonest_val_word src R TA rs hok)).Pads) :=
  splitPads (ir.spareCell d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) 0
    (ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) (ir.claimCount (d := d) (Pk := R.Pk))
    (claimReads rs)
    (routes_path _ 0 _ _ _ _ (readsOnly_fieldMaskedReduction src R.forms rs))
    (fieldClaimHonest src R TA rs hok) (fun _ a _ => ir.fieldHonestLog src R.forms rs a)
    (fieldClaimHonest_val_word src R TA rs hok) π

/-- **The honest committed cells of domain `d`** at the realized edges `rs`, the honest run's
pads `π` and the Frobenius response's cells' values `fv` (`fieldHonestCells` at `splitOn`). -/
noncomputable def honestCellsOn
    (fv : FrobPads (frobB R.forms.commitment R.Pk.p R.forms.chain) → (I (ir.domainField d)).K)
    (a : ir.Cell d → (I (ir.domainField d)).K)
    (π : ((treeOn src R rs hok).path.honestRun
      (routes_path _ 0 _ _ _ _ (readsOnly_fieldMaskedReduction src R.forms rs))
      (fieldClaimHonest src R TA rs hok) (masksOn src R rs)
      (fun _ a _ => ir.fieldHonestLog src R.forms rs a)
      (fieldClaimHonest_val_word src R TA rs hok)).Pads) :
    ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K :=
  ir.fieldHonestCells a (listBranchPads src R TA rs hok (splitOn src R TA rs hok π).1)
    (splitOn src R TA rs hok π).2 fv

/-- **The honest committed cells commit the honest run** on the honest domain, at any values of
the Frobenius response's cells: every branch (`branch_commits`), the rows
(`fieldHonestCells_place`), the words (`honestView_word`) and the masks
(`PEdge.maskCommits_of_maskVal`). -/
theorem commits_honestCellsOn
    (fv : FrobPads (frobB R.forms.commitment R.Pk.p R.forms.chain) → (I (ir.domainField d)).K)
    (p : ir.DomainPub I) (a : ir.Cell d → (I (ir.domainField d)).K) π
    (h : ir.HonestDom d p a) :
    ((treeOn src R rs hok).path.honestRun
      (routes_path _ 0 _ _ _ _ (readsOnly_fieldMaskedReduction src R.forms rs))
      (fieldClaimHonest src R TA rs hok) (masksOn src R rs)
      (fun _ a _ => ir.fieldHonestLog src R.forms rs a)
      (fieldClaimHonest_val_word src R TA rs hok)).Commits p a π
        (honestCellsOn src R TA rs hok fv a π) := by
  have hbase := h.1.base
  set sp := splitOn src R TA rs hok π with hsp
  refine (commits_honestRun_iff _ 0 _ _ _ _ _ _ _ p a π _).2 ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine (FieldProof.MaskedReduction.Honest.commits_ofList_iff _ _ (List.nodup_finRange _) p a
      _ _).2 fun b _ => ?_
    have hc := branch_commits hok TA (handOk_forms src R TA) p hbase
      (listBranchPads src R TA rs hok sp.1) sp.2 fv (ir.branchEquiv d R.Pk b)
    rw [padsOfIdx_branch] at hc
    exact hc
  · exact ⟨(fieldHonestCells_place hbase _ _).1.trans (treeCells_fieldHonestLog hok hbase),
      (fieldHonestCells_place hbase _ _).2⟩
  · intro z hz
    exact honestView_word (Pads := ir.ClaimPads d src R.forms R.Pk) hok.tree hok.place hbase _ 0
        _ 0 _ 0 _ _ z hz
  · exact maskCommits_of_maskVal _ _ (maskCellsDistinct_fieldEdges rs) _
      (fieldHonestCells_maskVal src R TA rs hok _ _)

end On

variable (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false)

/-- **The simulator data of domain `d`'s tree domain** (`RingSwitching.TreeFieldProof.SimData`): the
masked reduction's simulator (`fieldClaimSim`) and the opening test's simulator at the domain's
numbers (`OpeningNumbers.sim`). -/
def fieldSimData : (ir.fieldDomain src R hF).SimData where
  maskedReduction := ir.fieldClaimSim src R.forms R.rs
  opening := R.numbers.sim _ _ _ _ _ _ (R.treeFree src hF)

/-- **The simulator data of domain `d`'s circuit proof** (`RingSwitching.TreeFieldProof.sim` at
`fieldSimData`). -/
def fieldSim : (ir.fieldProof src R hF).proof.Sim :=
  (ir.fieldDomain src R hF).sim (ir.fieldRelation src R hF) (fieldSimData src R hF)

/-- **The honest data of domain `d`'s tree domain** (`RingSwitching.TreeFieldProof.HonestData`) on
the honest domain (`HonestDom`): the honest masked reduction (`fieldClaimHonest`), the kits' honest
masks (`masksOn`), the honest logical assignment as the words' values (`fieldHonestLog`), and the
honest committed cells (`honestCellsOn`, no Frobenius cell at the forms the check admits), which
commit the honest run (`commits_honestCellsOn`). -/
noncomputable def fieldHonestData :
    (ir.fieldDomain src R hF).HonestData (ir.fieldRelation src R hF) (fieldSimData src R hF)
      (ir.Cell d → (I (ir.domainField d)).K) (ir.HonestDom d) where
  maskedReduction := fieldClaimHonest src R TA R.rs R.claimOk
  masks := masksOn src R R.rs
  val _ a _ := ir.fieldHonestLog src R.forms R.rs a
  val_word := fieldClaimHonest_val_word src R TA R.rs R.claimOk
  cells := honestCellsOn src R TA R.rs R.claimOk fun _ => 0
  commits p a π h := commits_honestCellsOn src R TA R.rs R.claimOk _ p a π h

/-- **The opening test's honest prover for domain `d`'s honest data**: the honest prover at the
domain's numbers (`OpeningNumbers.honest`), for which the honest committed cells are admissible,
their prefix cells in `S0` (`OpeningNumbers.admissible`). -/
noncomputable def fieldHonestOpening : (fieldHonestData src R TA hF).Opening where
  cpHonest := R.numbers.honest _ _ _ _ _ _ (R.treeFree src hF)
  admissible p a π h := by
    refine R.numbers.admissible (R.treeFree src hF) fun j => ?_
    dsimp only [fieldHonestData]
    change ir.fieldHonestCells a _ _ _ (.inl j) ∈ R.Pk.S0
    simp only [fieldHonestCells, treeHonestCells, cellVal, treeRootAt, treeBase]
    cases hv : maskVal (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) _ (.inl j) with
    | none => exact R.Pk.S0.zero_mem
    | some v =>
      obtain ⟨e, he, πe, c, hc, rfl⟩ := exists_of_maskVal (h := hv) ..
      rcases c with j0 | o
      · exact e.kit.masks.preVal_mem πe j0
      · obtain ⟨o', ho'⟩ := fieldEdges_maskOwn he o
        exact absurd (hc.symm.trans ho') (by simp)

/-- **The honest prover of domain `d`'s circuit proof** at the realized edges `rs` and the closed
domain `C` (`GordieHowe.DomainProof.Honest`), at an honest predicate `hpred` giving the domain's
predicate (`hh`): the cells with filler `0` as the honest input (`zeroFiller`,
`holds_zeroFiller`), the closed domain's honest prover at the honest data `Hd`. -/
noncomputable def fieldHonestOn (rs : List (REdge (I (ir.domainField d)) R.Pk)) (hok : ir.ClaimOk rs)
    {closed : FieldProof.MaskedRowReduction (I (ir.domainField d)).K
      (ir.FCell src R.forms R.Pk rs) (ir.DomainPub I)
      (ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K) id}
    (C : RingSwitching.ClosedDomain (I (ir.domainField d)).K (ir.FCell src R.forms R.Pk rs)
      (ir.DomainPub I) closed) {SD : C.SimData}
    (Hd : C.HonestData SD (ir.Cell d → (I (ir.domainField d)).K) (ir.HonestDom d))
    {hpred : (ir.layout I).Constraint (ir.Valuation I) (ir.domainOf I d).Cells}
    (hh : ∀ x a r, hpred x a r → (ir.domainOf I d).Holds x a r) :
    (fieldProofOn src R rs hok C).Honest hpred (C.sim (fieldRelationOn src R rs hok C) SD) where
  In := ir.Cell d → (I (ir.domainField d)).K
  dom p a := ir.HonestDom d p a
  encode := zeroFiller
  dom_of x a r h := ⟨holds_zeroFiller (hh x a r h), fillerZero_zeroFiller a⟩
  circuit := C.honest (fieldRelationOn src R rs hok C) Hd

/-- **The honest prover of domain `d`'s circuit proof** (`GordieHowe.DomainProof.Honest`) at an
honest predicate `hpred` giving the domain's predicate (`hh`): the cells with filler `0` as the
honest input (`zeroFiller`, `holds_zeroFiller`), the tree domain's honest prover at the honest data
(`fieldHonestData`). `TA`: the circuits accept honest inputs (`CircuitsAccept`, a field of the
proof system proved from the GKR certificates). -/
noncomputable def fieldHonest {hpred : (ir.layout I).Constraint (ir.Valuation I) (ir.domainOf I d).Cells}
    (hh : ∀ x a r, hpred x a r → (ir.domainOf I d).Holds x a r) :
    (ir.fieldProof src R hF).Honest hpred (fieldSim src R hF) :=
  fieldHonestOn src R R.rs R.claimOk (ir.fieldDomain src R hF).toClosed
    (RingSwitching.TreeFieldProof.HonestData.toClosed _ (fieldHonestData src R TA hF)
      (fieldHonestOpening src R TA hF)) hh

end Proof

end

end GordieHowe.RealizedProgram
