-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.CommitFreeHonest
public import GordieHowe.ProofSystem.Program.FieldForkHonest

@[expose] public section

/-!
# GordieHowe: the product-free domain, forked

The series–parallel form of the product-free domain `d` (`fieldProofFree`), as the tree domain's
(`fieldFork`) at the free edges (`FieldReady.rsFree`):

* **the fork** (`fieldForkFree`): the branches of the domain's masked reduction at the free edges,
  and the join over the free tree's run followed by the Frobenius response on the layout
  (`TreeSpec.frobJoin`);
* **soundness** (`fieldForkSoundFree`): each branch's part's, the join's masked reduction at the
  fixed transcripts, the closing of the run followed by the response (`TreeSpec.frobClosing`) and
  the layout's opening test (`TreeSpec.frobSound`);
* **the simulator and the honest data** (`fieldForkSimFree`, `fieldForkHonestFree`): the branches'
  and, at the join, the honest run followed by the honest Frobenius response on the honest
  committed cells holding the response's mask and its square.

The forked circuit proof of domain `d` dispatches on whether it has the Frobenius response
(`frobB`): `fieldForkShapeOf`, `fieldForkOracleOf`, `fieldForkFullOf`, `fieldForkSimOf`,
`fieldForkHonestOf`.
-/

namespace GordieHowe.RealizedProgram

open Export PEdge IOP

section

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **At the evaluation test the join's closed reduction of the forked product-free domain has no
product triple**: the join's masked reduction has the masked reduction's product triples
(`FieldProof.MaskedReduction.fixAt`), which are none (`isEmpty_fieldMaskedReduction_Q`), and no
stage of the free tree has one (`productFree_rsFree`). Its opening test needs it only at the
evaluation test (`OpeningNumbers.NeedsProductFree`). -/
theorem FieldReady.frobJoinFree (h : R.FrobOk) (hN : R.numbers.NeedsProductFree) :
    IsEmpty ((treeOn src R R.rsFree R.claimOk_free).path.closeFrob
      (ir.fieldJoinMaskedReductionOn src R R.rsFree) (fieldFrobCells src R h)).Q :=
  have he := R.opening_of_needsProductFree hN
  (treeOn src R R.rsFree R.claimOk_free).path.isEmpty_closeFrob_Q _
    (isEmpty_fieldMaskedReduction_Q src he R.rsFree)
    (productFree_treeOn src R R.rsFree R.claimOk_free
      (FieldReady.productFree_rsFree (FieldReady.commitFreeOk_of_eval he)))

/-- **The closed join of the forked product-free domain** (`TreeSpec.layoutFrob`): the free tree's
run on the join's masked reduction at the free edges followed by the Frobenius response, on the
layout at the domain's opening numbers (`FieldReady.numbers`). -/
abbrev forkJoinFree (h : R.FrobOk) :=
  (treeOn src R R.rsFree R.claimOk_free).layoutFrob R.numbers
    (ir.fieldJoinMaskedReductionOn src R R.rsFree) (fieldFrobCells src R h)
    (residual_of_chainsAt src R h) (R.frobJoinFree src h)

/-- **The forked product-free domain `d`** (`forkOn` at the free edges and `forkJoinFree`). -/
abbrev fieldForkFree (h : R.FrobOk) :=
  ir.forkOn src R R.rsFree R.claimOk_free (forkJoinFree src R h)

/-- **The forked soundness of the product-free domain `d`** (`forkSoundOn`): the closing of the
run followed by the Frobenius response (`TreeSpec.frobClosing`) and the layout's opening test
(`TreeSpec.frobSound`). -/
noncomputable def fieldForkSoundFree (h : R.FrobOk) :
    (ir.fieldForkFree src R h).Sound (ir.FieldHolds I src R.forms R.rsFree) :=
  haveI := h.charP
  ir.forkSoundOn src R R.rsFree R.claimOk_free (forkJoinFree src R h)
    ((treeOn src R R.rsFree R.claimOk_free).frobClosing R.numbers
      (ir.fieldJoinMaskedReductionOn src R R.rsFree) (fieldFrobCells src R h)
      (residual_of_chainsAt src R h) (R.frobJoinFree src h)
      (routes_path _ 0 _ _ _ _ ((readsOnly_fieldMaskedReduction src R.forms R.rsFree).fixAt _ _)))
    ((treeOn src R R.rsFree R.claimOk_free).frobSound R.numbers
      (ir.fieldJoinMaskedReductionOn src R R.rsFree) (fieldFrobCells src R h)
      (residual_of_chainsAt src R h) (R.frobJoinFree src h))

/-- **The forked circuit proof of the product-free domain `d`.** -/
abbrev fieldForkShapeFree (h : R.FrobOk) :=
  (ir.fieldForkFree src R h).shapeOf (FixedAtOn (R := R) (ir.fieldForkFree src R h).view)
    fun x => x

/-- **How the product-free domain's forked verdict reads its oracle message.** -/
abbrev fieldForkOracleFree (h : R.FrobOk) :=
  (ir.fieldForkFree src R h).oracleOf (FixedAtOn (R := R) (ir.fieldForkFree src R h).view)
    fun x => x

/-! ### The honest prover -/

variable (TA : ir.CircuitsAccept I src)

/-- **The simulator data of the forked product-free domain** (`forkSimDataOn`): at the join, the
run's simulator followed by the Frobenius response's and the layout's opening simulator. -/
def forkSimDataFree (h : R.FrobOk) : (ir.fieldForkFree src R h).SimData :=
  forkSimDataOn src R R.rsFree R.claimOk_free (forkJoinFree src R h)
    { ip := ((treeOn src R R.rsFree R.claimOk_free).path.simRun
          (forkJoinClaimSim src R R.rsFree R.claimOk_free (forkJoinFree src R h))).append
        (Frobenius.sim (fieldFrobCells src R h))
      opening := (treeOn src R R.rsFree R.claimOk_free).frobSim R.numbers
        (ir.fieldJoinMaskedReductionOn src R R.rsFree) (fieldFrobCells src R h)
        (residual_of_chainsAt src R h) (R.frobJoinFree src h) }

/-- **The join's honest data** of the forked product-free domain (`ClosedDomain.HonestData`): the
join's honest run (`forkJoinRun`) followed by the honest Frobenius response
(`Tree.honestCloseFrob`), the committed cells (`forkCellsOn`) holding the response's mask and its
square (`FrobPads.vals`), which commit the run (`commits_forkCellsOn`) and the response
(`frobCommits_fieldHonestCells`), and the layout's opening honest prover. -/
noncomputable def forkJoinHonestDataFree (h : R.FrobOk) :
    (forkJoinFree src R h).HonestData (forkSimDataFree src R h).join
      ((ir.fieldForkFree src R h).JoinIn
        (forkBranchHonest src R TA R.rsFree R.claimOk_free (forkJoinFree src R h)))
      ((ir.fieldForkFree src R h).JoinDom
        (forkBranchHonest src R TA R.rsFree R.claimOk_free (forkJoinFree src R h))) where
  ip := haveI := h.charP
    (treeOn src R R.rsFree R.claimOk_free).path.honestCloseFrob (fieldFrobCells src R h)
      (routes_path _ 0 _ _ _ _ ((readsOnly_fieldMaskedReduction src R.forms R.rsFree).fixAt _ _))
      (forkJoinClaimHonest src R TA R.rsFree R.claimOk_free (forkJoinFree src R h))
      (masksOn src R R.rsFree) (fun _ x _ => ir.fieldHonestLog src R.forms R.rsFree x.1)
      (forkJoinClaimHonest_val_word src R TA R.rsFree R.claimOk_free (forkJoinFree src R h))
      (fun x π => forkCellsOn src R TA R.rsFree R.claimOk_free (forkJoinFree src R h)
        (fun _ => 0) x π)
      fun _ x π _ => chainsAt_fieldHonestCells src R TA h _ _ _
  cells x π :=
    forkCellsOn src R TA R.rsFree R.claimOk_free (forkJoinFree src R h)
      (FrobPads.vals _ h.frob π.2) x π.1
  commits p' x π hx :=
    ⟨commits_forkCellsOn src R TA R.rsFree R.claimOk_free (forkJoinFree src R h) _ p' x π.1 hx,
      frobCommits_fieldHonestCells src R TA h _ _ π.2⟩
  cpHonest := (treeOn src R R.rsFree R.claimOk_free).frobHonest R.numbers
    (ir.fieldJoinMaskedReductionOn src R R.rsFree) (fieldFrobCells src R h)
    (residual_of_chainsAt src R h) (R.frobJoinFree src h)
  admissible p' x π hx := by
    refine TreeSpec.admissible_frob _ _ _ _ _ _ fun j => ?_
    change ir.fieldHonestCells x.1 _ _ _ (.inl j) ∈ R.Pk.S0
    simp only [fieldHonestCells, treeHonestCells, cellVal, treeRootAt, treeBase]
    cases hv : maskVal (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) _
        (.inl j) with
    | none => exact R.Pk.S0.zero_mem
    | some v =>
      obtain ⟨e, he, πe, c, hc, rfl⟩ := exists_of_maskVal (h := hv) ..
      rcases c with j0 | o
      · exact e.kit.masks.preVal_mem πe j0
      · obtain ⟨o', ho'⟩ := fieldEdges_maskOwn he o
        exact absurd (hc.symm.trans ho') (by simp)

/-- **The simulator of the forked product-free domain** (`TreeFork.simulatorOf` at the fixed claims
and `forkSimDataFree`).

Running time: that of `TreeFork.simulatorOf` (its paragraph). This running time is argued here, not
proved in Lean. -/
def fieldForkSimFree (h : R.FrobOk) :
    (ir.fieldForkShapeFree src R h).Simulator (ir.fieldForkOracleFree src R h) :=
  (ir.fieldForkFree src R h).simulatorOf (FixedAtOn (R := R) (ir.fieldForkFree src R h).view)
    (fun x => x) (forkSimDataFree src R h)

/-- **The honest data of the forked product-free domain** (`forkHonestOn` at
`forkJoinHonestDataFree`). -/
noncomputable def fieldForkHonestFree (h : R.FrobOk) :
    (ir.fieldForkFree src R h).HonestData (forkSimDataFree src R h)
      (ir.Cell d → (I (ir.domainField d)).K) (ir.HonestDom d) :=
  forkHonestOn src R TA R.rsFree R.claimOk_free (forkJoinFree src R h)
    (forkJoinHonestDataFree src R TA h)

/-! ### The dispatch -/

/-- **The arm of domain `d`'s forked circuit proof at whether it has the Frobenius response**
(`frobB`, given as `b` with its equation): the tree domain's (`fieldForkShape`) or the
product-free domain's (`fieldForkShapeFree`). -/
def fieldForkShapeArm : (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
    FieldProof.BranchShape (fieldProofOf src R b hb).Pub (fieldProofOf src R b hb).Wit
  | false, hb => ir.fieldForkShape src R hb
  | true, hb => ir.fieldForkShapeFree src R (R.frobOk hb)

/-- **The commit rounds of domain `d`'s forked circuit proof end with a prover round** at either arm
(`OpeningNumbers.endsProver_commitRounds`). -/
theorem endsProver_fieldForkShapeArm : ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    (fieldForkShapeArm src R b hb).commitRounds.EndsProver
  | false, _ => OpeningNumbers.endsProver_commitRounds _
  | true, _ => OpeningNumbers.endsProver_commitRounds _

/-- **The forked circuit proof of domain `d` at whether it has the Frobenius response** (`frobB`,
given as `b` with its equation): the arm's (`fieldForkShapeArm`), with the number of branches
`ir.nBranch d R.Pk` (both arms') stated outside the dispatch, so that it reads at a domain whose
dispatch does not reduce. The fields whose types read the number of branches (the branches and
the verdict) dispatch one by one. A plain definition, as are the arm and the oracle's dispatch: the
kernel compares two applications of it argument by argument, and never reduces the dispatch at a
domain whose `frobB` does not reduce. -/
def fieldForkShapeOf (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) :
    FieldProof.BranchShape (fieldProofOf src R b hb).Pub (fieldProofOf src R b hb).Wit where
  Com := (fieldForkShapeArm src R b hb).Com
  nc := (fieldForkShapeArm src R b hb).nc
  commitRounds := (fieldForkShapeArm src R b hb).commitRounds
  commitFintype := (fieldForkShapeArm src R b hb).commitFintype
  commitDecEq := (fieldForkShapeArm src R b hb).commitDecEq
  commitInhabited := (fieldForkShapeArm src R b hb).commitInhabited
  ext := (fieldForkShapeArm src R b hb).ext
  nb := ir.nBranch d R.Pk
  nb_pos := Nat.succ_pos _
  bn := match b, hb with
    | false, hb => (ir.fieldForkShape src R hb).bn
    | true, hb => (ir.fieldForkShapeFree src R (R.frobOk hb)).bn
  branch := match b, hb with
    | false, hb => (ir.fieldForkShape src R hb).branch
    | true, hb => (ir.fieldForkShapeFree src R (R.frobOk hb)).branch
  branchFintype := match b, hb with
    | false, hb => (ir.fieldForkShape src R hb).branchFintype
    | true, hb => (ir.fieldForkShapeFree src R (R.frobOk hb)).branchFintype
  branchDecEq := match b, hb with
    | false, hb => (ir.fieldForkShape src R hb).branchDecEq
    | true, hb => (ir.fieldForkShapeFree src R (R.frobOk hb)).branchDecEq
  branchInhabited := match b, hb with
    | false, hb => (ir.fieldForkShape src R hb).branchInhabited
    | true, hb => (ir.fieldForkShapeFree src R (R.frobOk hb)).branchInhabited
  jn := (fieldForkShapeArm src R b hb).jn
  join := (fieldForkShapeArm src R b hb).join
  joinFintype := (fieldForkShapeArm src R b hb).joinFintype
  joinDecEq := (fieldForkShapeArm src R b hb).joinDecEq
  joinInhabited := (fieldForkShapeArm src R b hb).joinInhabited
  joinNonemptyIdx := (fieldForkShapeArm src R b hb).joinNonemptyIdx
  V := match b, hb with
    | false, hb => (ir.fieldForkShape src R hb).V
    | true, hb => (ir.fieldForkShapeFree src R (R.frobOk hb)).V

/-- **How domain `d`'s forked verdict reads its oracle message** at its dispatch. -/
def fieldForkOracleOf : (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
    (fieldForkShapeOf src R b hb).Oracle
  | false, hb => ir.fieldForkOracle src R hb
  | true, hb => ir.fieldForkOracleFree src R (R.frobOk hb)

/-- **The forked soundness of domain `d`** at its dispatch, for its circuit proof's relation. -/
noncomputable def fieldForkFullOf : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
    (fieldForkShapeOf src R b hb).Sound (fieldProofOf src R b hb).holds
  | false, hb => ir.fieldForkFull src R hb
  | true, hb => (ir.fieldForkSoundFree src R (R.frobOk hb)).toFork

/-- **The simulator of domain `d`'s forked circuit proof** at its dispatch.

Running time: that of `fieldForkSim` or `fieldForkSimFree`. This running time is argued here,
not proved in Lean. -/
def fieldForkSimOf : (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
    (fieldForkShapeOf src R b hb).Simulator (fieldForkOracleOf src R b hb)
  | false, hb => fieldForkSim src R hb
  | true, hb => fieldForkSimFree src R (R.frobOk hb)

/-- **The honest prover of domain `d`'s forked circuit proof** at its dispatch
(`TreeFork.Sound.honest`). -/
noncomputable def fieldForkHonestOf : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
    (fieldForkShapeOf src R b hb).Honest (ir.Cell d → (I (ir.domainField d)).K)
  | false, hb => (ir.fieldForkSound src R hb).honest (fieldForkHonest src R TA hb)
  | true, hb => (ir.fieldForkSoundFree src R (R.frobOk hb)).honest
      (fieldForkHonestFree src R TA (R.frobOk hb))

/-- **Completeness of domain `d`'s forked circuit proof** at its dispatch. -/
theorem fieldForkHonestOf_accepts : ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    (fieldForkHonestOf src R TA b hb).Accepts (ir.HonestDom d)
  | false, hb => (ir.fieldForkSound src R hb).accepts (fieldForkHonest src R TA hb)
  | true, hb => (ir.fieldForkSoundFree src R (R.frobOk hb)).accepts
      (fieldForkHonestFree src R TA (R.frobOk hb))

/-- **Zero knowledge of domain `d`'s forked circuit proof** at its dispatch: the simulator is
perfect on the honest domain. -/
theorem fieldForkSimOf_perfect : ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    (fieldForkSimOf src R b hb).Perfect (fieldForkHonestOf src R TA b hb) (ir.HonestDom d)
  | false, hb => (ir.fieldForkSound src R hb).perfect (fieldForkHonest src R TA hb)
  | true, hb => (ir.fieldForkSoundFree src R (R.frobOk hb)).perfect
      (fieldForkHonestFree src R TA (R.frobOk hb))

end

end GordieHowe.RealizedProgram
