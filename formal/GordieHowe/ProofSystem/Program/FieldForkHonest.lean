-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldHonest
public import GordieHowe.ProofSystem.Program.FieldFork

@[expose] public section

/-!
# GordieHowe: the honest prover of any domain's circuit proof, forked

The honest data of the forked domain `d` (`GordieHowe.RealizedProgram.fieldForkSound`, `TreeFork.Sound.HonestData`)
given that the circuits accept honest inputs (`CircuitsAccept`, a field of the proof system proved
from the GKR certificates):

* **the branches** (`GordieHowe.RealizedProgram.forkBranchHonest`): each branch's honest masked reduction
  (`GordieHowe.RealizedProgram.branchHonest`) at the join's logical assignment;
* **the join** (`GordieHowe.RealizedProgram.forkJoinHonestData`): the domain's masked reduction at the honest branches'
  transcripts (`MaskedReduction.Honest.fixAt`, complete by the branches' completeness and the rows,
  `GordieHowe.RealizedProgram.forkJoin_complete`), the kits' honest masks, and the honest committed cells
  (`GordieHowe.RealizedProgram.fieldHonestCells`) at the branches' pads, which commit every branch, the rows, the
  words and the masks;
* **the forked honest data** (`GordieHowe.RealizedProgram.fieldForkHonest`).
-/

namespace GordieHowe.RealizedProgram

open Export PEdge IOP

section

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)
  (TA : ir.CircuitsAccept I src)

/-! ### The honest side at any realized edges and any closed join -/

section On

variable (rs : List (REdge (I (ir.domainField d)) R.Pk)) (hok : ir.ClaimOk rs)
  {closed : FieldProof.MaskedRowReduction (I (ir.domainField d)).K (ir.FCell src R.forms R.Pk rs)
    (ir.DomainPub I × ir.ForkTrsOn src R rs)
    (ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K) id}
  (C : RingSwitching.ClosedDomain (I (ir.domainField d)).K (ir.FCell src R.forms R.Pk rs)
    (ir.DomainPub I × ir.ForkTrsOn src R rs) closed)

/-- **Each branch's simulator** (`branchSim`).

Running time: that of `branchSim`. This running time is argued here, not proved in Lean. -/
def forkBranchSim (b : Fin (ir.nBranch d R.Pk)) : ((ir.forkOn src R rs hok C).branch b).Sim :=
  ir.branchSim src R.forms rs (ir.branchEquiv d R.Pk b)

/-- **Each branch's honest masked reduction** at the join's logical assignment (`branchHonest`,
`forkOn_view`), simulated by `forkBranchSim`. -/
noncomputable def forkBranchHonest (b : Fin (ir.nBranch d R.Pk)) :
    ((ir.forkOn src R rs hok C).branch b).Honest (ir.forkOn src R rs hok C).view
      (ir.Cell d → (I (ir.domainField d)).K) (ir.HonestDom d) (forkBranchSim src R rs hok C b) :=
  (ir.branchHonest src R.forms rs hok TA (handOk_forms src R TA)
    (ir.branchEquiv d R.Pk b)).congrView (ir.forkOn_view src R rs hok C).symm

/-- **The join's commitment**: the committed cells commit every branch at its pads, and the rows. -/
def ForkCommit (p' : (ir.forkOn src R rs hok C).JoinPub)
    (x : (ir.forkOn src R rs hok C).JoinIn (forkBranchHonest src R TA rs hok C))
    (w : ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K) : Prop :=
  (∀ b, (ir.branchHonest src R.forms rs hok TA (handOk_forms src R TA)
      (ir.branchEquiv d R.Pk b)).Commits p'.1 x.1 (x.2 b) w) ∧
    ir.RowsCommit src R.forms rs p'.1 x.1 w

/-- **The join's masked reduction is complete at the honest branches' transcripts**: every
branch's output by its completeness, the rows by `rows_of_honest`
(`outHolds_fieldForkTranscriptOn_iff`). -/
theorem forkJoin_complete :
    ∀ p' x, (ir.forkOn src R rs hok C).JoinDom (forkBranchHonest src R TA rs hok C) p' x →
      ∀ w, ForkCommit src R TA rs hok C p' x w →
        (ir.fieldMaskedReduction src R.forms rs).OutHolds
          (ir.forkOn src R rs hok C).join.path.level.view p'.1
          (ir.fieldForkTranscriptOn src R rs p'.2) w := by
  intro p' x hx w hw
  obtain ⟨hdom, chs, htrs⟩ := hx
  refine (ir.outHolds_fieldForkTranscriptOn_iff src R rs _ p'.1 p'.2 w).2 ⟨fun b => ?_, ?_⟩
  · rw [htrs b]
    exact (forkBranchHonest src R TA rs hok C b).complete p'.1 x.1 hdom (x.2 b) w (hw.1 b) (chs b)
  · have h := rows_of_honest hok p'.1 x.1 hdom w hw.2
    unfold FixedAtOn
    rw [show (ir.forkOn src R rs hok C).join.path.level.view =
      (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk)).view from forkOn_view src R rs hok C]
    exact h

/-- **The join's masked-reduction simulator**: the empty simulator at the fixed transcripts
(`MaskedReduction.Sim.fixAt`).

Running time: constant. This running time is argued here, not proved in Lean. -/
def forkJoinClaimSim : (ir.forkOn src R rs hok C).join.maskedReduction.Sim :=
  FieldProof.MaskedReduction.Sim.fixAt (ir.fieldMaskedReduction src R.forms rs) Prod.fst
    (fun p' => ir.fieldForkTranscriptOn src R rs p'.2)

/-- **The join's honest masked reduction**: the domain's masked reduction at the honest branches'
transcripts (`MaskedReduction.Honest.fixAt`), its committed cells' words the honest logical
assignment's; simulated by `forkJoinClaimSim`. -/
def forkJoinClaimHonest :
    (ir.forkOn src R rs hok C).join.maskedReduction.Honest
      (ir.forkOn src R rs hok C).join.path.level.view
      ((ir.forkOn src R rs hok C).JoinIn (forkBranchHonest src R TA rs hok C))
      ((ir.forkOn src R rs hok C).JoinDom (forkBranchHonest src R TA rs hok C))
      (forkJoinClaimSim src R rs hok C) :=
  (FieldProof.MaskedReduction.Honest.fixAt (ir.fieldMaskedReduction src R.forms rs) Prod.fst
      (fun p' => ir.fieldForkTranscriptOn src R rs p'.2)
    (ForkCommit src R TA rs hok C) (forkJoin_complete src R TA rs hok C)).withCommits
    fun _ x _ w => ∀ z, (ir.forkOn src R rs hok C).join.path.IsWord z →
      (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk)).view w z =
        ir.fieldHonestLog src R.forms rs x.1 z

theorem forkJoinClaimHonest_val_word :
    ∀ p' x π w, (forkJoinClaimHonest src R TA rs hok C).Commits p' x π w →
      ∀ z, (ir.forkOn src R rs hok C).join.path.IsWord z →
        (ir.forkOn src R rs hok C).join.path.level.view w z =
          ir.fieldHonestLog src R.forms rs x.1 z :=
  fun _p _x _π _w hw z hz => by
    rw [show (ir.forkOn src R rs hok C).join.path.level.view =
      (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk)).view from forkOn_view src R rs hok C]
    exact hw.2 z hz

/-- **The join's honest run** (`Tree.honestRun`): the join's honest masked reduction, the kits'
honest masks (`masksOn`) and the honest logical assignment as the words' values. -/
abbrev forkJoinRun :=
  (ir.forkOn src R rs hok C).join.path.honestRun
    (routes_path _ 0 _ _ _ _ ((readsOnly_fieldMaskedReduction src R.forms rs).fixAt _ _))
    (forkJoinClaimHonest src R TA rs hok C) (masksOn src R rs)
    (fun _ x _ => ir.fieldHonestLog src R.forms rs x.1)
    (forkJoinClaimHonest_val_word src R TA rs hok C)

/-- **The join's honest run's pads split** into the masked reduction's and the masks'
(`PEdge.splitPads`). -/
abbrev forkSplitOn (π : (forkJoinRun src R TA rs hok C).Pads) :=
  splitPads (ir.spareCell d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) 0
    (ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk))
    (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads rs)
    (routes_path _ 0 _ _ _ _ ((readsOnly_fieldMaskedReduction src R.forms rs).fixAt _ _))
    (forkJoinClaimHonest src R TA rs hok C) (fun _ x _ => ir.fieldHonestLog src R.forms rs x.1)
    (forkJoinClaimHonest_val_word src R TA rs hok C) π

/-- **The honest committed cells of the join** at the branches' pads, the masks' pads of the
honest run's pads `π` and the Frobenius cells' values `fv`. -/
def forkCellsOn
    (fv : FrobPads (frobB R.forms.commitment R.Pk.p R.forms.chain) → (I (ir.domainField d)).K)
    (x : (ir.forkOn src R rs hok C).JoinIn (forkBranchHonest src R TA rs hok C))
    (π : (forkJoinRun src R TA rs hok C).Pads) :
    ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K :=
  ir.fieldHonestCells x.1 x.2 (forkSplitOn src R TA rs hok C π).2 fv

/-- **The join's honest committed cells commit the join's honest run** on the join's honest
domain, at any Frobenius cells' values: every branch (`branch_commits`), the rows
(`fieldHonestCells_place`), the words (`honestView_word`) and the masks
(`PEdge.maskCommits_of_maskVal`). -/
theorem commits_forkCellsOn
    (fv : FrobPads (frobB R.forms.commitment R.Pk.p R.forms.chain) → (I (ir.domainField d)).K) (p')
    (x) (π)
    (hx : (ir.forkOn src R rs hok C).JoinDom (forkBranchHonest src R TA rs hok C) p' x) :
    (forkJoinRun src R TA rs hok C).Commits p' x π (forkCellsOn src R TA rs hok C fv x π) := by
  have hbase := hx.1.1.base
  refine (commits_honestRun_iff _ 0 _ _ _ _ _ _ _ p' x π _).2 ⟨⟨⟨fun b => ?_, ?_⟩, ?_⟩, ?_⟩
  · let bp : ir.BranchPads src R.forms rs hok TA (handOk_forms src R TA) := x.2
    have hc := branch_commits hok TA (handOk_forms src R TA) p'.1 hbase bp
      (forkSplitOn src R TA rs hok C π).2 fv (ir.branchEquiv d R.Pk b)
    rw [padsOfIdx_branch bp b] at hc
    exact hc
  · exact ⟨(fieldHonestCells_place hbase _ _).1.trans (treeCells_fieldHonestLog hok hbase),
      (fieldHonestCells_place hbase _ _).2⟩
  · intro z hz
    exact honestView_word (Pads := ir.ClaimPads d src R.forms R.Pk) hok.tree hok.place hbase _ 0
        _ 0 _ 0 _ _ z hz
  · exact maskCommits_of_maskVal _ _ (maskCellsDistinct_fieldEdges rs) _
      (fieldHonestCells_maskVal src R TA rs hok _ _)

/-- **The simulator data of the fork at `rs` and `C`** (`TreeFork.SimData`): every branch's
simulator (`forkBranchSim`) and the join's `SDj`. -/
def forkSimDataOn (SDj : C.SimData) : (ir.forkOn src R rs hok C).SimData where
  branch := forkBranchSim src R rs hok C
  join := SDj

/-- **The honest data of the fork at `rs` and `C`** (`TreeFork.HonestData`) on the honest domain
(`HonestDom`): the branches' honest masked reductions (`forkBranchHonest`) and the join's honest
data `Hj`. -/
noncomputable def forkHonestOn {SDj : C.SimData}
    (Hj : C.HonestData SDj ((ir.forkOn src R rs hok C).JoinIn (forkBranchHonest src R TA rs hok C))
      ((ir.forkOn src R rs hok C).JoinDom (forkBranchHonest src R TA rs hok C))) :
    (ir.forkOn src R rs hok C).HonestData (forkSimDataOn src R rs hok C SDj)
      (ir.Cell d → (I (ir.domainField d)).K) (ir.HonestDom d) where
  branch := forkBranchHonest src R TA rs hok C
  join := Hj

end On

variable (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false)

/-! ### The tree domain's fork -/

/-- **The join's simulator data** (`RingSwitching.TreeFieldProof.SimData`): the join's
masked-reduction simulator (`forkJoinClaimSim`) and the opening test's simulator at the domain's
numbers (`TreeSpec.numbersSim`). -/
def forkJoinSimData : (ir.fieldForkJoin src R hF).SimData where
  maskedReduction := forkJoinClaimSim src R R.rs R.claimOk (ir.fieldForkJoin src R hF).toClosed
  opening := (ir.fieldTreeOf src R).numbersSim R.numbers (ir.fieldJoinMaskedReduction src R) _ _
    (R.joinFree src hF)

/-- **The join's honest data** (`RingSwitching.TreeFieldProof.HonestData`): the join's honest
masked reduction (`forkJoinClaimHonest`), the kits' honest masks, the honest logical assignment as
the words' values, and the honest committed cells at the branches' pads (`forkCellsOn`), which
commit the join's honest run (`commits_forkCellsOn`). -/
def forkJoinHonestData :
    (ir.fieldForkJoin src R hF).HonestData (ir.fieldForkSound src R hF).joinRel
      (forkJoinSimData src R hF)
      ((ir.fieldFork src R hF).JoinIn (forkBranchHonest src R TA R.rs R.claimOk
        (ir.fieldForkJoin src R hF).toClosed))
      ((ir.fieldFork src R hF).JoinDom (forkBranchHonest src R TA R.rs R.claimOk
        (ir.fieldForkJoin src R hF).toClosed)) where
  maskedReduction := forkJoinClaimHonest src R TA R.rs R.claimOk
    (ir.fieldForkJoin src R hF).toClosed
  masks := masksOn src R R.rs
  val _ x _ := ir.fieldHonestLog src R.forms R.rs x.1
  val_word := forkJoinClaimHonest_val_word src R TA R.rs R.claimOk
    (ir.fieldForkJoin src R hF).toClosed
  cells := forkCellsOn src R TA R.rs R.claimOk (ir.fieldForkJoin src R hF).toClosed fun _ => 0
  commits p' x π hx := commits_forkCellsOn src R TA R.rs R.claimOk
    (ir.fieldForkJoin src R hF).toClosed _ p' x π hx

/-- **The join's opening test's honest prover for its honest data**: the honest prover at the
domain's numbers (`TreeSpec.numbersHonest`), for which the honest committed cells are admissible,
their prefix cells in `S0` (`TreeSpec.admissible_numbers`). -/
noncomputable def forkJoinHonestOpening : (forkJoinHonestData src R TA hF).Opening where
  cpHonest := (ir.fieldTreeOf src R).numbersHonest R.numbers (ir.fieldJoinMaskedReduction src R) _ _
    (R.joinFree src hF)
  admissible p' x π hx := by
    refine TreeSpec.admissible_numbers _ _ _ _ _ _ fun j => ?_
    change forkCellsOn src R TA R.rs R.claimOk (ir.fieldForkJoin src R hF).toClosed (fun _ => 0) x π
      (.inl j) ∈ R.Pk.S0
    simp only [forkCellsOn, fieldHonestCells, treeHonestCells, cellVal, treeRootAt, treeBase]
    cases hv : maskVal (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) _ (.inl j) with
    | none => exact R.Pk.S0.zero_mem
    | some v =>
      obtain ⟨e, he, πe, c, hc, rfl⟩ := exists_of_maskVal (h := hv) ..
      rcases c with j0 | o
      · exact e.kit.masks.preVal_mem πe j0
      · obtain ⟨o', ho'⟩ := fieldEdges_maskOwn he o
        exact absurd (hc.symm.trans ho') (by simp)

/-- **The simulator data of the forked domain `d`** (`forkSimDataOn` at the join's closed
simulator data). -/
def forkSimData : (ir.fieldFork src R hF).SimData :=
  forkSimDataOn src R R.rs R.claimOk (ir.fieldForkJoin src R hF).toClosed
    (RingSwitching.TreeFieldProof.SimData.toClosed _ (forkJoinSimData src R hF))

/-- **The simulator of the forked domain `d`** (`TreeFork.simulatorOf` at the fixed claims and
`forkSimData`), of its forked circuit proof (`fieldForkShape`, `fieldForkOracle`).

Running time: that of `TreeFork.simulatorOf` (its paragraph). This running time is argued here, not
proved in Lean. -/
def fieldForkSim : (ir.fieldForkShape src R hF).Simulator (ir.fieldForkOracle src R hF) :=
  (ir.fieldFork src R hF).simulatorOf (FixedAt (R := R) (ir.fieldFork src R hF).view) (fun x => x)
    (forkSimData src R hF)

/-- **The honest data of the forked domain `d`** (`forkHonestOn` at the join's closed honest
data). `TA`: the circuits accept honest inputs (`CircuitsAccept`, a field of the proof system
proved from the GKR certificates). -/
noncomputable def fieldForkHonest :
    (ir.fieldFork src R hF).HonestData (forkSimData src R hF) (ir.Cell d → (I (ir.domainField d)).K)
      (ir.HonestDom d) :=
  forkHonestOn src R TA R.rs R.claimOk (ir.fieldForkJoin src R hF).toClosed
    (RingSwitching.TreeFieldProof.HonestData.toClosed _ (forkJoinHonestData src R TA hF)
      (forkJoinHonestOpening src R TA hF))

end

end GordieHowe.RealizedProgram
