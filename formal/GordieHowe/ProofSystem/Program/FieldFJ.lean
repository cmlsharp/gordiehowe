-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldProofSystem
public import GordieHowe.ProofSystem.Program.FieldForkCodecs
public import GordieHowe.ProofSystem.Program.FieldForkSizes
public import GordieHowe.ProofSystem.Program.FieldForkFreeCodecs
public import GordieHowe.ProofSystem.Program.Transcript.TranscriptData
public import GordieHowe.Foundations.ToMathlib.FinGetElem
public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Charges
public import GordieHowe.ProofSystem.FieldProof.OutsideReader
public import GordieHowe.ProofSystem.Program.DomainCharges

@[expose] public section

/-!
# GordieHowe: the series–parallel transcript of a program on the generic per-field domain proofs

The C++ series–parallel transcript (`GordieHowe.SPBCS.ProofSystemTranscript`) of the multi-circuit IOP with forked
domains on the generic per-field domain proofs (`GordieHowe.RealizedProgram.ProofSystem.fieldBranches`), from the program's own
parts (label, statement codec, branch names, the phases' codecs and readers) and every domain's
field codec (`GordieHowe.RealizedProgram.FieldCodec`) and size bounds (`GordieHowe.RealizedProgram.ForkFits`):

* **the transcript** (`GordieHowe.RealizedProgram.ProofSystem.fieldForkTranscript`): every domain's commit rounds, branches, join
  and leaves by `FieldForkCodecs`, and a declared largest grant;
* **the largest grant** (`GordieHowe.RealizedProgram.ProofSystem.sup_fieldForkTranscript_maxGrant`):
  when the fields' readers grant nothing, the largest grant of a round is at most the application
  phase's, the joins', the Frobenius responses' points', the opening tests' and the branches' (the
  single-hand GKR's weights points) at the circuits' shapes
  (`GordieHowe.RealizedProgram.ProofSystem.fieldForkGrant`);
* **the loads** (`GordieHowe.RealizedProgram.ProofSystem.fieldForkLoads`,
  `GordieHowe.RealizedProgram.ProofSystem.fieldForkLoadsGranted`): every round's load within its
  domain's load figure (`FieldReady.loadFig`), or at its grant (the single-hand GKR's weights
  points, the first combination), the phases' given;
* **the round errors** (`GordieHowe.RealizedProgram.ProofSystem.fieldForkError_le`): every
  domain's commit rounds within its opening test's commit charges, a batch branch's rounds within
  the batch's summed errors, GKR's rounds within its form's charges (`branchError_le`), and the
  join's combinations, Frobenius response, opening test and column query each within its own term,
  as `FieldRoundsLeOf` lists them;
* **the queries and the leaves** (`GordieHowe.RealizedProgram.ProofSystem.fieldIop_queries`, `GordieHowe.RealizedProgram.ProofSystem.fieldIop_nLeaves`);
* **the rounds of the branches** (`GordieHowe.RealizedProgram.colsIP_n`, `GordieHowe.RealizedProgram.mergedIP_n`,
  `GordieHowe.RealizedProgram.gkrBranch_n`).
-/

namespace GordieHowe.RealizedProgram.ProofSystem.IOP

open GordieHowe.IOP IOP.ProtocolSpec IOP.SPTerm SPBCS

variable {Stmt W : Type} {rel : Set (Stmt × W)} (C : IOP Stmt W rel)

/-- **Every component's readers at their grants** satisfy `good` when the domains' commit rounds',
the application phase's, the branches' and the join parts' do (as `readersOf_allLoads`). -/
theorem readersOf_allGranted {rr : ∀ d, SpecReaders (C.circuit d).commitRounds}
    {rApp : SpecReaders C.app.spec} {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)}
    {rjn : ∀ d, SpecReaders (C.circuit d).join} {good : ℕ → SPBCS.Load → Prop}
    (hr : ∀ d, (rr d).AllGranted good) (happ : rApp.AllGranted good)
    (hbr : ∀ d b, (rbr d b).AllGranted good) (hjn : ∀ d, (rjn d).AllGranted good) :
    ∀ j, (C.readersOf rr rApp rbr rjn j).AllGranted good
  | .pre => SpecReaders.AllGranted.append (r₁ := fun c => (commitSpec.not_challengeIdx c).elim)
      (fun c => (commitSpec.not_challengeIdx c).elim)
      (SpecReaders.AllGranted.append (SpecReaders.AllGranted.appendN C.m hr) happ)
  | .br d b => hbr d b
  | .jn d => hjn d

/-- **The largest grant of a round of any component** is at most the application phase's and
every domain's commit rounds', join parts' and branches'. -/
theorem sup_readersOf_maxGrant_le {rr : ∀ d, SpecReaders (C.circuit d).commitRounds}
    {rApp : SpecReaders C.app.spec} {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)}
    {rjn : ∀ d, SpecReaders (C.circuit d).join} :
    Finset.univ.sup (fun q : C.term.Leaf => (C.readersOf rr rApp rbr rjn q.label).maxGrant) ≤
      max rApp.maxGrant (Finset.univ.sup fun d =>
        max (max (rr d).maxGrant (rjn d).maxGrant) (Finset.univ.sup fun b => (rbr d b).maxGrant)) := by
  have hd : ∀ d, max (max (rr d).maxGrant (rjn d).maxGrant)
      (Finset.univ.sup fun b => (rbr d b).maxGrant) ≤
      max rApp.maxGrant (Finset.univ.sup fun d => max (max (rr d).maxGrant (rjn d).maxGrant)
        (Finset.univ.sup fun b => (rbr d b).maxGrant)) :=
    fun d => (Finset.le_sup (f := fun d => max (max (rr d).maxGrant (rjn d).maxGrant)
      (Finset.univ.sup fun b => (rbr d b).maxGrant)) (Finset.mem_univ d)).trans (le_max_right _ _)
  exact Finset.sup_le fun q _ => SpecReaders.maxGrant_le_iff.2 (C.readersOf_allGranted
    (fun d => SpecReaders.maxGrant_le_iff.1
      (((le_max_left _ _).trans (le_max_left _ _)).trans (hd d)))
    (SpecReaders.maxGrant_le_iff.1 (le_max_left _ _))
    (fun d b i => (SpecReaders.grant_le_maxGrant _ i).trans
      ((Finset.le_sup (f := fun b => (rbr d b).maxGrant) (Finset.mem_univ b)).trans
        ((le_max_right _ _).trans (hd d))))
    (fun d => SpecReaders.maxGrant_le_iff.1
      (((le_max_right _ _).trans (le_max_left _ _)).trans (hd d))) q.label)

end GordieHowe.RealizedProgram.ProofSystem.IOP

namespace GordieHowe.RealizedProgram

open scoped GordieHowe.FinGetElem

open Export ProofSystem.PhaseLayout IOP GordieHowe.QROM GordieHowe.SPBCS SPBCS.Configurations
open scoped NNReal

section

/-- **The size bounds of domain `d`'s forked proof at `2^20` bytes**: the arrays at most `Mx`
elements (`ForkSizesLe`), a GKR message and the opening test's writes within `2^20` bytes, the
challenge reads at most `Lmax` elements (`ForkLoadSizesLe`). -/
structure ForkFits {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
    (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P) where
  /-- The largest array. -/
  Mx : ℕ
  /-- An array of `Mx` elements fits. -/
  mx : 9 + Mx * R.cod.fb ≤ 2 ^ 20
  /-- The arrays have at most `Mx` elements. -/
  sizes : ForkSizesLe R Mx
  /-- A GKR message fits. -/
  gkr : 9 + 2 * R.cod.fb ≤ 2 ^ 20
  /-- The opening test's proof-phase writes fit. -/
  writes : R.cert.fig.writeBytes R.cod.fb ≤ 2 ^ 20
  /-- The opening test's commit-round writes fit. -/
  commitWrites : R.cert.fig.commitWriteBytes R.cod.fb ≤ 2 ^ 20
  /-- The largest challenge read. -/
  Lmax : ℕ
  /-- The challenge reads have at most `Lmax` elements. -/
  loads : ForkLoadSizesLe src R Lmax
  /-- The stream grants of the join's challenges (none by default). -/
  grants : ForkGrants := {}

/-- **The Frobenius response's field element fits** (`ForkFits.gkr`). -/
theorem ForkFits.respFits {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
    {src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c} {R : ir.FieldReady I d P}
    (h : ForkFits src R) : 1 + R.cod.fb ≤ 2 ^ 20 := by
  have := h.gkr
  omega

/-! ## The rounds of the branches -/

section Rounds

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c)
  (F : ir.FitForms d) {Pk : (I (ir.domainField d)).Packing} (rs : List (REdge (I (ir.domainField d))
      Pk))

/-- A covered batch on columns has its terminal's rounds (`BatchedZerocheck.movesAt`;
`AffineBatch.sizeAt`). -/
theorem colsIP_n (i : Fin (ir.cbatches d Pk).length) :
    (ir.colsIP src F rs i).n = BatchedZerocheck.movesAt (F.batch (ir.cbatches d Pk)[i].idx)
      (ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).D
      (ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).n :=
  ((ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).sizeAt
    (Pub := ir.DomainPub I) _ (F.fits _) (ir.colsPadCell src F rs i)
    (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).n_eq

/-- A covered merged batch on columns has its batch phase's `2 n + 5` rounds: the merging challenge
is drawn in the zerocheck point's move. -/
theorem mergedIP_n (i : Fin (ir.mbatches d Pk).length) :
    (ir.mergedIP src F rs i).n =
      2 * (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) (ir.mbatches d Pk)[i]).n + 5 := by
  change 1 + (1 + (1 + (IOP.roundLength _ + (1 + (1 + 0))))) = _
  rw [IOP.roundLength_eq]
  omega

/-- A covered batch on bits has its terminal's rounds (`BatchedZerocheck.movesAt`) and the `8`
moves of the `4` bit rounds (`AffineBatch.sizeAt`, `FieldProof.Part.Size.coordSumcheck`). -/
theorem sumIP_n (i : Fin (ir.sumBatches d Pk).length) :
    (ir.sumIP src F rs i).n =
      BatchedZerocheck.movesAt (F.batch ((ir.sumBatches d Pk)[i]).cb.idx)
      (ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).D
      (ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).n + 8 :=
  (((ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).sizeAt
      (Pub := ir.DomainPub I) _ (F.fits _) (ir.sumBatchPadCell src F rs i)
      (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).coordSumcheck
    (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i) ((ir.sumBatches d Pk)[i]).nodes)).n_eq

/-- A covered merged batch on bits has its batch phase's `2 n + 5` rounds (the merging challenge
drawn in the zerocheck point's move) and the `8` moves of the `4` bit rounds. -/
theorem sumMergedIP_n (i : Fin (ir.sumMBatches d Pk).length) :
    (ir.sumMergedIP src F rs i).n =
      2 * (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumMBatches d Pk)[i]).mb).n + 13 := by
  change 1 + (1 + (1 + (IOP.roundLength _ + (1 + (1 + 0))))) +
    IOP.roundLength 4 = _
  rw [IOP.roundLength_eq, IOP.roundLength_eq]
  omega

/-- GKR's branch has every circuit's moves at the GKR form (`GKR.LayeredCircuit.movesAt`;
`GKR.LayeredCircuit.sizeAt`). -/
theorem gkrBranch_n :
    (ir.branchIP src F rs (.inr ())).n = ((List.finRange (ir.circs d).length).map fun i =>
      (ir.circSource d src i).movesAt F.gkr).sum := by
  change (FieldProof.MaskedReduction.ofList (ncOf := fun _ => 1) (ir.gkrIP src F rs)
      (List.finRange _)).n = _
  rw [ofList_n]
  exact congrArg List.sum (List.map_congr_left fun i _ =>
    ((ir.circSource d src i).sizeAt (ir.circNodes d src i)
      (ir.treeInputForms rs (ir.ClaimPads d src F Pk) (ir.circAt d i) (src (ir.circAt d i)).d)
      F.gkr (ir.gkrPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).n_eq)

end Rounds

section ForkRounds

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The rounds of domain `d`'s covered batches at its forms**: every covered batch's moves at
its terminal (`BatchedZerocheck.movesAt`; `8` more on bits for the bit sumcheck) and every merged
batch's `2 n + 5` (`8` more on bits). -/
def forkBatchRounds : ℕ :=
  ∑ i : Fin (ir.cbatches d R.Pk).length,
      BatchedZerocheck.movesAt (R.forms.batch (ir.cbatches d R.Pk)[i].idx)
        (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).D
        (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).n +
    ∑ i : Fin (ir.sumBatches d R.Pk).length,
      (BatchedZerocheck.movesAt (R.forms.batch ((ir.sumBatches d R.Pk)[i]).cb.idx)
        (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).D
        (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).n + 8) +
    ∑ i : Fin (ir.mbatches d R.Pk).length,
      (2 * (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).n + 5) +
    ∑ i : Fin (ir.sumMBatches d R.Pk).length,
      (2 * (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).n + 13)

/-- **The rounds of domain `d`'s branches and join at its forms**: the covered batches'
(`forkBatchRounds`), every circuit's GKR moves at the GKR form (`GKR.LayeredCircuit.movesAt`), the
join's at most `2 · #edges`, the Frobenius response's moves (`forkFrobRows`) and the opening
test's proof phase (`OpeningFig.nProof`). -/
def forkRoundsOf : ℕ :=
  forkBatchRounds R + ∑ i, (ir.circSource d src i).movesAt R.forms.gkr +
    (2 * R.rs.length + forkFrobRows R + R.cert.fig.nProof)

/-- **The rounds of domain `d`'s branches and join** are at most `forkRoundsOf`. -/
theorem fieldFork_roundsOf (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false) :
    ∑ b, (ir.fieldForkShape src R hF).bn b + (ir.fieldForkShape src R hF).jn ≤
      forkRoundsOf src R := by
  have hb : ∑ b, (ir.fieldForkShape src R hF).bn b =
      ((List.finRange (ir.nBranch d R.Pk)).map fun b =>
        (ir.branchIP src R.forms R.rs (ir.branchEquiv d R.Pk b)).n).sum := by
    rw [Fin.sum_univ_def]
  have hj := forkJoin_n_le src R hF
  rw [length_fieldEdges] at hj
  rw [hb, sum_branch (f := fun j => (ir.branchIP src R.forms R.rs j).n)]
  have hc : ∑ i : Fin (ir.cbatches d R.Pk).length,
      (ir.branchIP src R.forms R.rs (.inl (.inl (.inl i)))).n =
      ∑ i : Fin (ir.cbatches d R.Pk).length,
        BatchedZerocheck.movesAt (R.forms.batch (ir.cbatches d R.Pk)[i].idx)
          (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).D
          (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).n :=
    Finset.sum_congr rfl fun i _ => colsIP_n src R.forms R.rs i
  have hsb : ∑ i : Fin (ir.sumBatches d R.Pk).length,
      (ir.branchIP src R.forms R.rs (.inl (.inl (.inr i)))).n =
      ∑ i : Fin (ir.sumBatches d R.Pk).length,
        (BatchedZerocheck.movesAt (R.forms.batch ((ir.sumBatches d R.Pk)[i]).cb.idx)
          (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).D
          (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).n + 8) :=
    Finset.sum_congr rfl fun i _ => sumIP_n src R.forms R.rs i
  have hm : ∑ i : Fin (ir.mbatches d R.Pk).length,
      (ir.branchIP src R.forms R.rs (.inl (.inr (.inl i)))).n =
      ∑ i : Fin (ir.mbatches d R.Pk).length,
        (2 * (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).n + 5) :=
    Finset.sum_congr rfl fun i _ => mergedIP_n src R.forms R.rs i
  have hsm : ∑ i : Fin (ir.sumMBatches d R.Pk).length,
      (ir.branchIP src R.forms R.rs (.inl (.inr (.inr i)))).n =
      ∑ i : Fin (ir.sumMBatches d R.Pk).length,
        (2 * (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).n + 13) :=
    Finset.sum_congr rfl fun i _ => sumMergedIP_n src R.forms R.rs i
  have hg : (ir.branchIP src R.forms R.rs (.inr ())).n =
      ∑ i, (ir.circSource d src i).movesAt R.forms.gkr := by
    rw [gkrBranch_n, ← Fin.sum_univ_def]
  rw [hc, hsb, hm, hsm, hg, forkRoundsOf, forkBatchRounds]
  omega

/-- **The rounds of the product-free domain's branches and join** are at most `forkRoundsOf`: the
branches at the free edges, the join's with the Frobenius response's two moves
(`forkJoinFree_n_le`). -/
theorem fieldForkFree_roundsOf (h : R.FrobOk) :
    ∑ b, (ir.fieldForkShapeFree src R h).bn b + (ir.fieldForkShapeFree src R h).jn ≤
      forkRoundsOf src R := by
  have hb : ∑ b, (ir.fieldForkShapeFree src R h).bn b =
      ((List.finRange (ir.nBranch d R.Pk)).map fun b =>
        (ir.branchIP src R.forms R.rsFree (ir.branchEquiv d R.Pk b)).n).sum := by
    rw [Fin.sum_univ_def]
  have hj := forkJoinFree_n_le src R h
  rw [length_fieldEdges, List.length_map] at hj
  rw [hb, sum_branch (f := fun j => (ir.branchIP src R.forms R.rsFree j).n)]
  have hc : ∑ i : Fin (ir.cbatches d R.Pk).length,
      (ir.branchIP src R.forms R.rsFree (.inl (.inl (.inl i)))).n =
      ∑ i : Fin (ir.cbatches d R.Pk).length,
        BatchedZerocheck.movesAt (R.forms.batch (ir.cbatches d R.Pk)[i].idx)
          (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).D
          (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).n :=
    Finset.sum_congr rfl fun i _ => colsIP_n src R.forms R.rsFree i
  have hsb : ∑ i : Fin (ir.sumBatches d R.Pk).length,
      (ir.branchIP src R.forms R.rsFree (.inl (.inl (.inr i)))).n =
      ∑ i : Fin (ir.sumBatches d R.Pk).length,
        (BatchedZerocheck.movesAt (R.forms.batch ((ir.sumBatches d R.Pk)[i]).cb.idx)
          (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).D
          (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).n + 8) :=
    Finset.sum_congr rfl fun i _ => sumIP_n src R.forms R.rsFree i
  have hm : ∑ i : Fin (ir.mbatches d R.Pk).length,
      (ir.branchIP src R.forms R.rsFree (.inl (.inr (.inl i)))).n =
      ∑ i : Fin (ir.mbatches d R.Pk).length,
        (2 * (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).n + 5) :=
    Finset.sum_congr rfl fun i _ => mergedIP_n src R.forms R.rsFree i
  have hsm : ∑ i : Fin (ir.sumMBatches d R.Pk).length,
      (ir.branchIP src R.forms R.rsFree (.inl (.inr (.inr i)))).n =
      ∑ i : Fin (ir.sumMBatches d R.Pk).length,
        (2 * (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).n + 13) :=
    Finset.sum_congr rfl fun i _ => sumMergedIP_n src R.forms R.rsFree i
  have hg : (ir.branchIP src R.forms R.rsFree (.inr ())).n =
      ∑ i, (ir.circSource d src i).movesAt R.forms.gkr := by
    rw [gkrBranch_n, ← Fin.sum_univ_def]
  rw [hc, hsb, hm, hsm, hg, forkRoundsOf, forkBatchRounds, forkFrobRows_of_true h.frob]
  omega

end ForkRounds

/-! ### The forked domain at its dispatch

The forked circuit proof of domain `d` at whether it has the Frobenius response
(`fieldForkShapeOf`): at `b = false` the tree domain's (`FieldForkCodecs`), at `b = true` the
product-free domain's with the Frobenius response (`FieldForkFreeCodecs`). Each statement reads at
a domain whose dispatch does not reduce: its right side is stated on the ready data. -/

section ForkDispatch

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The forked domain has a branch per covered batch and GKR's** at both arms (`nBranch`). -/
theorem nb_fieldForkShapeOf : ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    (fieldForkShapeOf src R b hb).nb = ir.nBranch d R.Pk
  | false, _ => rfl
  | true, _ => rfl

/-- **The join's commit phase has two rounds** at both arms (`forkJoin_nc`,
`forkJoinFree_nc`). -/
theorem nc_fieldForkShapeOf :
    ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b), (fieldForkShapeOf src R b hb).nc = 2
  | false, hb => forkJoin_nc src R hb
  | true, hb => forkJoinFree_nc src R (R.frobOk hb)

/-- **The join's tree has the certificate's `N` leaves** at both arms (`forkJoin_nLeaves`,
`forkJoinFree_nLeaves`). -/
theorem nLeaves_fieldForkOracleOf :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    (fieldForkOracleOf src R b hb).nLeaves = R.cert.fig.leaves
  | false, hb => forkJoin_nLeaves src R hb
  | true, hb => forkJoinFree_nLeaves src R (R.frobOk hb)

/-- **The join's opening queries the certificate's `nreq` columns** at both arms
(`forkJoin_card_queries`, `forkJoinFree_card_queries`). -/
theorem card_queries_fieldForkOracleOf :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    ∀ ch, ((fieldForkOracleOf src R b hb).queries ch).card = R.cert.fig.queries
  | false, hb, ch => forkJoin_card_queries src R hb ch.right
  | true, hb, ch => forkJoinFree_card_queries src R (R.frobOk hb) ch.right

/-- **The rounds of the forked domain's branches and join** at both arms (`fieldFork_roundsOf`,
`fieldForkFree_roundsOf`). -/
theorem fieldForkShapeOf_rounds :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    ∑ i, (fieldForkShapeOf src R b hb).bn i + (fieldForkShapeOf src R b hb).jn ≤
      forkRoundsOf src R
  | false, hb => fieldFork_roundsOf src R hb
  | true, hb => fieldForkFree_roundsOf src R (R.frobOk hb)

/-! #### The codecs at the dispatch -/

/-- **The codecs of the join's commit rounds** (`forkCommitWrites`, `forkCommitWritesFree`). -/
def forkCommitWritesOf {fb B : ℕ}
    (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hc : R.cert.fig.commitWriteBytes fb ≤ B) : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      SpecWrites (fieldForkShapeOf src R b hb).commitRounds B
  | false, hb => forkCommitWrites src R hb FB hc
  | true, hb => forkCommitWritesFree src R (R.frobOk hb) FB hc

/-- **The codecs of the forked domain's branches** (`forkBranchWrites`,
`forkBranchWritesFree`). -/
def forkBranchWritesOf {fb B Mx : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx) (hgkr : 9 + 2 * fb ≤ B) : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      (i : Fin (fieldForkShapeOf src R b hb).nb) →
        SpecWrites ((fieldForkShapeOf src R b hb).branch i) B
  | false, hb => forkBranchWrites src R hb FB hMx hs hgkr
  | true, hb => forkBranchWritesFree src R (R.frobOk hb) FB hMx hs hgkr

/-- **The codecs of the join** (`forkJoinWrites`, `forkJoinWritesFree`; the Frobenius response's
one field element within `B`, `hr`). -/
def forkJoinWritesOf {fb B Mx : ℕ}
    (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx) (hr : 1 + fb ≤ B)
    (hw : R.cert.fig.writeBytes fb ≤ B) :
    (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      SpecWrites (fieldForkShapeOf src R b hb).join B
  | false, hb => forkJoinWrites src R hb FB hMx hs hw
  | true, hb => forkJoinWritesFree src R (R.frobOk hb) FB hMx hs hr hw

/-- **The leaf codec of the join's tree** (`forkLeafCodec`, `forkLeafCodecFree`). -/
def forkLeafCodecOf {fb : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb) :
    (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      Codec (fieldForkOracleOf src R b hb).Leaf
  | false, hb => forkLeafCodec src R hb FB
  | true, hb => forkLeafCodecFree src R (R.frobOk hb) FB

/-- **The challenge readers of the join's commit rounds** (`forkCommitReaders`,
`forkCommitReadersFree`). -/
def forkCommitReadersOf (rd : CReader (I (ir.domainField d)).K) : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      SpecReaders (fieldForkShapeOf src R b hb).commitRounds
  | false, hb => forkCommitReaders src R hb rd
  | true, hb => forkCommitReadersFree src R (R.frobOk hb) rd

/-- **The challenge readers of the forked domain's branches** (`forkBranchReaders`,
`forkBranchReadersFree`). -/
def forkBranchReadersOf (fb : ℕ) (r : FieldProof.FieldReaders (I (ir.domainField d)).K) :
    (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      (i : Fin (fieldForkShapeOf src R b hb).nb) →
        SpecReaders ((fieldForkShapeOf src R b hb).branch i)
  | false, hb => forkBranchReaders src R hb fb r
  | true, hb => forkBranchReadersFree src R (R.frobOk hb) fb r

/-- **The challenge readers of the join** (`forkJoinReaders`, `forkJoinReadersFree`). -/
def forkJoinReadersOf (rd : CReader (I (ir.domainField d)).K) (g : ForkGrants) : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      SpecReaders (fieldForkShapeOf src R b hb).join
  | false, hb => forkJoinReaders src R hb rd g
  | true, hb => forkJoinReadersFree src R (R.frobOk hb) rd g

/-- **A serialized leaf has at most the numbers' bytes per leaf** (`OpeningFig.leafBytesWithin`)
when the opening test's figure is at most `Lmax`, under `OpeningFig.leafOk`, given the circuits'
correspondence `T` (`forkLeafBytes_le`, `forkLeafBytesFree_le`). -/
theorem length_ser_forkLeafCodecOf_le (T : ir.CircuitsEnforce I src) {Lmax fb : ℕ}
    (hL : forkElemsFig R ≤ Lmax) (hn : R.cert.fig.leafOk = true)
    (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb) : ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b)
    (c : (fieldForkOracleOf src R b hb).Leaf),
    ((forkLeafCodecOf src R FB b hb).ser c).length ≤ R.cert.fig.leafBytesWithin fb Lmax
  | false, hb, c => (length_ser_forkLeafCodec_le src R hb FB c).trans
      (forkLeafBytes_le T hb hL hn)
  | true, hb, c => (length_ser_forkLeafCodecFree_le src R (R.frobOk hb) FB c).trans
      (forkLeafBytesFree_le src R (R.frobOk hb) T hL hn)

/-- **The join's commit rounds' largest grant is within `forkOpeningGrant`** when the field reader
grants nothing, given the circuits' correspondence `T`
(`maxGrant_forkCommitReaders`, `maxGrant_forkCommitReadersFree`, `forkOpeningGrant_le`). -/
theorem maxGrant_forkCommitReadersOf (T : ir.CircuitsEnforce I src)
    {rd : CReader (I (ir.domainField d)).K} (hrd : rd.grant = 0) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      (forkCommitReadersOf src R rd b hb).maxGrant ≤ forkOpeningGrant R
  | false, hb => (maxGrant_forkCommitReaders hrd).trans_le
      ((le_max_left _ _).trans (forkOpeningGrant_le T hb))
  | true, hb => (maxGrant_forkCommitReadersFree src R (R.frobOk hb) hrd).trans_le
      ((le_max_left _ _).trans (forkOpeningGrantFree_le R (R.frobOk hb) T))

/-- **The branches' largest grants are within `forkBranchGrant`** when neither field reader grants
(`branchReaders_maxGrant_le`, at either arm's edges), given the circuits' correspondence `T`. -/
theorem forkBranchReadersOf_maxGrant_le (T : ir.CircuitsEnforce I src) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) i,
      (forkBranchReadersOf src R R.cod.fb R.cod.readers b hb i).maxGrant ≤ forkBranchGrant R
  | false, _, _ => branchReaders_maxGrant_le T R.rs R.cod.fb R.cod.readers_ungranted _
  | true, _, _ => branchReaders_maxGrant_le T R.rsFree R.cod.fb R.cod.readers_ungranted _

/-- **The join's readers' largest grant is within `forkJoinGrant`, the Frobenius response's point's
grant and `forkOpeningGrant`** when the field reader grants nothing, given the circuits'
correspondence `T` (`maxGrant_forkJoinReaders`, `maxGrant_forkJoinReadersFree`). -/
theorem maxGrant_forkJoinReadersOf (T : ir.CircuitsEnforce I src)
    {rd : CReader (I (ir.domainField d)).K} (hrd : rd.grant = 0)
    (g : ForkGrants) : ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      (forkJoinReadersOf src R rd g b hb).maxGrant ≤
        max (forkJoinGrant R g) (max (forkFrobGrant R) (forkOpeningGrant R))
  | false, hb => (maxGrant_forkJoinReaders hrd g).trans_le (max_le_max le_rfl
      (le_max_of_le_right ((le_max_right _ _).trans (forkOpeningGrant_le T hb))))
  | true, hb => (maxGrant_forkJoinReadersFree src R (R.frobOk hb) hrd g).trans_le
      (max_le_max le_rfl (max_le_max le_rfl
        ((le_max_right _ _).trans (forkOpeningGrantFree_le R (R.frobOk hb) T))))

/-- **The commit rounds' loads are within the domain's load figure** (`FieldReady.loadFig`;
`forkCommitReaders_allLoads`, `forkCommitReadersFree_allLoads`), given the circuits'
correspondence `T`. -/
theorem forkCommitReadersOf_allLoads (T : ir.CircuitsEnforce I src) {Lmax : ℕ}
    (hL : ForkRestSizesLe src R Lmax) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      (forkCommitReadersOf src R R.cod.rd b hb).AllLoads (· ≤ R.loadFig Lmax)
  | false, hb => forkCommitReaders_allLoads T hb hL
  | true, hb => forkCommitReadersFree_allLoads src R (R.frobOk hb) T hL

/-- **The branches' loads are within the domain's load figure** at every form and either arm's
edges, when every circuit's weights points draw at most `Lmax` elements
(`branchReaders_allLoads_loadFig`). -/
theorem forkBranchReadersOf_allLoads (fb : ℕ) {Lmax : ℕ} (hL : ForkRestSizesLe src R Lmax)
    (hw : ∀ i, (ir.circSource d src i).weightsAt R.forms.gkr ≤ Lmax) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) i,
      (forkBranchReadersOf src R fb R.cod.readers b hb i).AllLoads (· ≤ R.loadFig Lmax)
  | false, _, _ => branchReaders_allLoads_loadFig R.rs fb hL hw _
  | true, _, _ => branchReaders_allLoads_loadFig R.rsFree fb hL hw _

/-- **The branches' loads at their grants satisfy `good`** at every form and either arm's edges
(`branchReaders_allGranted`), given the circuits' correspondence `T`. -/
theorem forkBranchReadersOf_allGranted (T : ir.CircuitsEnforce I src) (fb : ℕ) {Lmax : ℕ}
    (hL : ForkRestSizesLe src R Lmax) {good : ℕ → Load → Prop} (hg : ∀ g L, good 0 L → good g L)
    (hrest : ∀ L, L ≤ R.loadFig Lmax → good 0 L)
    (hw : ∀ m ≤ R.forms.gkr.weightsWithin (ir.gkrWidth d), ∀ g L,
      FieldProof.OpeningTest.elemsGrant m fb ≤ g → L ≤ R.cod.rd.load.nsmul m → good g L) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) i,
      (forkBranchReadersOf src R fb R.cod.readers b hb i).AllGranted good
  | false, _, _ => branchReaders_allGranted T R.rs fb hL hg hrest hw _
  | true, _, _ => branchReaders_allGranted T R.rsFree fb hL hg hrest hw _

/-- **The join's loads are within the domain's load figure** (`forkJoinReaders_allLoads`,
`forkJoinReadersFree_allLoads`), given the circuits' correspondence `T`. -/
theorem forkJoinReadersOf_allLoads (T : ir.CircuitsEnforce I src) (g : ForkGrants) {Lmax : ℕ}
    (hL : ForkLoadSizesLe src R Lmax) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      (forkJoinReadersOf src R R.cod.rd g b hb).AllLoads (· ≤ R.loadFig Lmax)
  | false, hb => forkJoinReaders_allLoads T hb g hL
  | true, hb => forkJoinReadersFree_allLoads src R (R.frobOk hb) T g hL

/-- **The join's readers at their grants** (`forkJoinReaders_allGranted`,
`forkJoinReadersFree_allGranted`), given the circuits' correspondence `T`. -/
theorem forkJoinReadersOf_allGranted (T : ir.CircuitsEnforce I src) (g : ForkGrants) {Lmax : ℕ}
    (hL : ForkRestSizesLe src R Lmax) {good : ℕ → Load → Prop}
    (hg : ∀ g L, good 0 L → good g L) (hrest : ∀ L, L ≤ R.loadFig Lmax → good 0 L)
    (hstage : ∀ n ≤ ir.claimCount (d := d) (Pk := R.Pk),
      good ((CReader.pi n R.cod.rd).extend (g.stage 0)).grant (R.cod.rd.load.nsmul n)) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      (forkJoinReadersOf src R R.cod.rd g b hb).AllGranted good
  | false, hb => forkJoinReaders_allGranted T hb g hL hg hrest hstage
  | true, hb => forkJoinReadersFree_allGranted src R (R.frobOk hb) T g hL hg hrest hstage

/-! #### The errors at the dispatch -/

/-- **The commit rounds' errors** are each within `δ` at either arm: the join's opening test's
commit charges are the domain's opening test's (`OpeningNumbers.commitCharges_sound_congr`), within
`δ` (`FieldRoundsLeOf.opening`; `TreeFork.Sound.toFork_εc_le`). -/
theorem fieldForkFullOf_commit_le {δ : ℝ≥0} : ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    ir.FieldRoundsLeOf src R b hb δ → ∀ j, (fieldForkFullOf src R b hb).εc j ≤ δ
  | false, hb, hk, j => by
    have he : (ir.fieldForkSound src R hb).cpSound.commitCharges =
        (R.openingSound src hb).commitCharges := OpeningNumbers.commitCharges_sound_congr _ _
    exact (ir.fieldForkSound src R hb).toFork_εc_le (fun x hx => hk.opening
      (c := (R.openingSound src hb).commitCharges) (by simp [FieldReady.openingChargesOf]) x
      (he ▸ hx)) j
  | true, hb, hk, j => by
    have he : (ir.fieldForkSoundFree src R (R.frobOk hb)).cpSound.commitCharges =
        (R.openingSoundFree src (R.frobOk hb)).commitCharges :=
      OpeningNumbers.commitCharges_sound_congr _ _
    exact (ir.fieldForkSoundFree src R (R.frobOk hb)).toFork_εc_le (fun x hx => hk.opening
      (c := (R.openingSoundFree src (R.frobOk hb)).commitCharges)
      (by simp [FieldReady.openingChargesOf]) x (he ▸ hx)) j

/-- **The branches' round errors** are each within `δ` at either arm (`branchError_le`, at the
ready data's edges or the free edges) under the circuits' correspondence `T`. -/
theorem fieldForkFullOf_branch_le (T : ir.CircuitsEnforce I src) {δ : ℝ≥0} :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      ir.FieldRoundsLeOf src R b hb δ → ∀ i j, (fieldForkFullOf src R b hb).εb i j ≤ δ
  | false, _, hk, _, j => ir.branchError_le src R.forms R.rs T hk.batchCharges hk.gkrCharges _ j
  | true, _, hk, _, j => ir.branchError_le src R.forms R.rsFree T hk.batchCharges hk.gkrCharges _ j

/-- **The run's errors at the join** are each within `δ` when the combinations' charge is: the
join's masked reduction has no challenge, and the tree combines at most once per edge
(`RingSwitching.Tree.runError_le_sum`, `combinations_treeOn_le`). -/
theorem runError_forkJoin_le (rs : List (REdge (I (ir.domainField d)) R.Pk)) (hok : ir.ClaimOk rs)
    {δ : ℝ≥0} (hl : rs.length = R.rs.length)
    (hc : (R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K ≤ δ)
    (ε : (ir.fieldJoinMaskedReductionOn src R rs).spec.ChallengeIdx → ℝ≥0) (i) :
    (treeOn src R rs hok).path.runError (ir.fieldJoinMaskedReductionOn src R rs) ε i ≤ δ := by
  refine ((treeOn src R rs hok).path.runError_le_sum _ ε i).trans ?_
  rw [Finset.sum_eq_zero fun i _ => i.1.elim0, zero_add]
  refine le_trans ?_ hc
  gcongr
  rw [← hl]
  exact_mod_cast ir.combinations_treeOn_le src R rs hok

/-- **The run's errors at the join sum to at most the combinations' charge** (as
`runError_forkJoin_le`; `RingSwitching.Tree.sum_runError`). -/
theorem sum_runError_forkJoin_le (rs : List (REdge (I (ir.domainField d)) R.Pk))
    (hok : ir.ClaimOk rs) (hl : rs.length = R.rs.length)
    (ε : (ir.fieldJoinMaskedReductionOn src R rs).spec.ChallengeIdx → ℝ≥0) :
    ∑ i, (treeOn src R rs hok).path.runError (ir.fieldJoinMaskedReductionOn src R rs) ε i ≤
      (R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K := by
  rw [RingSwitching.Tree.sum_runError, Finset.sum_eq_zero fun i _ => i.1.elim0, zero_add]
  gcongr
  rw [← hl]
  exact_mod_cast ir.combinations_treeOn_le src R rs hok

/-- **The join's round errors** are each within `δ` at either arm: the run's within the
combinations' charge (`runError_forkJoin_le`), the Frobenius response's within its charge
(`Frobenius.bounds_error`, `FieldRoundsLeOf.frob`), and the opening test's proof phase within the
domain's opening test's charges (`OpeningNumbers.charges_sound_congr`, `FieldRoundsLeOf.opening`;
`TreeFork.Sound.toFork_εj_le`). -/
theorem fieldForkFullOf_join_le {δ : ℝ≥0} : ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    ir.FieldRoundsLeOf src R b hb δ → ∀ j, (fieldForkFullOf src R b hb).εj j ≤ δ
  | false, hb, hk, j => by
    have he : (ir.fieldForkSound src R hb).cpSound.charges = (R.openingSound src hb).charges :=
      OpeningNumbers.charges_sound_congr _ _
    exact (ir.fieldForkSound src R hb).toFork_εj_le
      (runError_forkJoin_le src R R.rs R.claimOk rfl hk.combinations _)
      (fun x hx => hk.opening (c := (R.openingSound src hb).charges)
        (by simp [FieldReady.openingChargesOf]) x (he ▸ hx)) j
  | true, hb, hk, j => by
    have he : (ir.fieldForkSoundFree src R (R.frobOk hb)).cpSound.charges =
        (R.openingSoundFree src (R.frobOk hb)).charges := OpeningNumbers.charges_sound_congr _ _
    refine (ir.fieldForkSoundFree src R (R.frobOk hb)).toFork_εj_le
      (ProtocolSpec.appendError_le
        (runError_forkJoin_le src R R.rsFree R.claimOk_free (List.length_map _) hk.combinations _)
        ((Frobenius.bounds_error _ _).le_of_forall fun x hx => ?_))
      (fun x hx => hk.opening (c := (R.openingSoundFree src (R.frobOk hb)).charges)
        (by simp [FieldReady.openingChargesOf]) x (he ▸ hx)) j
    simp only [Frobenius.charges, PartCharges.diag, List.mem_singleton] at hx
    exact hx ▸ hk.frob rfl

/-- **The round errors of the forked domain sum to at most `fieldSumBoundOf`** at either arm: the
commit rounds to the opening test's commit charges (`TreeFork.Sound.sum_toFork_εc_le`), the
branches to the covered batches' and GKR's charges (`sum_branchError_le`), the join to the
combinations' charge, the Frobenius response's where the domain has it and the opening test's
proof-phase charges (`TreeFork.Sound.sum_toFork_εj_le`, `sum_runError_forkJoin_le`). -/
theorem fieldForkFullOf_sum_le (T : ir.CircuitsEnforce I src) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      ∑ j, (fieldForkFullOf src R b hb).εc j +
        ((∑ i, ∑ j, (fieldForkFullOf src R b hb).εb i j) + ∑ j, (fieldForkFullOf src R b hb).εj j) ≤
          ir.fieldSumBoundOf I src R b hb
  | false, hb => by
    have hc : (ir.fieldForkSound src R hb).cpSound.commitCharges =
        (R.openingSound src hb).commitCharges := OpeningNumbers.commitCharges_sound_congr _ _
    have hp : (ir.fieldForkSound src R hb).cpSound.charges = (R.openingSound src hb).charges :=
      OpeningNumbers.charges_sound_congr _ _
    have h1 := (ir.fieldForkSound src R hb).sum_toFork_εc_le
    have h3 := (ir.fieldForkSound src R hb).sum_toFork_εj_le
    rw [hc] at h1
    rw [hp] at h3
    calc _ ≤ (R.openingSound src hb).commitCharges.sumList.sum +
          (((PartCharges.sumOf (ir.batchCharges d R.forms R.Pk)).sum +
            (ir.gkrCharges I d src R.forms.gkr).sumList.sum) +
          ((R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K +
            (R.openingSound src hb).charges.sumList.sum)) :=
        add_le_add h1 (add_le_add (ir.sum_branchError_le src R.forms R.rs T)
          (h3.trans (add_le_add (sum_runError_forkJoin_le src R R.rs R.claimOk rfl _) le_rfl)))
      _ = ir.fieldSumBoundOf I src R false hb := by
        simp only [fieldSumBoundOf, FieldReady.partChargesOf, FieldReady.openingChargesOf,
          frobChargesAt, PartCharges.sumOf, List.flatMap_append, List.cons_append,
          List.nil_append, List.sum_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          PartCharges.pair, List.sum_cons, List.sum_nil, add_zero]
        ring
  | true, hb => by
    have hc : (ir.fieldForkSoundFree src R (R.frobOk hb)).cpSound.commitCharges =
        (R.openingSoundFree src (R.frobOk hb)).commitCharges :=
      OpeningNumbers.commitCharges_sound_congr _ _
    have hp : (ir.fieldForkSoundFree src R (R.frobOk hb)).cpSound.charges =
        (R.openingSoundFree src (R.frobOk hb)).charges := OpeningNumbers.charges_sound_congr _ _
    have h1 := (ir.fieldForkSoundFree src R (R.frobOk hb)).sum_toFork_εc_le
    have h3 := (ir.fieldForkSoundFree src R (R.frobOk hb)).sum_toFork_εj_le
    rw [hc] at h1
    rw [hp] at h3
    calc _ ≤ (R.openingSoundFree src (R.frobOk hb)).commitCharges.sumList.sum +
          (((PartCharges.sumOf (ir.batchCharges d R.forms R.Pk)).sum +
            (ir.gkrCharges I d src R.forms.gkr).sumList.sum) +
          (((R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K +
            (Frobenius.charges (I (ir.domainField d)).K).sumList.sum) +
            (R.openingSoundFree src (R.frobOk hb)).charges.sumList.sum)) :=
        add_le_add h1 (add_le_add (ir.sum_branchError_le src R.forms R.rsFree T)
          (h3.trans (add_le_add ((ProtocolSpec.sum_appendError _ _).trans_le (add_le_add
            (sum_runError_forkJoin_le src R R.rsFree R.claimOk_free (List.length_map _) _)
            (Frobenius.bounds_error _ _).sum_le)) le_rfl)))
      _ = ir.fieldSumBoundOf I src R true hb := by
        simp only [fieldSumBoundOf, FieldReady.partChargesOf, FieldReady.openingChargesOf,
          frobChargesAt, PartCharges.sumOf, List.flatMap_append, List.cons_append,
          List.nil_append, List.sum_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          PartCharges.pair, List.sum_cons, List.sum_nil, add_zero]
        ring

end ForkDispatch

namespace ProofSystem

variable {P : ProofParams} {ir : RealizedProgram} {I : Interp} (B : ir.ProofSystem P I)
  (R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P) {W Stmt : Type}
  {rel : Set (ir.Valuation I × W)}
  (Lw : Lowering (ir.layout I) (Constraint.guard (ir.stmtOk I) (Constraint.ofRel rel))
    (GordieHowe.Domain.lowered (B.withFieldProofs R).domains))
  (f : Stmt → ir.Valuation I) (fits : ∀ d : Fin ir.domains.length, ForkFits B.src (R d))

/-- **The multi-circuit IOP with forked domains on the generic per-field domain proofs** at the
lowering `Lw`, the statement read through `f`. -/
abbrev fieldIop := ((B.fieldBranches R).iopOf Lw).comap f

/-- **The C++ series–parallel transcript on the generic per-field domain proofs** (module docstring). -/
def fieldForkTranscript (label : List Byte) (k : ℕ) (stmt : Codec Stmt)
    (name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte)
    (appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20))
    (appReaders : SpecReaders (B.fieldIop R Lw f).app.spec) (maxGrant : ℕ) :
    ProofSystemTranscript (B.fieldIop R Lw f) where
  label := label
  k := k
  stmt := stmt
  name := name
  commitWrites d := forkCommitWritesOf B.src (R d) (R d).cod.FB (fits d).commitWrites _ rfl
  appWrites := appWrites
  branchWrites d :=
    forkBranchWritesOf B.src (R d) (R d).cod.FB (fits d).mx (fits d).sizes (fits d).gkr _ rfl
  joinWrites d :=
    forkJoinWritesOf B.src (R d) (R d).cod.FB (fits d).mx (fits d).sizes (fits d).respFits
      (fits d).writes _ rfl
  leaf d := forkLeafCodecOf B.src (R d) (R d).cod.FB _ rfl
  commitReaders d := forkCommitReadersOf B.src (R d) (R d).cod.rd _ rfl
  appReaders := appReaders
  branchReaders d := forkBranchReadersOf B.src (R d) (R d).cod.fb (R d).cod.readers _ rfl
  joinReaders d := forkJoinReadersOf B.src (R d) (R d).cod.rd (fits d).grants _ rfl
  maxGrant := maxGrant

/-- **The largest grant of the transcript on the generic per-field domain proofs** at the joins'
grants `g`: the application phase's readers' and every domain's join's (`forkJoinGrant`), its
Frobenius response's point's (`forkFrobGrant`, none without the response), its opening test's
(`forkOpeningGrant`) and its branches' (`forkBranchGrant`) at the circuits' shapes. -/
def fieldForkGrant (g : Fin ir.domains.length → ForkGrants) {n : ℕ} {Q : ProtocolSpec n}
    (appReaders : SpecReaders Q) : ℕ :=
  max appReaders.maxGrant (Finset.univ.sup fun d =>
    max (max (forkJoinGrant (R d) (g d)) (max (forkFrobGrant (R d)) (forkOpeningGrant (R d))))
      (forkBranchGrant (R d)))

/-- **A domain's commit rounds', join's and branches' largest grants are within its part of
`fieldForkGrant`** when the field reader grants nothing (`maxGrant_forkCommitReadersOf`,
`maxGrant_forkJoinReadersOf`, `forkBranchReadersOf_maxGrant_le`). -/
theorem forkReaders_maxGrant_le (d : Fin ir.domains.length) (hrd : (R d).cod.rd.grant = 0)
    (g : ForkGrants) :
    max (max (forkCommitReadersOf B.src (R d) (R d).cod.rd _ rfl).maxGrant
        (forkJoinReadersOf B.src (R d) (R d).cod.rd g _ rfl).maxGrant)
        (Finset.univ.sup fun b =>
          (forkBranchReadersOf B.src (R d) (R d).cod.fb (R d).cod.readers _ rfl b).maxGrant) ≤
      max (max (forkJoinGrant (R d) g) (max (forkFrobGrant (R d)) (forkOpeningGrant (R d))))
        (forkBranchGrant (R d)) :=
  max_le_max
    (max_le ((maxGrant_forkCommitReadersOf B.src (R d) B.enforce hrd _ rfl).trans
        (le_max_of_le_right (le_max_right _ _)))
      (maxGrant_forkJoinReadersOf B.src (R d) B.enforce hrd g _ rfl))
    (Finset.sup_le fun b _ => forkBranchReadersOf_maxGrant_le B.src (R d) B.enforce _ rfl b)

/-- **The largest grant of a round of the transcript** is at most `fieldForkGrant` when the
fields' readers grant nothing (`IOP.sup_readersOf_maxGrant_le`, `forkReaders_maxGrant_le`). -/
theorem sup_fieldForkTranscript_maxGrant (hrd : ∀ d, (R d).cod.rd.grant = 0) {label : List Byte}
    {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIop R Lw f).app.spec} {mg : ℕ} :
    Finset.univ.sup (fun q : (B.fieldIop R Lw f).term.Leaf => ((B.fieldForkTranscript R Lw f fits
      label k stmt name appWrites appReaders mg).readers q.label).maxGrant) ≤
      fieldForkGrant R (fun d => (fits d).grants) appReaders :=
  (B.fieldIop R Lw f).sup_readersOf_maxGrant_le.trans
    (max_le_max le_rfl (Finset.sup_mono_fun fun d _ =>
      B.forkReaders_maxGrant_le R d (hrd d) _))

/-- **Every round's load satisfies `good`** when every load within its domain's load figure
(`FieldReady.loadFig`) does and the phases' readers' loads do. -/
theorem fieldForkLoads {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIop R Lw f).app.spec} {mg : ℕ} {good : Load → Prop}
    (hgood : ∀ d L, L ≤ (R d).loadFig (fits d).Lmax → good L)
    (hw : ∀ (d : Fin ir.domains.length) i,
      (ir.circSource d B.src i).weightsAt (R d).forms.gkr ≤ (fits d).Lmax)
    (happ : appReaders.AllLoads good) :
    ∀ j, ((B.fieldForkTranscript R Lw f fits label k stmt name appWrites appReaders
      mg).readers j).AllLoads
      good :=
  (B.fieldIop R Lw f).readersOf_allLoads
    (fun d => (forkCommitReadersOf_allLoads B.src (R d) B.enforce (fits d).loads.rest _ rfl).mono
      fun _ h => hgood d _ h)
    happ
    (fun d b => (forkBranchReadersOf_allLoads B.src (R d) (R d).cod.fb (fits d).loads.rest
      (hw d) _ rfl b).mono fun _ h => hgood d _ h)
    (fun d => (forkJoinReadersOf_allLoads B.src (R d) B.enforce _ (fits d).loads _ rfl).mono
      fun _ h => hgood d _ h)

/-- **Every round's load at its grant satisfies `good`**, a predicate larger grants keep, when
every load within its domain's load figure at the rest sizes `Lr d` passes at grant `0`, every
domain's first combination passes at its grant for every number of touching claims up to the
claim count, and the phases' readers do. -/
theorem fieldForkLoadsGranted {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIop R Lw f).app.spec} {mg : ℕ} {good : ℕ → Load → Prop}
    (hg : ∀ g L, good 0 L → good g L) {Lr : Fin ir.domains.length → ℕ}
    (hLr : ∀ d, ForkRestSizesLe B.src (R d) (Lr d))
    (hrest : ∀ d L, L ≤ (R d).loadFig (Lr d) → good 0 L)
    (hw : ∀ d : Fin ir.domains.length, ∀ m ≤ (R d).forms.gkr.weightsWithin (ir.gkrWidth d), ∀ g L,
      FieldProof.OpeningTest.elemsGrant m (R d).cod.fb ≤ g → L ≤ (R d).cod.rd.load.nsmul m →
        good g L)
    (hstage : ∀ d : Fin ir.domains.length, ∀ n ≤ ir.claimCount (d := (d : ℕ)) (Pk := (R d).Pk),
      good ((CReader.pi n (R d).cod.rd).extend ((fits d).grants.stage 0)).grant
        ((R d).cod.rd.load.nsmul n))
    (happ : appReaders.AllGranted good) :
    ∀ j, ((B.fieldForkTranscript R Lw f fits label k stmt name appWrites appReaders
      mg).readers j).AllGranted
      good :=
  (B.fieldIop R Lw f).readersOf_allGranted
    (fun d => SpecReaders.AllGranted.of_allLoads hg
      ((forkCommitReadersOf_allLoads B.src (R d) B.enforce (hLr d) _ rfl).mono (hrest d)))
    happ
    (fun d b => forkBranchReadersOf_allGranted B.src (R d) B.enforce (R d).cod.fb (hLr d) hg
      (hrest d) (hw d) _ rfl b)
    (fun d => forkJoinReadersOf_allGranted B.src (R d) B.enforce _ (hLr d) hg (hrest d)
      (hstage d) _ rfl)

/-! ### Statements read through a map and checked (`comapWith`) -/

/-- **The multi-circuit IOP with forked domains on the generic per-field domain proofs** at the
lowering `Lw`, the statement read through `f` and checked by `chk`. -/
abbrev fieldIopWith (chk : Stmt → Bool) :=
  ((B.fieldBranches R).iopOf Lw).comapWith f chk

/-- **The C++ series–parallel transcript of `fieldIopWith`** (as `fieldForkTranscript`). -/
def fieldForkTranscriptWith (chk : Stmt → Bool) (label : List Byte) (k : ℕ)
    (stmt : Codec Stmt)
    (name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m, Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) →
      List Byte)
    (appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20))
    (appReaders : SpecReaders (B.fieldIopWith R Lw f chk).app.spec) (maxGrant : ℕ) :
    ProofSystemTranscript (B.fieldIopWith R Lw f chk) where
  label := label
  k := k
  stmt := stmt
  name := name
  commitWrites d := forkCommitWritesOf B.src (R d) (R d).cod.FB (fits d).commitWrites _ rfl
  appWrites := appWrites
  branchWrites d :=
    forkBranchWritesOf B.src (R d) (R d).cod.FB (fits d).mx (fits d).sizes (fits d).gkr _ rfl
  joinWrites d :=
    forkJoinWritesOf B.src (R d) (R d).cod.FB (fits d).mx (fits d).sizes (fits d).respFits
      (fits d).writes _ rfl
  leaf d := forkLeafCodecOf B.src (R d) (R d).cod.FB _ rfl
  commitReaders d := forkCommitReadersOf B.src (R d) (R d).cod.rd _ rfl
  appReaders := appReaders
  branchReaders d := forkBranchReadersOf B.src (R d) (R d).cod.fb (R d).cod.readers _ rfl
  joinReaders d := forkJoinReadersOf B.src (R d) (R d).cod.rd (fits d).grants _ rfl
  maxGrant := maxGrant

/-- **The largest grant of a round of `fieldForkTranscriptWith`** (as
`sup_fieldForkTranscript_maxGrant`). -/
theorem sup_fieldForkTranscriptWith_maxGrant (hrd : ∀ d, (R d).cod.rd.grant = 0)
    {chk : Stmt → Bool} {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m, Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) →
      List Byte}
    {appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIopWith R Lw f chk).app.spec} {mg : ℕ} :
    Finset.univ.sup (fun q : (B.fieldIopWith R Lw f chk).term.Leaf =>
      ((B.fieldForkTranscriptWith R Lw f fits chk label k stmt name appWrites appReaders
        mg).readers q.label).maxGrant) ≤
      fieldForkGrant R (fun d => (fits d).grants) appReaders :=
  (B.fieldIopWith R Lw f chk).sup_readersOf_maxGrant_le.trans
    (max_le_max le_rfl (Finset.sup_mono_fun fun d _ =>
      B.forkReaders_maxGrant_le R d (hrd d) _))

/-- **Every round's load of `fieldForkTranscriptWith` satisfies `good`** (as `fieldForkLoads`). -/
theorem fieldForkLoadsWith {chk : Stmt → Bool} {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m, Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) →
      List Byte}
    {appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIopWith R Lw f chk).app.spec} {mg : ℕ} {good : Load → Prop}
    (hgood : ∀ d L, L ≤ (R d).loadFig (fits d).Lmax → good L)
    (hw : ∀ (d : Fin ir.domains.length) i,
      (ir.circSource d B.src i).weightsAt (R d).forms.gkr ≤ (fits d).Lmax)
    (happ : appReaders.AllLoads good) :
    ∀ j, ((B.fieldForkTranscriptWith R Lw f fits chk label k stmt name appWrites
      appReaders mg).readers j).AllLoads good :=
  (B.fieldIopWith R Lw f chk).readersOf_allLoads
    (fun d => (forkCommitReadersOf_allLoads B.src (R d) B.enforce (fits d).loads.rest _ rfl).mono
      fun _ h => hgood d _ h)
    happ
    (fun d b => (forkBranchReadersOf_allLoads B.src (R d) (R d).cod.fb (fits d).loads.rest
      (hw d) _ rfl b).mono fun _ h => hgood d _ h)
    (fun d => (forkJoinReadersOf_allLoads B.src (R d) B.enforce _ (fits d).loads _ rfl).mono
      fun _ h => hgood d _ h)

/-- **Every round's load of `fieldForkTranscriptWith` at its grant satisfies `good`** (as
`fieldForkLoadsGranted`). -/
theorem fieldForkLoadsGrantedWith {chk : Stmt → Bool} {label : List Byte} {k : ℕ}
    {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m, Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) →
      List Byte}
    {appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIopWith R Lw f chk).app.spec} {mg : ℕ} {good : ℕ → Load → Prop}
    (hg : ∀ g L, good 0 L → good g L) {Lr : Fin ir.domains.length → ℕ}
    (hLr : ∀ d, ForkRestSizesLe B.src (R d) (Lr d))
    (hrest : ∀ d L, L ≤ (R d).loadFig (Lr d) → good 0 L)
    (hw : ∀ d : Fin ir.domains.length, ∀ m ≤ (R d).forms.gkr.weightsWithin (ir.gkrWidth d), ∀ g L,
      FieldProof.OpeningTest.elemsGrant m (R d).cod.fb ≤ g → L ≤ (R d).cod.rd.load.nsmul m →
        good g L)
    (hstage : ∀ d : Fin ir.domains.length, ∀ n ≤ ir.claimCount (d := (d : ℕ)) (Pk := (R d).Pk),
      good ((CReader.pi n (R d).cod.rd).extend ((fits d).grants.stage 0)).grant
        ((R d).cod.rd.load.nsmul n))
    (happ : appReaders.AllGranted good) :
    ∀ j, ((B.fieldForkTranscriptWith R Lw f fits chk label k stmt name appWrites
      appReaders mg).readers j).AllGranted good :=
  (B.fieldIopWith R Lw f chk).readersOf_allGranted
    (fun d => SpecReaders.AllGranted.of_allLoads hg
      ((forkCommitReadersOf_allLoads B.src (R d) B.enforce (hLr d) _ rfl).mono (hrest d)))
    happ
    (fun d b => forkBranchReadersOf_allGranted B.src (R d) B.enforce (R d).cod.fb (hLr d) hg
      (hrest d) (hw d) _ rfl b)
    (fun d => forkJoinReadersOf_allGranted B.src (R d) B.enforce _ (hLr d) hg (hrest d)
      (hstage d) _ rfl)

/-- Domain `d` has a branch per covered batch and GKR's (`nBranch`). -/
theorem fieldForkNb (d : Fin (B.fieldIop R Lw f).m) :
    ((B.fieldIop R Lw f).circuit d).nb = ir.nBranch d (R d).Pk :=
  nb_fieldForkShapeOf B.src (R d) _ rfl

/-- **Every round of the series–parallel composite on the generic per-field domain proofs, on its own,
is at most `δ`** (`IOP.Sound.error_le`): every domain's round charges within `δ`
(`FieldRoundsLeOf`): its commit rounds within its opening test's commit charges
(`fieldForkFullOf_commit_le`), a batch branch's rounds within the batch's summed errors, GKR's
rounds within its form's charges (`branchError_le`), the join's combinations, Frobenius response,
opening test and column query within their own terms (`fieldForkFullOf_join_le`); and the phases'
given. -/
theorem fieldForkError_le [Inhabited W] {proj : ir.Valuation I → ir.Assignment I → W}
    {S : KnowledgeStateFunction (ir.sourceVerifier I)} {ε : (ir.sourceSpec I).ChallengeIdx → ℝ≥0}
    (hS : ir.SourceSound I rel proj S ε) {δ : ℝ≥0}
    (hk : ∀ d : Fin ir.domains.length, ir.FieldRoundsLeOf B.src (R d) _ rfl δ)
    (happ : ∀ j, ((B.fieldBranches R).soundIOPSound (B.fieldBranchesSound R) hS).εapp j ≤ δ) :
    ∀ c, (((B.fieldBranches R).soundIOPSound (B.fieldBranchesSound R) hS).comap f).error c ≤ δ
        :=
  IOP.Sound.error_le _
    (fun d j => fieldForkFullOf_commit_le B.src (R d) _ rfl (hk d) j)
    happ (fun d b j => fieldForkFullOf_branch_le B.src (R d) B.enforce _ rfl (hk d) b j)
    (fun d j => fieldForkFullOf_join_le B.src (R d) _ rfl (hk d) j)

/-- **The round errors of the series–parallel composite on the generic per-field domain proofs sum
to at most** the domains' `fieldSumBoundOf` and the application phase's errors
(`IOP.Sound.sum_error`): each domain's commit rounds to its opening test's commit charges
(`fieldForkFullOf_sum_le`), its branches to the covered batches' phase errors
and GKR's shape budgets (`sum_branchError_le`), its join to the combinations', test and column
terms (`RingSwitching.TreeFieldProof.sum_ipError`, `sum_cpError`). -/
theorem fieldForkError_sum_le [Inhabited W] {proj : ir.Valuation I → ir.Assignment I → W}
    {S : KnowledgeStateFunction (ir.sourceVerifier I)} {ε : (ir.sourceSpec I).ChallengeIdx → ℝ≥0}
    (hS : ir.SourceSound I rel proj S ε) :
    ∑ c, (((B.fieldBranches R).soundIOPSound (B.fieldBranchesSound R) hS).comap f).error c ≤
      ∑ d : Fin ir.domains.length, ir.fieldSumBoundOf I B.src (R d) _ rfl +
        ∑ j, ((B.fieldBranches R).soundIOPSound (B.fieldBranchesSound R) hS).εapp j :=
  IOP.Sound.sum_error_le _ fun d =>
    fieldForkFullOf_sum_le B.src (R d) B.enforce _ rfl

/-- **Every round of the composite read through `f` and checked** (as `fieldForkError_le`). -/
theorem fieldForkErrorWith_le [Inhabited W] {chk : Stmt → Bool} {proj : ir.Valuation I → ir.Assignment I → W}
    {S : KnowledgeStateFunction (ir.sourceVerifier I)} {ε : (ir.sourceSpec I).ChallengeIdx → ℝ≥0}
    (hS : ir.SourceSound I rel proj S ε) {δ : ℝ≥0}
    (hk : ∀ d : Fin ir.domains.length, ir.FieldRoundsLeOf B.src (R d) _ rfl δ)
    (happ : ∀ j, ((B.fieldBranches R).soundIOPSound (B.fieldBranchesSound R) hS).εapp j ≤ δ) :
    ∀ c, (((B.fieldBranches R).soundIOPSound (B.fieldBranchesSound R) hS).comapWith f chk).error
        c ≤ δ :=
  IOP.Sound.error_le _
    (fun d j => fieldForkFullOf_commit_le B.src (R d) _ rfl (hk d) j)
    happ (fun d b j => fieldForkFullOf_branch_le B.src (R d) B.enforce _ rfl (hk d) b j)
    (fun d j => fieldForkFullOf_join_le B.src (R d) _ rfl (hk d) j)

/-- **The round errors of the composite read through `f` and checked sum to at most** the
domains' `fieldSumBoundOf` and the application phase's errors
(`IOP.Sound.sum_error`): each domain's commit rounds to its opening test's commit charges
(`fieldForkFullOf_sum_le`), its branches to the covered batches' phase errors
and GKR's shape budgets (`sum_branchError_le`), its join to the combinations', test and column
terms (`RingSwitching.TreeFieldProof.sum_ipError`, `sum_cpError`). -/
theorem fieldForkErrorWith_sum_le [Inhabited W] {chk : Stmt → Bool}
    {proj : ir.Valuation I → ir.Assignment I → W}
    {S : KnowledgeStateFunction (ir.sourceVerifier I)} {ε : (ir.sourceSpec I).ChallengeIdx → ℝ≥0}
    (hS : ir.SourceSound I rel proj S ε) :
    ∑ c, (((B.fieldBranches R).soundIOPSound (B.fieldBranchesSound R) hS).comapWith f chk).error
      c ≤
      ∑ d : Fin ir.domains.length, ir.fieldSumBoundOf I B.src (R d) _ rfl +
        ∑ j, ((B.fieldBranches R).soundIOPSound (B.fieldBranchesSound R) hS).εapp j :=
  IOP.Sound.sum_error_le _ fun d =>
    fieldForkFullOf_sum_le B.src (R d) B.enforce _ rfl

end ProofSystem

end

end GordieHowe.RealizedProgram
