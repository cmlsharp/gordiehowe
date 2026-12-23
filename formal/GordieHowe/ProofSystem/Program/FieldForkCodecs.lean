-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldFork
public import GordieHoweNative.ProofSystem.Program.Figures
public import GordieHowe.ProofSystem.RingSwitching.PlanTreeCodecs
public import GordieHowe.ProofSystem.Zerocheck.BatchedCodecs
public import GordieHowe.ProofSystem.Program.Transcript.PrefixCodecs
public import GordieHowe.ProofSystem.Program.Transcript.Readers
public import GordieHowe.ProofSystem.Program.Transcript.HandAtCodecs
public import GordieHowe.ProofSystem.Zerocheck.BatchAtCodecs

@[expose] public section

/-!
# GordieHowe: the codecs and challenge readers of any domain, forked

The write codecs and challenge readers of the forked domain `d` (`GordieHowe.RealizedProgram.fieldFork`), at a field's
byte codec `FB` and challenge reader `rd`:

* **the branches** (`GordieHowe.RealizedProgram.forkBranchWrites`,
  `GordieHowe.RealizedProgram.forkBranchReaders`): a covered batch's phase at its terminal
  (`GordieHowe.BatchedZerocheck.AffineBatch.codecAt`), a merged batch's merging challenge and
  zerocheck point in one move and the rest of its batch phase (`GordieHowe.BatchedZerocheck.fusedWrites`), GKR's every
  circuit at its form in sequence (`GKR.LayeredCircuit.codecAt`, `gkrCodec`);
* **the join** (`GordieHowe.RealizedProgram.forkJoinWrites`, `GordieHowe.RealizedProgram.forkJoinReaders`): the join's masked row reduction (the
  fixed masked reduction, no rounds; every stage's combination challenge and measurements,
  `PEdge.runWrites`), then Ligero with the prefix-row test; its commit rounds and leaves
  (`GordieHowe.RealizedProgram.forkCommitWrites`, `GordieHowe.RealizedProgram.forkCommitReaders`, `GordieHowe.RealizedProgram.forkLeafCodec`);
* **the sizes**: the join's commit phase's `2` rounds, its tree's `N` leaves, its `t` queries, its
  `2` rounds per stage and Ligero's `3` (`GordieHowe.RealizedProgram.forkJoin_nc`,
  `GordieHowe.RealizedProgram.forkJoin_nLeaves`, `GordieHowe.RealizedProgram.forkJoin_n_le`).

The array sizes enter through one decidable bound (`GordieHowe.RealizedProgram.ForkSizesLe`).
-/

namespace GordieHowe.RealizedProgram

open Export PEdge IOP GordieHowe.QROM GordieHowe.SPBCS SPBCS.Configurations

section

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)
  (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false)

/-! ## The sizes -/

/-- **The arrays of domain `d`'s forked proof have at most `Mx` field elements**: every covered
batch's skip message, round message and terminal claims (read at any pads, here `Unit`), the bit
rounds' messages, and every stage's measurements. -/
structure ForkSizesLe (Mx : ℕ) : Prop where
  /-- A covered batch's skip message. -/
  cols_e : ∀ i : Fin (ir.cbatches d R.Pk).length,
    (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).e ≤ Mx
  /-- A covered batch's round message. -/
  cols_D : ∀ i : Fin (ir.cbatches d R.Pk).length,
    (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).D ≤ Mx
  /-- A covered batch's terminal claims. -/
  cols_k : ∀ i : Fin (ir.cbatches d R.Pk).length,
    (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).k ≤ Mx
  /-- A covered batch on bits' skip message. -/
  bits_e : ∀ i : Fin (ir.sumBatches d R.Pk).length,
    (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).e ≤ Mx
  /-- A covered batch on bits' round message. -/
  bits_D : ∀ i : Fin (ir.sumBatches d R.Pk).length,
    (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).D ≤ Mx
  /-- A covered batch on bits' terminal claims. -/
  bits_k : ∀ i : Fin (ir.sumBatches d R.Pk).length,
    (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).k ≤ Mx
  /-- A bit round's message after a covered batch on bits. -/
  bits_round : ∀ _ : Fin (ir.sumBatches d R.Pk).length, 2 ≤ Mx
  /-- A merged batch's skip message. -/
  merged_e : ∀ i : Fin (ir.mbatches d R.Pk).length,
    (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).e ≤ Mx
  /-- A merged batch's round message. -/
  merged_D : ∀ i : Fin (ir.mbatches d R.Pk).length,
    (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).D ≤ Mx
  /-- A merged batch's terminal claims. -/
  merged_k : ∀ i : Fin (ir.mbatches d R.Pk).length,
    (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).k ≤ Mx
  /-- A merged batch on bits' skip message. -/
  mergedBits_e : ∀ i : Fin (ir.sumMBatches d R.Pk).length,
    (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).e ≤ Mx
  /-- A merged batch on bits' round message. -/
  mergedBits_D : ∀ i : Fin (ir.sumMBatches d R.Pk).length,
    (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).D ≤ Mx
  /-- A merged batch on bits' terminal claims. -/
  mergedBits_k : ∀ i : Fin (ir.sumMBatches d R.Pk).length,
    (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).k ≤ Mx
  /-- A bit round's message after a merged batch on bits. -/
  mergedBits_round : ∀ _ : Fin (ir.sumMBatches d R.Pk).length, 2 ≤ Mx
  /-- Every stage's measurements. -/
  stages : ∀ r ∈ R.rs, r.plan.degree ≤ Mx

instance (Mx : ℕ) : Decidable (ForkSizesLe R Mx) :=
  decidable_of_iff
    ((∀ i : Fin (ir.cbatches d R.Pk).length,
        (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).e ≤ Mx) ∧
      (∀ i : Fin (ir.cbatches d R.Pk).length,
        (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).D ≤ Mx) ∧
      (∀ i : Fin (ir.cbatches d R.Pk).length,
        (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).k ≤ Mx) ∧
      (∀ i : Fin (ir.sumBatches d R.Pk).length,
        (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).e ≤ Mx) ∧
      (∀ i : Fin (ir.sumBatches d R.Pk).length,
        (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).D ≤ Mx) ∧
      (∀ i : Fin (ir.sumBatches d R.Pk).length,
        (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).k ≤ Mx) ∧
      (∀ _ : Fin (ir.sumBatches d R.Pk).length,
        2 ≤ Mx) ∧
      (∀ i : Fin (ir.mbatches d R.Pk).length,
        (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).e ≤ Mx) ∧
      (∀ i : Fin (ir.mbatches d R.Pk).length,
        (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).D ≤ Mx) ∧
      (∀ i : Fin (ir.mbatches d R.Pk).length,
        (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).k ≤ Mx) ∧
      (∀ i : Fin (ir.sumMBatches d R.Pk).length,
        (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).e ≤ Mx) ∧
      (∀ i : Fin (ir.sumMBatches d R.Pk).length,
        (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).D ≤ Mx) ∧
      (∀ i : Fin (ir.sumMBatches d R.Pk).length,
        (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).k ≤ Mx) ∧
      (∀ _ : Fin (ir.sumMBatches d R.Pk).length,
        2 ≤ Mx) ∧
      (∀ r ∈ R.rs,
        r.plan.degree ≤ Mx))
    (by
      constructor <;> intro h <;>
        obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h <;>
        exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩)

variable {src R hF}

/-- An array of at most `Mx` elements fits. -/
theorem fits_of_le {fb B Mx m : ℕ} (hMx : 9 + Mx * fb ≤ B) (h : m ≤ Mx) : 9 + m * fb ≤ B :=
  (Nat.add_le_add_left (Nat.mul_le_mul_right fb h) 9).trans hMx

/-- **Every stage's measurements fit.** -/
theorem stages_fit {fb B Mx : ℕ} (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx) :
    ∀ e ∈ ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk), 9 + e.d * fb ≤ B := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_mapIdx.1 he
  exact fits_of_le hMx (hs.stages _ (List.getElem_mem ha))

variable (src R hF)

/-! ## The branches -/

/-- **The codec of the GKR branch**: every circuit's GKR at the GKR form in sequence
(`GKR.LayeredCircuit.codecAt`, `FieldProof.Part.Codec.ofList`). -/
def gkrCodec (rs : List (REdge (I (ir.domainField d)) R.Pk)) :
    FieldProof.Part.Codec (ir.branchIP src R.forms rs (.inr ())) :=
  FieldProof.Part.Codec.ofList (M := ir.gkrIP src R.forms rs)
    (fun i => (ir.circSource d src i).codecAt (ir.circNodes d src i) (ir.treeInputForms rs
        (ir.ClaimPads d src R.forms R.Pk) (ir.circAt d i) (src (ir.circAt d i)).d) R.forms.gkr
      (ir.gkrPadCell src R.forms rs i)
      (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk)))
    (List.finRange _)

/-- **The codecs of branch `j`**: a covered batch's phase at its terminal
(`BatchedZerocheck.AffineBatch.codecAt`), followed on bits by the four bit rounds, a merged
batch's (`BatchedZerocheck.fusedWrites`: the merging challenge and the zerocheck point in one move,
no codec, then the rest of the batch phase), every circuit's GKR at the GKR form in sequence
(`GKR.LayeredCircuit.codecAt`). -/
def branchWrites (rs : List (REdge (I (ir.domainField d)) R.Pk)) {fb B Mx : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx) (hgkr : 9 + 2 * fb ≤ B) :
    (j : ir.BranchIdx d R.Pk) → SpecWrites (ir.branchIP src R.forms rs j).spec B
  | .inl (.inl (.inl i)) =>
    ((ir.colsBatchAt rs (ir.ClaimPads d src R.forms R.Pk) (ir.cbatches d R.Pk)[i]).codecAt
        (ir.DomainPub I) (R.forms.batch (ir.cbatches d R.Pk)[i].idx) (R.forms.fits _)
        (ir.colsPadCell src R.forms rs i)
        (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk))).writes FB
      (((ir.colsBatchAt rs (ir.ClaimPads d src R.forms R.Pk)
          (ir.cbatches d R.Pk)[i]).writeBytes_le
        ((colsBatchAt_e rs (ir.ClaimPads d src R.forms R.Pk) Unit _).trans_le (hs.cols_e i))
        ((colsBatchAt_D rs (ir.ClaimPads d src R.forms R.Pk) Unit _).trans_le (hs.cols_D i))
        ((colsBatchAt_k rs (ir.ClaimPads d src R.forms R.Pk) Unit _).trans_le
          (hs.cols_k i))).trans hMx)
  | .inl (.inl (.inr i)) =>
    ((ir.bitsBatchAt rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumBatches d R.Pk)[i]).cb).codecAt
        (ir.DomainPub I) (R.forms.batch ((ir.sumBatches d R.Pk)[i]).cb.idx) (R.forms.fits _)
        (ir.sumBatchPadCell src R.forms rs i)
        (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk))).writes FB
      (((ir.bitsBatchAt rs (ir.ClaimPads d src R.forms R.Pk)
          ((ir.sumBatches d R.Pk)[i]).cb).writeBytes_le
        ((bitsBatchAt_e rs (ir.ClaimPads d src R.forms R.Pk) Unit _).trans_le (hs.bits_e i))
        ((bitsBatchAt_D rs (ir.ClaimPads d src R.forms R.Pk) Unit _).trans_le (hs.bits_D i))
        ((bitsBatchAt_k rs (ir.ClaimPads d src R.forms R.Pk) Unit _).trans_le
          (hs.bits_k i))).trans hMx) ++
      BatchedZerocheck.roundWrites FB 2 (fits_of_le hMx (hs.bits_round i)) 4
  | .inl (.inr (.inl i)) =>
    BatchedZerocheck.fusedWrites FB _ _ _ _ (fits_of_le hMx (hs.merged_e i))
      (fits_of_le hMx (hs.merged_D i)) (fits_of_le hMx (hs.merged_k i))
  | .inl (.inr (.inr i)) =>
    BatchedZerocheck.fusedWrites FB _ _ _ _ (fits_of_le hMx (hs.mergedBits_e i))
        (fits_of_le hMx (hs.mergedBits_D i)) (fits_of_le hMx (hs.mergedBits_k i)) ++
      BatchedZerocheck.roundWrites FB 2 (fits_of_le hMx (hs.mergedBits_round i)) 4
  | .inr _ => (gkrCodec src R rs).writes FB
      (FieldProof.Part.Codec.ofList_writeBytes_le _ (fun _ => hgkr) _)

/-- **The challenge readers of branch `j`** at field width `fb` and field readers `r`: a covered
batch's at its terminal (`BatchedZerocheck.AffineBatch.codecAt`), followed on bits by the four bit
rounds, a merged batch's (`BatchedZerocheck.fusedReaders`: the merging challenge and the zerocheck
point from one challenge point, then the rest of the batch phase), every circuit's GKR at the GKR
form (`GKR.LayeredCircuit.codecAt`). -/
def branchReaders (rs : List (REdge (I (ir.domainField d)) R.Pk)) (fb : ℕ) (r : FieldProof.FieldReaders (I (ir.domainField d)).K) :
    (j : ir.BranchIdx d R.Pk) → SpecReaders (ir.branchIP src R.forms rs j).spec
  | .inl (.inl (.inl i)) =>
    ((ir.colsBatchAt rs (ir.ClaimPads d src R.forms R.Pk) (ir.cbatches d R.Pk)[i]).codecAt
        (ir.DomainPub I) (R.forms.batch (ir.cbatches d R.Pk)[i].idx) (R.forms.fits _)
        (ir.colsPadCell src R.forms rs i)
        (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk))).readers fb r
  | .inl (.inl (.inr i)) =>
    ((ir.bitsBatchAt rs (ir.ClaimPads d src R.forms R.Pk) ((ir.sumBatches d R.Pk)[i]).cb).codecAt
        (ir.DomainPub I) (R.forms.batch ((ir.sumBatches d R.Pk)[i]).cb.idx) (R.forms.fits _)
        (ir.sumBatchPadCell src R.forms rs i)
        (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk))).readers fb r ++
      BatchedZerocheck.roundReaders r.elem 2 4
  | .inl (.inr (.inl _)) => BatchedZerocheck.fusedReaders r.elem _ _ _ _
  | .inl (.inr (.inr _)) =>
    BatchedZerocheck.fusedReaders r.elem _ _ _ _ ++ BatchedZerocheck.roundReaders r.elem 2 4
  | .inr _ => (gkrCodec src R rs).readers fb r

/-- **The codecs of the forked domain's branches** (`branchWrites` at `branchEquiv`). -/
def forkBranchWrites {fb B Mx : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx) (hgkr : 9 + 2 * fb ≤ B)
    (b : Fin (ir.fieldFork src R hF).nb) : SpecWrites ((ir.fieldFork src R hF).branch b).spec B :=
  branchWrites src R R.rs FB hMx hs hgkr (ir.branchEquiv d R.Pk b)

/-- **The challenge readers of the forked domain's branches.** -/
def forkBranchReaders (fb : ℕ) (r : FieldProof.FieldReaders (I (ir.domainField d)).K)
    (b : Fin (ir.fieldFork src R hF).nb) : SpecReaders ((ir.fieldFork src R hF).branch b).spec :=
  branchReaders src R R.rs fb r (ir.branchEquiv d R.Pk b)

/-! ## The join -/

/-- **The join's masked row reduction**: the join's tree closed on the fixed masked reduction. -/
abbrev forkJoinIp := (ir.fieldTreeOf src R).path.close (ir.fieldJoinMaskedReduction src R)

/-- **The codecs of the join**: the join's masked row reduction (the fixed masked reduction, no rounds; every stage's
combination challenge and measurements, `PEdge.runWrites`), then the proof phase of Ligero with
the join's opening test (`FieldProof.OpeningTest.Transcript.writes`). -/
def forkJoinWrites {fb B Mx : ℕ}
    (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx)
    (hw : R.cert.fig.writeBytes fb ≤ B) :
    SpecWrites (ir.fieldForkShape src R hF).join B :=
  runWrites FB (ir.spareCell d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) 0
      (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) (ir.claimCount (d := d) (Pk :=
          R.Pk))
      (claimReads R.rs) (ir.fieldJoinMaskedReduction src R) (SpecWrites.ofNone (P := FieldProof.MaskedRowReduction.noRounds) fun i => i.elim0)
      (stages_fit hMx hs) ++
    (ir.fieldFork src R hF).join.domain.cpData.transcript.writes FB
      ((fieldFork_writeBytes src R hF fb).trans_le hw)

/-- **The challenge readers of the join**: every stage's combination challenge
(`PEdge.runReaders`), the stage at position `i` granted `g.stage i` stream bytes, then the proof
phase of the join's opening test (`FieldProof.OpeningTest.Transcript.readers`), its first
challenge granted `g.linear`. -/
def forkJoinReaders (rd : CReader (I (ir.domainField d)).K) (g : ForkGrants) :
    SpecReaders (ir.fieldForkShape src R hF).join :=
  runReaders rd g.stage (ir.spareCell d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) 0
      (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) (ir.claimCount (d := d) (Pk :=
          R.Pk))
      (claimReads R.rs) (ir.fieldJoinMaskedReduction src R) (fun i => i.1.elim0) ++
    (ir.fieldFork src R hF).join.domain.cpData.transcript.readers rd g.linear

/-- **The codecs of the join's commit rounds**
(`FieldProof.OpeningTest.Transcript.commitWrites`). -/
def forkCommitWrites {fb B : ℕ}
    (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hc : R.cert.fig.commitWriteBytes fb ≤ B) :
    SpecWrites (ir.fieldForkShape src R hF).commitRounds B :=
  (ir.fieldFork src R hF).join.domain.cpData.transcript.commitWrites FB
    ((fieldFork_commitWriteBytes src R hF fb).trans_le hc)

/-- **The challenge readers of the join's commit rounds**
(`FieldProof.OpeningTest.Transcript.commitReaders`). -/
def forkCommitReaders (rd : CReader (I (ir.domainField d)).K) :
    SpecReaders (ir.fieldForkShape src R hF).commitRounds :=
  (ir.fieldFork src R hF).join.domain.cpData.transcript.commitReaders rd

/-- **The leaf codec of the join's tree** (`FieldProof.OpeningTest.Transcript.leafCodec`). -/
def forkLeafCodec {fb : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb) :
    Codec (ir.fieldForkOracle src R hF).Leaf :=
  (ir.fieldFork src R hF).join.domain.cpData.transcript.leafCodec FB

/-- A serialized leaf has at most the opening test's bytes per leaf. -/
theorem length_ser_forkLeafCodec_le {fb : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (c : (ir.fieldForkOracle src R hF).Leaf) :
    ((forkLeafCodec src R hF FB).ser c).length ≤
      (ir.fieldFork src R hF).join.domain.cpData.transcript.leafBytes fb :=
  (ir.fieldFork src R hF).join.domain.cpData.laws.length_ser_leafCodec_le FB c

/-! ## The sizes of the join -/

/-- The join's commit phase has two rounds. -/
theorem forkJoin_nc : (ir.fieldForkShape src R hF).nc = 2 :=
  (ir.fieldFork src R hF).join.domain.cpData.laws.nc_eq.trans (fieldFork_nCommit src R hF)

/-- The join's tree has the numbers' leaves (`OpeningFig.leaves`). -/
theorem forkJoin_nLeaves :
    (ir.fieldForkOracle src R hF).nLeaves = R.cert.fig.leaves :=
  (ir.fieldFork src R hF).join.domain.cpData.laws.nLeaves_eq.trans (fieldFork_N src R hF)

/-- The join's opening queries the numbers' columns (`OpeningFig.queries`). -/
theorem forkJoin_card_queries
    (ch : (ir.fieldForkSound src R hF).joinProof.cp.spec.Challenges) :
    ((ir.fieldForkSound src R hF).joinProof.cp.queries ch).card = R.cert.fig.queries :=
  ((ir.fieldFork src R hF).join.domain.cpData.laws.card_queries ch).trans (fieldFork_t src R hF)

/-- **The join has at most two rounds per stage and the opening test's proof-phase rounds**
(`OpeningFig.nProof`). -/
theorem forkJoin_n_le :
    (ir.fieldForkShape src R hF).jn ≤ 2 * (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms
        R.Pk)).length + R.cert.fig.nProof := by
  have h := (ir.fieldFork src R hF).join.domain.cpData.laws.n_eq.trans
    (fieldFork_nProof src R hF)
  change (forkJoinIp src R).n + (ir.fieldFork src R hF).join.domain.cp.commitProve.n ≤ _
  rw [h]
  have hr := run_n_le (ir.spareCell d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) 0
    (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) (ir.claimCount (d := d) (Pk :=
        R.Pk))
    (claimReads R.rs) (ir.fieldJoinMaskedReduction src R)
  change ((PEdge.path (ir.spareCell d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) 0
      (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) (ir.claimCount (d := d) (Pk :=
          R.Pk))
      (claimReads R.rs)).run (ir.fieldJoinMaskedReduction src R)).n + R.cert.fig.nProof ≤ _
  change _ ≤ 0 + _ at hr
  omega

/-! ## The grants -/

variable {src R hF}

/-- **The join's commit rounds' largest grant is the opening test's commit grant** when the field
reader grants nothing (`fieldFork_commitGrant`; `0` at Ligero). -/
theorem maxGrant_forkCommitReaders {rd : CReader (I (ir.domainField d)).K}
    (hrd : rd.grant = 0) :
    (forkCommitReaders src R hF rd).maxGrant =
      R.cert.fig.commitGrant (forkWitnessRows src R) R.cod.fb :=
  ((ir.fieldFork src R hF).join.domain.cpData.laws.maxGrant_commitReaders hrd).trans
    (fieldFork_commitGrant src R hF)

/-- **The shapes of the planned edges** (`PEdge.shape`): each edge's relative degree and parent. -/
def edgeShapes {F : FieldInterp} {Pk : F.Packing} (rs : List (REdge F Pk)) : List (ℕ × Option ℕ) :=
  rs.mapIdx fun a e => (e.plan.degree, parentIdx (rs.map REdge.plan) a)

/-- **The edges' shapes depend on their plans only.** -/
theorem edgeShapes_congr {F : FieldInterp} {Pk : F.Packing} {rs rs' : List (REdge F Pk)}
    (h : rs.map REdge.plan = rs'.map REdge.plan) : edgeShapes rs = edgeShapes rs' := by
  unfold edgeShapes
  have hl : rs.length = rs'.length := by simpa using congrArg List.length h
  refine List.ext_getElem (by simp [hl]) fun a h1 h2 => ?_
  have ha : a < rs.length := by simpa using h1
  have ha' : a < rs'.length := by simpa using h2
  have hp : rs[a].plan = rs'[a].plan := by
    have := congrArg (fun l => l[a]?) h
    simpa [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem ha'] using this
  simp [List.getElem_mapIdx, hp, h]

theorem map_shape_fieldEdges {F : FieldInterp} {Pk : F.Packing} (rs : List (REdge F Pk))
    (Pads : Type) : (ir.fieldEdges d Pk rs Pads).map PEdge.shape = edgeShapes rs :=
  List.ext_getElem (by simp [fieldEdges, edgeShapes]) fun _ _ _ => by
    simp [fieldEdges, edgeShapes, plannedEdge, PEdge.shape]

variable (R) in
/-- **The largest grant of the join's readers** at the grants `g`: the stages' combination
challenges at which two or more claims touch (`PEdge.runGrant` at the plan's edge shapes and the
claims' nodes) and Ligero's constraint challenge. -/
def forkJoinGrant (g : ForkGrants) : ℕ :=
  max (runGrant g.stage 0 (edgeShapes R.rs) (ir.claimCount (d := d) (Pk := R.Pk)) (claimReads R.rs))
    g.linear

/-- **The largest grant of the join's readers** is `forkJoinGrant` or the opening test's proof
grant (`OpeningFig.proofGrant`, `fieldFork_proofGrant`) when the field reader grants nothing. -/
theorem maxGrant_forkJoinReaders {rd : CReader (I (ir.domainField d)).K} (hrd : rd.grant = 0)
    (g : ForkGrants) :
    (forkJoinReaders src R hF rd g).maxGrant = max (forkJoinGrant R g)
      (R.cert.fig.proofGrant (forkWitnessRows src R) (forkPreparedRows src R) R.cod.fb) := by
  unfold forkJoinReaders forkJoinGrant
  rw [max_assoc]
  refine (SpecReaders.maxGrant_append _ _).trans (congrArg₂ max ?_ ?_)
  · refine (runReaders_maxGrant rd hrd _ _ _ _ _ _ _ _).trans ?_
    rw [map_shape_fieldEdges]
    refine max_eq_right ?_
    exact (SpecReaders.Ungranted.maxGrant_eq fun i => i.1.elim0).le.trans (Nat.zero_le _)
  · rw [(ir.fieldFork src R hF).join.domain.cpData.laws.maxGrant_readers hrd _,
      fieldFork_proofGrant src R hF]

end

end GordieHowe.RealizedProgram
