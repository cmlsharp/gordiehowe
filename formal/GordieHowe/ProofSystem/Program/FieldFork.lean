-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldDomain
public import GordieHowe.ProofSystem.RingSwitching.TreeFork
public import GordieHowe.ProofSystem.FieldProof.ClaimFix
public import GordieHowe.ProofSystem.Program.OpeningFigures

@[expose] public section

/-!
# GordieHowe: the circuit proof of any domain, forked

The series–parallel form (`TreeFork`, `lib/gordiehowe/transcript_fork.h`) of the circuit proof of
domain `d` of a valid realized program (`GordieHowe.RealizedProgram.fieldProof`):

* **the branches** (`GordieHowe.RealizedProgram.fieldFork`): the domain's masked reduction's branches in order
  (`GordieHowe.RealizedProgram.branchIP` at `GordieHowe.RealizedProgram.branchEquiv`): each covered batch on columns, on bits, each
  covered merged batch on columns, on bits, then GKR (the circuits in sequence), each on the domain's public input;
* **the join** (`GordieHowe.RealizedProgram.fieldFork`): the domain's tree domain at the numbers of
  its opening test (`TreeSpec.layoutDomain` at `FieldReady.numbers`) at the domain's masked
  reduction read at the branches' transcripts
  (`MaskedReduction.fixAt`, `GordieHowe.RealizedProgram.fieldForkTranscript`), so its stages and its Ligero setup are the
  domain's;
* **soundness** (`GordieHowe.RealizedProgram.fieldForkSound`): each branch's part's (`GordieHowe.RealizedProgram.branchPart`), the rows and the
  quadratic triples as the fixed claims (`GordieHowe.RealizedProgram.FixedAt`), the join's masked reduction sound at the fixed
  transcript (`MaskedReduction.Sound.fixAt`, `GordieHowe.RealizedProgram.outHolds_fieldForkTranscript_iff`), the readout the
  committed cells and the domain's predicate under the circuits' correspondence (`CircuitsEnforce`,
  a field of the proof system proved from the GKR certificates;
  `GordieHowe.RealizedProgram.holds_of_fieldSat`).
-/

namespace GordieHowe.RealizedProgram

open Export PEdge BatchedZerocheck IOP IOP.ProtocolSpec Ligero.MaskRow
open scoped NNReal

section

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The full transcripts of the branches** at the realized edges `rs`. -/
abbrev ForkTrsOn (rs : List (REdge (I (ir.domainField d)) R.Pk)) : Type :=
  (b : Fin (ir.nBranch d R.Pk)) → (ir.branchIP src R.forms rs (ir.branchEquiv d R.Pk
      b)).spec.Transcript
    (Fin.last (ir.branchIP src R.forms rs (ir.branchEquiv d R.Pk b)).n)

/-- **The full transcripts of the branches.** -/
abbrev ForkTrs : Type := ir.ForkTrsOn src R R.rs

/-- **The masked reduction's transcript from the branches'** at the realized edges `rs`: the
branches' in order; the rows have no rounds. -/
def fieldForkTranscriptOn (rs : List (REdge (I (ir.domainField d)) R.Pk))
    (trs : ir.ForkTrsOn src R rs) :
    (ir.fieldMaskedReduction src R.forms rs).spec.Transcript (Fin.last (ir.fieldMaskedReduction
        src R.forms rs).n) :=
  Transcript.join (FieldProof.MaskedReduction.ofListTranscript trs (List.finRange _)) fun i => i.elim0

/-- **The masked reduction's transcript from the branches'** (`fieldForkTranscriptOn`). -/
abbrev fieldForkTranscript (trs : ir.ForkTrs src R) :
    (ir.fieldMaskedReduction src R.forms R.rs).spec.Transcript (Fin.last (ir.fieldMaskedReduction
        src R.forms R.rs).n) :=
  ir.fieldForkTranscriptOn src R R.rs trs

/-- **The join's masked reduction** at the realized edges `rs`: the domain's masked reduction at
the branches' transcripts. -/
def fieldJoinMaskedReductionOn (rs : List (REdge (I (ir.domainField d)) R.Pk)) :
    FieldProof.MaskedReduction (I (ir.domainField d)).K (ir.FCell src R.forms R.Pk rs)
        (ir.DomainPub I × ir.ForkTrsOn src R rs)
      (ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K) id (ir.FLog src R.forms R.Pk rs)
      (ir.claimCount (d := d) (Pk := R.Pk)) :=
  (ir.fieldMaskedReduction src R.forms rs).fixAt Prod.fst fun p' =>
    ir.fieldForkTranscriptOn src R rs p'.2

/-- **The join's masked reduction** (`fieldJoinMaskedReductionOn`). -/
abbrev fieldJoinMaskedReduction :
    FieldProof.MaskedReduction (I (ir.domainField d)).K (ir.FCell src R.forms R.Pk R.rs)
        (ir.DomainPub I × ir.ForkTrs src R)
      (ir.FCell src R.forms R.Pk R.rs → (I (ir.domainField d)).K) id (ir.FLog src R.forms R.Pk R.rs)
      (ir.claimCount (d := d) (Pk := R.Pk)) :=
  ir.fieldJoinMaskedReductionOn src R R.rs

variable {src R} in
/-- **The fixed claims** at the realized edges `rs` and the logical assignment `view`: the rows and
the quadratic triples. -/
def FixedAtOn {rs : List (REdge (I (ir.domainField d)) R.Pk)}
    (view : (ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K) →
      ir.FLog src R.forms R.Pk rs → (I (ir.domainField d)).K) (p : ir.DomainPub I)
    (x : ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K) : Prop :=
  (∀ q, (ir.rowClaims src R.forms rs p q).eval (view x) = 0) ∧
    Ligero.Routing.SourceProducts (ir.quadProducts src R.forms rs) x

/-- **The masked reduction's output at the branches' transcripts** at the realized edges `rs` is
every branch's output and the fixed claims. -/
theorem outHolds_fieldForkTranscriptOn_iff (rs : List (REdge (I (ir.domainField d)) R.Pk))
    (view : (ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K) →
      ir.FLog src R.forms R.Pk rs → (I (ir.domainField d)).K)
    (p : ir.DomainPub I) (trs : ir.ForkTrsOn src R rs)
    (x : ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K) :
    (ir.fieldMaskedReduction src R.forms rs).OutHolds view p (ir.fieldForkTranscriptOn src R rs trs)
        x ↔
      (∀ b, (ir.branchIP src R.forms rs (ir.branchEquiv d R.Pk b)).OutHolds view p (trs b) x) ∧
        FixedAtOn (R := R) view p x := by
  refine (FieldProof.MaskedReduction.outHolds_append_iff _ _ view p _ x).trans ?_
  erw [Transcript.left_join, Transcript.right_join]
  rw [FieldProof.MaskedReduction.outHolds_ofList_iff]
  refine and_congr (by simp only [List.mem_finRange, true_implies]) ?_
  exact FieldProof.MaskedReduction.outHolds_staticProducts_iff _ _ view p _ x

/-! ### The fork at any realized edges and any closed join

The forked domain `d` at realized edges `rs` with their checks `hok` and a closed domain `C` over
a closed row reduction of the join (`forkOn`): the branches of the domain's masked reduction at
`rs`, and the join over the tree at `rs` (`treeOn`) on the join's masked reduction at `rs`
(`fieldJoinMaskedReductionOn`), closed by `C`. Its soundness (`forkSoundOn`) needs the closing's
soundness and the opening test's. The tree domain's fork (`fieldFork`, Ligero) and the product-free
domain's (`fieldForkFree`, the Frobenius response) are its instances. -/

section On

variable (rs : List (REdge (I (ir.domainField d)) R.Pk)) (hok : ir.ClaimOk rs)
  {closed : FieldProof.MaskedRowReduction (I (ir.domainField d)).K (ir.FCell src R.forms R.Pk rs)
    (ir.DomainPub I × ir.ForkTrsOn src R rs)
    (ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K) id}
  (C : RingSwitching.ClosedDomain (I (ir.domainField d)).K (ir.FCell src R.forms R.Pk rs)
    (ir.DomainPub I × ir.ForkTrsOn src R rs) closed)

/-- **The join at the realized edges `rs` closed by `C`** (`RingSwitching.ForkJoin`). -/
abbrev forkJoinOn :
    RingSwitching.ForkJoin (I (ir.domainField d)).K R.Pk.p (ir.FCell src R.forms R.Pk rs)
      (ir.FLog src R.forms R.Pk rs) (ir.DomainPub I × ir.ForkTrsOn src R rs)
      (ir.claimCount (d := d) (Pk := R.Pk)) where
  path := (treeOn src R rs hok).path
  maskedReduction := ir.fieldJoinMaskedReductionOn src R rs
  closed := closed
  domain := C

/-- **The forked domain `d` at the realized edges `rs` and the closed join `C`**: the branches of
the masked reduction at `rs` in order (`branchIP` at `branchEquiv`) and the join `forkJoinOn`. -/
abbrev forkOn :
    TreeFork (I (ir.domainField d)).K R.Pk.p (ir.FCell src R.forms R.Pk rs)
      (ir.FLog src R.forms R.Pk rs) (ir.DomainPub I) (ir.claimCount (d := d) (Pk := R.Pk)) where
  nb := ir.nBranch d R.Pk
  nb_pos := Nat.succ_pos _
  ncb b := ir.branchNc d R.Pk (ir.branchEquiv d R.Pk b)
  branch b := ir.branchIP src R.forms rs (ir.branchEquiv d R.Pk b)
  join := ir.forkJoinOn src R rs hok C

/-- **The join's logical assignment is the tree layout's** (`path_level_eq`). -/
theorem forkOn_view :
    (ir.forkOn src R rs hok C).view = (ir.treeLevel d rs (ir.ClaimPads d src R.forms R.Pk)).view :=
  congrArg Level.view (path_level_eq _ 0 _ _ 0 _ Fin.elim0)

/-- **The forked soundness of domain `d`** at the realized edges `rs` and the closed join `C`:
each branch's part's (`branchPart`), the rows and the quadratic triples as the fixed claims
(`FixedAtOn`), the join's masked reduction sound at the fixed transcript
(`MaskedReduction.Sound.fixAt`, `outHolds_fieldForkTranscriptOn_iff`), the closing's soundness
`cl` and the opening test's `Hc`, the readout the committed cells and the domain's predicate under
the circuits' correspondence (`holds_of_fieldSat`). -/
noncomputable def forkSoundOn (cl : (ir.forkJoinOn src R rs hok C).Closing) (Hc : C.cp.Sound) :
    (ir.forkOn src R rs hok C).Sound (ir.FieldHolds I src R.forms rs) where
  sat b := (ir.branchPart src R.forms rs (ir.branchEquiv d R.Pk b)).sat
  εb b := (ir.branchPart src R.forms rs (ir.branchEquiv d R.Pk b)).error
  branchSound b := (ir.branchPart src R.forms rs (ir.branchEquiv d R.Pk b)).sound.congrView
    (ir.forkOn_view src R rs hok C).symm
  fixed := FixedAtOn (R := R) (ir.forkOn src R rs hok C).view
  εj i := i.1.elim0
  joinSound := FieldProof.MaskedReduction.Sound.fixAt _ _ _ fun p' x =>
    (ir.outHolds_fieldForkTranscriptOn_iff src R rs _ p'.1 p'.2 x).symm
  closing := cl
  cpSound := Hc
  readout x := x
  readout_sound p x _ hb hf T := by
    rw [FixedAtOn, forkOn_view] at hf
    exact ir.holds_of_fieldSat src R.forms rs hok T p x (.of_branches src R.forms rs hb hf.1 hf.2)

end On

/-- **Without the Frobenius response the join's closed reduction has no product triple where its
opening test needs none** (`OpeningNumbers.NeedsProductFree`, only at the evaluation test): the
join's masked reduction has the masked reduction's product triples
(`FieldProof.MaskedReduction.fixAt`), which are none (`isEmpty_fieldMaskedReduction_Q`), and no
stage of the tree has one (`FieldReady.productFree_fieldTreeOf`). -/
theorem FieldReady.joinFree (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false)
    (h : R.numbers.NeedsProductFree) :
    IsEmpty ((ir.fieldTreeOf src R).path.close (ir.fieldJoinMaskedReduction src R)).Q :=
  have he := R.opening_of_needsProductFree h
  (ir.fieldTreeOf src R).path.isEmpty_close_Q (isEmpty_fieldMaskedReduction_Q src he R.rs)
    (R.productFree_fieldTreeOf src hF he)

variable (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false)

/-- **The join's tree domain**: the domain's tree at the numbers of its opening test
(`TreeSpec.layoutDomain` at `FieldReady.numbers`) at the join's masked reduction; the join's claims
read the nodes of the masked reduction's (`readsOnly_fieldMaskedReduction`), which gives the
routing obligation. -/
abbrev fieldForkJoin :=
  (ir.fieldTreeOf src R).layoutDomain R.numbers (ir.fieldJoinMaskedReduction src R)
    (routes_path _ 0 _ _ _ _ ((readsOnly_fieldMaskedReduction src R.forms R.rs).fixAt _ _))
    (ir.residual_fieldTreeOf src R) (R.joinFree src hF)

/-- **The forked domain `d`** (see the module docstring); the join's claims read the nodes of the
masked reduction's (`readsOnly_fieldMaskedReduction`), which gives the routing obligation. -/
abbrev fieldFork :
    TreeFork (I (ir.domainField d)).K R.Pk.p (ir.FCell src R.forms R.Pk R.rs) (ir.FLog src R.forms
        R.Pk R.rs)
      (ir.DomainPub I) (ir.claimCount (d := d) (Pk := R.Pk)) :=
  ir.forkOn src R R.rs R.claimOk (ir.fieldForkJoin src R hF).toClosed

/-! ### The join's opening test -/

/-- **The witness rows of the join's layout** at its opening test's numbers
(`OpeningNumbers.witnessRows`). -/
def forkWitnessRows : ℕ :=
  R.numbers.witnessRows (npOf R.Pk R.rs) (ir.nwOf d (R.rs.map REdge.plan))
    (ir.RootOwn d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk))

/-- **The prepared rows of the join's closed reduction**: its linear rows and its product triples'
rows, which the evaluation test's proof grant counts. -/
def forkPreparedRows : ℕ :=
  Fintype.card (Ligero.Routing.PreparedRow
    ((ir.fieldTreeOf src R).path.close (ir.fieldJoinMaskedReduction src R)).Lin
    ((ir.fieldTreeOf src R).path.close (ir.fieldJoinMaskedReduction src R)).Q)

/-- The join's opening test has two commit rounds. -/
theorem fieldFork_nCommit :
    (ir.fieldFork src R hF).join.domain.cpData.transcript.nCommit = 2 :=
  OpeningNumbers.nCommit_data (R.joinFree src hF)

/-- The join's opening test has the numbers' proof-phase rounds (`OpeningFig.nProof`). -/
theorem fieldFork_nProof :
    (ir.fieldFork src R hF).join.domain.cpData.transcript.nProof = R.cert.fig.nProof :=
  R.nProof_numbers (R.joinFree src hF)

/-- The join's opening test has the numbers' leaves (`OpeningFig.leaves`). -/
theorem fieldFork_N :
    (ir.fieldFork src R hF).join.domain.cpData.transcript.leaves = R.cert.fig.leaves :=
  R.leaves_numbers (R.joinFree src hF)

/-- The join's opening test queries the numbers' columns (`OpeningFig.queries`). -/
theorem fieldFork_t :
    (ir.fieldFork src R hF).join.domain.cpData.transcript.queries = R.cert.fig.queries :=
  R.queries_numbers (R.joinFree src hF)

/-- **The join's load bound at the field's reader is within the domain's load figure** at the
test's elements (`FieldReady.loadFig`; `FieldReady.loadBound_numbers_le`). -/
theorem fieldFork_loadBound_le :
    (ir.fieldFork src R hF).join.domain.cpData.transcript.loadBound R.cod.rd ≤
      R.loadFig (ir.fieldFork src R hF).join.domain.cpData.transcript.testElems :=
  R.loadBound_numbers_le (R.joinFree src hF)

/-- **The join's commit rounds have the numbers' grant** (`OpeningFig.commitGrant`) at the
layout's witness rows. -/
theorem fieldFork_commitGrant :
    (ir.fieldFork src R hF).join.domain.cpData.transcript.commitGrant =
      R.cert.fig.commitGrant (forkWitnessRows src R) R.cod.fb :=
  R.commitGrant_numbers (R.joinFree src hF)

/-- **The join's proof phase has the numbers' grant** (`OpeningFig.proofGrant`) at the layout's
witness rows and the closed reduction's prepared rows. -/
theorem fieldFork_proofGrant :
    (ir.fieldFork src R hF).join.domain.cpData.transcript.proofGrant =
      R.cert.fig.proofGrant (forkWitnessRows src R) (forkPreparedRows src R) R.cod.fb :=
  R.proofGrant_numbers (R.joinFree src hF)

/-- The join's proof-phase codecs need the numbers' bytes (`OpeningFig.writeBytes`). -/
theorem fieldFork_writeBytes (fb : ℕ) :
    (ir.fieldFork src R hF).join.domain.cpData.transcript.writeBytes fb =
      R.cert.fig.writeBytes fb :=
  R.writeBytes_numbers (R.joinFree src hF) fb

/-- The join's commit-round codecs need the numbers' bytes (`OpeningFig.commitWriteBytes`). -/
theorem fieldFork_commitWriteBytes (fb : ℕ) :
    (ir.fieldFork src R hF).join.domain.cpData.transcript.commitWriteBytes fb =
      R.cert.fig.commitWriteBytes fb :=
  R.commitWriteBytes_numbers (R.joinFree src hF) fb

/-- **The join's logical assignment is the tree's** (`path_level_eq`). -/
theorem fieldFork_view :
    (ir.fieldFork src R hF).view = (ir.treeLevel d R.rs (ir.ClaimPads d src R.forms R.Pk)).view :=
  ir.forkOn_view src R R.rs R.claimOk _

variable {src R} in
/-- **The fixed claims** at the logical assignment `view` (`FixedAtOn`). -/
abbrev FixedAt (view : (ir.FCell src R.forms R.Pk R.rs → (I (ir.domainField d)).K) →
      ir.FLog src R.forms R.Pk R.rs → (I (ir.domainField d)).K) (p : ir.DomainPub I)
    (x : ir.FCell src R.forms R.Pk R.rs → (I (ir.domainField d)).K) : Prop :=
  FixedAtOn (R := R) view p x

/-- **The masked reduction's output at the branches' transcripts** is every branch's output and the fixed
claims (`outHolds_fieldForkTranscriptOn_iff`). -/
theorem outHolds_fieldForkTranscript_iff
    (view : (ir.FCell src R.forms R.Pk R.rs → (I (ir.domainField d)).K) →
      ir.FLog src R.forms R.Pk R.rs → (I (ir.domainField d)).K)
    (p : ir.DomainPub I) (trs : ir.ForkTrs src R)
    (x : ir.FCell src R.forms R.Pk R.rs → (I (ir.domainField d)).K) :
    (ir.fieldMaskedReduction src R.forms R.rs).OutHolds view p (ir.fieldForkTranscript src R trs)
        x ↔
      (∀ b, (ir.branchIP src R.forms R.rs (ir.branchEquiv d R.Pk b)).OutHolds view p (trs b) x) ∧
        FixedAt (R := R) view p x :=
  ir.outHolds_fieldForkTranscriptOn_iff src R R.rs view p trs x

/-- **The forked soundness of domain `d`** (see the module docstring). -/
noncomputable def fieldForkSound :
    (ir.fieldFork src R hF).Sound (ir.FieldHolds I src R.forms R.rs) :=
  ir.forkSoundOn src R R.rs R.claimOk _ (ir.fieldForkJoin src R hF).closing
    ((ir.fieldTreeOf src R).numbersSound R.numbers (ir.fieldJoinMaskedReduction src R) _ _
      (R.joinFree src hF))

/-- **The forked circuit proof of domain `d`** (`TreeFork.shapeOf` at the fixed claims; the
forked soundness's `toShape`). -/
abbrev fieldForkShape :=
  (ir.fieldFork src R hF).shapeOf (FixedAt (R := R) (ir.fieldFork src R hF).view) fun x => x

/-- **The forked soundness of domain `d`'s forked circuit proof.** -/
noncomputable abbrev fieldForkFull := (ir.fieldForkSound src R hF).toFork

/-- **How domain `d`'s forked verdict reads its oracle message** (`TreeFork.oracleOf`; the forked
soundness's `oracle`). -/
abbrev fieldForkOracle :=
  (ir.fieldFork src R hF).oracleOf (FixedAt (R := R) (ir.fieldFork src R hF).view) fun x => x

end

end GordieHowe.RealizedProgram
