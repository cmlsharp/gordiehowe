-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.EvalFreeTree
public import GordieHowe.Model.IOP.PartCharges
public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Charges

@[expose] public section

/-!
# GordieHowe: the circuit proof of any domain of a valid realized program

The circuit proof of domain `d` of a program (`GordieHowe.RealizedProgram.fieldProof`), one
construction for every domain without the Frobenius response (`frobB` false) of every program
that passes the decidable checks, from its ready data (`GordieHowe.RealizedProgram.FieldReady`):

* **the tree domain** (`GordieHowe.RealizedProgram.fieldDomain`): the plan's tree (`fieldTree`,
  every edge's stage combining the claims that read its child, `claimReads`, with no combination
  when at most one does) on the tree layout with the opening test at the domain's numbers
  (`TreeSpec.layoutDomain` at `FieldReady.numbers`: Ligero, or the evaluation test, whose
  product-free closed reduction `FieldReady.treeFree` gives), the masked reduction of the domain's
  batches, circuits and rows (`fieldMaskedReduction`);
* **the circuit proof** (`GordieHowe.RealizedProgram.fieldProof`): of the domain's predicate under
  the circuits' correspondence (`CircuitsEnforce`, a field of the proof system proved from the GKR
  certificates; `Domain.guard`), the witness the committed cells, the domain's cells decoded from
  them (`treeDecode`); its soundness (`GordieHowe.RealizedProgram.fieldSound`);
* **the combinations** (at most one per edge, `combinations_fieldTreeOf_le`) and the Frobenius
  response's charges where a domain has it (`frobChargesAt`). The domain's round charges at every
  form are `FieldReady.partChargesOf` (`DomainCharges.lean`).
-/

namespace GordieHowe.RealizedProgram

open Export PEdge BatchedZerocheck IOP Ligero.MaskRow
open scoped NNReal

section

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}

variable (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)
  (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false)

/-- **The tree domain of domain `d`** (`TreeSpec.layoutDomain`) at the numbers of its opening test
(`FieldReady.numbers`), for a domain without the Frobenius response, whose closed tree has no
product triple where the opening test needs none (`FieldReady.treeFree`). -/
def fieldDomain :
    RingSwitching.TreeFieldProof (I (ir.domainField d)).K R.Pk.p (ir.FCell src R.forms R.Pk R.rs)
        (ir.FLog src R.forms R.Pk R.rs)
      (ir.DomainPub I) (ir.claimCount (d := d) (Pk := R.Pk)) :=
  (ir.fieldTreeOf src R).layoutDomain R.numbers
    (ir.fieldMaskedReduction src R.forms R.rs)
    (routes_path _ 0 _ _ _ _ (readsOnly_fieldMaskedReduction src R.forms R.rs))
    (ir.residual_fieldTreeOf src R) (R.treeFree src hF)

variable (ir I) in
/-- **What domain `d`'s proof proves** on the committed cells `x`: given the circuits'
correspondence (`CircuitsEnforce`), the domain's predicate on the decoded cells. -/
abbrev FieldHolds (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) {d : ℕ}
    (F : ir.FitForms d) {Pk : (I (ir.domainField d)).Packing}
    (rs : List (REdge (I (ir.domainField d)) Pk))
    (p : ir.DomainPub I) (x : ir.FCell src F Pk rs → (I (ir.domainField d)).K) : Prop :=
  ir.CircuitsEnforce I src →
    (ir.domainOf I d).Holds p.stmt (ir.treeDecode d rs (ir.ClaimPads d src F Pk) x) p.run

/-! ### The circuit proof at any realized edges and any closed domain

The relation, the circuit proof and the masked reduction's soundness of domain `d` at realized
edges `rs` with their checks `hok` and a closed domain `C` on their cells: the tree domain's
(`fieldDomain`, at the ready data's edges) or the product-free domain's (`fieldDomainFree`, at the
free edges). -/

section On

variable (rs : List (REdge (I (ir.domainField d)) R.Pk)) (hok : ir.ClaimOk rs)

/-- **The masked reduction's soundness at the tree's level**: its part's (`fieldPart`), the level
independent of the claims (`treeOn_view`). -/
noncomputable def fieldClaimSoundOn :
    (ir.fieldMaskedReduction src R.forms rs).Sound (treeOn src R rs hok).path.level.view
      (ir.FieldSat src R.forms rs) (ir.fieldPart src R.forms rs).error :=
  (ir.fieldPart src R.forms rs).sound.congrView (treeOn_view src R rs hok).symm

variable {closed : FieldProof.MaskedRowReduction (I (ir.domainField d)).K
    (ir.FCell src R.forms R.Pk rs) (ir.DomainPub I)
    (ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K) id}
  (C : RingSwitching.ClosedDomain (I (ir.domainField d)).K (ir.FCell src R.forms R.Pk rs)
    (ir.DomainPub I) closed)

/-- **The relation of domain `d`'s closed domain `C`**: the masked reduction's relation
(`FieldSat`) on the committed cells, which are the witness; it gives the domain's predicate on the
decoded cells under the circuits' correspondence (`CircuitsEnforce`; `holds_of_fieldSat`).

Running time of the readout: it returns the committed cells unchanged.
This running time is argued here, not proved in Lean. -/
def fieldRelationOn : C.Relation (ir.FieldHolds I src R.forms rs) where
  sat := ir.FieldSat src R.forms rs
  readout x := x
  readout_sound p x _ h T := ir.holds_of_fieldSat src R.forms rs hok T p x h

/-- **The circuit proof of domain `d`** at the realized edges `rs` and the closed domain `C`,
under the circuits' correspondence (`CircuitsEnforce`). -/
def fieldProofOn :
    DomainProof (ir.layout I) (ir.Valuation I) ((ir.domainOf I d).guard (ir.CircuitsEnforce I src))
    where
  Pub := ir.DomainPub I
  Wit := ir.FCell src R.forms R.Pk rs → (I (ir.domainField d)).K
  holds := ir.FieldHolds I src R.forms rs
  proof := C.proof (fieldRelationOn src R rs hok C)
  pub x r := ⟨x, r⟩
  decode := ir.treeDecode d rs (ir.ClaimPads d src R.forms R.Pk)
  enforce _ _ _ h := GordieHowe.Domain.holds_guard_iff.2 h

end On

/-- **The relation of domain `d`'s tree domain** (`fieldRelationOn` at its closed domain). -/
def fieldRelation : (ir.fieldDomain src R hF).Relation (ir.FieldHolds I src R.forms R.rs) :=
  fieldRelationOn src R R.rs R.claimOk (ir.fieldDomain src R hF).toClosed

/-- **The circuit proof of domain `d` under the circuits' correspondence** (`CircuitsEnforce`;
`fieldProofOn` at the tree domain's closed domain). -/
def fieldProof :
    DomainProof (ir.layout I) (ir.Valuation I) ((ir.domainOf I d).guard (ir.CircuitsEnforce I src)) :=
  fieldProofOn src R R.rs R.claimOk (ir.fieldDomain src R hF).toClosed

/-- **The masked reduction's soundness at the tree's level** (`fieldClaimSoundOn`). -/
noncomputable def fieldClaimSoundAt :
    (ir.fieldMaskedReduction src R.forms R.rs).Sound (ir.fieldDomain src R hF).path.level.view
      (ir.fieldRelation src R hF).sat (ir.fieldPart src R.forms R.rs).error :=
  fieldClaimSoundOn src R R.rs R.claimOk

/-- **The soundness of domain `d`'s opening test** (`TreeSpec.numbersSound` at the domain's
numbers). -/
noncomputable def FieldReady.openingSound : (ir.fieldDomain src R hF).cp.Sound :=
  (ir.fieldTreeOf src R).numbersSound R.numbers (ir.fieldMaskedReduction src R.forms R.rs) _ _
    (R.treeFree src hF)

/-- **The soundness of domain `d`'s circuit proof** (`RingSwitching.TreeFieldProof.sound`). -/
noncomputable def fieldSound : (ir.fieldProof src R hF).proof.Sound :=
  (ir.fieldDomain src R hF).sound (ir.fieldRelation src R hF) (R.openingSound src hF)
    (ir.fieldClaimSoundAt src R hF)

/-- **The plan's tree combines at most once per edge.** -/
theorem combinations_fieldTreeOf_le : (ir.fieldTreeOf src R).path.combinations ≤ R.rs.length := by
  change (PEdge.path _ 0 (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) _
      _).combinations ≤ _
  have h := combinations_path_le (ir.spareCell d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) 0
    (ir.fieldEdges d R.Pk R.rs (ir.ClaimPads d src R.forms R.Pk)) _ (claimReads R.rs)
  rwa [length_fieldEdges] at h

/-- **A tree at the realized edges `rs` combines at most once per edge.** -/
theorem combinations_treeOn_le (rs : List (REdge (I (ir.domainField d)) R.Pk))
    (hok : ir.ClaimOk rs) : (treeOn src R rs hok).path.combinations ≤ rs.length := by
  change (PEdge.path _ 0 (ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) _
      _).combinations ≤ _
  have h := combinations_path_le (ir.spareCell d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) 0
    (ir.fieldEdges d R.Pk rs (ir.ClaimPads d src R.forms R.Pk)) _ (claimReads rs)
  rwa [length_fieldEdges] at h

/-- **The charges of a domain's Frobenius response** on a field `K`, where the domain has it
(`frobB`): `1 / |K|` (`Frobenius.charges`); none otherwise. -/
noncomputable def frobChargesAt (K : Type) [Fintype K] : Bool → List (PartCharges ℝ≥0)
  | true => [Frobenius.charges K]
  | false => []

end

end GordieHowe.RealizedProgram
