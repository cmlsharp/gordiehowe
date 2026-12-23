-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.ProgramCheck
public import GordieHoweNative.Language.CircuitCheck
public import GordieHowe.Applications.FieldInterps.Registry
public import GordieHowe.Applications.FieldInterps.LinkOrder
public import GordieHowe.ProofSystem.Program.FieldTable
public import GordieHowe.ProofSystem.Program.ProgramFigures
public import GordieHowe.Language.RealizedProgram.MemberValues
public import GordieHowe.Foundations.ReedSolomon.JohnsonAgreement

@[expose] public section

/-!
# The conditions of a program

`CoreConditions d`: every fact about a program's data `d` that its proof system needs, one named
predicate per field; `ProgramConditions d` adds the facts of its honest strategy, figures,
frontend shapes, and optional source-role placement and coverage. Hand-written proofs learn about a program only from these conditions
and the small data (`d.fieldTable`, `d.figures`).

Every predicate and accessor that reads only the computational inputs (`RuntimeInputs`: the
program, the proof's parameters, the field table and the figures) is defined once, on those
inputs; at a program's data `d` it applies through its inputs (`d.TableausFit`). Only
the circuits' condition (`CircuitsOk`) reads a certificate.

`programOk_sound` gives the conditions that `ProgramData.programOkB` checks; the others are
proved per program in a module of their own (`GordieHowe/Language/ProgramCheck.lean`).

**Not certified.** The conditions that no theorem reads are not fields here and no check
certifies them: the messages' order (`MessagesMatch`), the exported reads (`ReadsSound`) and
degrees (`DegreesSound`), the type sources (`TypeSources`), the targets (`TargetsAdmit`), the pad
realizations (`PadRealized`), the eleven plan conditions of `Plan.Valid`, the structure records' key order (`Structure.keysOkB`), and the degree-zero and
closure annotations those checks read.

**Facts about earlier conditions.** The domains' checks (`FieldOkAt`) and the opening
certificates' fit (`TableausFit`) are stated at the opening certificates that the parameters' check
(`ParamsOk`) gives (`cert`: a Ligero tableau or evaluation numbers), and the figures (`FiguresOk`)
at the ready data the core conditions give. Each is stated for every proof of the earlier condition:
the proofs are proof-irrelevant, so
one proof at the program's conditions gives the statement at any.
-/

namespace GordieHowe

open RealizedProgram ReedSolomon.HiddenDerivative SPBCS SPBCS.Configurations QROM

/-! ## Tableaus -/

/-- **The Ligero numbers of a Johnson tableau.** -/
def JohnsonDesc.shape (j : JohnsonDesc) : Ligero.Relative.Shape where
  rate := j.rate
  nreq := j.nreq
  blockEnc := j.blockEnc
  nrep := j.nrep
  r := j.r
  rule := .ligero

/-- **A Johnson tableau's line certificate holds**: the weighted Johnson certificate at degree
`D = block − 1` on `N` points (`IsJohnsonWeightedCertificate`), `2 ≤ block ≤ agree ≤ N`,
`B ≤ 2 D + 1`, and the refined exceptional count within `exceptions`
(`RSCode.lineCertificate_of_weightedJohnson`). -/
structure JohnsonDesc.Ok (j : JohnsonDesc) : Prop where
  cert : IsJohnsonWeightedCertificate j.shape.N (j.shape.block - 1) j.agree j.m j.B j.H
  block_ge : 2 ≤ j.shape.block
  block_le : j.shape.block ≤ j.agree
  agree_le : j.agree ≤ j.shape.N
  B_le : j.B ≤ 2 * (j.shape.block - 1) + 1
  count_le : johnsonWeightedRefinedExceptionCount j.shape.N (j.shape.block - 1) j.agree j.B j.H ≤
    (j.exceptions : ℚ)

instance (n D A m B H : ℕ) : Decidable (IsJohnsonWeightedCertificate n D A m B H) := by
  unfold IsJohnsonWeightedCertificate; infer_instance

theorem JohnsonDesc.ok_iff (j : JohnsonDesc) : j.Ok ↔
    IsJohnsonWeightedCertificate j.shape.N (j.shape.block - 1) j.agree j.m j.B j.H ∧
      2 ≤ j.shape.block ∧ j.shape.block ≤ j.agree ∧ j.agree ≤ j.shape.N ∧
      j.B ≤ 2 * (j.shape.block - 1) + 1 ∧
      johnsonWeightedRefinedExceptionCount j.shape.N (j.shape.block - 1) j.agree j.B j.H ≤
        (j.exceptions : ℚ) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

instance (j : JohnsonDesc) : Decidable j.Ok := decidable_of_iff _ j.ok_iff.symm

/-- **The tableau of a Johnson descriptor**: its numbers, the mask test, and the line certificate
of the weighted Johnson certificate. -/
def JohnsonDesc.cert (j : JohnsonDesc) (h : j.Ok) : LigeroCert where
  Sh := j.shape
  agree := j.agree
  exceptions := j.exceptions
  line C hk := ⟨by rw [hk]; exact h.block_le,
    RSCode.lineCertificate_of_weightedJohnson C h.cert (by rw [hk]; have := h.block_ge; omega)
      (by have := h.block_ge; omega) (by have := h.block_ge; have := h.block_le; omega) h.agree_le
      h.B_le h.count_le⟩
  masking := .split

/-- **A tableau descriptor checks**: a library tableau always, a Johnson tableau by its line
certificate. -/
def TableauDesc.Ok : TableauDesc → Prop
  | .library _ => True
  | .johnson j => j.Ok

instance (t : TableauDesc) : Decidable t.Ok := by cases t <;> unfold TableauDesc.Ok <;> infer_instance

/-- **The tableau of a checked descriptor.** -/
def TableauDesc.cert : (t : TableauDesc) → t.Ok → LigeroCert
  | .library k, _ => k.cert
  | .johnson j, h => j.cert h

/-- **A Johnson tableau has its descriptor's numbers.** -/
theorem JohnsonDesc.cert_nums (j : JohnsonDesc) (h : j.Ok) : (j.cert h).nums = j.nums := rfl

/-- **The tableau of a checked descriptor has the descriptor's numbers.** -/
theorem TableauDesc.cert_nums : ∀ (t : TableauDesc) (h : t.Ok), (t.cert h).nums = t.nums
  | .library k, _ => k.cert_nums
  | .johnson j, h => j.cert_nums h

/-! ## The parameters -/

/-- **The opening parameters check**: a library tableau always, a Johnson tableau by its line
certificate (`JohnsonDesc.Ok`), the evaluation test's numbers by their validity
(`EvalNums.Valid`). -/
def OpeningParams.Ok : OpeningParams → Prop
  | .library _ => True
  | .johnson j => j.Ok
  | .eval n => n.Valid

instance (p : OpeningParams) : Decidable p.Ok := by
  cases p <;> unfold OpeningParams.Ok <;> infer_instance

/-- **A domain's parameters fit its declaration.** -/
structure DomainParams.Fits (x : RealizedProgram.DomainDecl) (p : DomainParams) : Prop where
  /-- The opening parameters are for the declared kind of opening test. -/
  kind : p.opening.kind = x.opening
  /-- The opening parameters check. -/
  opening : p.opening.Ok

instance (x : RealizedProgram.DomainDecl) (p : DomainParams) : Decidable (p.Fits x) :=
  decidable_of_iff (p.opening.kind = x.opening ∧ p.opening.Ok)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.kind, h.opening⟩⟩

/-- **The parameters fit the program.** -/
structure ParamsOk (ir : RealizedProgram) (prm : ProofParams) : Prop where
  /-- One entry per program domain, in order, each fitting its declaration. -/
  domains : List.Forall₂ (fun x p => DomainParams.Fits x p) ir.domains prm.domains
  /-- The hash is a known hash. -/
  hash : (Export.hashBytes prm.hash).isSome = true

instance (ir : RealizedProgram) (prm : ProofParams) : Decidable (ParamsOk ir prm) :=
  decidable_of_iff (List.Forall₂ (fun x p => DomainParams.Fits x p) ir.domains prm.domains ∧
      (Export.hashBytes prm.hash).isSome = true)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.domains, h.hash⟩⟩

/-- **The one check of the parameters record.** -/
def paramsOkB (ir : RealizedProgram) (prm : ProofParams) : Bool := decide (ParamsOk ir prm)

theorem paramsOkB_iff {ir : RealizedProgram} {prm : ProofParams} :
    paramsOkB ir prm = true ↔ ParamsOk ir prm := decide_eq_true_iff

/-- **Checked parameters have one entry per program domain.** -/
theorem ParamsOk.length {ir : RealizedProgram} {prm : ProofParams} (h : ParamsOk ir prm) :
    prm.domains.length = ir.domains.length :=
  h.domains.length_eq.symm

/-- **Checked parameters fit the program at domain `i`** (`DomainParams.Fits`). -/
theorem ParamsOk.fit {ir : RealizedProgram} {prm : ProofParams} (h : ParamsOk ir prm)
    (i : Fin ir.domains.length) :
    (prm.domains[(i : ℕ)]'(by rw [h.length]; exact i.2)).Fits ir.domains[(i : ℕ)] := by
  have hfit := (List.forall₂_iff_get.1 h.domains).2 i i.2 (by rw [h.length]; exact i.2)
  simpa only [List.get_eq_getElem] using hfit

namespace RuntimeInputs

variable (r : RuntimeInputs)

/-! ## The named conditions on the computational inputs -/

/-- **A domain's tableau descriptor checks** (`TableauDesc.Ok`), at checked parameters. -/
theorem tableauDesc_ok {r : RuntimeInputs} (h : ParamsOk r.program r.params) {i : ℕ}
    {D : TableauDesc} (hD : r.tableauDesc? i = some D) : D.Ok := by
  unfold RuntimeInputs.tableauDesc? at hD
  cases hp : r.params.domains[i]? with
  | none => rw [hp] at hD; cases hD
  | some p =>
    rw [hp, Option.bind_some] at hD
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    have hfit := (List.forall₂_iff_get.1 h.domains).2 i (h.domains.length_eq ▸ hi) hi
    simp only [List.get_eq_getElem] at hfit
    have ho := hfit.opening
    rcases hq : r.params.domains[i].opening with k | j | e <;> rw [hq] at hD ho
    · cases hD
      exact trivial
    · cases hD
      exact ho
    · cases hD

/-- **Domain `i`'s opening certificate**, at checked parameters: the certificate of the Ligero
tableau the parameters name (`TableauDesc.cert`), or the evaluation numbers they state. -/
def cert (h : ParamsOk r.program r.params) (i : Fin r.program.domains.length) : OpeningCert :=
  match ho : (r.params.domains[(i : ℕ)]'(by rw [h.length]; exact i.2)).opening with
  | .library k => .ligero (TableauDesc.cert (.library k) trivial)
  | .johnson j => .ligero (TableauDesc.cert (.johnson j) (by
      have hok := (h.fit i).opening
      rw [ho] at hok
      exact hok))
  | .eval n => .eval n

/-- **The certificate's figures are the parameters' opening figures** (`RuntimeInputs.openingFig`):
a Ligero certificate's numbers are its descriptor's (`TableauDesc.cert_nums`), the evaluation
numbers are the parameters'. -/
theorem cert_fig {r : RuntimeInputs} (h : ParamsOk r.program r.params)
    (i : Fin r.program.domains.length) : (r.cert h i).fig = r.openingFig i := by
  have hi' : (i : ℕ) < r.params.domains.length := by rw [h.length]; exact i.2
  unfold cert RuntimeInputs.openingFig
  rw [List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
  split
  · rename_i k ho
    try simp only [ho]
    exact congrArg FigCheck.OpeningFig.ligero (TableauDesc.cert_nums _ _)
  · rename_i j ho
    try simp only [ho]
    exact congrArg FigCheck.OpeningFig.ligero (TableauDesc.cert_nums _ _)
  · rename_i n ho
    try simp only [ho]
    rfl

/-- **At a tableau descriptor the certificate is a Ligero certificate** with the descriptor's
numbers (`TableauDesc.cert_nums`). -/
theorem cert_ligero {r : RuntimeInputs} (h : ParamsOk r.program r.params)
    (i : Fin r.program.domains.length) {D : TableauDesc} (hD : r.tableauDesc? i = some D) :
    ∃ l : LigeroCert, r.cert h i = .ligero l ∧ l.nums = D.nums := by
  have hi' : (i : ℕ) < r.params.domains.length := by rw [h.length]; exact i.2
  unfold RuntimeInputs.tableauDesc? at hD
  rw [List.getElem?_eq_getElem hi', Option.bind_some] at hD
  unfold cert
  split
  · rename_i k ho
    rw [ho] at hD
    cases hD
    exact ⟨_, rfl, TableauDesc.cert_nums _ _⟩
  · rename_i j ho
    rw [ho] at hD
    cases hD
    exact ⟨_, rfl, TableauDesc.cert_nums _ _⟩
  · rename_i n ho
    rw [ho] at hD
    cases hD

/-- **Without a tableau descriptor the certificate is the evaluation numbers the parameters
state.** -/
theorem cert_eval {r : RuntimeInputs} (h : ParamsOk r.program r.params)
    (i : Fin r.program.domains.length) (hD : r.tableauDesc? i = none) :
    ∃ n, r.cert h i = .eval n ∧ (r.params.domains[(i : ℕ)]?).map (·.opening) = some (.eval n) := by
  have hi' : (i : ℕ) < r.params.domains.length := by rw [h.length]; exact i.2
  unfold RuntimeInputs.tableauDesc? at hD
  rw [List.getElem?_eq_getElem hi', Option.bind_some] at hD
  unfold cert
  split
  · rename_i k ho
    rw [ho] at hD
    cases hD
  · rename_i j ho
    rw [ho] at hD
    cases hD
  · rename_i n ho
    exact ⟨n, rfl, by rw [List.getElem?_eq_getElem hi', Option.map_some, ho]⟩

/-- **A domain with a tableau descriptor is declared with Ligero**, at checked parameters
(`DomainParams.Fits.kind`). -/
theorem opening_of_tableauDesc {r : RuntimeInputs} (h : ParamsOk r.program r.params)
    (i : Fin r.program.domains.length) {D : TableauDesc} (hD : r.tableauDesc? i = some D) :
    r.program.domains[(i : ℕ)].opening = .ligero := by
  have hi' : (i : ℕ) < r.params.domains.length := by rw [h.length]; exact i.2
  have hk := (h.fit i).kind
  unfold RuntimeInputs.tableauDesc? at hD
  rw [List.getElem?_eq_getElem hi', Option.bind_some] at hD
  rcases hq : (r.params.domains[(i : ℕ)]'hi').opening with k | j | e <;> rw [hq] at hD hk
  · exact hk.symm
  · exact hk.symm
  · cases hD

/-- **The program's interpretation**: the registry's, at its field table. -/
@[reducible] def interp : Interp := r.fieldTable.interp.interp

/-- **A field's packing facts have the program's characteristic** at an interpretation that
follows the registry (`FieldInterp.Packing.ringChar_eq`). -/
theorem _root_.GordieHowe.RealizedProgram.Interp.Registered.packing_p {I : Interp}
    {ir : RealizedProgram}
    (hr : I.Registered ir) {f : ℕ} (hf : f < ir.fields.length) (Pk : (I f).Packing) :
    Pk.p = (ir.field f).characteristic :=
  Pk.ringChar_eq.symm.trans ((hr.ringChar f hf).trans (hr.characteristic f hf))

/-- **Domain `i`'s checks** (`RealizedProgram.fieldOkB`): its packing facts, the registry's, and
its opening certificate (`cert`), at every proof that the parameters check, at an interpretation
that follows the registry (`Interp.Registered`, which gives the packing facts' characteristic) and
a well-formed program. -/
def FieldOkAt (i : Fin r.program.domains.length) : Prop :=
  ∀ h : ParamsOk r.program r.params, r.interp.Registered r.program → r.program.WellFormed →
    r.program.fieldOkB (I := r.interp) i r.params
      (r.fieldTable.fieldPacking (r.program.domainField i)) (r.cert h i) = true

/-- **Every domain's checks** hold at its opening certificate. -/
structure FieldsOk : Prop where
  /-- Every domain's checks. -/
  checks : ∀ i, r.FieldOkAt i

/-- **The field table is the program's** (`RealizedProgram.FieldTable`): its domain fields and
circuit domains. -/
def FieldTableOk : Prop :=
  r.program.FieldTable r.fieldTable.domainFields.length r.fieldTable.domainField
    r.fieldTable.circuitDomains.length r.fieldTable.circuitDomain

/-- **No field-form `mod_q`**, when the field table says so. -/
def NoFieldForm : Prop :=
  r.fieldTable.noFieldForm = true →
    ∀ p < r.program.predicates.length, r.program.isFieldForm p = false

/-- **Every domain's checks at its field's packing descriptor** (`RealizedProgram.fieldOkBD`), the
part `ProgramData.fieldsB`. -/
def FieldDescsOk : Prop :=
  ∀ i < r.fieldTable.domainFields.length, r.program.fieldOkBD i r.params (r.packingDesc i) = true

/-- **The packing descriptors are the registry's packing facts** at their queries
(`FieldInterp.Packing.desc`), at every domain of the field table. -/
def PackingsOk : Prop :=
  ∀ i < r.fieldTable.domainFields.length,
    (r.fieldTable.fieldPacking (r.fieldTable.domainField i)).desc (r.packingDesc i) =
      r.packingDesc i

instance : Decidable r.PackingsOk := by unfold PackingsOk; infer_instance

/-- **The packing descriptors are their keys' shape descriptors** (`FieldKey.shapeDesc`), at every
domain of the field table: the part of `PackingsOk` that reads no basis check. -/
def PackingsShapeOk : Prop :=
  ∀ i < r.fieldTable.domainFields.length,
    (r.fieldTable.interp.key (r.fieldTable.domainField i)).shapeDesc (r.packingDesc i) =
      r.packingDesc i

instance : Decidable r.PackingsShapeOk := by unfold PackingsShapeOk; infer_instance

/-- **The packing descriptors are the registry's packing facts**, from their shapes
(`PackingsShapeOk`) and the exported bases' checks (`FieldTable.edgeBasesB`). -/
theorem PackingsOk.of_shape {r : RuntimeInputs} (hB : r.fieldTable.edgeBasesB = true)
    (hs : r.PackingsShapeOk) : r.PackingsOk := fun i hi =>
  (r.fieldTable.desc_eq_shapeDesc hB _).trans (hs i hi)

/-- **Every domain's opening certificate fits its field and is the parameters' opening**: it fits
the domain's declared opening test at its field (`openingFitB`) and is the parameters' opening at
the domain (`OpeningCert.matchesB`), at every proof that the parameters check. -/
def TableausFit : Prop :=
  ∀ h : ParamsOk r.program r.params, ∀ i : Fin r.program.domains.length,
    (i : ℕ) < r.fieldTable.domainFields.length →
      r.program.openingFitB i (r.cert h i)
          (r.fieldTable.fieldPacking (r.fieldTable.domainField i)).q = true ∧
        (r.cert h i).matchesB r.params i = true

/-- **Every domain's tableau descriptor fits**, the part `ProgramData.tableausB`: a descriptor `t`
fits its field's packing descriptor (`tableauFitB`) and is the parameters' opening at the domain
(`ProofParams.openingMatchesB`); without a descriptor, the parameters state the evaluation test at
numbers `n`, the program declares the evaluation test, and `n` fits the packing descriptor's point
domain. -/
def TableauDescsFit : Prop :=
  ∀ i < r.fieldTable.domainFields.length,
    (∀ t, r.tableauDesc? i = some t →
      tableauFitB t.nums (r.packingDesc i).q = true ∧ r.params.openingMatchesB i t.nums = true) ∧
    (r.tableauDesc? i = none → ∃ n, (r.params.domains[i]?).map (·.opening) = some (.eval n) ∧
      (r.program.domains[i]?).map (·.opening) = some .eval ∧ n.validB = true ∧
        n.blockEnc ≤ (r.packingDesc i).q)

/-- **Every domain's opening certificate fits its field and is the parameters' opening**, from the
fit at the descriptors (`TableauDescsFit`) and the descriptors' match with the registry's packing
facts (`PackingsOk`): at a tableau descriptor the tableau's tests read only its numbers
(`LigeroCert.validB_eq_nums`), the descriptor's (`cert_ligero`); without one the evaluation
numbers (`cert_eval`); the descriptor's domain size is the field's. -/
theorem TableausFit.of_descs {r : RuntimeInputs} (hp : r.PackingsOk) (ht : r.TableauDescsFit) :
    r.TableausFit := by
  intro h i hi
  have hq : (r.fieldTable.fieldPacking (r.fieldTable.domainField i)).q = (r.packingDesc i).q :=
    congrArg PackingDesc.q (hp i hi)
  cases hD : r.tableauDesc? i with
  | some D =>
    obtain ⟨hfit, hm⟩ := (ht i hi).1 D hD
    obtain ⟨l, hl, hn⟩ := cert_ligero h i hD
    simp only [tableauFitB] at hfit
    rw [hl, openingFitB_ligero i.2 (opening_of_tableauDesc h i hD), OpeningCert.matchesB_ligero, hn,
      LigeroCert.validB_eq_nums, hn, hq]
    exact ⟨hfit, hm⟩
  | none =>
    obtain ⟨n, hpn, hx, hv, hle⟩ := (ht i hi).2 hD
    obtain ⟨n', hc, hpn'⟩ := cert_eval h i hD
    rw [hpn, Option.some.injEq, OpeningParams.eval.injEq] at hpn'
    subst hpn'
    rw [hc]
    rw [List.getElem?_eq_getElem i.2, Option.map_some, Option.some.injEq] at hx
    refine ⟨?_, ?_⟩
    · unfold RealizedProgram.openingFitB
      rw [List.getElem?_eq_getElem i.2]
      simp only [OpeningCert.fitB, hx, hv, hq, hle, beq_self_eq_true, decide_true, Bool.and_self]
    · simp only [OpeningCert.matchesB, hpn, beq_self_eq_true]

/-- **Every domain's checks**, from the part at the packing descriptors (`FieldDescsOk`), the
descriptors' match with the registry's packing facts (`PackingsOk`) and the opening certificates'
fit (`TableausFit`), at the field table (`RealizedProgram.fieldOkB_of_desc`). -/
theorem FieldsOk.of_descs {r : RuntimeInputs} (hft : r.FieldTableOk) (hd : r.FieldDescsOk)
    (hp : r.PackingsOk) (hf : r.TableausFit) : r.FieldsOk := by
  have hlen := hft.domains_length
  refine ⟨fun i h hr hw => ?_⟩
  have hi : (i : ℕ) < r.fieldTable.domainFields.length := hlen ▸ i.2
  have heq : r.program.domainField i = r.fieldTable.domainField i := hft.domainField_eq i hi
  obtain ⟨hv, hm⟩ := hf h i hi
  apply fieldOkB_of_desc (D := r.packingDesc i)
  · rw [heq]
    exact hp i hi
  · exact hd i hi
  · rw [heq]
    exact hv
  · exact hm
  · exact hr.packing_p (domainField_lt hw i.2) _

/-- **The completion certificate checks** (`RealizedProgram.completionB`) at the completion
inputs `c`. -/
def CompletionOk (c : CompletionInputs) : Prop :=
  r.program.completionB (primeNodesOf r.params r.program) c.nodes c.records c.gens c.cderivs = true

/-- **The honest roles check** (`RealizedProgram.honestRolesB`) at the completion inputs `c`. -/
def RolesOk (c : CompletionInputs) : Prop := r.program.honestRolesB c.nodes c.records = true

instance (c : CompletionInputs) : Decidable (r.RolesOk c) := by unfold RolesOk; infer_instance

instance (c : CompletionInputs) : Decidable (r.CompletionOk c) := by
  unfold CompletionOk; infer_instance

/-! ## The ready data and the figures -/

/-- **The facts the ready data reads**: well-formedness, the parameters, the interpretation
following the registry, every domain's checks and the absence of links. -/
structure ReadyFacts : Prop where
  /-- Well-formedness. -/
  wellFormed : r.program.WellFormed
  /-- The parameters. -/
  params : ParamsOk r.program r.params
  /-- The interpretation follows the registry. -/
  registered : r.interp.Registered r.program
  /-- Every domain's checks. -/
  fields : r.FieldsOk
  /-- The program has no link in the exponent. -/
  noLinks : r.program.linkSites = []

/-- **The codec of domain `i`'s field.** -/
def cod (i : Fin r.program.domains.length) :
    FieldCodec (r.interp (r.program.domainField i)) :=
  r.fieldTable.interp.codec _

/-- **The ready data of every domain**: the registry's packing facts, the opening certificate, the
field's codecs, the domain's checks and well-formedness. -/
def ready (h : r.ReadyFacts) (i : Fin r.program.domains.length) :
    r.program.FieldReady r.interp i r.params :=
  ⟨r.fieldTable.fieldPacking (r.program.domainField i), r.cert h.params i, r.cod i,
    h.fields.checks i h.params h.registered h.wellFormed, h.wellFormed, h.noLinks⟩

/-- **The bytes of the fields' elements.** -/
def fieldBytes : FieldBytesOf r.interp := r.fieldTable.interp.bytes

/-- **The readers of the fields' elements.** -/
def fieldReader (f : ℕ) : SPBCS.CReader (r.interp f).K :=
  r.fieldTable.interp.reader f

/-- **The largest load of a challenge** (`RealizedProgram.stdChalLoad`). -/
def chalLoadMax : Load :=
  r.program.stdChalLoad fun f => (r.fieldReader f).load

/-- **The readers' check** (`RealizedProgram.ReadersOk` at the fields' sizes). -/
def ReadersOk : Prop :=
  r.program.ReadersOk (fun f => (r.fieldReader f).load) r.interp.specCard

instance : Decidable r.ReadersOk := by unfold ReadersOk; infer_instance

/-- **The readers of the challenges' values** (`RealizedProgram.stdReaders`). -/
def samplerReaders (hr : r.ReadersOk) : SamplerReaders r.interp r.program :=
  stdReaders r.fieldReader r.fieldTable.interp.card hr

/-- Domain `i`'s largest array. -/
def maxArray (i : Fin r.program.domains.length) : ℕ := nthOr r.choices.maxArray i

/-- Domain `i`'s largest challenge read. -/
def maxRead (i : Fin r.program.domains.length) : ℕ := nthOr r.choices.maxRead i

/-- Domain `i`'s reads besides its first combination. -/
def restRead (i : Fin r.program.domains.length) : ℕ := nthOr r.choices.restRead i

/-- **The branch names**: each domain's field name, by the field table. -/
def branchName (i : Fin r.program.domains.length) : List Byte :=
  SPBCS.Configurations.asciiBytes (r.fieldTable.interp.key (r.fieldTable.domainField i)).name

/-- **The domains' size bounds** (`RealizedProgram.FitsOk`). -/
def FitsOk (h : r.ReadyFacts) : Prop :=
  ∀ i, RealizedProgram.FitsOk (r.ready h i) (r.cod i).fb (r.maxArray i) (r.maxRead i)

instance (h : r.ReadyFacts) : Decidable (r.FitsOk h) := by
  unfold FitsOk; infer_instance

/-- **The numbers of the domains** (`RealizedProgram.ForkNumbers`). -/
def numbers (h : r.ReadyFacts) (hf : r.FitsOk h) :
    ForkNumbers (r.ready h) where
  Mx := r.maxArray
  Lmax := r.maxRead
  ok := hf
  grants i := r.choices.grants.getD i {}

/-- **The transcript's largest grant** (`ProofSystem.fieldForkGrant`): the domains' joins',
opening tests', Frobenius responses' and branches' grants at the choices' stream grants, and the
challenges' readers'. -/
def grantMax (h : r.ReadyFacts) (hf : r.FitsOk h) (hr : r.ReadersOk) : ℕ :=
  ProofSystem.fieldForkGrant (r.ready h) (r.numbers h hf).grants
    (r.program.appReaders (r.samplerReaders hr) (fun _ => r.chalLoadMax)
      (chalLoad_stdReaders_le_std r.fieldReader r.fieldTable.interp.card hr))

/-- **The figures' facts at the ready data**: the readers, the size bounds, the messages' bound,
the figures' check (`ProgramFigures.Check`), the loads on the default stream and no doubled source
challenge, each when the figures say so, and the figures' seal form the program's. -/
structure FiguresFacts (h : r.ReadyFacts) : Prop where
  /-- The readers' check. -/
  readers : r.ReadersOk
  /-- The size bounds. -/
  fits : r.FitsOk h
  /-- The messages' bound. -/
  msg : ∀ k, r.program.msgB r.fieldBytes k ≤ 2 ^ 20
  /-- The figures' check. -/
  check : r.figs.Check (r.numbers h fits) r.sourceErrors
    (r.samplerReaders readers) r.chalLoadMax
    (chalLoad_stdReaders_le_std r.fieldReader r.fieldTable.interp.card readers)
    r.restRead (r.grantMax h fits readers)
  /-- The loads on the default stream, when the figures' default-stream decision says so. -/
  loads : r.figs.defaultLoads = true → r.figs.DefaultLoadsOk (r.numbers h fits)
  /-- No doubled source challenge, when the figures say so. -/
  sources : r.figs.doubledSources = false → r.program.NoDoubledSource
  /-- The figures' seal form is the program's. -/
  sealing : r.figs.sealing = r.program.sealing

end RuntimeInputs

namespace ProgramData

variable (d : ProgramData)

/-- **Every circuit's certificate checks** (`RealizedProgram.circuitCertB`), at its field's code
arithmetic, and its data's characteristic is its field's. -/
def CircuitsOk : Prop :=
  ∀ c < d.program.circuits.length,
    d.program.circuitCertB c (d.circuitCode c) (d.circuitData c) = true ∧
      (d.circuitData c).chr = (d.interp (d.fieldTable.circuitField c)).spec.characteristic

/-- The GKR part is exactly the existing circuit condition, at the selected field interpretation. -/
theorem gkrPartB_iff : d.gkrPartB = true ↔ d.CircuitsOk := by
  simp only [gkrPartB_eq, CircuitsOk, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq, RuntimeInputs.interp, InterpDesc.spec_eq,
    ← circuitCertB_eq_compiled]

end ProgramData

/-! ## The conditions -/

/-- **Everything the proof system needs about a program** (module docstring). The checks the
module docstring lists as not certified are not here. -/
structure CoreConditions (d : ProgramData) : Prop where
  /-- Well-formedness. -/
  wellFormed : d.program.WellFormed
  /-- The challenge order. -/
  order : d.program.ChallengeOrder
  /-- The pad order. -/
  pads : d.program.PadOrderValid
  /-- The realization's derivations. -/
  derivable : d.program.Derivable (primeNodesOf d.params d.program) (d.program.declaredRanges ++ [])
  /-- The cells checks. -/
  cells : d.program.CellsValid
  /-- The source part. -/
  source : d.program.SourceValid
  /-- Every domain's constraints read only its domain. -/
  locality : d.program.Local (treeNodesOf d.params d.program)
  /-- The program has no link in the exponent (decided per program; a linked program's proof
  system carries the link's own proof, design note F1). -/
  noLinks : d.program.linkSites = []
  /-- The interpretation's model. -/
  model : d.interp.Model d.params d.program []
  /-- The parameters fit the program. -/
  params : ParamsOk d.program d.params
  /-- Every domain's checks. -/
  fields : d.FieldsOk
  /-- The table selections (`RealizedProgram.selectionsB`): every certificate's gadget facts, which
  the frontends' table selections read (`RealizedProgram.TableSelect.ofSelections`). -/
  selections : d.program.selectionsB d.selections = true
  /-- Every circuit's certificate. -/
  circuits : d.CircuitsOk
  /-- The field table. -/
  fieldTable : d.FieldTableOk

/-- **The facts the ready data reads**, from the core conditions. -/
theorem CoreConditions.readyFacts {d : ProgramData} (h : CoreConditions d) : d.ReadyFacts :=
  ⟨h.wellFormed, h.params, h.model.registered, h.fields, h.noLinks⟩

/-- **The figures' facts** (`RuntimeInputs.FiguresFacts`), at every proof of the core
conditions. -/
def ProgramData.FiguresOk (d : ProgramData) : Prop :=
  ∀ h : CoreConditions d, d.FiguresFacts h.readyFacts

/-- **Everything a configuration needs about a program** (module docstring). -/
structure ProgramConditions (d : ProgramData) : Prop extends CoreConditions d where
  /-- The completion certificate. -/
  completion : d.CompletionOk d.completion
  /-- The honest roles. -/
  roles : d.RolesOk d.completion
  /-- No field-form `mod_q`, when the field table says so. -/
  noFieldForm : d.NoFieldForm
  /-- The figures. -/
  figures : d.FiguresOk
  /-- The shapes the frontends read. -/
  shapes : ShapesHold d.program d.shapes
  /-- Checked placement and coverage of the optional source-role table. -/
  sourceRoles : SourceRolesPartOk d.program d.sourceRoles

/-! ## Soundness of the check -/

/-- **The conditions `programOkB` checks**: well-formedness, the links in the exponent, the
challenge and pad orders, the derivations, the cells, the source part, locality, every domain's checks at its packing descriptor,
every domain's tableau at its descriptor's numbers, the table selections, the absence of
field-form `mod_q` where the field table states it, the completion certificate, the honest roles, the shapes,
the figures (present and checked at `withFigures`, absent otherwise), the optional source roles,
the GKR part and the opaque-function set. Applications transport the checked figures to
`FiguresOk` with the packing descriptors. -/
structure CheckedConditions (d : ProgramData) (withFigures : Bool) : Prop where
  wellFormed : d.program.WellFormed
  /-- The links in the exponent are well formed at the field table's keys. -/
  links : d.program.LinkWellFormed d.fieldTable.interp.key
  order : d.program.ChallengeOrder
  pads : d.program.PadOrderValid
  derivable : d.program.Derivable (primeNodesOf d.params d.program) (d.program.declaredRanges ++ [])
  cells : d.program.CellsValid
  source : d.program.SourceValid
  locality : d.program.Local (treeNodesOf d.params d.program)
  fieldDescs : d.FieldDescsOk
  tableaus : d.TableauDescsFit
  selections : d.program.selectionsB d.selections = true
  completion : d.CompletionOk d.completion
  roles : d.RolesOk d.completion
  noFieldForm : d.NoFieldForm
  shapes : ShapesHold d.program d.shapes
  figures : d.figuresPartB withFigures = true
  /-- Checked placement and coverage of the optional source-role table. -/
  sourceRoles : SourceRolesPartOk d.program d.sourceRoles
  circuits : d.CircuitsOk
  /-- The parameters name the field table's opaque-function set. -/
  opaqueSet : d.params.opaqueSet = d.fieldTable.interp.opaque
  /-- The field table's opaque-function set is `none` exactly when no opaque value takes an
  argument: `none` reads such a value as the constant `0`. -/
  opaqueFree : d.fieldTable.interp.opaque = .none ↔ d.opaqueFreeB = true

/-- **A domain's tableau check, as statements** (`ProgramData.tableauFitAtB`). -/
theorem ProgramData.tableauFitAt_sound {d : ProgramData} {i : ℕ}
    (h : d.tableauFitAtB i = true) :
    (∀ t, d.tableauDesc? i = some t →
      tableauFitB t.nums (d.packingDesc i).q = true ∧ d.params.openingMatchesB i t.nums = true) ∧
    (d.tableauDesc? i = none → ∃ n, (d.params.domains[i]?).map (·.opening) = some (.eval n) ∧
      (d.program.domains[i]?).map (·.opening) = some .eval ∧ n.validB = true ∧
        n.blockEnc ≤ (d.packingDesc i).q) := by
  unfold ProgramData.tableauFitAtB at h
  constructor
  · intro t ht
    simpa only [ht, Bool.and_eq_true] using h
  · intro hn
    simp only [hn] at h
    split at h
    · rename_i x n hx hpn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨n, hpn, by rw [hx, Option.map_some, h.1.1], h.1.2, h.2⟩
    · cases h

/-- **The check of a program is sound** (`ProgramData.programOkB`), each part by its checker's
soundness lemma. -/
theorem programOk_sound (d : ProgramData) {withFigures : Bool}
    (hall : d.programOkB withFigures = true) : CheckedConditions d withFigures :=
  have h : (d.coreOkB && d.completeB && d.shapesB && d.figuresPartB withFigures &&
      d.sourceRolesB && d.gkrPartB) = true := and_left hall
  have hparts : (d.coreOkB && d.completeB && d.shapesB && d.figuresPartB withFigures) = true :=
    and_left (and_left h)
  have hcc : (d.coreOkB && d.completeB) = true := and_left (and_left hparts)
  have hcore : d.coreOkB = true := and_left hcc
  have hv : d.validB = true := and_left (and_left hcore)
  have hr : d.realizationB = true := and_right (and_left hcore)
  have hf : (d.cellsB && d.sourceB && d.localityB && d.fieldsB && d.tableausB &&
      d.selectionsPartB) = true := and_right (and_right hcore)
  have hann : d.exprAnnB = true := and_left hr
  have hder : d.derivsB = true := and_right hr
  have hw : d.wellFormedB = true := and_left (and_left hv)
  have hcomp : d.completeB = true := and_right hcc
  have hwf : d.program.WellFormed :=
    wellFormed_of_ann_members hann d.records (and_left (and_left hw)) (and_right (and_left hw))
  have hcslft : (d.cellsB && d.sourceB && d.localityB && d.fieldsB && d.tableausB) = true :=
    and_left hf
  have hcslf : (d.cellsB && d.sourceB && d.localityB && d.fieldsB) = true := and_left hcslft
  have hcsl : (d.cellsB && d.sourceB && d.localityB) = true := and_left hcslf
  have hcs : d.cellsB = true := and_left (and_left hcsl)
  have hsrc : d.sourceB = true := and_right (and_left hcsl)
  have hloc : d.localityB = true := and_right hcsl
  { wellFormed := hwf
    links := (linksB_iff _ _).1 (and_right hw)
    order := (orderB_iff _).1 (and_right (and_left hv))
    pads := (padsB_iff _).1 (and_right hv)
    derivable := ⟨d.hints.derivs, derivationsValid_of_derivsB hwf hder⟩
    cells := cellsValid_of_placementB hcs
    source := .of_sourceChecksB hwf hsrc
    locality := Local.of_localWithB hwf (chalNode_eq_chalOf (and_left hloc)) (and_right hloc)
    fieldDescs := fun i hi => by
      have h := (allIdx_iff _ _ 0).1 (and_right hcslf) i hi
      rwa [Nat.zero_add] at h
    tableaus := fun i hi => by
      have h := (allIdx_iff _ _ 0).1 (and_right hcslft) i hi
      rw [Nat.zero_add] at h
      exact ProgramData.tableauFitAt_sound h
    selections := and_right hf
    completion := and_left (and_left hcomp)
    roles := and_right (and_left hcomp)
    noFieldForm := fun hnf => by
      have h := and_right hcomp
      rw [ProgramData.noFieldFormB, hnf] at h
      exact isFieldForm_eq_false_of_all h
    shapes := shapes_sound (and_right (and_left hparts))
    figures := and_right hparts
    sourceRoles := sourceRolesPart_sound (and_right (and_left h))
    circuits := (d.gkrPartB_iff).1 (and_right h)
    opaqueSet := (d.opaqueSetB_iff.1 (and_right hall)).1
    opaqueFree := (d.opaqueSetB_iff.1 (and_right hall)).2 }

end GordieHowe
