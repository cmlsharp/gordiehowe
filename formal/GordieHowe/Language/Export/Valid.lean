-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Export
public import GordieHoweNative.Language.Export.Valid
public import GordieHoweNative.Language.RealizedProgram.Valid
public import GordieHowe.ProofSystem.Ligero.RelativeLayout
public import GordieHowe.ProofSystem.Ligero.MaskRow.Layout
public import GordieHowe.ProofSystem.Program.Transcript.Format

@[expose] public section

/-!
# GordieHowe: plan validity

`Plan.Valid P` is the plan-level validity of a compiled plan (`GordieHowe.RealizedProgram.Export.Plan`):
decidable conditions on the plan's data, each a predicate of its own. No proof step of the
plan-level theorem (`thm:backend`) reads them, so the program checks
(`GordieHowe.ProgramData.programOkB`) do not certify them. The proofs consume the following
conditions:

* the program's well-formedness, challenge order and pad order (`valid.wellFormed`, `valid.order`
  and `valid.pads`, fields of `GordieHowe.RealizedProgram.Valid`);
* the realization's valid derivations (`GordieHowe.RealizedProgram.Derivable`), with the
  validity of each table (`GordieHowe.RealizedProgram.TableOk`);
* the checks of each domain (`GordieHowe.RealizedProgram.fieldOkB`): its packing edges and tree, placements,
  views, circuit inputs, batches and quadratic triples, and its Ligero certificate;
* the layout facts of each domain's Ligero tableau (`L.valid`, `Ligero.Relative.Shape.Valid`).

The conditions at `Plan.schemaVersion = 3`:

* `Plan.PackingAdmissible`: every domain's packing tree is admissible;
* `Plan.FieldsDecode`: every field decodes to a field of the registry `fieldRegistry`;
* `Plan.LookupsFit`: the lookup groups fit their domain's characteristic;
* `Plan.NoWrapHolds`: the no-wrap conditions of the certify conditions, the MAC equalities, the
  modular equalities and the filtered permutations;
* `Plan.LigeroShapesValid`: each domain's Ligero numbers satisfy the layout facts;
* `Plan.TranscriptFits`: the extended Fiat–Shamir points follow the stream rule and the
  transcript's sizes fit the setting's bounds;
* `Plan.MessageSpacesValid`: every late message's spaces are nodes of its domain's tree;
* `Plan.DomainNamesDistinct`, `Plan.RequestNamesDistinct`: the domain names and the request names
  are distinct, so a lookup by name returns the entry of that name (`Plan.domain_of_mem`,
  `Plan.request_of_mem`);
* `Plan.DomainNamesPresent`: every domain name the conditions resolve is a domain's;
* `Plan.MACNamesDistinct`: the MAC names are distinct and each names at most one modular equality.

The name conditions have one test, `Plan.namesOkB` (`Plan.namesOkB_iff`).

`GordieHowe.RealizedProgram.ChallengeOrder`, `GordieHowe.RealizedProgram.PadOrderValid`, `GordieHowe.RealizedProgram.TypeSources` and
`GordieHowe.RealizedProgram.TargetsAdmit` read the value table and the predicates of the realized program (`GordieHowe.RealizedProgram`,
`GordieHowe/Language/RealizedProgram/Valid.lean`, combined with this file's conditions in `GordieHowe.RealizedProgram.Valid`). No
condition bounds the challenges' degrees: the frontend's lowerings read the exported per-predicate
degrees.

**Data the plan does not carry**, so the conditions above cannot check it:
* for `Plan.LigeroShapesValid`: the line certificate's agreement threshold `A`, exceptional count
  `B` and Johnson certificate `(m, B_j, H)`, and the profile's target error, which the column bound
  reads (`GordieHowe/Applications/Shared/Tableaux.lean`, e.g. `gold4K512Line`, `gold4K512Agree`);
  the evaluation-point domain size `q` (the registry supplies it per field);
* for `Plan.TranscriptFits`: the round count of the circuit proofs
  (`GordieHowe.SPBCS.ProofSystemTranscript.Bounds.n_le`, `≤ 20795`), which needs the GKR circuits' round structure; the
  skip phase's index bits;
* the MAC's reduction taps: the plan exports the MAC's `convMax` itself, and no condition
  recomputes it with `Conv.convMax`.
-/

namespace GordieHowe.RealizedProgram.Export

/-! ## Lookups by name -/

/-- **The characteristic floor of a domain**: `characteristicFloor`, or the characteristic when the
exporter writes `0`. No condition checks the exported value against the characteristic: the
conditions that read the floor trust it. The C++ exporter writes the characteristic `p`. -/
def Domain.floor (d : Domain) : Nat :=
  if d.characteristicFloor = 0 then d.field.characteristic else d.characteristicFloor

/-- The characteristic of the field of domain `name`; `none` when there is no such domain, and
every condition that reads it is then false. -/
def Plan.charOf (P : Plan) (name : String) : Option Nat :=
  (P.domain name).map (·.field.characteristic)

/-- The characteristic floor of domain `name`; `none` when there is no such domain, and every
condition that reads it is then false. -/
def Plan.floorOf (P : Plan) (name : String) : Option Nat := (P.domain name).map Domain.floor

/-- The established bound of the range request named `name`. -/
def Plan.bound? (P : Plan) (name : String) : Option Nat :=
  (P.request name).map (·.realization.bound)

/-- **The names `l` are distinct** exactly when their test passes. -/
theorem namesDistinctB_iff : ∀ l : List String, namesDistinctB l = true ↔ l.Nodup
  | [] => by simp [namesDistinctB]
  | a :: l => by simp [namesDistinctB, namesDistinctB_iff l, List.nodup_cons]

/-- **A lookup by a name that occurs once** returns the entry of that name: in a list whose names
`f` are distinct, the first entry named `f a` is `a`. -/
theorem find?_name_of_nodup {α : Type} (f : α → String) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a : α}, a ∈ l →
      l.find? (fun x => decide (f x = f a)) = some a
  | [], _, _, ha => by simp at ha
  | b :: l, hn, a, ha => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha
    · simp
    · have hne : f b ≠ f a := fun he => hn.1 (he ▸ List.mem_map_of_mem ha)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact find?_name_of_nodup f hn.2 ha

/-- **The domain names are distinct.** -/
def Plan.DomainNamesDistinct (P : Plan) : Prop := (P.domains.map (·.name)).Nodup

theorem Plan.domainNamesDistinctB_iff (P : Plan) :
    P.domainNamesDistinctB = true ↔ P.DomainNamesDistinct :=
  namesDistinctB_iff _

instance (P : Plan) : Decidable P.DomainNamesDistinct :=
  decidable_of_iff _ P.domainNamesDistinctB_iff

/-- **The request names are distinct.** -/
def Plan.RequestNamesDistinct (P : Plan) : Prop := (P.requests.map (·.name)).Nodup

theorem Plan.requestNamesDistinctB_iff (P : Plan) :
    P.requestNamesDistinctB = true ↔ P.RequestNamesDistinct :=
  namesDistinctB_iff _

instance (P : Plan) : Decidable P.RequestNamesDistinct :=
  decidable_of_iff _ P.requestNamesDistinctB_iff

/-- **Under distinct domain names, a domain is the one its name looks up.** -/
theorem Plan.domain_of_mem {P : Plan} (h : P.DomainNamesDistinct) {d : Domain}
    (hd : d ∈ P.domains) {name : String} (hn : d.name = name) : P.domain name = some d := by
  subst hn
  exact find?_name_of_nodup (f := Domain.name) (l := P.domains) h hd

/-- **Under distinct request names, a request is the one its name looks up.** -/
theorem Plan.request_of_mem {P : Plan} (h : P.RequestNamesDistinct) {r : Request}
    (hr : r ∈ P.requests) {name : String} (hn : r.name = name) : P.request name = some r := by
  subst hn
  exact find?_name_of_nodup (f := Request.name) (l := P.requests) h hr

/-- **Under distinct domain names, a domain's characteristic is the one its name reads.** -/
theorem Plan.charOf_of_mem {P : Plan} (h : P.DomainNamesDistinct) {d : Domain}
    (hd : d ∈ P.domains) {name : String} (hn : d.name = name) :
    P.charOf name = some d.field.characteristic := by
  simp [Plan.charOf, P.domain_of_mem h hd hn]

/-- **Under distinct domain names, a domain's characteristic floor is the one its name reads.** -/
theorem Plan.floorOf_of_mem {P : Plan} (h : P.DomainNamesDistinct) {d : Domain}
    (hd : d ∈ P.domains) {name : String} (hn : d.name = name) :
    P.floorOf name = some d.floor := by
  simp [Plan.floorOf, P.domain_of_mem h hd hn]

/-- **Every domain name the plan's conditions resolve is a domain's**: the domain of every
table, the accumulator domain of every MAC record, and the domain of every modular equality, late
message and filtered permutation. -/
structure Plan.DomainNamesPresent (P : Plan) : Prop where
  /-- Every table's domain is present. -/
  tables : ∀ t ∈ P.tables, (P.domain t.domain).isSome
  /-- Every MAC record's accumulator domain is present. -/
  macs : ∀ m ∈ P.macs, (P.domain m.accDomain).isSome
  /-- Every modular equality's domain is present. -/
  modEqualities : ∀ e ∈ P.modEqualities, (P.domain e.domain).isSome
  /-- Every late message's domain is present. -/
  messages : ∀ m ∈ P.messages, (P.domain m.domain).isSome
  /-- Every filtered permutation's domain is present. -/
  filteredPermutations : ∀ f ∈ P.filteredPermutations, (P.domain f.domain).isSome

theorem Plan.domainNamesPresentB_iff (P : Plan) :
    P.domainNamesPresentB = true ↔ P.DomainNamesPresent := by
  simp only [Plan.domainNamesPresentB, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun h => ⟨⟨⟨⟨h.tables, h.macs⟩, h.modEqualities⟩, h.messages⟩, h.filteredPermutations⟩⟩

instance (P : Plan) : Decidable P.DomainNamesPresent :=
  decidable_of_iff _ P.domainNamesPresentB_iff

/-- **The MAC names are distinct, and each names at most one modular equality**, the MAC's tail
(`ModEquality.Lowered` skips the form check of an equality that has a MAC's name). -/
structure Plan.MACNamesDistinct (P : Plan) : Prop where
  /-- The MAC names are distinct. -/
  distinct : (P.macs.map (·.name)).Nodup
  /-- Each MAC name names at most one modular equality. -/
  tail : ∀ m ∈ P.macs, P.modEqualities.countP (·.name == m.name) ≤ 1

theorem Plan.macNamesDistinctB_iff (P : Plan) :
    P.macNamesDistinctB = true ↔ P.MACNamesDistinct := by
  simp only [Plan.macNamesDistinctB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    namesDistinctB_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.distinct, h.tail⟩⟩

instance (P : Plan) : Decidable P.MACNamesDistinct :=
  decidable_of_iff _ P.macNamesDistinctB_iff

/-! ## The packing trees -/

/-- **Every domain's packing tree is admissible** (`Domain.WellFormed`: the edges form a tree in
processing order and every edge is realizable). Consumed by the tree domain's construction from the
plan's tree: `TreeSpec` and `TreeSpec.layoutDomain` (`GordieHowe/ProofSystem/RingSwitching/TreeLayoutDomain.lean`) take the
tree's stages and their modes, `MaskScheme.squaringChainOver` the squaring-chain counts. -/
def Plan.PackingAdmissible (P : Plan) : Prop := ∀ d ∈ P.domains, d.WellFormed

instance (P : Plan) : Decidable P.PackingAdmissible :=
  inferInstanceAs (Decidable (∀ d ∈ P.domains, _))

/-- **A domain's fields decode against the registry entry `e`**: the field is `e`'s, every declared
subfield is one of `e`'s subfields with the field's characteristic and a degree dividing the
field's, the masking subfield is the field or a declared subfield, and every declared node of the
packing tree has the degree the edges write. -/
structure FieldEntry.Decodes (e : FieldEntry) (d : Domain) : Prop where
  /-- The field is the entry's. -/
  field : e.spec = d.field
  /-- Every declared subfield is a subfield of the entry. -/
  subfields : ∀ s ∈ d.subfields, ∃ se ∈ e.subfields, se.spec = s
  /-- Every declared subfield has the field's characteristic. -/
  char_eq : ∀ s ∈ d.subfields, s.characteristic = d.field.characteristic
  /-- Every declared subfield's degree divides the field's. -/
  degree_dvd : ∀ s ∈ d.subfields, s.degree ∣ d.field.degree
  /-- The masking subfield is the field or a declared subfield. -/
  masking : d.maskingSubfield = d.field.name ∨ ∃ s ∈ d.subfields, s.name = d.maskingSubfield
  /-- Every declared child of an edge has the degree the edge writes. -/
  children : ∀ pe ∈ d.packing, pe.declared = true → d.nodeDegree pe.child = some pe.childDegree
  /-- Every edge into the field has the field's degree as its parent's. -/
  roots : ∀ pe ∈ d.packing, pe.parent = d.field.name → pe.parentDegree = d.field.degree

theorem FieldEntry.decodes_iff (e : FieldEntry) (d : Domain) : e.Decodes d ↔
    e.spec = d.field ∧ (∀ s ∈ d.subfields, ∃ se ∈ e.subfields, se.spec = s) ∧
      (∀ s ∈ d.subfields, s.characteristic = d.field.characteristic) ∧
      (∀ s ∈ d.subfields, s.degree ∣ d.field.degree) ∧
      (d.maskingSubfield = d.field.name ∨ ∃ s ∈ d.subfields, s.name = d.maskingSubfield) ∧
      (∀ pe ∈ d.packing, pe.declared = true → d.nodeDegree pe.child = some pe.childDegree) ∧
      (∀ pe ∈ d.packing, pe.parent = d.field.name → pe.parentDegree = d.field.degree) :=
  ⟨fun h => ⟨h.field, h.subfields, h.char_eq, h.degree_dvd, h.masking, h.children, h.roots⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

instance (e : FieldEntry) (d : Domain) : Decidable (e.Decodes d) :=
  decidable_of_iff _ (e.decodes_iff d).symm

/-- **A domain's fields decode**: the domain has a registry entry and decodes against it. -/
def Domain.FieldsDecode (d : Domain) : Prop :=
  match d.entry? with
  | some e => e.Decodes d
  | none => False

instance (d : Domain) : Decidable d.FieldsDecode := by
  unfold Domain.FieldsDecode
  split <;> infer_instance

/-- **Every field decodes** to a field of the registry, with its subfields and their degrees.
Consumed by every instance's field data: the domain field, the masking subfield (`MaskSubfield`,
e.g. `MLDSA44.Native.mldsa6Mask`), the packing subfields (`gf2_256Subfield`) and the characteristic `p`
of `[CharP F p]` that `Plan.LookupsFit` and `Plan.NoWrapHolds` compare against. -/
def Plan.FieldsDecode (P : Plan) : Prop := ∀ d ∈ P.domains, d.FieldsDecode

instance (P : Plan) : Decidable P.FieldsDecode :=
  inferInstanceAs (Decidable (∀ d ∈ P.domains, _))

/-! ## The lookups -/

/-- **A lookup group fits the characteristic `p`** of its domain's field: fewer needles than `p`, the
table embeds into the field, the late support within the table (`Range.rangeArgument_sound`'s
`hSdyn`), and the needles within the group's capacity when it has one. -/
structure Table.Fits (p : Nat) (t : Table) : Prop where
  /-- Fewer needles than the characteristic. -/
  needles_lt : t.staticNeedles + t.lateNeedles < p
  /-- The table embeds into the field. -/
  size_le : t.size ≤ p
  /-- The late support lies in the table. -/
  sdyn_le : t.sdyn ≤ t.size
  /-- The needles fit the capacity (`0`: unbounded). -/
  capacity : t.capacity = 0 ∨ t.staticNeedles + t.lateNeedles ≤ t.capacity

theorem Table.fits_iff (p : Nat) (t : Table) : t.Fits p ↔
    t.staticNeedles + t.lateNeedles < p ∧ t.size ≤ p ∧ t.sdyn ≤ t.size ∧
      (t.capacity = 0 ∨ t.staticNeedles + t.lateNeedles ≤ t.capacity) :=
  ⟨fun h => ⟨h.needles_lt, h.size_le, h.sdyn_le, h.capacity⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

instance (p : Nat) (t : Table) : Decidable (t.Fits p) := decidable_of_iff _ (t.fits_iff p).symm

/-- **A lookup group fits its domain**: its domain exists and the group fits the characteristic of
the domain's field (`Table.Fits`). -/
def Table.FitsIn (P : Plan) (t : Table) : Prop :=
  match P.charOf t.domain with
  | some p => t.Fits p
  | none => False

instance (P : Plan) (t : Table) : Decidable (t.FitsIn P) := by
  unfold Table.FitsIn
  split <;> infer_instance

/-- **A request's late needles lie in its group's late support**: a request with late needles names
a group of its domain whose late support covers its honest bound. -/
def Plan.LateSupported (P : Plan) (r : Request) : Prop :=
  0 < r.realization.lateNeedles →
    ∃ t ∈ P.tables[r.realization.table]?, t.domain = r.domain ∧ r.honest ≤ t.sdyn

instance (P : Plan) (r : Request) : Decidable (P.LateSupported r) := by
  unfold Plan.LateSupported
  infer_instance

/-- **The lookups fit**: every table group fits the characteristic of its domain's field, and every
request with late needles lies in its group's late support. -/
structure Plan.LookupsFit (P : Plan) : Prop where
  /-- Every group fits its domain's characteristic. -/
  tables : ∀ t ∈ P.tables, t.FitsIn P
  /-- Every late request lies in its group's late support. -/
  late : ∀ r ∈ P.requests, P.LateSupported r

theorem Plan.lookupsFit_iff (P : Plan) : P.LookupsFit ↔
    (∀ t ∈ P.tables, t.FitsIn P) ∧ ∀ r ∈ P.requests, P.LateSupported r :=
  ⟨fun h => ⟨h.tables, h.late⟩, fun h => ⟨h.1, h.2⟩⟩

instance (P : Plan) : Decidable P.LookupsFit := decidable_of_iff _ P.lookupsFit_iff.symm

/-! ## The no-wrap conditions -/

/-- **The natural number of an exported `certify` value**: the exporter writes each side of a
`certify` condition exactly, as a nonnegative integer, so the value is the integer itself. -/
def certValue (z : Int) : Nat := z.toNat

/-- **A comparison of a `certify` condition holds**: `lhs < rhs` (`op = 0`), `lhs ≤ rhs`
(`op = 1`) or `lhs = rhs` (`op = 2`). -/
def CertOp (op : Int) (lhs rhs : Nat) : Prop :=
  (op = 0 ∧ lhs < rhs) ∨ (op = 1 ∧ lhs ≤ rhs) ∨ (op = 2 ∧ lhs = rhs)

instance (op : Int) (lhs rhs : Nat) : Decidable (CertOp op lhs rhs) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- **A `certify` condition holds**: its comparison holds on the exported values (`certValue`); a
condition without `lhs`, `rhs` or `op` does not hold. -/
def GadgetParams.CertifyHolds (g : GadgetParams) : Prop :=
  match g.params.lookup "lhs" with
  | none => False
  | some l =>
    match g.params.lookup "rhs" with
    | none => False
    | some r =>
      match g.params.lookup "op" with
      | none => False
      | some op => CertOp op (certValue l) (certValue r)

instance (g : GadgetParams) : Decidable g.CertifyHolds := by
  unfold GadgetParams.CertifyHolds
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

/-- **A request's established bound is admissible**: its honest bound is at most its established
bound, which is at most its maximum. -/
def Request.Admits (r : Request) : Prop :=
  r.honest ≤ r.realization.bound ∧ r.realization.bound ≤ r.max

instance (r : Request) : Decidable r.Admits := inferInstanceAs (Decidable (_ ∧ _))

/-- **The limbs' maximum** of a single-group MAC at the integer bound `p` and low radix `B`:
`(p - 2) / (2 + 2 B) + 1`. -/
def macDmax (p B : Nat) : Nat := (p - 2) / (2 + 2 * B) + 1

/-- **The maximum of `mac.low`'s bound**: `(p - 1) / 2` when the limbs are searched jointly
(`macDmax p B < max B (acc_max / (2 B) + 1)`), else `macDmax`. -/
def macLowMax (p B accMax : Nat) : Nat :=
  if macDmax p B < max B (accMax / (2 * B) + 1) then (p - 1) / 2 else macDmax p B

/-- **The maximum of `mac.high`'s bound**: `(p - 1) / (2 B)` when the limbs are searched jointly,
else `macDmax`. -/
def macHighMax (p B accMax : Nat) : Nat :=
  if macDmax p B < max B (accMax / (2 * B) + 1) then (p - 1) / (2 * B) else macDmax p B

/-- **The numbers of a single-group MAC equality**: the integer bound `p`, the low radix `B`, the
accumulator bound `acc_max` and the established bounds of `mac.low`, `mac.high` and `mac.nowrap`. -/
structure SingleMACNumbers where
  /-- The integer bound (the characteristic floor). -/
  p : Nat
  /-- The low radix `B`. -/
  radix : Nat
  /-- The accumulator bound. -/
  accMax : Nat
  /-- The established bound of `mac.low`. -/
  low : Nat
  /-- The established bound of `mac.high`. -/
  high : Nat
  /-- The established bound of `mac.nowrap`. -/
  nowrap : Nat

/-- **The conditions of a single-group MAC equality** on the numbers: `B ≥ 1`, `acc_max < p`,
the limbs' worst case below `p`, and the established bounds admissible against the honest bounds
`B`, `acc_max / (2 B) + 1`, `acc_max + 1` and maxima `macLowMax`, `macHighMax`, `p - 1`. -/
structure SingleMACNumbers.Valid (n : SingleMACNumbers) : Prop where
  radix_pos : 0 < n.radix
  accMax_lt : n.accMax < n.p
  limbs_lt : 2 * (n.low - 1) + 2 * n.radix * (n.high - 1) < n.p
  low_ge : n.radix ≤ n.low
  low_le : n.low ≤ macLowMax n.p n.radix n.accMax
  high_ge : n.accMax / (2 * n.radix) + 1 ≤ n.high
  high_le : n.high ≤ macHighMax n.p n.radix n.accMax
  nowrap_ge : n.accMax + 1 ≤ n.nowrap
  nowrap_le : n.nowrap ≤ n.p - 1

theorem SingleMACNumbers.valid_iff (n : SingleMACNumbers) : n.Valid ↔
    0 < n.radix ∧ n.accMax < n.p ∧ 2 * (n.low - 1) + 2 * n.radix * (n.high - 1) < n.p ∧
      n.radix ≤ n.low ∧ n.low ≤ macLowMax n.p n.radix n.accMax ∧
      n.accMax / (2 * n.radix) + 1 ≤ n.high ∧ n.high ≤ macHighMax n.p n.radix n.accMax ∧
      n.accMax + 1 ≤ n.nowrap ∧ n.nowrap ≤ n.p - 1 :=
  ⟨fun h => ⟨h.radix_pos, h.accMax_lt, h.limbs_lt, h.low_ge, h.low_le, h.high_ge, h.high_le,
      h.nowrap_ge, h.nowrap_le⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩

instance (n : SingleMACNumbers) : Decidable n.Valid := decidable_of_iff _ n.valid_iff.symm

/-- **A single-group MAC record is valid** (two quotient digits): its accumulator bound is
`nch · convMax + 1`, the high limb's coefficient is twice the low radix `B = nLow`, and the
numbers at the characteristic floor of the accumulator domain with the established bounds of
`<name>.low`, `.high`, `.nowrap` satisfy `SingleMACNumbers.Valid`. -/
def MAC.SingleValid (P : Plan) (m : MAC) : Prop :=
  match P.bound? (m.name ++ ".low") with
  | none => False
  | some l =>
    match P.bound? (m.name ++ ".high") with
    | none => False
    | some h =>
      match P.bound? (m.name ++ ".nowrap") with
      | none => False
      | some w =>
        match P.floorOf m.accDomain with
        | none => False
        | some p =>
          m.accMax = m.nch * m.convMax + 1 ∧ m.radixValue = 2 * m.nLow ∧
            (SingleMACNumbers.mk p m.nLow m.accMax l h w).Valid

instance (P : Plan) (m : MAC) : Decidable (m.SingleValid P) := by
  unfold MAC.SingleValid
  split
  · infer_instance
  · split
    · infer_instance
    · split
      · infer_instance
      · split <;> infer_instance

/-- **Chunk runs start at `pos` and follow each other**: each run `(first, count)` starts where
the previous one ends. -/
def RunsFrom : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | (first, count) :: rest, pos => first = pos ∧ RunsFrom rest (pos + count)

instance decidableRunsFrom : (l : List (Nat × Nat)) → (pos : Nat) → Decidable (RunsFrom l pos)
  | [], _ => isTrue trivial
  | (first, count) :: rest, pos =>
    have := decidableRunsFrom rest (pos + count)
    inferInstanceAs (Decidable (first = pos ∧ RunsFrom rest (pos + count)))

/-- **The conditions of a grouped MAC equality** for the record `m` at the characteristic `p`
of its accumulator domain, the established bounds `digit` of `<name>.gq` and `final` of
`<name>.final.q`, and the maximum `finalMax` of `<name>.final.q`: the groups are runs of
consecutive chunks covering the `nch` chunks, one per group; every group's
bound `|g| · convMax` is at most the group bound (`groupMax_le`), which is below `p`
(`groupBound_lt`) and below `2 T^digits` (`groupBound_lt_quot`); the residue tail below `p`
(`tail_lt`); the final sum's no-wrap conditions (`final_left`, `final_right`: the interval
`[-1, groups + 1]` with `m = 2`, `qlo = 0`); the established bounds admissible against the honest
bounds `T` and `⌊(groups + 1) / 2⌋ + 1`, the final one at most `finalMax`. -/
structure MAC.GroupedBounds (m : MAC) (p digit final finalMax : Nat) : Prop where
  runs : RunsFrom m.groupChunks 0
  runs_cover : (m.groupChunks.map Prod.snd).sum = m.nch
  runs_length : m.groupChunks.length = m.groups
  groupMax_le : ∀ run ∈ m.groupChunks, run.2 * m.convMax ≤ m.groupBound
  groupBound_lt : m.groupBound < p
  groupBound_lt_quot : m.groupBound < 2 * m.quotientBase ^ m.quotientDigits
  tail_lt : 2 * (digit ^ m.quotientDigits - 1) + 1 < p
  final_left : m.groups + 1 < p
  final_right : 2 * (final - 1) + 1 < p
  digit_ge : m.quotientBase ≤ digit
  digit_le : digit ≤ m.quotientBase
  final_ge : (m.groups + 1) / 2 + 1 ≤ final
  final_le : final ≤ finalMax

theorem MAC.groupedBounds_iff (m : MAC) (p digit final finalMax : Nat) :
    m.GroupedBounds p digit final finalMax ↔
      RunsFrom m.groupChunks 0 ∧ (m.groupChunks.map Prod.snd).sum = m.nch ∧
      m.groupChunks.length = m.groups ∧
      (∀ run ∈ m.groupChunks, run.2 * m.convMax ≤ m.groupBound) ∧ m.groupBound < p ∧
      m.groupBound < 2 * m.quotientBase ^ m.quotientDigits ∧
      2 * (digit ^ m.quotientDigits - 1) + 1 < p ∧ m.groups + 1 < p ∧
      2 * (final - 1) + 1 < p ∧ m.quotientBase ≤ digit ∧ digit ≤ m.quotientBase ∧
      (m.groups + 1) / 2 + 1 ≤ final ∧ final ≤ finalMax :=
  ⟨fun h => ⟨h.runs, h.runs_cover, h.runs_length, h.groupMax_le, h.groupBound_lt,
      h.groupBound_lt_quot, h.tail_lt, h.final_left, h.final_right, h.digit_ge, h.digit_le,
      h.final_ge, h.final_le⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩⟩

instance (m : MAC) (p digit final finalMax : Nat) :
    Decidable (m.GroupedBounds p digit final finalMax) :=
  decidable_of_iff _ (m.groupedBounds_iff p digit final finalMax).symm

/-- **A grouped MAC record is valid**: the requests `<name>.gq` and `<name>.final.q`
exist and the record satisfies `MAC.GroupedBounds` at the characteristic of its accumulator domain
with their established bounds and the final quotient's maximum. -/
def MAC.GroupedValid (P : Plan) (m : MAC) : Prop :=
  match P.request (m.name ++ ".gq") with
  | none => False
  | some d =>
    match P.request (m.name ++ ".final.q") with
    | none => False
    | some f =>
      match P.charOf m.accDomain with
      | none => False
      | some p => m.GroupedBounds p d.realization.bound f.realization.bound f.max

instance (P : Plan) (m : MAC) : Decidable (m.GroupedValid P) := by
  unfold MAC.GroupedValid
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

/-- **The conditions of a single-group MAC equality with one derived quotient digit** for the
record `m` at the integer bound `p` (the characteristic floor of its accumulator domain), the
established bound `digit` of `<name>.q` and its maximum `digitMax`: the accumulator bound is
`nch · convMax + 1`; the quotient's honest bound `n_high` is `⌊acc_max / 2⌋ + 1` (the C++'s
`Qmax + 1` at `m = 2`, `qlo = 0`, `compiler/mod.h`, `quotient`); the two sides of
`acc = bits(T) + 2 q` lie below `p`: `acc_max < p` (`.leftSpan`) and `2 (digit − 1) + 1 < p`
(`.rightSpan`, `.cap`); the established bound is admissible against `n_high` and at most `digitMax`.
The integer equality follows (`MAC.OneDigitBounds.eq_of_modEq`). -/
structure MAC.OneDigitBounds (m : MAC) (p digit digitMax : Nat) : Prop where
  accMax_eq : m.accMax = m.nch * m.convMax + 1
  high_eq : m.nHigh = m.accMax / 2 + 1
  accMax_lt : m.accMax < p
  digit_lt : 2 * (digit - 1) + 1 < p
  digit_ge : m.nHigh ≤ digit
  digit_le : digit ≤ digitMax

theorem MAC.oneDigitBounds_iff (m : MAC) (p digit digitMax : Nat) :
    m.OneDigitBounds p digit digitMax ↔
      m.accMax = m.nch * m.convMax + 1 ∧ m.nHigh = m.accMax / 2 + 1 ∧ m.accMax < p ∧
        2 * (digit - 1) + 1 < p ∧ m.nHigh ≤ digit ∧ digit ≤ digitMax :=
  ⟨fun h => ⟨h.accMax_eq, h.high_eq, h.accMax_lt, h.digit_lt, h.digit_ge, h.digit_le⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

instance (m : MAC) (p digit digitMax : Nat) : Decidable (m.OneDigitBounds p digit digitMax) :=
  decidable_of_iff _ (m.oneDigitBounds_iff p digit digitMax).symm

/-- **The one-digit lowering is an integer equality**: under `MAC.OneDigitBounds`, an accumulator
`acc ≤ acc_max`, a bit `t ≤ 1` and a quotient digit `q < digit` whose field equation
`acc ≡ t + 2 q` holds modulo `p` satisfy it over the naturals: both sides lie below `p`. -/
theorem MAC.OneDigitBounds.eq_of_modEq {m : MAC} {p digit digitMax : Nat}
    (h : m.OneDigitBounds p digit digitMax) {acc t q : Nat} (hacc : acc ≤ m.accMax)
    (ht : t ≤ 1) (hq : q < digit) (heq : acc % p = (t + 2 * q) % p) :
    acc = t + 2 * q := by
  have h1 : acc < p := lt_of_le_of_lt hacc h.accMax_lt
  have h2 : t + 2 * q < p := by have := h.digit_lt; omega
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq

/-- **A single-group MAC record with one derived quotient digit is valid**: the request `<name>.q`
exists and the record satisfies `MAC.OneDigitBounds` at the characteristic floor of its
accumulator domain with its established bound and maximum. -/
def MAC.OneDigitValid (P : Plan) (m : MAC) : Prop :=
  match P.request (m.name ++ ".q") with
  | none => False
  | some d =>
    match P.floorOf m.accDomain with
    | none => False
    | some p => m.OneDigitBounds p d.realization.bound d.max

instance (P : Plan) (m : MAC) : Decidable (m.OneDigitValid P) := by
  unfold MAC.OneDigitValid
  split
  · infer_instance
  · split <;> infer_instance

/-- **A MAC record has a lowering whose plan conditions hold**: the single-group form with two
quotient digits (`MAC.SingleValid`), the single-group form with one derived quotient digit (the
C++'s one-digit quotient when `Qmax + 1` fits a table; `MAC.OneDigitValid`), or the grouped form
with at least three groups and one derived final digit (the C++'s one-digit final quotient,
`Qmax = ⌊(groups + 1) / 2⌋ ≥ 2`; `MAC.GroupedValid`). -/
def MAC.Lowerable (P : Plan) (m : MAC) : Prop :=
  (m.groups = 1 ∧ m.tail = .digits ∧ m.tailDigits = 2 ∧ m.SingleValid P) ∨
    (m.groups = 1 ∧ m.tail = .oneDigit ∧ m.OneDigitValid P) ∨
    (2 < m.groups ∧ m.tail = .oneDigit ∧ m.GroupedValid P)

instance (P : Plan) (m : MAC) : Decidable (m.Lowerable P) := by
  unfold MAC.Lowerable
  infer_instance

/-- **The plan conditions of a modular-tail MAC record**: one group, the modular tail, a positive
accumulator bound `accMax`, and the characteristic of its accumulator domain (a domain of the plan)
at least the threshold `4 (accMax / 2 + 1) + accMax - 1`. -/
def MAC.ModularValid (P : Plan) (m : MAC) : Prop :=
  m.groups = 1 ∧ m.tail = .modular ∧ 0 < m.accMax ∧
    match P.charOf m.accDomain with
    | some p => 4 * (m.accMax / 2 + 1) + m.accMax - 1 ≤ p
    | none => False

instance (P : Plan) (m : MAC) : Decidable (m.ModularValid P) := by
  unfold MAC.ModularValid
  cases P.charOf m.accDomain <;> dsimp only <;> infer_instance

/-- **The quotient's lower end** `qlo = ⌈lo / m⌉` of a modular equality. -/
def ModEquality.qlo (e : ModEquality) : Int := -((-e.intervalLo) / (e.modulus : Int))

/-- **The quotient's span** `Qmax = ⌊hi / m⌋ - qlo`. -/
def ModEquality.qmax (e : ModEquality) : Nat := (e.intervalHi / (e.modulus : Int) - e.qlo).toNat

/-- **The no-wrap conditions** of a modular equality at the characteristic `p` for a quotient below
`Q`: `hi - m qlo < p` and `m (Q - 1) + (m qlo - lo) < p`. -/
structure ModEquality.NoWrapAt (e : ModEquality) (p Q : Nat) : Prop where
  left : e.intervalHi - e.modulus * e.qlo < p
  right : ((e.modulus * (Q - 1) : Nat) : Int) + (e.modulus * e.qlo - e.intervalLo) < p

instance (e : ModEquality) (p Q : Nat) : Decidable (e.NoWrapAt p Q) :=
  decidable_of_iff (e.intervalHi - e.modulus * e.qlo < p ∧
      ((e.modulus * (Q - 1) : Nat) : Int) + (e.modulus * e.qlo - e.intervalLo) < p)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.left, h.right⟩⟩

/-- **The bound of a weighted sum of limbs** in radix `R`, limb `j` below `N[j]`:
`Σ_j R^j (N[j] - 1) + 1`. -/
def limbsBoundList (R : Nat) (N : List Nat) : Nat :=
  ((N.zipIdx.map fun (n, j) => R ^ j * (n - 1)).sum) + 1

/-- **The decimal digits of `n`**, most significant first, with `fuel` steps (`decimal` takes
`n + 1`, enough for every `n`). -/
def decimalDigits : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, n =>
    (if n < 10 then [] else decimalDigits fuel (n / 10)) ++ [Char.ofNat (48 + n % 10)]

/-- **The decimal numeral of `n`** (the digits of `Nat.repr n`, written with definitions the kernel
reduces in a module, where `Nat.repr` does not). -/
def decimal (n : Nat) : String := String.ofList (decimalDigits (n + 1) n)

/-- **The range requests of a modular equality's quotient digits**, by the C++ names
(`compiler/mod.h`, `quotient`, `digits`, `committed_digits`): one derived digit `<name>.q`; two
digits `<name>.low`, `<name>.high`; `k ≥ 3` derived digits `<name>.d0`, …, `<name>.d(k-2)`,
`<name>.high`; one committed digit `<name>.q` (`committed_digits`, the committed-quotient form);
`k ≥ 2` committed digits `<name>.d0`, …, `<name>.d(k-1)`. -/
def ModEquality.digitRequests (e : ModEquality) : List String :=
  if e.topDerived then
    if e.digits = 1 then [e.name ++ ".q"]
    else if e.digits = 2 then [e.name ++ ".low", e.name ++ ".high"]
    else ((List.range (e.digits - 1)).map fun j => e.name ++ ".d" ++ decimal j) ++
      [e.name ++ ".high"]
  else if e.digits = 1 then [e.name ++ ".q"]
  else (List.range e.digits).map fun j => e.name ++ ".d" ++ decimal j

/-- **A modular equality's form is valid** at the characteristic `p`, with the established bounds
`N` of its digit requests (`none`: a request is missing): the field equality has `m = p`; the
constant and Bit quotients have `Qmax` `0` and `1`, `m` positive and not a multiple of `p`, and no
wrap at `1` and `2`; the digit forms have `m` positive, `m · B^(k-1)` not a multiple of `p`, a
positive base, no wrap at `limbsBoundList B N`, and in the committed form `Qmax < B^k`. -/
def ModEquality.FormValid (p : Nat) (N : Option (List Nat)) (e : ModEquality) : Prop :=
  match e.quotient with
  | .fieldEquality => e.modulus = p
  | .constant => 0 < e.modulus ∧ ¬ p ∣ e.modulus ∧ e.qmax = 0 ∧ e.NoWrapAt p 1
  | .bit => 0 < e.modulus ∧ ¬ p ∣ e.modulus ∧ e.qmax = 1 ∧ e.NoWrapAt p 2
  | .digits =>
    match N with
    | some N => 0 < e.modulus ∧ ¬ p ∣ e.modulus * e.base ^ (e.digits - 1) ∧ 0 < e.base ∧
        e.NoWrapAt p (limbsBoundList e.base N) ∧ (e.topDerived = false → e.qmax < e.base ^ e.digits)
    | none => False

instance (p : Nat) (N : Option (List Nat)) (e : ModEquality) : Decidable (e.FormValid p N) := by
  unfold ModEquality.FormValid
  split
  · infer_instance
  · infer_instance
  · infer_instance
  · split <;> infer_instance

/-- **A modular equality is lowered**: it is a MAC's tail, which the MAC's lowering realizes
(`Plan.NoWrapHolds.macs`), or its form is valid at the characteristic of its domain with the
established bounds of its digit requests. -/
def ModEquality.Lowered (P : Plan) (e : ModEquality) : Prop :=
  e.name ∈ P.macs.map (·.name) ∨
    match P.charOf e.domain with
    | some p => e.FormValid p (e.digitRequests.mapM P.bound?)
    | none => False

instance (P : Plan) (e : ModEquality) : Decidable (e.Lowered P) := by
  unfold ModEquality.Lowered
  cases P.charOf e.domain <;> dsimp only <;> infer_instance

/-! ## The range requests by pointer

The compiler names, per MAC record and per modular equality, the index of each range request its
lowering reads (`RealizedProgram.Structure.macRequests`, `.modRequests`). The check at a pointer
compares the request's name with the expected one and sweeps the requests before it for that name,
so the request at the pointer is the request of that name (`Plan.request_of_requestAt`); the
conditions above, which read the requests by name, follow (`MAC.lowerable_of_at`,
`ModEquality.lowered_of_at`) without a search by name. -/

/-- **Request `i` of the plan, checked to be the request named `name`**: it has that name and no
request before it does. -/
def Plan.requestAt (P : Plan) (name : String) (i : Nat) : Option Request :=
  match P.requests[i]? with
  | some r =>
    if r.name = name ∧ (P.requests.take i).all (fun r' => decide (r'.name ≠ name)) = true
      then some r
    else none
  | none => none

/-- **The request at a checked pointer is the request of that name.** -/
theorem Plan.request_of_requestAt {P : Plan} {name : String} {i : Nat} {r : Request}
    (h : P.requestAt name i = some r) : P.request name = some r := by
  unfold requestAt at h
  cases hr : P.requests[i]? with
  | none => simp [hr] at h
  | some r' =>
    simp only [hr] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨hn, hall⟩ := hc
      have hi : i < P.requests.length := (List.getElem?_eq_some_iff.1 hr).1
      have hdrop : P.requests.drop i = r :: P.requests.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hi]
        congr
        exact (List.getElem?_eq_some_iff.1 hr).2
      have hnone : (P.requests.take i).find? (·.name = name) = none := by
        rw [List.find?_eq_none]
        intro x hx
        have := List.all_eq_true.1 hall x hx
        simpa using this
      unfold Plan.request
      rw [← List.take_append_drop i P.requests, List.find?_append, hnone, hdrop]
      simp [hn]
    · cases h

/-- **The request of slot `k` of the pointers `ptrs`, checked to be named `name`.** -/
def Plan.requestVia (P : Plan) (ptrs : List Nat) (k : Nat) (name : String) : Option Request :=
  ptrs[k]?.bind (P.requestAt name)

theorem Plan.request_of_requestVia {P : Plan} {ptrs : List Nat} {k : Nat} {name : String}
    {r : Request} (h : P.requestVia ptrs k name = some r) : P.request name = some r := by
  unfold requestVia at h
  cases hk : ptrs[k]? with
  | none => simp [hk] at h
  | some i =>
    simp only [hk, Option.bind_some] at h
    exact Plan.request_of_requestAt h

/-- **`MAC.SingleValid` at the pointers `ptrs`** (`<name>.low`, `.high`, `.nowrap`). -/
def MAC.SingleValidAt (P : Plan) (m : MAC) (ptrs : List Nat) : Prop :=
  match P.requestVia ptrs 0 (m.name ++ ".low") with
  | none => False
  | some l =>
    match P.requestVia ptrs 1 (m.name ++ ".high") with
    | none => False
    | some h =>
      match P.requestVia ptrs 2 (m.name ++ ".nowrap") with
      | none => False
      | some w =>
        match P.floorOf m.accDomain with
        | none => False
        | some p =>
          m.accMax = m.nch * m.convMax + 1 ∧ m.radixValue = 2 * m.nLow ∧
            (SingleMACNumbers.mk p m.nLow m.accMax l.realization.bound
              h.realization.bound w.realization.bound).Valid

instance (P : Plan) (m : MAC) (ptrs : List Nat) : Decidable (m.SingleValidAt P ptrs) := by
  unfold MAC.SingleValidAt
  split
  · infer_instance
  · split
    · infer_instance
    · split
      · infer_instance
      · split <;> infer_instance

theorem MAC.singleValid_of_at {P : Plan} {m : MAC} {ptrs : List Nat}
    (h : m.SingleValidAt P ptrs) : m.SingleValid P := by
  unfold SingleValidAt at h
  split at h
  · exact h.elim
  · rename_i l hl
    split at h
    · exact h.elim
    · rename_i hh hh'
      split at h
      · exact h.elim
      · rename_i w hw
        simp only [SingleValid, Plan.bound?, Plan.request_of_requestVia hl,
          Plan.request_of_requestVia hh', Plan.request_of_requestVia hw, Option.map_some]
        exact h

/-- **`MAC.GroupedValid` at the pointers `ptrs`** (`<name>.gq`, `.final.q`). -/
def MAC.GroupedValidAt (P : Plan) (m : MAC) (ptrs : List Nat) : Prop :=
  match P.requestVia ptrs 0 (m.name ++ ".gq") with
  | none => False
  | some d =>
    match P.requestVia ptrs 1 (m.name ++ ".final.q") with
    | none => False
    | some f =>
      match P.charOf m.accDomain with
      | none => False
      | some p => m.GroupedBounds p d.realization.bound f.realization.bound f.max

instance (P : Plan) (m : MAC) (ptrs : List Nat) : Decidable (m.GroupedValidAt P ptrs) := by
  unfold MAC.GroupedValidAt
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

theorem MAC.groupedValid_of_at {P : Plan} {m : MAC} {ptrs : List Nat}
    (h : m.GroupedValidAt P ptrs) : m.GroupedValid P := by
  unfold GroupedValidAt at h
  split at h
  · exact h.elim
  · rename_i d hd
    split at h
    · exact h.elim
    · rename_i f hf
      simp only [GroupedValid, Plan.request_of_requestVia hd, Plan.request_of_requestVia hf]
      exact h

/-- **`MAC.OneDigitValid` at the pointers `ptrs`** (`<name>.q`). -/
def MAC.OneDigitValidAt (P : Plan) (m : MAC) (ptrs : List Nat) : Prop :=
  match P.requestVia ptrs 0 (m.name ++ ".q") with
  | none => False
  | some d =>
    match P.floorOf m.accDomain with
    | none => False
    | some p => m.OneDigitBounds p d.realization.bound d.max

instance (P : Plan) (m : MAC) (ptrs : List Nat) : Decidable (m.OneDigitValidAt P ptrs) := by
  unfold MAC.OneDigitValidAt
  split
  · infer_instance
  · split <;> infer_instance

theorem MAC.oneDigitValid_of_at {P : Plan} {m : MAC} {ptrs : List Nat}
    (h : m.OneDigitValidAt P ptrs) : m.OneDigitValid P := by
  unfold OneDigitValidAt at h
  split at h
  · exact h.elim
  · rename_i d hd
    simp only [OneDigitValid, Plan.request_of_requestVia hd]
    exact h

/-- **`MAC.Lowerable` at the pointers `ptrs`**: the same forms, each reading its requests at the
pointers. -/
def MAC.LowerableAt (P : Plan) (m : MAC) (ptrs : List Nat) : Prop :=
  (m.groups = 1 ∧ m.tail = .digits ∧ m.tailDigits = 2 ∧ m.SingleValidAt P ptrs) ∨
    (m.groups = 1 ∧ m.tail = .oneDigit ∧ m.OneDigitValidAt P ptrs) ∨
    (2 < m.groups ∧ m.tail = .oneDigit ∧ m.GroupedValidAt P ptrs)

instance (P : Plan) (m : MAC) (ptrs : List Nat) : Decidable (m.LowerableAt P ptrs) := by
  unfold MAC.LowerableAt
  infer_instance

theorem MAC.lowerable_of_at {P : Plan} {m : MAC} {ptrs : List Nat}
    (h : m.LowerableAt P ptrs) : m.Lowerable P := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨h1, h2, h3, singleValid_of_at h4⟩
  · exact .inr (.inl ⟨h1, h2, oneDigitValid_of_at h3⟩)
  · exact .inr (.inr ⟨h1, h2, groupedValid_of_at h3⟩)

/-- **The established bounds of the requests `names` at the pointers `ptrs`**, each checked to be
the request of its name; `none` when the lists differ in length or a pointer fails. -/
def Plan.boundsVia (P : Plan) : List Nat → List String → Option (List Nat)
  | [], [] => some []
  | i :: is, n :: ns =>
    match P.requestAt n i, P.boundsVia is ns with
    | some r, some bs => some (r.realization.bound :: bs)
    | _, _ => none
  | _, _ => none

theorem Plan.mapM_bound_of_boundsVia {P : Plan} :
    ∀ {ptrs : List Nat} {names : List String} {N : List Nat},
      P.boundsVia ptrs names = some N → names.mapM P.bound? = some N
  | [], [], N, h => by
    simp only [boundsVia, Option.some.injEq] at h
    subst h
    rfl
  | i :: is, n :: ns, N, h => by
    simp only [boundsVia] at h
    split at h
    · rename_i r bs hr hbs
      cases h
      simp [List.mapM_cons, Plan.bound?, Plan.request_of_requestAt hr,
        Plan.mapM_bound_of_boundsVia hbs]
    · cases h
  | [], _ :: _, _, h => by simp [boundsVia] at h
  | _ :: _, [], _, h => by simp [boundsVia] at h

/-- **`ModEquality.Lowered` at the pointers `ptrs`** of its digit requests. -/
def ModEquality.LoweredAt (P : Plan) (e : ModEquality) (ptrs : List Nat) : Prop :=
  e.name ∈ P.macs.map (·.name) ∨
    match P.charOf e.domain with
    | some p => e.FormValid p (P.boundsVia ptrs e.digitRequests)
    | none => False

instance (P : Plan) (e : ModEquality) (ptrs : List Nat) : Decidable (e.LoweredAt P ptrs) := by
  unfold ModEquality.LoweredAt
  cases P.charOf e.domain <;> dsimp only <;> infer_instance

/-- **A form valid at no bounds is valid at any**, unless it reads them (the digit forms). -/
theorem ModEquality.formValid_of_none {p : Nat} {e : ModEquality} (N : Option (List Nat))
    (h : e.FormValid p none) : e.FormValid p N := by
  unfold FormValid at h ⊢
  cases hq : e.quotient <;> simp only [hq] at h ⊢ <;> exact h

theorem ModEquality.lowered_of_at {P : Plan} {e : ModEquality} {ptrs : List Nat}
    (h : e.LoweredAt P ptrs) : e.Lowered P := by
  rcases h with h | h
  · exact .inl h
  · refine .inr ?_
    cases hp : P.charOf e.domain with
    | none =>
      rw [hp] at h
      exact h.elim
    | some p =>
      rw [hp] at h
      dsimp only at h ⊢
      cases hb : P.boundsVia ptrs e.digitRequests with
      | none =>
        rw [hb] at h
        exact formValid_of_none _ h
      | some N =>
        rw [hb] at h
        rw [Plan.mapM_bound_of_boundsVia hb]
        exact h

/-- **A filtered permutation's windows do not wrap** (`end - first + L ≤ ord(α)` at
`ord(α) = 2^bits - 1`): in the exported fields `last - first + 2 · len ≤ 2^bits - 1`
(`last = end - len`); and the offset field is a declared subfield of the domain of degree `bits`
(the position generator's field). -/
structure FilteredPermutation.NoWrapIn (d : Domain) (f : FilteredPermutation) : Prop where
  /-- The windows do not wrap. -/
  windows : ∀ w ∈ f.windows, w.last - w.first + 2 * w.len ≤ 2 ^ f.positionBits - 1
  /-- The offset field is a declared subfield of degree `bits`. -/
  offsetField : ∃ s ∈ d.subfields, s.name = f.offsetField ∧ s.degree = f.positionBits

theorem FilteredPermutation.noWrapIn_iff (d : Domain) (f : FilteredPermutation) :
    f.NoWrapIn d ↔
      (∀ w ∈ f.windows, w.last - w.first + 2 * w.len ≤ 2 ^ f.positionBits - 1) ∧
        ∃ s ∈ d.subfields, s.name = f.offsetField ∧ s.degree = f.positionBits :=
  ⟨fun h => ⟨h.windows, h.offsetField⟩, fun h => ⟨h.1, h.2⟩⟩

instance (d : Domain) (f : FilteredPermutation) : Decidable (f.NoWrapIn d) :=
  decidable_of_iff _ (f.noWrapIn_iff d).symm

/-- **The no-wrap conditions hold**: every `certify` condition holds (the C++ certificates the
lowerings' parameter conditions follow from: the modular equalities' no-wrap conditions from
`.leftSpan`, `.rightSpan`, `.cap`, `.digits`; the range groups' bound by the characteristic from
`.counts`); every request's established bound is admissible (`Request.Admits`); every MAC record has
a lowering whose conditions hold (`MAC.Lowerable`); every modular equality is lowered
(`ModEquality.Lowered`); and every filtered permutation's windows do not wrap in its domain
(`FilteredPermutation.NoWrapIn`). -/
structure Plan.NoWrapHolds (P : Plan) : Prop where
  /-- Every `certify` condition holds. -/
  certified : ∀ g ∈ P.gadgets, g.kind = "certify" → g.CertifyHolds
  /-- Every established bound is admissible. -/
  admits : ∀ r ∈ P.requests, r.Admits
  /-- Every MAC record is lowerable. -/
  macs : ∀ m ∈ P.macs, m.Lowerable P
  /-- Every modular equality is lowered. -/
  modEqualities : ∀ e ∈ P.modEqualities, e.Lowered P
  /-- Every filtered permutation's windows do not wrap. -/
  windows : ∀ f ∈ P.filteredPermutations, ∃ d ∈ P.domains, d.name = f.domain ∧ f.NoWrapIn d

theorem Plan.noWrapHolds_iff (P : Plan) : P.NoWrapHolds ↔
    (∀ g ∈ P.gadgets, g.kind = "certify" → g.CertifyHolds) ∧ (∀ r ∈ P.requests, r.Admits) ∧
      (∀ m ∈ P.macs, m.Lowerable P) ∧ (∀ e ∈ P.modEqualities, e.Lowered P) ∧
      ∀ f ∈ P.filteredPermutations, ∃ d ∈ P.domains, d.name = f.domain ∧ f.NoWrapIn d :=
  ⟨fun h => ⟨h.certified, h.admits, h.macs, h.modEqualities, h.windows⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

instance (P : Plan) : Decidable P.NoWrapHolds := decidable_of_iff _ P.noWrapHolds_iff.symm

/-- **The no-wrap conditions with the range requests read at the pointers** `macPtrs` (per MAC
record's index, `RealizedProgram.Structure.macRequests`) and `modPtrs` (per modular equality's
index, `.modRequests`); a missing entry reads no pointer. -/
def Plan.NoWrapHoldsAt (P : Plan) (macPtrs modPtrs : List (Nat × List Nat)) : Prop :=
  (∀ g ∈ P.gadgets, g.kind = "certify" → g.CertifyHolds) ∧ (∀ r ∈ P.requests, r.Admits) ∧
    (∀ i (hi : i < P.macs.length), P.macs[i].LowerableAt P ((macPtrs.lookup i).getD [])) ∧
    (∀ i (hi : i < P.modEqualities.length),
      P.modEqualities[i].LoweredAt P ((modPtrs.lookup i).getD [])) ∧
    ∀ f ∈ P.filteredPermutations, ∃ d ∈ P.domains, d.name = f.domain ∧ f.NoWrapIn d

instance (P : Plan) (macPtrs modPtrs : List (Nat × List Nat)) :
    Decidable (P.NoWrapHoldsAt macPtrs modPtrs) := by
  unfold Plan.NoWrapHoldsAt
  infer_instance

/-- **The no-wrap conditions at pointers give the no-wrap conditions.** -/
theorem Plan.noWrapHolds_of_at {P : Plan} {macPtrs modPtrs : List (Nat × List Nat)}
    (h : P.NoWrapHoldsAt macPtrs modPtrs) : P.NoWrapHolds := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun m hm => ?_, fun e he => ?_, h5⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact MAC.lowerable_of_at (h3 i hi)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ModEquality.lowered_of_at (h4 i hi)

/-! ## The Ligero tableaus -/

/-- **A tableau's numbers are valid** at the evaluation-point domain of size `q` and the relative
degree `D` (the field's degree over the masking subfield): the exported `k` and `N` are the C++'s
`k = (block_enc + 1) / (2 + rate)` and `N = block_enc - (2k - 1)` (`ligero_param.h:275, 303`),
the layout facts of the packing tree's layout `Ligero.MaskRow.TreeLayout.Valid` hold (at most
`r` queries for the blinding width `r`, so `t ≤ k − ℓ` for the `ℓ = k − r` entries per row, and
`ℓ ≥ 1`), with the mask test `2t ≤ k` (`Ligero.MaskTest.hidingOf`'s `t_le_half`), and the tableau
fits the transcript's size bounds (`k ≤ 2^12`, `D ≤ 2^10`, rows `≤ 2^20`). The tree size `N`
has no fixed bound: the zero-knowledge games take the configuration's own proof bound
(`Configuration.proofBound`).

No condition bounds the subfield masks by the row width: the compiler commits a domain's
subfield masks, the prefix cells of every subfield-masks edge of its tree, in `⌈np / w⌉` whole
prefix rows (`lib/gordiehowe/compiler/tree_zk.h`, `prefix_padded`; the prefix-row test
`PrefixSubfieldTest`, `compiler/packing.h`), which the tree layout models (`TreeLayout.prefixRows`).
The one-row bound `D² ≤ k − t` belongs to the one-level relative layout
(`Ligero.Relative.Shape.Valid.masks_le`), whose instances check it themselves. -/
structure Ligero.Valid (l : Ligero) (q D : Nat) : Prop where
  k_eq : l.k = (l.blockEnc + 1) / (2 + l.rate)
  N_eq : l.N = l.blockEnc - (2 * l.k - 1)
  enc_le_domain : l.blockEnc ≤ q
  t_pos : 0 < l.t
  t_le_r : l.t ≤ l.r
  r_lt_k : l.r < l.k
  split_cover : l.masking = .split → 2 * l.t ≤ l.k
  D_pos : 0 < D
  rate_lt : 2 * l.k < l.N
  t_le_N : l.t ≤ l.N
  k_le : l.k ≤ 2 ^ 12
  D_le : D ≤ 2 ^ 10
  rows_le : l.nrow ≤ 2 ^ 20
  ldtReps_pos : 0 < l.ldtReps

theorem Ligero.valid_iff (l : Ligero) (q D : Nat) : l.Valid q D ↔
    l.k = (l.blockEnc + 1) / (2 + l.rate) ∧ l.N = l.blockEnc - (2 * l.k - 1) ∧
      l.blockEnc ≤ q ∧ 0 < l.t ∧ l.t ≤ l.r ∧ l.r < l.k ∧ (l.masking = .split → 2 * l.t ≤ l.k) ∧
      0 < D ∧ 2 * l.k < l.N ∧ l.t ≤ l.N ∧ l.k ≤ 2 ^ 12 ∧ D ≤ 2 ^ 10 ∧
      l.nrow ≤ 2 ^ 20 ∧ 0 < l.ldtReps :=
  ⟨fun h => ⟨h.k_eq, h.N_eq, h.enc_le_domain, h.t_pos, h.t_le_r, h.r_lt_k, h.split_cover,
      h.D_pos, h.rate_lt, h.t_le_N, h.k_le, h.D_le, h.rows_le, h.ldtReps_pos⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

instance (l : Ligero) (q D : Nat) : Decidable (l.Valid q D) :=
  decidable_of_iff _ (l.valid_iff q D).symm

/-- **A domain's tableau is valid** at its registry entry's point domain and its relative degree
`[field : masking subfield]`. -/
def Domain.LigeroValid (d : Domain) : Prop :=
  match d.entry? with
  | some e => d.ligero.Valid e.points (d.field.degree / d.maskingDegree)
  | none => False

instance (d : Domain) : Decidable d.LigeroValid := by
  unfold Domain.LigeroValid
  split <;> infer_instance

/-- **Every domain's Ligero tableau is valid** (`Ligero.Valid`): the conditions of
`Ligero.MaskRow.TreeLayout.Valid` and `Ligero.MaskTest.hidingOf`, and the transcript's size bounds. The
line certificate and the column bound at the profile's target read numbers the plan does not export
(see the module docstring). -/
def Plan.LigeroShapesValid (P : Plan) : Prop := ∀ d ∈ P.domains, d.LigeroValid

instance (P : Plan) : Decidable P.LigeroShapesValid :=
  inferInstanceAs (Decidable (∀ d ∈ P.domains, _))

/-! ## The transcript -/

/-- **The digest bytes of a protocol hash** (`SPBCS.ProofSystemTranscript.k`): `32` for SHA-256, `48` for
SHA-384; `none` for any other name. -/
def hashBytes (name : String) : Option Nat :=
  if name = "SHA-256" then some 32 else if name = "SHA-384" then some 48 else none

/-- **A domain's streams fit at `k`-byte digests**: its extended Fiat–Shamir points follow the
C++ rule at the default budget `k + fsExtraBytes` and its registry entry's element bytes
(`Domain.FollowsStreamRule`; `SPBCS.ProofSystemTranscript.stream`), and those bytes
are at most `35`. -/
def Domain.StreamsFit (k : Nat) (d : Domain) : Prop :=
  match d.entry? with
  | some e => d.FollowsStreamRule (k + SPBCS.Configurations.fsExtraBytes) e.bytes ∧ e.bytes ≤ 35
  | none => False

instance (k : Nat) (d : Domain) : Decidable (d.StreamsFit k) := by
  unfold Domain.StreamsFit
  split <;> infer_instance

/-- **The transcript fits at `k`-byte digests**: the digest has at most `2^10` bytes
(`SPBCS.ProofSystemTranscript.Bounds.k_le`); every domain's streams fit (`Domain.StreamsFit`); there are at
most two circuits; at most `2^10` columns are opened; the late messages have at most `2^20` bytes. -/
structure Plan.TranscriptFitsAt (P : Plan) (k : Nat) : Prop where
  digest_le : k ≤ 2 ^ 10
  streams : ∀ d ∈ P.domains, d.StreamsFit k
  circuits_le : P.domains.length ≤ 2
  queries_le : (P.domains.map (·.ligero.t)).sum ≤ 2 ^ 10
  messages_le : (P.messages.map (·.bytes)).sum ≤ 2 ^ 20

theorem Plan.transcriptFitsAt_iff (P : Plan) (k : Nat) : P.TranscriptFitsAt k ↔
    k ≤ 2 ^ 10 ∧ (∀ d ∈ P.domains, d.StreamsFit k) ∧ P.domains.length ≤ 2 ∧
      (P.domains.map (·.ligero.t)).sum ≤ 2 ^ 10 ∧ (P.messages.map (·.bytes)).sum ≤ 2 ^ 20 :=
  ⟨fun h => ⟨h.digest_le, h.streams, h.circuits_le, h.queries_le, h.messages_le⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

instance (P : Plan) (k : Nat) : Decidable (P.TranscriptFitsAt k) :=
  decidable_of_iff _ (P.transcriptFitsAt_iff k).symm

/-- **The transcript fits** at the digest bytes of the plan's hash. -/
def Plan.TranscriptFits (P : Plan) : Prop :=
  match hashBytes P.hash with
  | some k => P.TranscriptFitsAt k
  | none => False

instance (P : Plan) : Decidable P.TranscriptFits := by
  unfold Plan.TranscriptFits
  split <;> infer_instance

/-! ## The message spaces -/

/-- **The element bytes of node `name`** of a registry entry: the field's, or a subfield's; `0`
when the entry has no such node. -/
def FieldEntry.bytesOf (e : FieldEntry) (name : String) : Nat :=
  if name = e.spec.name then e.bytes
  else ((e.subfields.find? (·.spec.name = name)).map (·.bytes)).getD 0

/-- **The space a message's elements are written in**: its pad space when it is a subfield message,
else the field (`Field`) or the masking subfield (`Subfield`). -/
def Message.space (d : Domain) (m : Message) : String :=
  if m.subfieldMessage then m.padSpace
  else if m.maskingSpace = "Field" then d.field.name else d.maskingSubfield

/-- **A message's spaces are valid in domain `d`** with registry entry `e`: the masking space is
`Field` or `Subfield`; the pad space is the default (`""`) or a node of the tree (the pad's space,
`Export.Message.padSpace`); a subfield message has a pad space that is a node of the tree, other
than the field unless the field has degree `1` (a prime field is its own prime subfield; the
verifier refuses an encoding outside the pad space); and the message's bytes are its size times the
element bytes of its space (the codec's `Codec.FieldBytes`). -/
structure Message.SpaceIn (d : Domain) (e : FieldEntry) (m : Message) : Prop where
  maskingSpace : m.maskingSpace = "Field" ∨ m.maskingSpace = "Subfield"
  padSpace : m.padSpace = "" ∨ m.padSpace ∈ d.treeNodes
  subfield : m.subfieldMessage = true →
    m.padSpace ∈ d.treeNodes ∧ (m.padSpace ≠ d.field.name ∨ d.field.degree = 1)
  bytes_pos : 0 < e.bytesOf (m.space d)
  bytes_eq : m.bytes = m.size * e.bytesOf (m.space d)

theorem Message.spaceIn_iff (d : Domain) (e : FieldEntry) (m : Message) : m.SpaceIn d e ↔
    (m.maskingSpace = "Field" ∨ m.maskingSpace = "Subfield") ∧
      (m.padSpace = "" ∨ m.padSpace ∈ d.treeNodes) ∧
      (m.subfieldMessage = true →
        m.padSpace ∈ d.treeNodes ∧ (m.padSpace ≠ d.field.name ∨ d.field.degree = 1)) ∧
      0 < e.bytesOf (m.space d) ∧ m.bytes = m.size * e.bytesOf (m.space d) :=
  ⟨fun h => ⟨h.maskingSpace, h.padSpace, h.subfield, h.bytes_pos, h.bytes_eq⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

instance (d : Domain) (e : FieldEntry) (m : Message) : Decidable (m.SpaceIn d e) :=
  decidable_of_iff _ (m.spaceIn_iff d e).symm

/-- **A message's spaces are valid**: its domain exists, has a registry entry, and the message's
spaces are valid in it. -/
def Message.SpaceValid (P : Plan) (m : Message) : Prop :=
  match P.domain m.domain with
  | some d =>
    match d.entry? with
    | some e => m.SpaceIn d e
    | none => False
  | none => False

instance (P : Plan) (m : Message) : Decidable (m.SpaceValid P) := by
  unfold Message.SpaceValid
  split
  · split <;> infer_instance
  · infer_instance

/-- **Every late message's spaces are valid** (`Message.SpaceIn`). Consumed by the late values'
masking spaces (the pads drawn in the pad space) and the message codecs. -/
def Plan.MessageSpacesValid (P : Plan) : Prop := ∀ m ∈ P.messages, m.SpaceValid P

instance (P : Plan) : Decidable P.MessageSpacesValid :=
  inferInstanceAs (Decidable (∀ m ∈ P.messages, _))

/-! ## The plan -/

/-- **A plan is valid**: the conditions on the plan's data hold. The conditions on the program
(`RealizedProgram.ChallengeOrder`, `RealizedProgram.PadOrderValid`, `RealizedProgram.TypeSources`, `RealizedProgram.TargetsAdmit`)
are in `RealizedProgram.Valid`. -/
structure Plan.Valid (P : Plan) : Prop where
  /-- The packing trees are admissible. -/
  packing : P.PackingAdmissible
  /-- Every field decodes. -/
  fields : P.FieldsDecode
  /-- The lookups fit. -/
  lookups : P.LookupsFit
  /-- The no-wrap conditions hold. -/
  noWrap : P.NoWrapHolds
  /-- The Ligero tableaus are valid. -/
  ligero : P.LigeroShapesValid
  /-- The transcript fits. -/
  transcript : P.TranscriptFits
  /-- The message spaces are valid. -/
  messages : P.MessageSpacesValid
  /-- The domain names are distinct. -/
  domainNames : P.DomainNamesDistinct
  /-- The request names are distinct. -/
  requestNames : P.RequestNamesDistinct
  /-- Every resolved domain name is a domain's. -/
  domainsPresent : P.DomainNamesPresent
  /-- The MAC names are distinct, each naming at most one modular equality. -/
  macNames : P.MACNamesDistinct

theorem Plan.valid_iff (P : Plan) : P.Valid ↔
    P.PackingAdmissible ∧ P.FieldsDecode ∧ P.LookupsFit ∧ P.NoWrapHolds ∧
      P.LigeroShapesValid ∧ P.TranscriptFits ∧ P.MessageSpacesValid ∧ P.DomainNamesDistinct ∧
      P.RequestNamesDistinct ∧ P.DomainNamesPresent ∧ P.MACNamesDistinct :=
  ⟨fun h => ⟨h.packing, h.fields, h.lookups, h.noWrap, h.ligero, h.transcript, h.messages,
      h.domainNames, h.requestNames, h.domainsPresent, h.macNames⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

/-- **The plan's names resolve uniquely** exactly when their test passes (`Plan.namesOkB`): the
four name conditions of `Plan.Valid`. -/
theorem Plan.namesOkB_iff (P : Plan) : P.namesOkB = true ↔
    P.DomainNamesDistinct ∧ P.RequestNamesDistinct ∧ P.DomainNamesPresent ∧
      P.MACNamesDistinct := by
  simp only [Plan.namesOkB, Bool.and_eq_true, P.domainNamesDistinctB_iff,
    P.requestNamesDistinctB_iff, P.domainNamesPresentB_iff, P.macNamesDistinctB_iff, and_assoc]

instance (P : Plan) : Decidable P.Valid := decidable_of_iff _ P.valid_iff.symm

end GordieHowe.RealizedProgram.Export
