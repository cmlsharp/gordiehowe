-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Data
public import GordieHoweNative.Language.ProofParams
public import GordieHoweNative.Language.OpeningMatch
public import GordieHoweNative.Language.PackingDesc
public import GordieHoweNative.Language.RealizedProgram.WithPlan
public import GordieHoweNative.Language.RealizedProgram.Structure
public import GordieHoweNative.Language.RealizedProgram.Annotations
public import GordieHoweNative.Language.Realizations.Derivation.Basic
public import GordieHoweNative.Language.Completeness.Deriv
public import GordieHoweNative.Language.Completeness.Basic
public import GordieHoweNative.ProofSystem.Program.Figures
public import GordieHoweNative.Language.RealizedProgram.Shapes
public import GordieHoweNative.Language.RealizedProgram.SourceRoles
public import GordieHoweNative.Language.Realizations.SelectionCheck

/-!
# GordieHowe: a program's data

`ProgramData`: everything the compiler emits about one program: its computational inputs
(`RuntimeInputs`: the realized program, its plan, the field table, the tableaus and the figures;
`CompletionInputs`: the structure records and the completion certificate), and the witnesses only
its check reads (the hints, the GKR certificates, the shapes, and an optional source-role table).
Each
program's value is a constructor literal of named constants
(`GordieHowe.Generated.<App>.<Params>.data`), so each projection is one unfolding and one
projection step.

The field table, the figures and the shapes (the kinds and body parts of the values and predicates
the application frontends name, `RealizedProgram.ShapeClaim`) are small data. Every type the proof system states per domain or
per circuit is computed from the field table (`FieldTable.interp`, `FieldTable.domainField`) and
the field registry (`GordieHowe/Applications/FieldInterps/Registry.lean`), never from `program` or
`plan`.

The program's check, its parts' soundness and the conditions they give are library code in
`GordieHowe`.
-/

@[expose] public section

namespace GordieHowe

open RealizedProgram

/-! ## Descriptors -/

/-- **The fields the library interprets**, one per Lean field of the registry
(`GordieHowe/Applications/FieldInterps/Registry.lean`, `FieldKey.interp`). -/
inductive FieldKey where
  /-- `GF(2^128)` (`RealizedProgram.gf128`). -/
  | gf128
  /-- `GF(2^256)` (`RealizedProgram.gf256`). -/
  | gf256
  /-- `F_q^6`, `q = 8380417` (`RealizedProgram.fq6`). -/
  | fq6
  /-- `F_q^9`, `q = 12289` (`RealizedProgram.fq9`). -/
  | fq9
  /-- `F_q^11`, `q = 8380417` (`RealizedProgram.fq11`). -/
  | fq11
  /-- `F_q^20`, `q = 12289` (`RealizedProgram.fq20`). -/
  | fq20
  /-- Goldilocks² (`RealizedProgram.gold2`). -/
  | gold2
  /-- Goldilocks⁴ (`RealizedProgram.gold4`). -/
  | gold4
  /-- The P-256 base field (`RealizedProgram.p256`). -/
  | p256
  deriving DecidableEq, Repr, Inhabited

/-- **The shape of a program's interpretation**: one field for every field identifier (`one`), or
field `0` and one field for every other identifier (`two`, `Interp.twoField`), with the
opaque-function set. -/
inductive InterpDesc where
  /-- Field `k` for every identifier. -/
  | one (k : FieldKey) (o : OpaqueKey)
  /-- Field `k0` for identifier `0`, `k1` for every other. -/
  | two (k0 k1 : FieldKey) (o : OpaqueKey)
  deriving DecidableEq, Repr, Inhabited

/-- **The descriptor's opaque-function set.** -/
@[reducible] def InterpDesc.opaque : InterpDesc → OpaqueKey
  | .one _ o => o
  | .two _ _ o => o

/-- **The key of field identifier `f`**: `one`'s key, or `two`'s first key at `0` and its second
key elsewhere. -/
@[reducible] def InterpDesc.key : InterpDesc → Nat → FieldKey
  | .one k _, _ => k
  | .two k0 _ _, 0 => k0
  | .two _ k1 _, _ + 1 => k1

/-- **Entry `i` of a short list of naturals**, `0` past its end: structural and reducible, so on a
literal list and a literal index it reduces at reducible transparency. -/
@[reducible] def nthOr : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nthOr l n

/-! ## Small data -/

/-- **The field table of a program**: the interpretation's shape, each domain's field identifier,
each circuit's domain, each field identifier's packing descriptor, and a claim the compiler may
state and a check confirms: the program has no field-form `mod_q` (`noFieldForm`). The flag at
`false` claims nothing. -/
structure FieldTable where
  /-- The interpretation's shape and opaque-function set. -/
  interp : InterpDesc
  /-- Domain `i`'s field identifier. -/
  domainFields : List Nat
  /-- Circuit `c`'s domain. -/
  circuitDomains : List Nat
  /-- Field identifier `f`'s packing descriptor. -/
  packing : List PackingDesc
  /-- When `true`, the program has no field-form `mod_q`; `false` makes no claim. -/
  noFieldForm : Bool
  deriving Repr, Inhabited

/-- Domain `i`'s field identifier. -/
@[reducible] def FieldTable.domainField (t : FieldTable) (i : Nat) : Nat := nthOr t.domainFields i

/-- Circuit `c`'s domain. -/
@[reducible] def FieldTable.circuitDomain (t : FieldTable) (c : Nat) : Nat :=
  nthOr t.circuitDomains c

/-- Circuit `c`'s field identifier: its domain's. -/
@[reducible] def FieldTable.circuitField (t : FieldTable) (c : Nat) : Nat :=
  t.domainField (t.circuitDomain c)

/-- **The figure choices of a program**: the configuration's inputs from which the Lean computes
the figures (`FigCheck.figuresOf`). The round errors' exponent, the Chernoff exponent and point,
each domain's largest array, largest challenge read, reads besides its first combination and
stream grants (in domain order), and each challenge's source error fraction (in challenge order;
`(0, 1)` at a challenge that is no source). -/
structure FigureChoices where
  /-- The exponent of the round errors' denominator. -/
  errorExp : Nat
  /-- The Chernoff exponent of the loads. -/
  chernoff : Nat
  /-- The numerator of the Chernoff point. -/
  zNum : Nat
  /-- The denominator of the Chernoff point. -/
  zDen : Nat
  /-- Each domain's largest array. -/
  maxArray : List Nat
  /-- Each domain's largest challenge read. -/
  maxRead : List Nat
  /-- Each domain's reads besides its first combination. -/
  restRead : List Nat
  /-- Each domain's stream grants. -/
  grants : List ForkGrants
  /-- Each challenge's source error fraction. -/
  sourceErrors : List (Nat × Nat)
  deriving Inhabited

/-- **Challenge `j`'s source error fraction**: its entry, `(0, 1)` past the list's end. The check
requires one entry per challenge. -/
@[expose] def FigureChoices.src (c : FigureChoices) (j : Nat) : Nat × Nat :=
  c.sourceErrors.getD j (0, 1)

/-- **The figures' data of a program**: the figure choices and the figures, which the Lean
printer computes from the program's data and the choices (`scripts/print_figures.sh`) and the
check compares with that computation. -/
structure FiguresData where
  /-- The figure choices. -/
  choices : FigureChoices
  /-- The figures. -/
  figures : ProgramFigures

/-- **The computational inputs of a program**: everything its proof system and certified data
read. The realized program, its plan, the field table, each domain's Ligero tableau descriptor
and the figures. Every definition the proof system reads is a function of these inputs
(`GordieHowe/Applications/Program/Conditions.lean`, `Runtime.lean`). -/
structure RuntimeInputs where
  /-- The realized program. -/
  program : RealizedProgram
  /-- The proof's parameters. -/
  params : ProofParams
  /-- The field table. -/
  fieldTable : FieldTable
  /-- The figures' data; none at a program certified only for its proof system. -/
  figures : Option FiguresData

/-- **The computational inputs of the honest strategy**: the structure records, the completion
certificate's generators and derivations, and the honest nodes (the packing nodes known to
contain `1`). -/
structure CompletionInputs where
  /-- The structure records. -/
  records : Structure
  /-- The completion certificate's generators. -/
  gens : Gens
  /-- The completion certificate's derivations. -/
  cderivs : CDerivations
  /-- The honest nodes. -/
  nodes : List (Nat × String)

/-- **The hints**: the certificates that make the checks local and that only the program's check
reads. The expression annotations, the derivations, and checked assignment-read rows. -/
structure Hints where
  /-- The expression annotations. -/
  exprAnn : ExprAnn
  /-- The derivations of the realization. -/
  derivs : Derivations
  /-- Exact assignment-read rows, checked against the prefix recurrence. Rows are required:
  the empty default passes only for a program with no values; nonempty programs reject
  omitted rows. Every exporter emits them. -/
  assignmentReads : List (List Nat) := []

/-- **Everything the compiler emits about one program** (module docstring): the computational
inputs of the proof system (`inputs`) and of the honest strategy (`completion`), and the
witnesses only the program's check reads. `d.program` is `d.inputs.program`, and a definition
of `RuntimeInputs` applies to `d` as `d.inputs`. -/
structure ProgramData extends inputs : RuntimeInputs, completion : CompletionInputs where
  /-- The hints. -/
  hints : Hints
  /-- The GKR certificate of each circuit. -/
  circuits : List CircuitData
  /-- The shapes the application frontends read. -/
  shapes : List ShapeClaim
  /-- Optional source-role assignments. Runtime consumers use their separate computable constant. -/
  sourceRoles : Option (List SourceRoleEntry) := none
  /-- The table selections' certificates (`RealizedProgram.SelCert`, one per `select_row`). -/
  selections : List RealizedProgram.SelCert := []

/-- **The figure choices of a program**: its figures' data's; empty choices without figures. -/
@[expose] def RuntimeInputs.choices (r : RuntimeInputs) : FigureChoices :=
  match r.figures with
  | some F => F.choices
  | none => ⟨0, 0, 0, 1, [], [], [], [], []⟩

/-- **The figures of a program**: its figures' data's; zero figures without figures, at the
Chernoff point's denominator `1` of the empty choices (`RuntimeInputs.choices`). -/
@[expose] def RuntimeInputs.figs (r : RuntimeInputs) : ProgramFigures :=
  match r.figures with
  | some F => F.figures
  | none => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, false, false, .unsealed⟩

/-- **Challenge `j`'s source error fraction** (`FigureChoices.src`). -/
@[expose] def RuntimeInputs.sourceErrors (r : RuntimeInputs) (j : Nat) : Nat × Nat :=
  r.choices.src j

/-- **Domain `i`'s tableau descriptor**: the Ligero tableau of its opening parameters; none when
the parameters have no domain `i` or its opening test is the evaluation test. -/
def RuntimeInputs.tableauDesc? (r : RuntimeInputs) (i : Nat) : Option TableauDesc :=
  (r.params.domains[i]?).bind (·.opening.tableau?)

namespace ProgramData

variable (d : ProgramData)

/-- **The shapes part**: every shape claim holds of the program (`RealizedProgram.shapesB`; its
soundness `ProgramData.shapes_sound`). -/
def shapesB : Bool := d.program.shapesB d.shapes

/-- **The source-role part**, requiring complete source assignments when a table is present. -/
def sourceRolesB : Bool := sourceRolesPartB d.program d.sourceRoles

end ProgramData

end GordieHowe
