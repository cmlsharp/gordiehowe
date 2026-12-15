-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.HonestFields
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.SourceRoleFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.SourceRoleFacts
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.DigitFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Certified
public import GordieHoweCerts.Applications.MLDSA44.Emulated.HonestFull
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Statement
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Frontend.Basic
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Honest

@[expose] public section

/-!
# GordieHowe: the checked honest facts of the emulated source of `MLDSA44.Ring.Carrier.V2QParams`

The program's instance of the honest strategy's class (`MldsaEmulatedHonest`) at its digit layout
(`GordieHowe.MLDSA44.Emulated.V2QCarrierSource.layout`), on the tables of
`GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Program.program`: the crossing `mac.equal` and the
operands of every cross-field `equal`, the statement's values and the committed source cells'
classes. These read the program's gadgets by index; the program-wide facts the honest strategy
reads are its honest roles (`GordieHowe.ProgramConditions.roles`). The bound values' facts come
from the realization condition (`GordieHowe.CoreConditions.derivable`, `DerivationsValid.bound`).
-/

namespace GordieHowe.MLDSA44.Emulated.V2QCarrierSource.Honest

open Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Names

open RealizedProgram
open Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource (interp)
open Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource (core)

/-- **The realized program.** -/
abbrev Pg : RealizedProgram := Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Program.program

/-- **The plan's prime-subfield nodes.** -/
abbrev PN : ℕ → List String :=
  primeNodesOf Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Params.params
    Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Program.program

/-- **The MAC realization** of `mac.equal`. -/
def macReal : MacRealization :=
  match (Pg.predicate (Emulated.MldsaENames.macEqual Pg)).body with
  | .cross c => c.mac
  | _ => default

/-- The native program's domain `H` honest facts at the emulated program's native program. -/
instance : MLDSA44.MldsaHHonest (Emulated.MldsaEmbed.nat Pg) :=
  inferInstanceAs (MLDSA44.MldsaHHonest Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Program.program)

/-- The native program's selection facts at the emulated program's native program. -/
instance : MLDSA44.MldsaHSelHonest (Emulated.MldsaEmbed.nat Pg) :=
  inferInstanceAs (MLDSA44.MldsaHSelHonest Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Program.program)

/-- The native source program draws SampleInBall's challenges once: no second-draw bodies. -/
instance : MLDSA44.MldsaHCopies (Emulated.MldsaEmbed.nat Pg) := .of_nil rfl

/-! ## The program's instance of the honest strategy's class -/

/-- Each digit of the layout is a committed cell with the witness's size and field. -/
theorem digit_cells {u : ℕ} (hu : u ∈ V2QCarrierSource.layout.digitValues) :
    Pg.privCellB u = true ∧ (Pg.value u).size = 1024 ∧ Pg.valueField u = 0 := by
  have hw : u ∈ Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Names.names.signatureWDigits.map
      RealizedProgram.Id.val ∨
      u ∈ Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Names.names.zDigits.map RealizedProgram.Id.val ∨
      u ∈ Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Names.names.hintOffsetDigits.map
          RealizedProgram.Id.val ∨
      u ∈ Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Names.names.hintSlackDigits.map
          RealizedProgram.Id.val := by
    simpa only [Emulated.MldsaELayout.digitValues, V2QCarrierSource.layout, List.mem_append, or_assoc]
        using hu
  rcases hw with h | h | h | h
  · exact DigitFacts.w_cells h
  · exact DigitFacts.z_cells h
  · exact DigitFacts.offset_cells h
  · exact DigitFacts.slack_cells h

/-- **Every source-role row is of a class** (`Emulated.cellRowClass`), decided over the
generated rows. -/
theorem cellRows : Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.SourceRoles.roles.all
    (fun r => decide (Emulated.cellRowClass Pg r)) = true := by
  rw [Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.SourceRoles.roles_eq]
  decide +kernel

end GordieHowe.MLDSA44.Emulated.V2QCarrierSource.Honest

namespace GordieHowe.MLDSA44.Emulated.V2QCarrierSource

open Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Names

open RealizedProgram
open Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource (interp)
open Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource (core)
open Honest

/-- **The statement of an honest input**: its key and context, whose `ExpandA` finishes within the
byte budget since its signature verifies. -/
def keyStmtOf (i : MLDSA44.HonestInput) : KeyStmt :=
  ⟨i.y.pk, i.valid.verify.expandA⟩

/-- **the emulated source of `MLDSA44.Ring.Carrier.V2QParams`'s facts of the honest strategy** (`MldsaEmulatedHonest`),
supplied by checked facts. -/
noncomputable instance honest :
    Emulated.MldsaEmulatedHonest Pg RealizedProgram.gold4 gf256 where
  stmtOfKey := stmtOfKey
  PN := PN
  bound := core.derivable.elim fun _ hD => hD.bound
  keyOf := keyOf_stmtOfKey
  stmt_tr := Emulated.stmtOfKey_tr
  hCells := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.SourceRoleFacts.rolesOk.privCells_embedded
    Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.value_w1_2ewords_private_field_sources
    (by rw [Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.SourceRoles.roles_eq]; decide +kernel)
    Pg embedding core.wellFormed
  eOf_val := by decide +kernel
  a_nodup := by decide +kernel
  a_cells := Emulated.a_cells_of core.wellFormed
    (by
      rw [aFixedCells_eq]
      intro v hv
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_h_header.1,
          Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_h_kind, by shape_decide⟩
      · exact ⟨Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_challenge_2ec_header.1,
          Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_challenge_2ec_kind, by shape_decide⟩
      · exact ⟨Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_hint_2ew1_header.1,
          Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_hint_2ew1_kind, by shape_decide⟩
      · exact ⟨Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_hint_2enonpositive_header.1,
          Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_hint_2enonpositive_kind,
          by shape_decide⟩)
    (fun _ h => ⟨(digit_cells h).1, (digit_cells h).2.2⟩)
  z_kind := Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_z_kind
  signatureW_kind := Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_signature_2ew_kind
  hintOffset_kind := Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_hint_2eoffset_kind
  hintSlack_kind := Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_hint_2eslack_kind
  boundVals := by shape_decide
  digitSizes := fun _ h => (digit_cells h).2.1
  h_size := by shape_decide
  challengeC_size := by shape_decide
  hintW1_size := by shape_decide
  hintNonpositive_size := by shape_decide
  wFits := ⟨by decide, by decide, by decide⟩
  zFits := ⟨by decide, by decide, by decide⟩
  offsetFits := ⟨by decide, by decide, by decide⟩
  slackFits := ⟨by decide, by decide, by decide⟩
  offsetRoom := by decide
  wellFormed := core.wellFormed
  registered := core.model.registered
  lawful := core.model.lawful
  macModel := core.model.macModel
  bounded i := stmtOf_eq (keyStmtOf i) ▸ stmtBounded_stmtOf (keyStmtOf i)
  checks := Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.statement_checks
  realPreds := Emulated.realPreds_of fun _ hq =>
    (Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.NameFacts.realizationPreds_mem_iff.1 hq).2
  coverage := Emulated.coverage_of
    -- Every held pair's native predicate is domain `H`'s, decided once as a list.
    (by decide +kernel)
    -- Every predicate is a held pair's target or one of the program's own, decided per predicate.
    (by
      rw [Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.predicates_length]
      decide +kernel)
  len6 := by shape_decide
  macReal := macReal
  hb := Emulated.hb_of fun _ h => by
    -- The body fact names the realization, a MAC.
    open Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts in
    have h0 := predicate_mac_2eequal_body
    cases (CrossPred.mk.inj (PredBody.cross.inj (h0.symm.trans h))).2.2.2.2.2
    simp only [macReal, h, CrossPred.mac_mk_mac]
  crossOperands := Emulated.crossOperands_of
    Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.cross_predicates
  cell_classes := Emulated.cell_classes_of
    Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.SourceRoleFacts.rolesOk
    cellRows
    (Emulated.stmtBound_not_priv Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_z_kind
      Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_signature_2ew_kind
      Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_hint_2eoffset_kind
      Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.ShapeFacts.value_hint_2eslack_kind)
  secondDrawCorr _ _ h := by
    simp [show (Emulated.MldsaEmbed.natNames (program := Pg)).secondDrawPreds = [] from rfl] at h

end GordieHowe.MLDSA44.Emulated.V2QCarrierSource
