-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Emulated.QROMParams.Certified
public import GordieHoweCerts.Applications.MLDSA44.Emulated.HonestFull
public import GordieHoweCerts.Applications.MLDSA44.Emulated.QROMParams.Setting
public import GordieHoweCerts.Applications.MLDSA44.Emulated.QROMParams.Frontend.Basic
public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.Facts
public import GordieHoweCerts.Applications.MLDSA44.Emulated.QROMParams.SourceRoleCoverage
public import GordieHoweCerts.Applications.MLDSA44.Emulated.QROMParams.SourceCellCoverage
public import GordieHoweCerts.Applications.MLDSA44.Emulated.QROMParams.DigitFacts

@[expose] public section

/-!
# GordieHowe: the checked honest facts of `MLDSA44.Emulated.QROMParams`

The program's instance of the honest strategy's class (`MldsaEmulatedHonest`) at its digit layout
(`GordieHowe.MLDSA44.Emulated.QROMParams.layout`), on the tables of
`GordieHowe.Generated.MLDSA44.Emulated.QROMParams.Program.program`: the crossing `mac.equal` and the operands of every cross-field
`equal`, the statement's values and the committed source cells' classes. These read the program's
gadgets by index; the program-wide facts the honest strategy reads are its honest roles
(`GordieHowe.ProgramConditions.roles`). The bound values' facts come from the realization condition
(`GordieHowe.CoreConditions.derivable`, `DerivationsValid.bound`).
-/

namespace GordieHowe.MLDSA44.Emulated.QROMParams.Honest

open Generated.MLDSA44.Emulated.QROMParams.Names

open RealizedProgram
open Generated.MLDSA44.Emulated.QROMParams (interp)
open Generated.MLDSA44.Emulated.QROMParams (conditions)

/-- **The realized program.** -/
abbrev Pg : RealizedProgram := Generated.MLDSA44.Emulated.QROMParams.Program.program

/-- **The plan's prime-subfield nodes.** -/
abbrev PN : ℕ → List String :=
  primeNodesOf Generated.MLDSA44.Emulated.QROMParams.Params.params Generated.MLDSA44.Emulated.QROMParams.Program.program

/-- **The MAC realization** of `mac.equal`. -/
def macReal : MacRealization :=
  match (Pg.predicate (Emulated.MldsaENames.macEqual Pg)).body with
  | .cross ⟨_, _, _, _, _, r⟩ => r
  | _ => default

/-- The native program's domain `H` honest facts at the emulated program's native program. -/
instance : MLDSA44.MldsaHHonest (Emulated.MldsaEmbed.nat Pg) :=
  inferInstanceAs (MLDSA44.MldsaHHonest Generated.MLDSA44.Native.QROMParams.Program.program)

/-- The native program's selection facts at the emulated program's native program. -/
instance : MLDSA44.MldsaHSelHonest (Emulated.MldsaEmbed.nat Pg) :=
  inferInstanceAs (MLDSA44.MldsaHSelHonest Generated.MLDSA44.Native.QROMParams.Program.program)

/-- The native program's second-draw bodies (none) at the emulated program's native program. -/
instance : MLDSA44.MldsaHCopies (Emulated.MldsaEmbed.nat Pg) :=
  inferInstanceAs (MLDSA44.MldsaHCopies Generated.MLDSA44.Native.QROMParams.Program.program)

/-! ## The program's instance of the honest strategy's class -/

/-- A value read in the field it was cast to and back is itself. -/
theorem castElt_back {a b : ℕ} (h : b = a) (x : (interp a).K) :
    castElt (b := a) (castElt (a := a) (b := b) x) = x := by
  subst h
  simp

theorem stmt_tr (pk : MLDSA44.PublicKey44) (j : ℕ) (hj : j < 512) :
    (castElt (b := 1) (QROMParams.stmtOfKey pk Generated.MLDSA44.Emulated.QROMParams.Names.names.tr
        j) : (interp 1).K) =
      Bits.constBit (MLDSA44.PoP.Compose.trOf pk ⟨j / 8, by omega⟩).toNat (j % 8) := by
  unfold QROMParams.stmtOfKey QROMParams.stmtOfKeyWith
  rw [dif_neg (fun h => absurd h.1 (by decide)), dif_neg (fun h => absurd h.1 (by decide)), dif_pos
      ⟨rfl, hj⟩]
  exact castElt_back (by shape_decide) _

/-- Each digit of the layout is a committed cell with the witness's size and field. -/
theorem digit_cells {u : ℕ} (hu : u ∈ QROMParams.layout.digitValues) :
    Pg.privCellB u = true ∧ (Pg.value u).size = 1024 ∧ Pg.valueField u = 0 := by
  have hw : u ∈ Generated.MLDSA44.Emulated.QROMParams.Names.names.signatureWDigits.map
      RealizedProgram.Id.val ∨
      u ∈ Generated.MLDSA44.Emulated.QROMParams.Names.names.zDigits.map RealizedProgram.Id.val ∨
      u ∈ Generated.MLDSA44.Emulated.QROMParams.Names.names.hintOffsetDigits.map
          RealizedProgram.Id.val ∨
      u ∈ Generated.MLDSA44.Emulated.QROMParams.Names.names.hintSlackDigits.map
          RealizedProgram.Id.val := by
    simpa only [Emulated.MldsaELayout.digitValues, QROMParams.layout, List.mem_append, or_assoc]
        using hu
  rcases hw with h | h | h | h
  · exact DigitFacts.w_cells h
  · exact DigitFacts.z_cells h
  · exact DigitFacts.offset_cells h
  · exact DigitFacts.slack_cells h

/-- The committed source cells' classes from checked source-role coverage. -/
theorem cell_classes : (List.range Pg.values.length).all (fun v =>
    !Pg.privCellB v || !decide (Pg.IsSourceValue v) ||
      (Pg.valueField v == 1 && (Pg.value v).node.map (·.name) == some "GF(2^16)" &&
        (Emulated.eOf Pg v).any fun u => ((Emulated.MldsaEmbed.natNames (program := Pg)).wordsOwner?
            u).isSome ||
          ([Generated.MLDSA44.Native.QROMParams.Names.names.w1Words,
              Generated.MLDSA44.Native.QROMParams.Names.names.muOutWords,
              Generated.MLDSA44.Native.QROMParams.Names.names.selectThresholdWords,
              Generated.MLDSA44.Native.QROMParams.Names.names.memReadValue,
              Generated.MLDSA44.Native.QROMParams.Names.names.memCEnc,
            Generated.MLDSA44.Native.QROMParams.Names.names.memFinalOrigin,
                Generated.MLDSA44.Native.QROMParams.Names.names.memUnit,
                Generated.MLDSA44.Native.QROMParams.Names.names.memOrigin].map
                RealizedProgram.Id.val).contains u) ||
      (Pg.valueField v == 1 && (Pg.value v).node.map (·.name) == some "bit" &&
        (Emulated.eOf Pg v).any fun u => ([Generated.MLDSA44.Native.QROMParams.Names.names.msg,
            Generated.MLDSA44.Native.QROMParams.Names.names.msgInMessage,
            Generated.MLDSA44.Native.QROMParams.Names.names.selectJ,
            Generated.MLDSA44.Native.QROMParams.Names.names.memReadOrigin].map
          RealizedProgram.Id.val).contains u) ||
      (Pg.valueField v == 0 && (Pg.value v).node.map (·.name) == some "GF(p^1)" &&
        (Emulated.aValues Pg QROMParams.layout).contains v)) = true :=
  SourceCellCoverage.cell_classes

end GordieHowe.MLDSA44.Emulated.QROMParams.Honest

namespace GordieHowe.MLDSA44.Emulated.QROMParams

open Generated.MLDSA44.Emulated.QROMParams.Names

open RealizedProgram
open Generated.MLDSA44.Emulated.QROMParams (interp)
open Generated.MLDSA44.Emulated.QROMParams (conditions)
open Honest

/-- **The statement of an honest input**: its key and context, whose `ExpandA` finishes within the
byte budget since its signature verifies. -/
def keyStmtOf (i : MLDSA44.HonestInput) : KeyStmt :=
  ⟨i.y.pk, i.valid.verify.expandA⟩

/-- **`MLDSA44.Emulated.QROMParams`'s facts of the honest strategy** (`MldsaEmulatedHonest`), supplied by checked facts. -/
noncomputable instance honest :
    Emulated.MldsaEmulatedHonest Pg RealizedProgram.gold4 gf256 where
  stmtOfKey := stmtOfKey
  PN := PN
  bound := conditions.derivable.elim fun _ hD => hD.bound
  keyOf := keyOf_stmtOfKey
  stmt_tr := Honest.stmt_tr
  hCells := SourceRoleCoverage.hCells
    (by rw [Generated.MLDSA44.Native.QROMParams.SourceRoles.roles_eq]; decide +kernel)
    Pg embedding conditions.wellFormed
  eOf_val := by decide +kernel
  a_nodup := by decide +kernel
  a_cells := by
    intro v hv
    change v ∈ [names.h, names.challengeC, names.hintW1, names.hintNonpositive].map
        RealizedProgram.Id.val ++
      QROMParams.layout.digitValues at hv
    rcases List.mem_append.mp hv with h | h
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨conditions.wellFormed.privCellB_of_kind_priv
          Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_h_header.1
          Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_h_kind,
          Generated.MLDSA44.Emulated.QROMParams.Reads.field59⟩
      · exact ⟨conditions.wellFormed.privCellB_of_kind_priv
          Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_challenge_2ec_header.1
          Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_challenge_2ec_kind,
          Generated.MLDSA44.Emulated.QROMParams.Reads.field60⟩
      · exact ⟨conditions.wellFormed.privCellB_of_kind_priv
          Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_hint_2ew1_header.1
          Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_hint_2ew1_kind,
          Generated.MLDSA44.Emulated.QROMParams.Reads.field63⟩
      · exact ⟨conditions.wellFormed.privCellB_of_kind_priv
          Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_hint_2enonpositive_header.1
          Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_hint_2enonpositive_kind,
          Generated.MLDSA44.Emulated.QROMParams.Reads.field64⟩
    · exact ⟨(digit_cells h).1, (digit_cells h).2.2⟩
  z_kind := Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_z_kind
  signatureW_kind := Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_signature_2ew_kind
  hintOffset_kind := Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_hint_2eoffset_kind
  hintSlack_kind := Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.value_hint_2eslack_kind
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
  wellFormed := conditions.wellFormed
  registered := conditions.model.registered
  lawful := conditions.model.lawful
  macModel := conditions.model.macModel
  bounded i := stmtOf_eq (keyStmtOf i) ▸ stmtBounded_stmtOf (keyStmtOf i)
  checks := Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.statement_checks
  realPreds := by
    simp only [Generated.MLDSA44.Emulated.QROMParams.Names.realizationPreds_val,
        List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    shape_decide
  coverage := by
    -- The held pairs land on the run `heldPreds`, decided once as a list; the predicates outside
    -- it are decided one by one against the short cases.
    have hheld : ∀ p ∈ Emulated.MldsaEmbed.held Pg,
        ((Emulated.MldsaEmbed.natNames (program := Pg)).hPreds.lo : ℕ) ≤ p.1 ∧
          p.1 ≤ (Emulated.MldsaEmbed.natNames (program := Pg)).hPreds.hi := by
      decide +kernel
    have htgt : (Emulated.MldsaEmbed.held Pg).map Prod.snd =
        (Emulated.MldsaENames.heldPreds Pg).toList := by
      decide +kernel
    intro q hq
    rw [Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.predicates_length] at hq
    have hlo : ((Emulated.MldsaENames.heldPreds Pg).lo : ℕ) = _ :=
        Generated.MLDSA44.Emulated.QROMParams.Names.heldPreds_lo_val
    have hhi : ((Emulated.MldsaENames.heldPreds Pg).hi : ℕ) = _ :=
        Generated.MLDSA44.Emulated.QROMParams.Names.heldPreds_hi_val
    by_cases h : ((Emulated.MldsaENames.heldPreds Pg).lo : ℕ) ≤ q ∧ q ≤
        (Emulated.MldsaENames.heldPreds Pg).hi
    · left
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (htgt ▸ RealizedProgram.IdRange.mem_toList.2 h)
      exact ⟨p, hp, rfl, Or.inl (hheld p hp)⟩
    · right
      have hm : q ∈ List.range (Emulated.MldsaENames.heldPreds Pg).lo ++
          [(Emulated.MldsaENamesV1.mac Pg),
          (Emulated.MldsaENames.signatureRelationSource Pg), (Emulated.MldsaENames.macEqual Pg)].map
              RealizedProgram.Id.val := by
        simp only [List.mem_append, List.mem_range, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, Generated.MLDSA44.Emulated.QROMParams.Names.mac_val,
              Generated.MLDSA44.Emulated.QROMParams.Names.signatureRelationSource_val,
              Generated.MLDSA44.Emulated.QROMParams.Names.macEqual_val]
        omega
      clear h hq
      revert q
      decide +kernel
  len6 := Generated.MLDSA44.Emulated.QROMParams.Reads.lenRef6
  macReal := macReal
  hb := by
    rw [Generated.MLDSA44.Emulated.QROMParams.Names.macEqualLeft_val,
        Generated.MLDSA44.Emulated.QROMParams.Names.macEqualRight_val,
        Generated.MLDSA44.Emulated.QROMParams.Names.macEqual_val,
        Generated.MLDSA44.Emulated.QROMParams.Names.domainH_val,
      Generated.MLDSA44.Emulated.QROMParams.Names.domainA_val]
    obtain ⟨c, h⟩ := PredBody.exists_real_of_eq_cross Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.predicate_mac_2eequal_body
    have hm : macReal = c :=
        by simp only [macReal, Pg, Generated.MLDSA44.Emulated.QROMParams.Names.macEqual_val, h]
    rw [h, hm]
  crossOperands := by
    rw [Generated.MLDSA44.Emulated.QROMParams.Names.macEqualLeft_val,
        Generated.MLDSA44.Emulated.QROMParams.Names.macEqualRight_val]
    apply crossOperandsB_of_operands
    intro p hp dx x dy y k real hb
    obtain ⟨q, hq, hqp⟩ := exists_index_of_mem hp
    have hc : (Pg.predicate q).body.isCross = true := by rw [hqp, hb]; rfl
    have hm := mem_crossPredicateIds_iff.mpr ⟨hq, hc⟩
    rw [Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.cross_predicates] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst q
    obtain ⟨r, hr⟩ := PredBody.exists_real_of_eq_cross Generated.MLDSA44.Emulated.QROMParams.ShapeFacts.predicate_mac_2eequal_body
    rw [hqp, hb] at hr
    cases hr
    exact ⟨rfl, rfl, rfl, rfl⟩
  cell_classes := cell_classes
  secondDrawCorr _ _ h := by
    simp [show (Emulated.MldsaEmbed.natNames (program := Pg)).secondDrawPreds = [] from rfl] at h

end GordieHowe.MLDSA44.Emulated.QROMParams
