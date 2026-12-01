-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Native.HonestFull
public import GordieHoweCerts.Generated.MLDSA44.Native.QROMParams.Certified
public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.Setting
public import GordieHowe.Applications.MLDSA44.Frontend.QField
public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.SourceRoleCoverage
public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.HonestWordFacts

public section

/-!
# Checked honest facts for `MLDSA44.Native.QROMParams`

The existing honest-strategy interfaces are supplied by named shape facts, completion checks,
and source-role coverage. Generated Program and Plan definitions are opaque here. Hash and
selection instances consume the separate checked word facts; no program table is evaluated.
-/

namespace GordieHowe.MLDSA44.Native.QROMParams.Honest

open Generated.MLDSA44.Native.QROMParams.Names


open RealizedProgram
open Generated.MLDSA44.Native.QROMParams (interp)
open Generated.MLDSA44.Native.QROMParams (conditions)
open Generated.MLDSA44.Native.QROMParams.ShapeFacts

/-- **The realized program.** -/
abbrev Pg : RealizedProgram := Generated.MLDSA44.Native.QROMParams.Program.program

/-- **The realized program's prime-subfield nodes.** -/
abbrev PN : ℕ → List String :=
  primeNodesOf Generated.MLDSA44.Native.QROMParams.Params.params Generated.MLDSA44.Native.QROMParams.Program.program

/-- **The MAC realization** of `mac.equal`. -/
def macReal : MacRealization :=
  match (Pg.predicate names.macEqual).body with
  | .cross ⟨_, _, _, _, _, r⟩ => r
  | _ => default

/-! ## The program's instance of the honest strategy's class -/

theorem stmtTr (pk : MLDSA44.PublicKey44) (j : ℕ) (hj : j < 512) :
    (castElt (b := 1) (QROMParams.stmtOfKey pk names.tr j) : (interp 1).K) =
      Bits.constBit (MLDSA44.PoP.Compose.trOf pk ⟨j / 8, by omega⟩).toNat (j % 8) := by
  have hf : Pg.valueField names.tr = 1 := valueShape_field value_tr_header.2
  rw [QROMParams.stmtOfKey_apply, QROMParams.stmtOfKeyWith_apply]
  rw [dif_neg (fun h => absurd h.1 (by decide)), dif_neg (fun h => absurd h.1 (by decide)),
    dif_pos ⟨rfl, hj⟩]
  exact castElt_castElt_of_eq hf.symm _

theorem stmtKeyAHat (pk : MLDSA44.PublicKey44) (j : ℕ) (hj : j < 4096) :
    ∃ n : ℕ, (castElt (b := 0) (QROMParams.stmtOfKey pk names.keyAHat j) : (interp 0).K) = n := by
  have hf : Pg.valueField names.keyAHat = 0 := valueShape_field value_key_2ea_5fhat_header.2
  rw [QROMParams.stmtOfKey_apply, QROMParams.stmtOfKeyWith_apply]
  rw [dif_pos ⟨rfl, hj⟩]
  exact ⟨_, castElt_castElt_of_eq hf.symm _⟩

theorem stmtKeyT1 (pk : MLDSA44.PublicKey44) (j : ℕ) (hj : j < 1024) :
    ∃ n : ℕ, (castElt (b := 0) (QROMParams.stmtOfKey pk names.keyT1 j) : (interp 0).K) = n := by
  have hf : Pg.valueField names.keyT1 = 0 := valueShape_field value_key_2et1_header.2
  rw [QROMParams.stmtOfKey_apply, QROMParams.stmtOfKeyWith_apply]
  rw [dif_neg (fun h => absurd h.1 (by decide)), dif_pos ⟨rfl, hj⟩]
  exact ⟨_, castElt_castElt_of_eq hf.symm _⟩

/-- The committed source cells' classes from checked source-role coverage. -/
theorem cell_classes : (List.range Pg.values.length).all (fun v =>
    !Pg.privCellB v || !decide (Pg.IsSourceValue v) ||
      (Pg.valueField v == 1 && (Pg.value v).node.map (·.name) == some "GF(2^16)" &&
        ((names.toMldsaNNames.wordsOwner? v).isSome ||
          (names.hWordCells.map RealizedProgram.Id.val).contains v)) ||
      (Pg.valueField v == 1 && (Pg.value v).node.map (·.name) == some "bit" &&
        (names.hBitCells.map RealizedProgram.Id.val).contains v) ||
      (Pg.valueField v == 0 && (Pg.value v).node.map (·.name) == some "GF(p^1)" &&
        (Native.AValues Pg).contains v)) = true := SourceRoleCoverage.cell_classes

/-- The honest hash facts of the native program at the QROM parameters. -/
instance : MLDSA44.MldsaHHonest Pg where
  words_checks := HonestWordFacts.wordsChecks
  muOut_view := HonestWordFacts.muOut_view
  w1_view := HonestWordFacts.w1_view
  msg_cells := HonestWordFacts.msg_cells
  hashInputs_ne := Generated.MLDSA44.Native.QROMParams.Names.hashInputs_ne
  wordsOwner_checks := Generated.MLDSA44.Native.QROMParams.Names.wordsOwner_checks

/-- The SampleInBall cells of the native program at the QROM parameters. -/
instance : MLDSA44.MldsaHSelHonest Pg where
  sel_cells := HonestWordFacts.sel_cells
  mem_cells := HonestWordFacts.mem_cells
  memCells_ne := Generated.MLDSA44.Native.QROMParams.Names.memCells_ne
  selCells_ne := Generated.MLDSA44.Native.QROMParams.Names.selCells_ne
  cells_notHash := Generated.MLDSA44.Native.QROMParams.Names.cells_notHash
  hPreds_toList := Generated.MLDSA44.Native.QROMParams.Names.hPreds_toList
  hWordCells_eq := Generated.MLDSA44.Native.QROMParams.Names.hWordCells_eq
  hBitCells_eq := Generated.MLDSA44.Native.QROMParams.Names.hBitCells_eq
  memCells_eq := Generated.MLDSA44.Native.QROMParams.Names.memCells_eq

/-- The native program at the QROM parameters draws SampleInBall once. -/
instance : MLDSA44.MldsaHCopies Pg := .of_nil rfl

/-- The program declares no statement bound. -/
theorem noBounds : Pg.declaredRanges = [] := statement_ranges

/-- **`MLDSA44.Native.QROMParams`'s facts of the honest strategy** (`MldsaNativeHonest`), supplied by checked facts. -/
noncomputable instance honest : Native.MldsaNativeHonest Pg RealizedProgram.fq11 gf256 where
  PN := PN
  noBounds := noBounds
  stmtOfKey := QROMParams.stmtOfKey
  bound := conditions.derivable.elim fun _ hD => hD.bound
  wellFormed := conditions.wellFormed
  registered := conditions.model.registered
  lawful := conditions.model.lawful
  macModel := conditions.model.macModel
  keyOf := QROMParams.keyOf_stmtOfKey
  stmtKeyAHat := stmtKeyAHat
  stmtKeyT1 := stmtKeyT1
  stmtTr := stmtTr
  checks := statement_checks
  realPreds := by
    intro q hq
    simp only [realizationPreds_val, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Pg.inSource_of_realization predicate_mac_2eA_role.2
    · exact Pg.inSource_of_realization predicate_range_2enorm_2ez_2etop_role.2
    · exact Pg.inSource_of_type_realization predicate_mac_2eblind_2eboolean_role.2
        (valueShape_role value_mac_2eblind_header.2)
    · exact Pg.inSource_of_realization predicate_mac_2elow_role.2
    · exact Pg.inSource_of_realization predicate_mac_2ehigh_role.2
    · exact Pg.inSource_of_realization predicate_mac_2enowrap_role.2
    · exact Pg.inSource_of_realization predicate_mac_role.2
  preds_cover := Generated.MLDSA44.Native.QROMParams.Names.preds_cover
  copies := .of_nil rfl
  aCells_eq := Generated.MLDSA44.Native.QROMParams.Names.aCells_eq
  aCellOf_roles := Generated.MLDSA44.Native.QROMParams.Names.aCellOf_roles
  keyKinds := ⟨Generated.MLDSA44.Native.QROMParams.ShapeFacts.value_key_2ea_5fhat_kind,
      Generated.MLDSA44.Native.QROMParams.ShapeFacts.value_key_2et1_kind⟩
  a_cells := by
    intro v hv
    simp only [Native.AValues, aCells_val, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv value_h_header.1 value_h_kind, valueShape_field value_h_header.2⟩
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv value_challenge_2ec_header.1 value_challenge_2ec_kind, valueShape_field value_challenge_2ec_header.2⟩
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv value_signature_2ew_header.1 value_signature_2ew_kind, valueShape_field value_signature_2ew_header.2⟩
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv value_hint_2ew1_header.1 value_hint_2ew1_kind, valueShape_field value_hint_2ew1_header.2⟩
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv value_hint_2enonpositive_header.1 value_hint_2enonpositive_kind, valueShape_field value_hint_2enonpositive_header.2⟩
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv
        value_z_2edigit_2elow_header.1 value_z_2edigit_2elow_kind,
        valueShape_field value_z_2edigit_2elow_header.2⟩
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv
        value_z_2edigit_2ehigh_header.1 value_z_2edigit_2ehigh_kind,
        valueShape_field value_z_2edigit_2ehigh_header.2⟩
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv
        value_hint_2eoffset_2edigit_2elow_header.1 value_hint_2eoffset_2edigit_2elow_kind,
        valueShape_field value_hint_2eoffset_2edigit_2elow_header.2⟩
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv
        value_hint_2eoffset_2edigit_2ehigh_header.1 value_hint_2eoffset_2edigit_2ehigh_kind,
        valueShape_field value_hint_2eoffset_2edigit_2ehigh_header.2⟩
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv
        value_hint_2eslack_2edigit_2elow_header.1 value_hint_2eslack_2edigit_2elow_kind,
        valueShape_field value_hint_2eslack_2edigit_2elow_header.2⟩
    · exact ⟨conditions.wellFormed.privCellB_of_kind_priv
        value_hint_2eslack_2edigit_2ehigh_header.1 value_hint_2eslack_2edigit_2ehigh_kind,
        valueShape_field value_hint_2eslack_2edigit_2ehigh_header.2⟩
  z_kind := ⟨_, _, rfl, Generated.MLDSA44.Native.QROMParams.ShapeFacts.value_z_kind⟩
  offset_kind := ⟨_, _, rfl,
      Generated.MLDSA44.Native.QROMParams.ShapeFacts.value_hint_2eoffset_kind⟩
  slack_kind := ⟨_, _, rfl, Generated.MLDSA44.Native.QROMParams.ShapeFacts.value_hint_2eslack_kind⟩
  a_bound := by
    refine ⟨valueShape_field value_z_header.2, valueShape_field value_hint_2eoffset_header.2, valueShape_field value_hint_2eslack_header.2, value_z_header.1, value_hint_2eoffset_header.1, value_hint_2eslack_header.1, ?_, valueShape_size value_h_header.2, valueShape_size value_challenge_2ec_header.2, valueShape_size value_signature_2ew_header.2, valueShape_size value_hint_2ew1_header.2, valueShape_size value_hint_2enonpositive_header.2, valueShape_size value_z_2ecompletion_2elow_header.2, valueShape_size value_z_2ecompletion_2ehigh_header.2, valueShape_size value_range_2estatic_3aA_2e512_header.2⟩
    intro v hv
    simp only [zDigits_val, hintOffsetDigits_val, hintSlackDigits_val, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact valueShape_size value_z_2edigit_2elow_header.2
    · exact valueShape_size value_z_2edigit_2ehigh_header.2
    · exact valueShape_size value_hint_2eoffset_2edigit_2elow_header.2
    · exact valueShape_size value_hint_2eoffset_2edigit_2ehigh_header.2
    · exact valueShape_size value_hint_2eslack_2edigit_2elow_header.2
    · exact valueShape_size value_hint_2eslack_2edigit_2ehigh_header.2
  predicates_length := predicates_length
  macEqualRight_len := by
    have he : Pg.expr names.macEqualRight = _ := expr_mac_2eequal_2eshape_2eright_eq
    have hk : Pg.expr names.macEqualRight ≠ default := by
      rw [he]
      decide
    rw [exprLen_ref conditions.wellFormed.refsOrdered (expr_lt_of_ne_default hk),
      he, exprLen_reindex]
    decide
  macReal := macReal
  macEqual_body := by
    simp only [macEqual_val, macEqualLeft_val, macEqualRight_val, domainH_val, domainA_val]
    obtain ⟨c, h⟩ := PredBody.exists_real_of_eq_cross Generated.MLDSA44.Native.QROMParams.ShapeFacts.predicate_mac_2eequal_body
    have hm : macReal = c := by simp only [macReal, Pg, macEqual_val, h]
    rw [h, hm]
  crossOperands := by
    simp only [macEqualLeft_val, macEqualRight_val, domainH_val, domainA_val]
    apply crossOperandsB_of_operands
    intro p hp dx x dy y k real hb
    obtain ⟨q, hq, hqp⟩ := exists_index_of_mem hp
    have hc : (Pg.predicate q).body.isCross = true := by rw [hqp, hb]; rfl
    have hm := mem_crossPredicateIds_iff.mpr ⟨hq, hc⟩
    rw [cross_predicates] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst q
    obtain ⟨r, hr⟩ := PredBody.exists_real_of_eq_cross predicate_mac_2eequal_body
    rw [hqp, hb] at hr
    cases hr
    exact ⟨rfl, rfl, rfl, rfl⟩
  cell_classes := cell_classes

end GordieHowe.MLDSA44.Native.QROMParams.Honest
