-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.Falcon512.Native.QROMParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Native.QROMParams.SourceRoleFacts
public import GordieHoweCerts.Applications.Falcon512.Native.HonestFull
public import GordieHowe.Language.Honest.SourceRoles
public import GordieHoweCerts.Applications.Falcon512.Native.QROMParams.Frontend.HashFacts
public import GordieHoweCerts.Applications.Falcon512.Native.QROMParams.Frontend.AlgebraFacts

@[expose] public section

/-!
# GordieHowe: the gadget facts of `Falcon512.Native.QROMParams`

The program's instances of the honest strategy's classes, from its checked shape facts and source
roles: the hash's, the selection's, the norm's and domain `A`'s facts, the values' distinctness, the
operands of every cross-field `equal`, the covering of the source predicates and the committed
source cells' classes (`FalconHonestFull`).
-/

namespace GordieHowe.Falcon512.Native.QROMParams

open RealizedProgram
open Generated.Falcon512.Native.QROMParams.Program
open Generated.Falcon512.Native.QROMParams.ShapeFacts
open Generated.Falcon512.Native.QROMParams.Names (names realizationPreds_val normValues_val)
open HashShapeFacts

/-- The honest hash facts of the program of `Falcon512.Native.QROMParams`. -/
instance : FalconHHonest program where
  words_checks := words_checks
  state_checks := ⟨isBitsB_of_kind value_h2p_2eshake_2estate_kind, Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_h2p_2eshake_2estate_2ewords_header.1 value_h2p_2eshake_2estate_2ewords_kind,
    valueShape_field value_h2p_2eshake_2estate_header.2, valueShape_field value_h2p_2eshake_2estate_2ewords_header.2, valueShape_size value_h2p_2eshake_2estate_header.2, valueShape_size value_h2p_2eshake_2estate_2ewords_header.2, valueType_nodeName value_h2p_2eshake_2estate_2ewords_type.2⟩
  buf_checks := ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_nonce_header.1 value_nonce_kind, Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_message_header.1 value_message_kind, Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_message_2ein_5fmessage_header.1 value_message_2ein_5fmessage_kind, valueShape_field value_nonce_header.2, valueShape_field value_message_header.2, valueShape_field value_message_2ein_5fmessage_header.2⟩

/-- The selection values of the program of `Falcon512.Native.QROMParams`. -/
instance : FalconHSelHonest program where
  sel_checks := ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_h2p_2eselect_2eraw_2ewords_header.1 value_h2p_2eselect_2eraw_2ewords_kind, Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_h2p_2eselect_2ecount_header.1 value_h2p_2eselect_2ecount_kind, Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_h2p_2eselect_2efull_header.1 value_h2p_2eselect_2efull_kind, isBitsB_of_kind value_h2p_2eselect_2eraw_kind,
    valueShape_field value_h2p_2eselect_2eraw_2ewords_header.2, valueShape_field value_h2p_2eselect_2eraw_header.2, valueShape_field value_h2p_2eselect_2ecount_header.2, valueShape_field value_h2p_2eselect_2efull_header.2, valueShape_size value_h2p_2eselect_2eraw_2ewords_header.2, valueShape_size value_h2p_2eselect_2eraw_header.2, valueShape_size value_h2p_2eselect_2ecount_header.2, valueShape_size value_h2p_2eselect_2efull_header.2,
    by decide +kernel, by decide +kernel, valueType_nodeName value_h2p_2eselect_2eraw_2ewords_type.2⟩

/-- The honest norm facts of the program of `Falcon512.Native.QROMParams` (`Norm.FalconNormHonest`): the
norm's values are private committed cells. -/
noncomputable instance : Norm.FalconNormHonest program where
  privCell := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_s2_header.1 value_s2_kind
    · exact Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_signature_2es1_header.1 value_signature_2es1_kind
    · exact Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2ea_header.1 value_norm_2ea_kind
    · exact Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2esq_header.1 value_norm_2esq_kind
    · exact Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2ecc_header.1 value_norm_2ecc_kind
    · exact Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2end_header.1 value_norm_2end_kind
    · exact Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2enc_header.1 value_norm_2enc_kind
    · exact Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2eD_header.1 value_norm_2eD_kind
    · exact Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2eDc_header.1 value_norm_2eDc_kind

/-- The facts of honest domain A of the program of `Falcon512.Native.QROMParams`: the norm at field
`1`, the values' witness slots, the field-form signature equation, `c_A`'s check and `mac.equal`. -/
instance : FalconAHonest program where
  toFalconAAlg := inferInstance
  fieldA_one := rfl
  aSlotOf_roles := by decide +kernel
  a_checks := by
    intro v hv
    simp only [NormValues, normValues_val, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_crossing_2ec_5fA_header.1 value_crossing_2ec_5fA_kind, valueShape_field value_crossing_2ec_5fA_header.2, isConstant_of_priv value_crossing_2ec_5fA_kind⟩
    · exact ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_s2_header.1 value_s2_kind, valueShape_field value_s2_header.2, isConstant_of_priv value_s2_kind⟩
    · exact ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_signature_2es1_header.1 value_signature_2es1_kind, valueShape_field value_signature_2es1_header.2, isConstant_of_priv value_signature_2es1_kind⟩
    · exact ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2ea_header.1 value_norm_2ea_kind, valueShape_field value_norm_2ea_header.2, isConstant_of_priv value_norm_2ea_kind⟩
    · exact ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2esq_header.1 value_norm_2esq_kind, valueShape_field value_norm_2esq_header.2, isConstant_of_priv value_norm_2esq_kind⟩
    · exact ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2ecc_header.1 value_norm_2ecc_kind, valueShape_field value_norm_2ecc_header.2, isConstant_of_priv value_norm_2ecc_kind⟩
    · exact ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2end_header.1 value_norm_2end_kind, valueShape_field value_norm_2end_header.2, isConstant_of_priv value_norm_2end_kind⟩
    · exact ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2enc_header.1 value_norm_2enc_kind, valueShape_field value_norm_2enc_header.2, isConstant_of_priv value_norm_2enc_kind⟩
    · exact ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2eD_header.1 value_norm_2eD_kind, valueShape_field value_norm_2eD_header.2, isConstant_of_priv value_norm_2eD_kind⟩
    · exact ⟨Generated.Falcon512.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2eDc_header.1 value_norm_2eDc_kind, valueShape_field value_norm_2eDc_header.2, isConstant_of_priv value_norm_2eDc_kind⟩
  sizes_H := valueShape_size value_crossing_2ec_5fA_header.2
  signatureZeros_const := ⟨isConstant_of_kind value_signature_2eequation_2erealized_2econstant_2eright_kind, valueShape_field value_signature_2eequation_2erealized_2econstant_2eright_header.2, by
    erw [constEntries_of_kind value_signature_2eequation_2erealized_2econstant_2eright_kind]; decide +kernel⟩
  sigE_body := predicate_signature_2eequation_2erealized_body
  sigE_len := by
    simp only [shape_reads, exprLen, Expr.len, NamedOp.rows, valueShape_size value_statement_2ehhat_header.2, valueShape_size value_crossing_2ec_5fA_header.2, valueShape_size value_s2_header.2, valueShape_size value_signature_2es1_header.2]
  ca_body := predicate_crossing_2ec_5fA_2eboolean_body
  mac_body := by
    obtain ⟨real, h⟩ := PredBody.exists_real_of_eq_cross predicate_mac_2eequal_body
    exact ⟨_, real, h, by decide⟩
  cross_fields := ⟨valueShape_field value_h2p_2eselect_2eraw_header.2, valueShape_field value_crossing_2ec_5fA_header.2⟩

/-! ## The honest strategy's program facts -/

/-- The values of the program of `Falcon512.Native.QROMParams` are distinct where the honest valuation reads them. -/
instance : FalconHValues program where
  not_hash_norm := by
    unfold NormValues SelCells
    decide +kernel

private theorem source_cell_role {v : ℕ} (hlt : v < program.values.length)
    (hs : program.IsSourceValue v) (hp : program.privCellB v = true) :
    ∃ r ∈ Generated.Falcon512.Native.QROMParams.SourceRoles.roles, r.value = v := by
  have hk : (program.value v).needsSourceRole = true := by
    simp only [Value.needsSourceRole, show (program.value v).role = .source from hs, decide_true,
      Bool.true_and]
    rw [kind_of_privCellB hp]
  obtain ⟨r, hr⟩ := Generated.Falcon512.Native.QROMParams.SourceRoleFacts.rolesOk.covered v hlt hk
  obtain ⟨hm, he⟩ := sourceRoleTable_mem hr
  exact ⟨r, hm, he⟩

/-- **The realization's predicates** are no source predicates, and none but the signature
equation's realized row is a field-form row (the roles and bodies of the checked shape facts). -/
theorem realPreds : ∀ q ∈ names.realizationPreds.map Id.val, q ≠ names.signatureEquationRealized →
    program.inSource (program.predicate q) = false ∧ program.fieldRowRealB q = false := by
  intro q hq hne
  simp only [realizationPreds_val, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨program.inSource_of_realization predicate_mac_2eH_role.2,
      fieldRowRealB_of_not_field predicate_mac_2eH_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨c, h0⟩ := PredBody.exists_real_of_eq_cross predicate_mac_2eequal_body; rw [h0] at hb; cases hb)⟩
  · exact ⟨program.inSource_of_realization predicate_mac_2eA_2eg0_role.2,
      fieldRowRealB_of_not_field predicate_mac_2eA_2eg0_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨r, h0, hform, -⟩ := predicate_mac_body; rw [h0] at hb; cases hb; rw [hform] at hf; cases hf)⟩
  · exact ⟨program.inSource_of_realization predicate_mac_2eA_2eg1_role.2,
      fieldRowRealB_of_not_field predicate_mac_2eA_2eg1_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨r, h0, hform, -⟩ := predicate_mac_body; rw [h0] at hb; cases hb; rw [hform] at hf; cases hf)⟩
  · exact ⟨program.inSource_of_realization predicate_mac_2eA_2eg2_role.2,
      fieldRowRealB_of_not_field predicate_mac_2eA_2eg2_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨r, h0, hform, -⟩ := predicate_mac_body; rw [h0] at hb; cases hb; rw [hform] at hf; cases hf)⟩
  · exact ⟨program.inSource_of_realization predicate_mac_2eA_2eg3_role.2,
      fieldRowRealB_of_not_field predicate_mac_2eA_2eg3_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨r, h0, hform, -⟩ := predicate_mac_body; rw [h0] at hb; cases hb; rw [hform] at hf; cases hf)⟩
  · exact absurd rfl hne
  · exact ⟨program.inSource_of_realization predicate_range_2eencoding_2eslack_2ereconstruct_role.2,
      fieldRowRealB_of_not_field predicate_range_2eencoding_2eslack_2ereconstruct_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨r, h0⟩ := predicate_encoding_2eslack_body; rw [h0] at hb; cases hb)⟩
  · exact ⟨program.inSource_of_realization predicate_range_2eencoding_2eslack_2etop_role.2,
      fieldRowRealB_of_not_field predicate_range_2eencoding_2eslack_2etop_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨r, h0⟩ := predicate_encoding_2eslack_body; rw [h0] at hb; cases hb)⟩
  · exact ⟨program.inSource_of_type_realization predicate_mac_2eblind_2eboolean_role.2 (valueShape_role value_mac_2eblind_header.2),
      fieldRowRealB_of_role_type predicate_mac_2eblind_2eboolean_role.2⟩
  · exact ⟨program.inSource_of_realization predicate_mac_2er_2eboolean_role.2,
      fieldRowRealB_of_not_field predicate_mac_2er_2eboolean_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨r, h0, hform, -⟩ := predicate_mac_body; rw [h0] at hb; cases hb; rw [hform] at hf; cases hf)⟩
  · exact ⟨program.inSource_of_realization predicate_mac_2egq_role.2,
      fieldRowRealB_of_not_field predicate_mac_2egq_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨r, h0, hform, -⟩ := predicate_mac_body; rw [h0] at hb; cases hb; rw [hform] at hf; cases hf)⟩
  · exact ⟨program.inSource_of_realization predicate_mac_2efinal_2eq_role.2,
      fieldRowRealB_of_not_field predicate_mac_2efinal_2eq_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨r, h0, hform, -⟩ := predicate_mac_body; rw [h0] at hb; cases hb; rw [hform] at hf; cases hf)⟩
  · exact ⟨program.inSource_of_realization predicate_mac_role.2,
      fieldRowRealB_of_not_field predicate_mac_role.2 (by
      intro d q' a b real hb hf
      obtain ⟨c, h0⟩ := PredBody.exists_real_of_eq_cross predicate_mac_2eequal_body; rw [h0] at hb; cases hb)⟩

namespace Facts

/-- The committed source values' classes. -/
theorem cell_classes : (List.range program.values.length).all (fun v =>
    !program.privCellB v || !decide (program.IsSourceValue v) ||
      (program.valueField v == 0 && (program.value v).node.map (·.name) == some "GF(2^16)" &&
        (v == names.shakeStateWords || (names.wordsOwner? v).isSome || v == names.selectRawWords ||
          v == names.selectCount)) ||
      (program.valueField v == 0 && (program.value v).node.map (·.name) == some "bit" &&
        [(names.nonce : ℕ), names.message, names.messageInMessage, names.selectFull].contains v) ||
      (program.valueField v == 1 && (program.value v).node.map (·.name) == some "GF(p^1)" &&
        (NormValues program).contains v)) = true := by
  rw [List.all_eq_true]
  intro v hv
  have hlt := List.mem_range.1 hv
  by_cases hp : program.privCellB v = true
  swap
  · simp [hp]
  by_cases hs : program.IsSourceValue v
  swap
  · simp [hs]
  obtain ⟨r, hm, rfl⟩ := source_cell_role hlt hs hp
  rcases HashShapeFacts.role_value_cases r hm with ho | hl
  · obtain ⟨⟨p, t⟩, hw⟩ := Option.isSome_iff_exists.1 ho
    have hv' := FalconHNames.wordsVal_of_wordsOwner? names.toFalconHNames hw
    obtain ⟨_, _, _, _, _, hf, _, _, _, hn⟩ := word_facts p t
    have hf' := hf
    rw [hv'] at hf' hn
    simp [hf', hn, ho]
  · simp only [normValues_val, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_nonce_header.2, valueShape_node value_nonce_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_message_header.2, valueShape_node value_message_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_message_2ein_5fmessage_header.2, valueShape_node value_message_2ein_5fmessage_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_h2p_2eshake_2estate_2ewords_header.2, valueShape_node value_h2p_2eshake_2estate_2ewords_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_h2p_2eselect_2eraw_2ewords_header.2, valueShape_node value_h2p_2eselect_2eraw_2ewords_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_h2p_2eselect_2ecount_header.2, valueShape_node value_h2p_2eselect_2ecount_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_h2p_2eselect_2efull_header.2, valueShape_node value_h2p_2eselect_2efull_header.2, NormValues, normValues_val]
    · rw [hl] at hp; have hk := kind_of_privCellB hp; erw [value_statement_2ehhat_kind] at hk; cases hk
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_crossing_2ec_5fA_header.2, valueShape_node value_crossing_2ec_5fA_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_s2_header.2, valueShape_node value_s2_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_signature_2es1_header.2, valueShape_node value_signature_2es1_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_norm_2ea_header.2, valueShape_node value_norm_2ea_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_norm_2esq_header.2, valueShape_node value_norm_2esq_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_norm_2ecc_header.2, valueShape_node value_norm_2ecc_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_norm_2end_header.2, valueShape_node value_norm_2end_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_norm_2enc_header.2, valueShape_node value_norm_2enc_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_norm_2eD_header.2, valueShape_node value_norm_2eD_header.2, NormValues, normValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_norm_2eDc_header.2, valueShape_node value_norm_2eDc_header.2, NormValues, normValues_val]

end Facts

/-- The program's one statement bound: the key's entries `statement.hhat` below `q`. -/
theorem bounds : program.declaredRanges = [((names.statementHhat : ℕ), 12289)] := statement_ranges

open Facts in
/-- **The honest-strategy facts of the program of `Falcon512.Native.QROMParams`**: the operands of every
cross-field `equal`, the realization's predicates, the committed source cells' classes. -/
noncomputable instance : FalconHonestFull program
    (RealizedProgram.primeNodesOf Generated.Falcon512.Native.QROMParams.Params.params program) where
  bounds := bounds
  crossOperands := by
    refine crossOperandsB_of_crossPredicateIds cross_predicates ?_
    intro q hq
    rw [List.mem_singleton] at hq
    subst q
    obtain ⟨c, h⟩ := PredBody.exists_real_of_eq_cross predicate_mac_2eequal_body
    rw [h]
    simp [shape_reads, Expr.beq]
  realPreds := realPreds
  secondDrawPreds_nil := rfl
  predicates_length := Generated.Falcon512.Native.QROMParams.ShapeFacts.predicates_length
  checks_list := statement_checks
  cell_classes := Facts.cell_classes

end GordieHowe.Falcon512.Native.QROMParams
