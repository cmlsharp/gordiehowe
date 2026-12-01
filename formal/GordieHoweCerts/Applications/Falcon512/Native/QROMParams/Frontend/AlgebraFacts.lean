-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Native.Frontend.Algebra
public import GordieHoweCerts.Applications.Falcon512.Native.QROMParams.Frontend.Facts
public import GordieHoweCerts.Generated.Falcon512.Native.QROMParams.SourceRoleFacts
public import GordieHoweCerts.Generated.Falcon512.Native.QROMParams.Certified
public import GordieHowe.Language.Honest.SourceRoles
public import GordieHowe.Applications.Falcon512.Frontend.Norm

@[expose] public section

/-!
# GordieHowe frontend: domain `A`'s facts of `Falcon512.Native.QROMParams`

The program facts domain `A` reads (`GordieHowe.Falcon512.Native.FalconAAlg`, `Norm.FalconNorm`) for
`GordieHowe.Generated.Falcon512.Native.QROMParams.Program.program` at its names: the predicates' bodies, the shared expressions,
the values and the constants, read off the generated shape facts (`ShapeFacts`) and by `decide`.
-/

namespace GordieHowe.Falcon512.Native.QROMParams

open Generated.Falcon512.Native.QROMParams.Program
open Generated.Falcon512.Native.QROMParams.ShapeFacts
open Generated.Falcon512.Native.QROMParams.Names (names)
open RealizedProgram

/-- No source role reads a value bound to an expression. -/
private theorem role_not_bound {r : SourceRoleEntry} (hm : r ∈ Generated.Falcon512.Native.QROMParams.SourceRoles.roles) (e : Expr) :
    (program.value r.value).kind ≠ .bound e := by
  rcases HashShapeFacts.role_value_cases r hm with ho | hl
  · obtain ⟨⟨p, t⟩, hw⟩ := Option.isSome_iff_exists.1 ho
    rw [← FalconHNames.wordsVal_of_wordsOwner? _ hw, (HashShapeFacts.word_facts p t).2.1]
    intro hc
    cases hc
  · simp only [shape_reads, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl
    · rw [hl, value_nonce_kind]; intro hc; cases hc
    · rw [hl, value_message_kind]; intro hc; cases hc
    · rw [hl, value_message_2ein_5fmessage_kind]; intro hc; cases hc
    · rw [hl, value_h2p_2eshake_2estate_2ewords_kind]; intro hc; cases hc
    · rw [hl, value_h2p_2eselect_2eraw_2ewords_kind]; intro hc; cases hc
    · rw [hl, value_h2p_2eselect_2ecount_kind]; intro hc; cases hc
    · rw [hl, value_h2p_2eselect_2efull_kind]; intro hc; cases hc
    · rw [hl, value_statement_2ehhat_kind]; intro hc; cases hc
    · rw [hl, value_crossing_2ec_5fA_kind]; intro hc; cases hc
    · rw [hl, value_s2_kind]; intro hc; cases hc
    · rw [hl, value_signature_2es1_kind]; intro hc; cases hc
    · rw [hl, value_norm_2ea_kind]; intro hc; cases hc
    · rw [hl, value_norm_2esq_kind]; intro hc; cases hc
    · rw [hl, value_norm_2ecc_kind]; intro hc; cases hc
    · rw [hl, value_norm_2end_kind]; intro hc; cases hc
    · rw [hl, value_norm_2enc_kind]; intro hc; cases hc
    · rw [hl, value_norm_2eD_kind]; intro hc; cases hc
    · rw [hl, value_norm_2eDc_kind]; intro hc; cases hc

/-- The program binds no value to an expression. -/
theorem alg_noBound :
    ∀ v < program.values.length,
    (match (program.value v).kind with
    | .bound _ => false
    | _ => true) = true := by
  intro v hv
  cases hk : (program.value v).kind with
  | bound e =>
    have hb : (program.value v).kind.isBound = true := by rw [hk]; rfl
    have hs := (program.boundRecsV_sound (boundRecsV_of_completionB Generated.Falcon512.Native.QROMParams.conditions.completion hv) hb).1
    obtain ⟨r, hr⟩ := Generated.Falcon512.Native.QROMParams.SourceRoleFacts.rolesOk.bound_covered hv hs hb
    obtain ⟨hm, he⟩ := sourceRoleTable_mem hr
    exact absurd (he ▸ hk) (role_not_bound hm e)
  | _ => rfl

/-- The program's facts of domain `A` beyond the norm. -/
instance : FalconAAlg program where
  inSource_sig := ⟨predicate_signature_2eequation_2esource_role.1, program.inSource_of_source predicate_signature_2eequation_2esource_role.2⟩
  sig := by
    obtain ⟨real, h, -⟩ := predicate_signature_2eequation_2esource_body
    exact ⟨real, h⟩
  sizes_sig := ⟨valueShape_size value_s2_header.2, valueShape_size value_signature_2es1_header.2⟩
  primeA_sig := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨value_s2_header.1, valueShape_role value_s2_header.2, valueShape_typeSource value_s2_header.2, value_s2_type.2, valueShape_field value_s2_header.2, isConstant_of_priv value_s2_kind⟩
    · exact ⟨value_signature_2es1_header.1, valueShape_role value_signature_2es1_header.2, valueShape_typeSource value_signature_2es1_header.2, value_signature_2es1_type.2, valueShape_field value_signature_2es1_header.2, isConstant_of_priv value_signature_2es1_kind⟩
  fields_cA := ⟨valueShape_field value_crossing_2ec_5fA_header.2, isConstant_of_priv value_crossing_2ec_5fA_kind⟩
  noBound := alg_noBound
  hhatKind := value_statement_2ehhat_kind
  ops_sig := by
    simp only [NamedOp.cols, NamedOp.rows]
    erw [valueShape_size value_statement_2ehhat_header.2]
    simp only [and_self]

/-- The norm's index map of the batches (`6426` entries, decided coordinate by coordinate). -/
theorem normSqBatchIdx_entry : ∀ b < 17, ∀ m < 6, ∀ s < 63,
    names.normSqBatchIdx.entry ((6 * b + m) * 63 + s) =
      if 63 * b + s < 1024 then 6 * (63 * b + s) + m else 6144 := by
  decide +kernel

/-- **The generic norm's facts** at domain `A` (`FalconNorm` at the program's norm site). -/
instance falconNorm : Norm.FalconNorm program where
  domainField := Generated.Falcon512.Native.QROMParams.conditions.fieldTable.domainField_eq _ (by decide)
  refsOrdered := Generated.Falcon512.Native.QROMParams.conditions.wellFormed.refsOrdered
  inSource_A := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨predicate_norm_2ecenter_role.1, program.inSource_of_source predicate_norm_2ecenter_role.2⟩
    · exact ⟨predicate_norm_2etop_role.1, program.inSource_of_source predicate_norm_2etop_role.2⟩
    · exact ⟨predicate_norm_2ecolumn0_role.1, program.inSource_of_source predicate_norm_2ecolumn0_role.2⟩
    · exact ⟨predicate_norm_2ecolumn1_role.1, program.inSource_of_source predicate_norm_2ecolumn1_role.2⟩
    · exact ⟨predicate_norm_2ecolumn2_role.1, program.inSource_of_source predicate_norm_2ecolumn2_role.2⟩
    · exact ⟨predicate_norm_2ecolumn3_role.1, program.inSource_of_source predicate_norm_2ecolumn3_role.2⟩
    · exact ⟨predicate_norm_2ecolumn4_role.1, program.inSource_of_source predicate_norm_2ecolumn4_role.2⟩
    · exact ⟨predicate_norm_2ecolumn5_role.1, program.inSource_of_source predicate_norm_2ecolumn5_role.2⟩
    · exact ⟨predicate_norm_2enormalize_role.1, program.inSource_of_source predicate_norm_2enormalize_role.2⟩
    · exact ⟨predicate_norm_2ecomplement_role.1, program.inSource_of_source predicate_norm_2ecomplement_role.2⟩
    · exact ⟨predicate_norm_2eDc_2eboolean_role.1, program.inSource_of_type predicate_norm_2eDc_2eboolean_role.2 (valueShape_role value_norm_2eDc_header.2)⟩
    · exact ⟨predicate_encoding_2eb_2eboolean_role.1, program.inSource_of_source predicate_encoding_2eb_2eboolean_role.2⟩
    · exact ⟨predicate_norm_2ea_role.1, program.inSource_of_source predicate_norm_2ea_role.2⟩
    · exact ⟨predicate_norm_2esq_role.1, program.inSource_of_source predicate_norm_2esq_role.2⟩
    · exact ⟨predicate_norm_2ecc_role.1, program.inSource_of_source predicate_norm_2ecc_role.2⟩
    · exact ⟨predicate_norm_2end_role.1, program.inSource_of_source predicate_norm_2end_role.2⟩
    · exact ⟨predicate_norm_2enc_role.1, program.inSource_of_source predicate_norm_2enc_role.2⟩
    · exact ⟨predicate_norm_2eD_role.1, program.inSource_of_source predicate_norm_2eD_role.2⟩
    · exact ⟨predicate_encoding_2ehigh_role.1, program.inSource_of_source predicate_encoding_2ehigh_role.2⟩
    · exact ⟨predicate_encoding_2eslack_role.1, program.inSource_of_source predicate_encoding_2eslack_role.2⟩
  center := predicate_norm_2ecenter_body
  top := predicate_norm_2etop_body
  col0 := by
    obtain ⟨real, h, -⟩ := predicate_norm_2ecolumn0_body
    exact ⟨real, h⟩
  col1 := by
    obtain ⟨real, h, -⟩ := predicate_norm_2ecolumn1_body
    exact ⟨real, h⟩
  col2 := by
    obtain ⟨real, h, -⟩ := predicate_norm_2ecolumn2_body
    exact ⟨real, h⟩
  col3 := by
    obtain ⟨real, h, -⟩ := predicate_norm_2ecolumn3_body
    exact ⟨real, h⟩
  col4 := by
    obtain ⟨real, h, -⟩ := predicate_norm_2ecolumn4_body
    exact ⟨real, h⟩
  col5 := by
    obtain ⟨real, h, -⟩ := predicate_norm_2ecolumn5_body
    exact ⟨real, h⟩
  normalize := by
    obtain ⟨real, h, -⟩ := predicate_norm_2enormalize_body
    exact ⟨real, h⟩
  complement := by
    obtain ⟨real, h, -⟩ := predicate_norm_2ecomplement_body
    exact ⟨real, h⟩
  dcBool := predicate_norm_2eDc_2eboolean_body
  encB := predicate_encoding_2eb_2eboolean_body
  rangeA := predicate_norm_2ea_body
  rangeSq := predicate_norm_2esq_body
  rangeCc := predicate_norm_2ecc_body
  rangeNd := predicate_norm_2end_body
  rangeNc := predicate_norm_2enc_body
  rangeD := predicate_norm_2eD_body
  high := predicate_encoding_2ehigh_body
  slack := predicate_encoding_2eslack_body
  exprs_norm := ⟨expr_norm_2ecenter_2eshape_2eleft_2efirst_2efirst_eq, expr_norm_2ecenter_2eshape_2eleft_2esecond_2efirst_2efirst_2efirst_2efirst_eq, expr_norm_2ecenter_2eshape_2eleft_2esecond_2efirst_2efirst_2efirst_2esecond_2efirst_eq, expr_norm_2ecenter_2eshape_2eleft_2esecond_2efirst_2efirst_2esecond_2efirst_eq, expr_norm_2etop_2eshape_2eleft_eq, expr_norm_2ecolumn0_2eshape_2eleft_2efirst_eq, expr_norm_2ecolumn0_2eshape_2eright_2efirst_eq, expr_norm_2ecolumn0_2eshape_2eright_2esecond_2efirst_eq, expr_norm_2ecolumn1_2eshape_2eleft_2efirst_2efirst_2esecond_eq, expr_norm_2ecolumn1_2eshape_2eleft_2esecond_eq, expr_norm_2ecolumn1_2eshape_2eright_2efirst_eq, expr_norm_2ecolumn1_2eshape_2eright_2esecond_2efirst_eq, expr_norm_2ecolumn4_2eshape_2eleft_2efirst_2efirst_eq, expr_norm_2ecolumn2_2eshape_2eleft_2esecond_eq, expr_norm_2ecolumn2_2eshape_2eright_2efirst_eq, expr_norm_2ecolumn2_2eshape_2eright_2esecond_2efirst_eq, expr_norm_2ecolumn3_2eshape_2eleft_2esecond_eq, expr_norm_2ecolumn3_2eshape_2eright_2efirst_eq, expr_norm_2ecolumn3_2eshape_2eright_2esecond_2efirst_eq, expr_norm_2ecolumn4_2eshape_2eleft_2esecond_eq, expr_norm_2ecolumn4_2eshape_2eright_2efirst_eq, expr_norm_2ecolumn4_2eshape_2eright_2esecond_2efirst_eq, expr_norm_2ecolumn5_2eshape_2eleft_eq, expr_norm_2ecolumn5_2eshape_2eright_eq, expr_norm_2enormalize_2eshape_2eleft_2efirst_2efirst_eq, expr_norm_2enormalize_2eshape_2eleft_2efirst_2esecond_2efirst_eq, expr_norm_2enormalize_2eshape_2eleft_2esecond_eq, expr_norm_2enormalize_2eshape_2eright_2esecond_2efirst_eq, expr_norm_2ecomplement_2eshape_2eleft_2efirst_2efirst_eq, expr_norm_2ecomplement_2eshape_2eleft_2esecond_eq⟩
  exprs_enc := ⟨expr_encoding_2eb_2eboolean_2eshape_2eright_2eshared_2esecond_2efirst_eq, expr_encoding_2eb_2eboolean_2eshape_2eright_2eshared_2efirst_eq, expr_encoding_2eb_2eboolean_2eshape_2eright_eq⟩
  idx_enc := by
    decide +kernel
  sizes_A := ⟨valueShape_size value_s2_header.2, valueShape_size value_signature_2es1_header.2, valueShape_size value_norm_2ea_header.2, valueShape_size value_norm_2esq_header.2, valueShape_size value_norm_2ecc_header.2, valueShape_size value_norm_2end_header.2, valueShape_size value_norm_2enc_header.2, valueShape_size value_norm_2eD_header.2, valueShape_size value_norm_2eDc_header.2, valueShape_size value_norm_2ezero_header.2, valueShape_size value_norm_2ecenter_2econstant_2eright_header.2⟩
  primeA_all := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨value_s2_header.1, valueShape_role value_s2_header.2, valueShape_typeSource value_s2_header.2, value_s2_type.2, valueShape_field value_s2_header.2, isConstant_of_priv value_s2_kind⟩
    · exact ⟨value_signature_2es1_header.1, valueShape_role value_signature_2es1_header.2, valueShape_typeSource value_signature_2es1_header.2, value_signature_2es1_type.2, valueShape_field value_signature_2es1_header.2, isConstant_of_priv value_signature_2es1_kind⟩
    · exact ⟨value_norm_2ea_header.1, valueShape_role value_norm_2ea_header.2, valueShape_typeSource value_norm_2ea_header.2, value_norm_2ea_type.2, valueShape_field value_norm_2ea_header.2, isConstant_of_priv value_norm_2ea_kind⟩
    · exact ⟨value_norm_2esq_header.1, valueShape_role value_norm_2esq_header.2, valueShape_typeSource value_norm_2esq_header.2, value_norm_2esq_type.2, valueShape_field value_norm_2esq_header.2, isConstant_of_priv value_norm_2esq_kind⟩
    · exact ⟨value_norm_2ecc_header.1, valueShape_role value_norm_2ecc_header.2, valueShape_typeSource value_norm_2ecc_header.2, value_norm_2ecc_type.2, valueShape_field value_norm_2ecc_header.2, isConstant_of_priv value_norm_2ecc_kind⟩
    · exact ⟨value_norm_2end_header.1, valueShape_role value_norm_2end_header.2, valueShape_typeSource value_norm_2end_header.2, value_norm_2end_type.2, valueShape_field value_norm_2end_header.2, isConstant_of_priv value_norm_2end_kind⟩
    · exact ⟨value_norm_2enc_header.1, valueShape_role value_norm_2enc_header.2, valueShape_typeSource value_norm_2enc_header.2, value_norm_2enc_type.2, valueShape_field value_norm_2enc_header.2, isConstant_of_priv value_norm_2enc_kind⟩
    · exact ⟨value_norm_2eD_header.1, valueShape_role value_norm_2eD_header.2, valueShape_typeSource value_norm_2eD_header.2, value_norm_2eD_type.2, valueShape_field value_norm_2eD_header.2, isConstant_of_priv value_norm_2eD_kind⟩
  fields_A := ⟨valueShape_field value_norm_2eDc_header.2, isConstant_of_priv value_norm_2eDc_kind⟩
  noBound := alg_noBound
  consts_A := by
    refine ⟨isConstant_of_kind value_norm_2ezero_kind, valueShape_field value_norm_2ezero_header.2, ?_, isConstant_of_kind value_norm_2ecenter_2econstant_2eright_kind, valueShape_field value_norm_2ecenter_2econstant_2eright_header.2, ?_,
      isConstant_of_kind value_encoding_2eslack_2eoffset_kind, valueShape_field value_encoding_2eslack_2eoffset_header.2, ?_⟩
    · erw [constEntries_of_kind value_norm_2ezero_kind]; rfl
    · erw [constEntries_of_kind value_norm_2ecenter_2econstant_2eright_kind]; decide +kernel
    · erw [constEntries_of_kind value_encoding_2eslack_2eoffset_kind]; rfl
  normZero_const := ⟨[0], value_norm_2ezero_kind, rfl⟩
  normTarget_digits := ⟨valueShape_field value_norm_2etarget_header.2, [38, 16, 53, 1, 2, 0], value_norm_2etarget_kind, by decide⟩
  normCenterInputIdx_entry := by decide +kernel
  normDigit0Idx_entry := by decide +kernel
  normDigit1Idx_entry := by decide +kernel
  normDigit2Idx_entry := by decide +kernel
  normSq0Idx_entry := by decide +kernel
  normCc0Idx_entry := by decide +kernel
  normSq1Idx_entry := by decide +kernel
  normCc1Idx_entry := by decide +kernel
  normSq2Idx_entry := by decide +kernel
  normCc2Idx_entry := by decide +kernel
  normSq3Idx_entry := by decide +kernel
  normCc3Idx_entry := by decide +kernel
  normSq4Idx_entry := by decide +kernel
  normCc4Idx_entry := by decide +kernel
  normSq5Idx_entry := by decide +kernel
  normCenterInputIdx_size := by decide +kernel
  normDigit0Idx_size := by decide +kernel
  normDigit1Idx_size := by decide +kernel
  normDigit2Idx_size := by decide +kernel
  normCc4Idx_size := by decide +kernel
  normNdIdx_entry := by decide +kernel
  normNcIdx_entry := by decide +kernel
  normNcOutIdx_entry := by decide +kernel
  normComplementNdIdx_entry := by decide +kernel
  normDcIdx_entry := by decide +kernel
  normTopIdx_entry := by decide +kernel
  normSqBatchIdx_entry := normSqBatchIdx_entry
  idx_sizes := by decide +kernel

section NormSound

variable {FH FA : RealizedProgram.FieldInterp} [HField FH] [AField FA]

/-- **The norm's obligation** (`Falcon512.Native.NormSound`): the generic norm's advice
(`Norm.algOf` at the slack's high digit) wherever the source program holds. -/
theorem normSound : Native.NormSound program FH FA := fun e hs => by
  obtain ⟨k, hk, hkv⟩ := Norm.slack_below (program := program) (I := RealizedProgram.falconInterpOf FH FA) hs
  have hs2 : s2Vals (program.reader e) = Norm.s2F (program := program) e :=
    funext fun i => Native.s2Vals_eq e i
  have hs1 : ∀ i, (Norm.algOf e ((k / 64 : ℕ) : (RealizedProgram.falconInterpOf FH FA 1).K)).s1 i =
      Native.rdA e names.signatureS1 i := fun i => by
    rw [Norm.algOf_s1]
    rfl
  refine ⟨Norm.algOf e ((k / 64 : ℕ) : _), hs1, ?_, Norm.encodingBits hs _,
    ⟨Norm.digitsBelow hs, Norm.encodingRequests hs hk hkv⟩⟩
  rw [hs2]
  exact Norm.normHolds hs _

end NormSound

end GordieHowe.Falcon512.Native.QROMParams
