-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.SelectionCheck
public import GordieHowe.Applications.Falcon512.Ring.Frontend.Basic
public import GordieHowe.Applications.Falcon512.Ring.Honest
public import GordieHoweCerts.Generated.Falcon512.Ring.Native.QROMParams.Structure
public import GordieHoweCerts.Generated.Falcon512.Ring.Native.QROMParams.SourceRoleFacts
public import GordieHowe.Language.RealizedProgram.MemberValues
public import GordieHowe.Language.Honest.SourceRoles
public import GordieHoweCerts.Generated.Falcon512.Ring.Native.QROMParams.ShapeFacts
public import GordieHoweCerts.Generated.Falcon512.Ring.Native.QROMParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Ring.Native.QROMParams.Names
public import GordieHowe.ProofSystem.Program.Headlines
public import GordieHowe.ProofSystem.Program.FieldProofSystem
public import GordieHowe.Language.RealizedProgram.Placement

public section

/-!
# GordieHowe frontend: the program facts of `Falcon512.Ring.Native.QROMParams`

The native Falcon ring frontend's program facts (the table's selection `GordieHowe.Falcon512.Ring.FalconRingPowers`,
`GordieHowe.Falcon512.Ring.FalconRingSelect`, `GordieHowe.Falcon512.Ring.FalconRingBase`) and the generic norm's
(`GordieHowe.Falcon512.Norm.FalconNorm`) for `GordieHowe.Generated.Falcon512.Ring.Native.QROMParams.Program.program`
at the ring's names (`GordieHowe.Generated.Falcon512.Ring.Native.QROMParams.Names.names`) through the
generated shape facts for value kinds, predicate bodies and shared expressions, and domain `A`'s
field `F_q^20` (`GordieHowe.Falcon512.AField`).
-/

namespace GordieHowe.Falcon512.Ring.Native.QROMParams

open Generated.Falcon512.Ring.Native.QROMParams.Program
open Generated.Falcon512.Ring.Native.QROMParams (interp)
open Norm Ring RealizedProgram
open Generated.Falcon512.Ring.Native.QROMParams.ShapeFacts
open Generated.Falcon512.Ring.Native.QROMParams.Names (names)


/-- Domain `A` has the field recorded by the checked field table. -/
theorem domainField0_checked : program.domainField names.domainA = 0 :=
  Generated.Falcon512.Ring.Native.QROMParams.conditions.fieldTable.domainField_eq _ (by decide)

@[expose] instance : AField (interp 0) := inferInstanceAs (AField RealizedProgram.fq20)

/-- **The table's selection** (`member.signer`): the program check's certificate
(`GordieHowe.RealizedProgram.TableSelect.ofSelections` at `Generated.Falcon512.Ring.Native.QROMParams.selections`): the
record `key.spectrum`, the rows `statement.ring`, the natural-order transform of length `512`. -/
@[expose] instance : FalconRingPowers program where
  toTableSelect := TableSelect.ofSelections (ir := program) (cs := Generated.Falcon512.Ring.Native.QROMParams.selections)
    Generated.Falcon512.Ring.Native.QROMParams.core.wellFormed
    Generated.Falcon512.Ring.Native.QROMParams.checked.selections ⟨0, by decide⟩ 0
    (by decide)

/-- The selection's identifiers. -/
instance : FalconRingSelect program := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The membership's facts at the names: `ψ = 10302`, `−1 = 12288`. -/
@[expose] instance : FalconRingMember program where
  psi := 10302
  mOne := 12288
  domainField0 := domainField0_checked
  member := predicate_member_2esigner_body
  idxBool := predicate_member_2esigner_2eindex_2eboolean_body
  inSource := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨predicate_member_2esigner_role.1, program.inSource_of_source predicate_member_2esigner_role.2⟩
    · exact ⟨predicate_member_2esigner_2eindex_2eboolean_role.1, program.inSource_of_type predicate_member_2esigner_2eindex_2eboolean_role.2 (RealizedProgram.valueShape_role value_member_2esigner_2eindex_header.2)⟩
  consts := by
    exact ⟨RealizedProgram.isConstant_of_kind value_member_2ezero_kind,
      by rw [Generated.Falcon512.Ring.Native.QROMParams.Names.memberZero_val, RealizedProgram.constEntries_of_kind value_member_2ezero_kind]; rfl⟩
  table := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ringKind := value_statement_2ering_kind
  chalKind := value_statement_2ec_kind
  chal_ne_ring := by rw [Generated.Falcon512.Ring.Native.QROMParams.Names.statementC_val, Generated.Falcon512.Ring.Native.QROMParams.Names.statementRing_val]; decide
  fields := by
    intro v hv
    change program.valueField v = 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact RealizedProgram.valueShape_field value_member_2eone_header.2
    · exact RealizedProgram.valueShape_field value_member_2ezero_header.2
    · exact RealizedProgram.valueShape_field value_statement_2ering_header.2
    · exact RealizedProgram.valueShape_field value_key_2espectrum_header.2
    · exact RealizedProgram.valueShape_field value_member_2esigner_2eindex_header.2
    · exact RealizedProgram.valueShape_field value_member_2ering_2egamma_header.2
    · exact RealizedProgram.valueShape_field value_member_2ering_2epowers_header.2
    · exact RealizedProgram.valueShape_field value_member_2ering_2edigests_header.2
    · exact RealizedProgram.valueShape_field value_statement_2ec_header.2
    · exact RealizedProgram.valueShape_field value_s2_header.2
  sizes := ⟨RealizedProgram.valueShape_size value_member_2esigner_2eindex_header.2, RealizedProgram.valueShape_size value_key_2espectrum_header.2, RealizedProgram.valueShape_size value_statement_2ering_header.2, RealizedProgram.valueShape_size value_statement_2ec_header.2, RealizedProgram.valueShape_size value_s2_header.2⟩
  chalGamma := ⟨challenge_member_2ering_2egamma_full.2.2.2,
    challenge_member_2ering_2egamma_full.2.1, challenge_member_2ering_2egamma_full.2.2.1⟩
  isSourceChal_gamma := by
    rw [program.isSourceChal_iff_mem_sourceChallengeIds Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed,
      source_challenges, Generated.Falcon512.Ring.Native.QROMParams.Names.memberRingGamma_val]
    simp
  values_length := value_member_2eone_header.1
  privKinds := ⟨value_key_2espectrum_kind, value_member_2esigner_2eindex_kind, value_s2_kind⟩

/-- The native ring's facts outside the membership. -/
instance : FalconRingBase program where
  sigE := .add (.leaf names.statementC) (.scale (.const 12288) (.leaf names.signatureS1))
  nInv := 12265
  psiInv := 8974
  consts := ⟨rfl, rfl⟩
  invConsts := ⟨rfl, rfl⟩
  sigE_eq := rfl
  sigELen := rfl
  sig := predicate_signature_2eequation_body
  inSourceSig := ⟨predicate_signature_2eequation_role.1, program.inSource_of_source predicate_signature_2eequation_role.2⟩
  const0 := ⟨isConstant_of_kind value_signature_2ezero_kind,
    by rw [Generated.Falcon512.Ring.Native.QROMParams.Names.signatureZero_val, constEntries_of_kind value_signature_2ezero_kind]⟩
  sigFields := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact valueShape_field value_signature_2ezero_header.2
    · exact valueShape_field value_signature_2eQ_header.2
    · exact valueShape_field value_signature_2eequation_2epublic0_header.2
    · exact valueShape_field value_signature_2elambda_header.2
    · exact valueShape_field value_signature_2eequation_2epublic1_header.2
  sizes := ⟨valueShape_size value_signature_2es1_header.2, valueShape_size value_signature_2eQ_header.2,
    valueShape_size value_signature_2eequation_2epublic0_header.2,
    valueShape_size value_signature_2elambda_header.2,
    valueShape_size value_signature_2eequation_2epublic1_header.2,
    valueShape_size value_signature_2ezero_header.2⟩
  primeVals := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨value_s2_header.1, valueShape_role value_s2_header.2, valueShape_typeSource value_s2_header.2, value_s2_type.2⟩
    · exact ⟨value_signature_2es1_header.1, valueShape_role value_signature_2es1_header.2, valueShape_typeSource value_signature_2es1_header.2, value_signature_2es1_type.2⟩
  s1Field := valueShape_field value_signature_2es1_header.2
  s1Priv := value_signature_2es1_kind
  qPriv := value_signature_2eQ_kind
  rPow :=
    { consts := ⟨isConstant_of_kind value_member_2eone_kind,
        by rw [Generated.Falcon512.Ring.Native.QROMParams.Names.memberOne_val, constEntries_of_kind value_member_2eone_kind]; rfl⟩
      kind := value_signature_2er_kind
      chalField := challenge_signature_2er_full.2.2.1
      fields := ⟨valueShape_field value_member_2eone_header.2, valueShape_field value_signature_2er_header.2⟩
      sizes := ⟨valueShape_size value_member_2eone_header.2, valueShape_size value_signature_2er_header.2⟩
      values_pos := value_member_2eone_header.1 }
  chalR := ⟨challenge_signature_2er_full.2.2.2, challenge_signature_2er_full.2.1⟩
  isSourceChal_iff := fun j => by
    rw [program.isSourceChal_iff_mem_sourceChallengeIds Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed,
      source_challenges, Generated.Falcon512.Ring.Native.QROMParams.Names.memberRingGamma_val, Generated.Falcon512.Ring.Native.QROMParams.Names.signatureRChal_val]
    simp
  rChal_ne := by rw [Generated.Falcon512.Ring.Native.QROMParams.Names.signatureRChal_val, Generated.Falcon512.Ring.Native.QROMParams.Names.memberRingGamma_val]; decide
  pwKind := value_signature_2eequation_2epublic0_definition
  lamKind := value_signature_2elambda_definition
  rnKind := value_signature_2eequation_2epublic1_definition
  refsOrdered := Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.refsOrdered
  exprs_pos := by rw [exprs_length]; decide
  powPw := by
    rw [powSym_congr (agreesBelow_replica expr_table_holds.2 (by decide +kernel)) _ _ _
      (by decide +kernel)]
    decide +kernel
  pow256 := by
    rw [powSym_congr (agreesBelow_replica expr_table_holds.2 (by decide +kernel)) _ _ _
      (by decide +kernel)]
    decide +kernel

/-- The norm's index map of the batches (`6426` entries, decided coordinate by coordinate). -/
theorem normSqBatchIdx_entry : ∀ b < 17, ∀ m < 6, ∀ s < 63,
    names.normSqBatchIdx.entry ((6 * b + m) * 63 + s) =
      if 63 * b + s < 1024 then 6 * (63 * b + s) + m else 6144 := by
  decide +kernel

/-- The coefficient and first two digit index maps of the norm. -/
theorem norm_linear_entries : ∀ i < 1024, names.normCenterInputIdx.entry i = i ∧
    names.normDigit0Idx.entry i = 3 * i ∧ names.normDigit1Idx.entry i = 3 * i + 1 := by
  unfold names; dsimp only
  rw [idx34_eq, idx35_eq, idx36_eq]
  decide +kernel

/-- The first three digit columns and their carry index maps. -/
theorem norm_digit_entries : ∀ i < 1024, names.normSq0Idx.entry i = 6 * i ∧
    names.normCc0Idx.entry i = 5 * i ∧ names.normSq1Idx.entry i = 6 * i + 1 ∧
    names.normCc1Idx.entry i = 5 * i + 1 ∧ names.normSq2Idx.entry i = 6 * i + 2 ∧
    names.normCc2Idx.entry i = 5 * i + 2 := by
  unfold names; dsimp only
  rw [idx38_eq, idx39_eq, idx40_eq, idx41_eq, idx42_eq, idx43_eq]
  decide +kernel

/-- **The generic norm's facts** at the ring's one domain (`FalconNorm` at the ring's norm site,
`FalconRingNNames.normSite`). -/
@[expose] instance falconNorm : FalconNorm program where
  domainField := domainField0_checked
  refsOrdered := Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.refsOrdered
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
    · exact ⟨predicate_enc_2eb_2eboolean_role.1, program.inSource_of_source predicate_enc_2eb_2eboolean_role.2⟩
    · exact ⟨predicate_norm_2ea_role.1, program.inSource_of_source predicate_norm_2ea_role.2⟩
    · exact ⟨predicate_norm_2esq_role.1, program.inSource_of_source predicate_norm_2esq_role.2⟩
    · exact ⟨predicate_norm_2ecc_role.1, program.inSource_of_source predicate_norm_2ecc_role.2⟩
    · exact ⟨predicate_norm_2end_role.1, program.inSource_of_source predicate_norm_2end_role.2⟩
    · exact ⟨predicate_norm_2enc_role.1, program.inSource_of_source predicate_norm_2enc_role.2⟩
    · exact ⟨predicate_norm_2eD_role.1, program.inSource_of_source predicate_norm_2eD_role.2⟩
    · exact ⟨predicate_enc_2ehigh_role.1, program.inSource_of_source predicate_enc_2ehigh_role.2⟩
    · exact ⟨predicate_enc_2eslack_role.1, program.inSource_of_source predicate_enc_2eslack_role.2⟩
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
  encB := predicate_enc_2eb_2eboolean_body
  rangeA := predicate_norm_2ea_body
  rangeSq := predicate_norm_2esq_body
  rangeCc := predicate_norm_2ecc_body
  rangeNd := predicate_norm_2end_body
  rangeNc := predicate_norm_2enc_body
  rangeD := predicate_norm_2eD_body
  high := predicate_enc_2ehigh_body
  slack := predicate_enc_2eslack_body
  exprs_norm := ⟨expr_norm_2ecenter_2eshape_2eleft_2efirst_2efirst_eq,
    expr_norm_2ecenter_2eshape_2eleft_2esecond_2efirst_2efirst_2efirst_2efirst_eq,
    expr_norm_2ecenter_2eshape_2eleft_2esecond_2efirst_2efirst_2efirst_2esecond_2efirst_eq,
    expr_norm_2ecenter_2eshape_2eleft_2esecond_2efirst_2efirst_2esecond_2efirst_eq,
    expr_norm_2etop_2eshape_2eleft_eq,
    expr_norm_2ecolumn0_2eshape_2eleft_2efirst_eq,
    expr_norm_2ecolumn0_2eshape_2eright_2efirst_eq,
    expr_norm_2ecolumn0_2eshape_2eright_2esecond_2efirst_eq,
    expr_norm_2ecolumn1_2eshape_2eleft_2efirst_2efirst_2esecond_eq,
    expr_norm_2ecolumn1_2eshape_2eleft_2esecond_eq,
    expr_norm_2ecolumn1_2eshape_2eright_2efirst_eq,
    expr_norm_2ecolumn1_2eshape_2eright_2esecond_2efirst_eq,
    expr_norm_2ecolumn4_2eshape_2eleft_2efirst_2efirst_eq,
    expr_norm_2ecolumn2_2eshape_2eleft_2esecond_eq,
    expr_norm_2ecolumn2_2eshape_2eright_2efirst_eq,
    expr_norm_2ecolumn2_2eshape_2eright_2esecond_2efirst_eq,
    expr_norm_2ecolumn3_2eshape_2eleft_2esecond_eq,
    expr_norm_2ecolumn3_2eshape_2eright_2efirst_eq,
    expr_norm_2ecolumn3_2eshape_2eright_2esecond_2efirst_eq,
    expr_norm_2ecolumn4_2eshape_2eleft_2esecond_eq,
    expr_norm_2ecolumn4_2eshape_2eright_2efirst_eq,
    expr_norm_2ecolumn4_2eshape_2eright_2esecond_2efirst_eq,
    expr_norm_2ecolumn5_2eshape_2eleft_eq,
    expr_norm_2ecolumn5_2eshape_2eright_eq,
    expr_norm_2enormalize_2eshape_2eleft_2efirst_2efirst_eq,
    expr_norm_2enormalize_2eshape_2eleft_2efirst_2esecond_2efirst_eq,
    expr_norm_2enormalize_2eshape_2eleft_2esecond_eq,
    expr_norm_2enormalize_2eshape_2eright_2esecond_2efirst_eq,
    expr_norm_2ecomplement_2eshape_2eleft_2efirst_2efirst_eq,
    expr_norm_2ecomplement_2eshape_2eleft_2esecond_eq⟩
  exprs_enc := ⟨expr_enc_2eb_2eboolean_2eshape_2eright_2eshared_2esecond_2efirst_eq, expr_enc_2eb_2eboolean_2eshape_2eright_2eshared_2efirst_eq, expr_enc_2eb_2eboolean_2eshape_2eright_eq⟩
  idx_enc := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx55_eq, idx56_eq]
    decide +kernel
  sizes_A := ⟨valueShape_size value_s2_header.2, valueShape_size value_signature_2es1_header.2, valueShape_size value_norm_2ea_header.2, valueShape_size value_norm_2esq_header.2, valueShape_size value_norm_2ecc_header.2, valueShape_size value_norm_2end_header.2, valueShape_size value_norm_2enc_header.2, valueShape_size value_norm_2eD_header.2, valueShape_size value_norm_2eDc_header.2, valueShape_size value_member_2ezero_header.2, valueShape_size value_norm_2ecenter_2ezero_header.2⟩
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
  noBound := by
    intro v hv
    cases hk : (program.value v).kind with
    | bound e =>
      have hb : (program.value v).kind.isBound = true := by rw [hk]; rfl
      have hs := (program.boundRecsV_sound (boundRecsV_of_completionB Generated.Falcon512.Ring.Native.QROMParams.conditions.completion hv) hb).1
      obtain ⟨r, hr⟩ := Generated.Falcon512.Ring.Native.QROMParams.SourceRoleFacts.rolesOk.bound_covered hv hs hb
      obtain ⟨hm, he⟩ := sourceRoleTable_mem hr
      rw [Generated.Falcon512.Ring.Native.QROMParams.SourceRoles.roles_eq] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only at he
        subst he
        rw [value_statement_2ering_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_statement_2ec_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_key_2espectrum_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_member_2esigner_2eindex_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_s2_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_signature_2es1_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_signature_2eQ_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_norm_2ea_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_norm_2esq_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_norm_2ecc_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_norm_2end_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_norm_2enc_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_norm_2eD_kind] at hk
        contradiction
      · dsimp only at he
        subst he
        rw [value_norm_2eDc_kind] at hk
        contradiction
    | _ => rfl
  consts_A := by
    refine ⟨isConstant_of_kind value_member_2ezero_kind, valueShape_field value_member_2ezero_header.2, ?_, isConstant_of_kind value_norm_2ecenter_2ezero_kind, valueShape_field value_norm_2ecenter_2ezero_header.2, ?_, isConstant_of_kind value_enc_2eslack_2eoffset_kind, valueShape_field value_enc_2eslack_2eoffset_header.2, ?_⟩
    · erw [constEntries_of_kind value_member_2ezero_kind]; decide +kernel
    · erw [constEntries_of_kind value_norm_2ecenter_2ezero_kind]; decide +kernel
    · erw [constEntries_of_kind value_enc_2eslack_2eoffset_kind]; decide +kernel
  normZero_const := ⟨[0], value_member_2ezero_kind, rfl⟩
  normTarget_digits := ⟨valueShape_field value_norm_2etarget_header.2, [38, 16, 53, 1, 2, 0], value_norm_2etarget_kind, by decide⟩
  normCenterInputIdx_entry := fun i hi => (norm_linear_entries i hi).1
  normDigit0Idx_entry := fun i hi => (norm_linear_entries i hi).2.1
  normDigit1Idx_entry := fun i hi => (norm_linear_entries i hi).2.2
  normDigit2Idx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx37_eq]; decide +kernel
  normSq0Idx_entry := fun i hi => (norm_digit_entries i hi).1
  normCc0Idx_entry := fun i hi => (norm_digit_entries i hi).2.1
  normSq1Idx_entry := fun i hi => (norm_digit_entries i hi).2.2.1
  normCc1Idx_entry := fun i hi => (norm_digit_entries i hi).2.2.2.1
  normSq2Idx_entry := fun i hi => (norm_digit_entries i hi).2.2.2.2.1
  normCc2Idx_entry := fun i hi => (norm_digit_entries i hi).2.2.2.2.2
  normSq3Idx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx44_eq]; decide +kernel
  normCc3Idx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx45_eq]; decide +kernel
  normSq4Idx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx46_eq]; decide +kernel
  normCc4Idx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx47_eq]; decide +kernel
  normSq5Idx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx48_eq]; decide +kernel
  normCenterInputIdx_size := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx34_eq]; decide +kernel
  normDigit0Idx_size := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx35_eq]; decide +kernel
  normDigit1Idx_size := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx36_eq]; decide +kernel
  normDigit2Idx_size := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx37_eq]; decide +kernel
  normCc4Idx_size := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx47_eq]; decide +kernel
  normNdIdx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx49_eq]; decide +kernel
  normNcIdx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx51_eq]; decide +kernel
  normNcOutIdx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx52_eq]; decide +kernel
  normComplementNdIdx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx53_eq]; decide +kernel
  normDcIdx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx54_eq]; decide +kernel
  normTopIdx_entry := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx17_eq]; decide +kernel
  normSqBatchIdx_entry := normSqBatchIdx_entry
  idx_sizes := by
    rw [FalconRingNNames.normSite_toFalconNormNames]; unfold names; dsimp only
    rw [idx49_eq, idx50_eq, idx51_eq, idx52_eq, idx53_eq, idx54_eq, idx55_eq, idx56_eq, idx17_eq]
    decide +kernel


/-- The honest norm's source cells are private by their checked kinds. -/
instance : FalconNormHonest program where
  privCell := by
    intro v h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_s2_header.1 value_s2_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_signature_2es1_header.1 value_signature_2es1_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2ea_header.1 value_norm_2ea_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2esq_header.1 value_norm_2esq_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2ecc_header.1 value_norm_2ecc_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2end_header.1 value_norm_2end_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2enc_header.1 value_norm_2enc_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2eD_header.1 value_norm_2eD_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2eDc_header.1 value_norm_2eDc_kind

/-- The finite honest-role schema keeps its original meanings and checked private cells. -/
instance : FalconRingRoleFacts program where
  roles := by decide +kernel
  privCell := by
    intro p h
    change p ∈ [((names.keySpectrum : ℕ), .spec), ((names.memberSignerIndex : ℕ), .bit),
      ((names.s2 : ℕ), .nat .s2), ((names.signatureS1 : ℕ), .nat .s1), ((names.normA : ℕ), .nat .a),
      ((names.normSq : ℕ), .nat .sq), ((names.normCc : ℕ), .nat .cc), ((names.normNd : ℕ), .nat .nd),
      ((names.normNc : ℕ), .nat .nc), ((names.normD : ℕ), .nat .D), ((names.normDc : ℕ), .nat .Dc),
      ((names.signatureQ : ℕ), .nat .quot)] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_key_2espectrum_header.1 value_key_2espectrum_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_member_2esigner_2eindex_header.1 value_member_2esigner_2eindex_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_s2_header.1 value_s2_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_signature_2es1_header.1 value_signature_2es1_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2ea_header.1 value_norm_2ea_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2esq_header.1 value_norm_2esq_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2ecc_header.1 value_norm_2ecc_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2end_header.1 value_norm_2end_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2enc_header.1 value_norm_2enc_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2eD_header.1 value_norm_2eD_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_norm_2eDc_header.1 value_norm_2eDc_kind
    · exact Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_signature_2eQ_header.1 value_signature_2eQ_kind

/-- The native strategy's predicate coverage follows from the checked complete count and
ownership facts for the two realization predicates. -/
instance : FalconRingHonest program where
  dA_eq := rfl
  fA_eq := rfl
  s2_eq := rfl
  s1_eq := rfl
  cover := by
    intro q hq hs
    rw [predicates_length] at hq
    have hreal : ∀ r ∈ names.realizationPreds.map RealizedProgram.Id.val, q ≠ r := by
      intro r hr h
      subst h
      simp only [Generated.Falcon512.Ring.Native.QROMParams.Names.realizationPreds_val, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [program.inSource_of_realization predicate_range_2eenc_2eslack_2ereconstruct_role.2] at hs
        contradiction
      · rw [program.inSource_of_realization predicate_range_2eenc_2eslack_2etop_role.2] at hs
        contradiction
    simp only [Generated.Falcon512.Ring.Native.QROMParams.Names.realizationPreds_val, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hreal
    simp only [FalconRingNNames.normSite_toFalconNormNames, shape_reads, List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- The source strategy reads the complete checked statement and cell summaries. -/
instance : FalconRingSource program where
  wf := Generated.Falcon512.Ring.Native.QROMParams.conditions.wellFormed
  bounds := by
    intro vN hv
    rw [statement_ranges] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨Or.inl rfl, Nat.le_refl _⟩
    · exact ⟨Or.inr rfl, Nat.le_refl _⟩
  noCross := by
    intro q hq
    have hn : (program.predicate q).body.isCross ≠ true := by
      intro hc
      have hm := mem_crossPredicateIds_iff.mpr ⟨hq, hc⟩
      rw [cross_predicates] at hm
      exact List.not_mem_nil hm
    cases hb : (program.predicate q).body with
    | cross c => obtain ⟨_, _, _, _, _, _⟩ := c; exact False.elim (hn (by rw [hb]; rfl))
    | equal _ _ _ _ | mem _ _ _ _ | mod _ _ _ _ _ => rfl
  cells := by
    intro v hv hc
    have hcheck := cellB_of_completionB Generated.Falcon512.Ring.Native.QROMParams.conditions.completion hv
    obtain ⟨nr, hn, hm⟩ := cellNodeInB_spec (cellNodeInB_of_cellB program hcheck hc
        (linkSiteOf?_eq_none program Generated.Falcon512.Ring.Native.QROMParams.noLinksOk))
    change (_, nr.name) ∈ Generated.Falcon512.Ring.Native.QROMParams.Honest.nodes at hm
    rw [Generated.Falcon512.Ring.Native.QROMParams.Honest.nodes_eq] at hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    exact ⟨by simp only [hn, Option.map_some, hm.2],
      (program.isCellValue_valueField hc).trans hm.1, hm.1⟩
  checks := by
    intro m hm
    rw [statement_checks] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · refine ⟨Or.inl ?_, by decide⟩
      apply memberValue?_of_memberValuesB
        (ProgramData.memberValuesB_of_programOk GordieHoweCheck.Falcon512.Ring.Native.QROMParams.programOk) (k := 0)
      · rw [statement_checks]; rfl
      · rw [Structure.memberValueTab_eq, Generated.Falcon512.Ring.Native.QROMParams.Structure.memberValues_eq]; rfl
    · refine ⟨Or.inr ?_, by decide⟩
      apply memberValue?_of_memberValuesB
        (ProgramData.memberValuesB_of_programOk GordieHoweCheck.Falcon512.Ring.Native.QROMParams.programOk) (k := 1)
      · rw [statement_checks]; rfl
      · rw [Structure.memberValueTab_eq, Generated.Falcon512.Ring.Native.QROMParams.Structure.memberValues_eq]; rfl


end GordieHowe.Falcon512.Ring.Native.QROMParams

