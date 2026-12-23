-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.SelectionCheck
public import GordieHowe.Applications.Falcon512.Ring.Carrier.Frontend
public import GordieHowe.Applications.Falcon512.Ring.Carrier.Honest
public import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.QROMParams.Structure
public import GordieHowe.Language.RealizedProgram.MemberValues
public import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.QROMParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.QROMParams.ShapeFacts
public import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.QROMParams.Names

public section

/-!
# GordieHowe: the frontend's program facts of `Falcon512.Ring.Carrier.QROMParams`

The program facts the Falcon ring frontend reads (the table's selection `GordieHowe.Falcon512.Ring.FalconRingPowers`,
`GordieHowe.Falcon512.Ring.FalconRingSelect`, `GordieHowe.Falcon512.Ring.FalconRingMember`, `GordieHowe.Falcon512.Ring.FalconCarrierBase`),
derived from the checked shapes, completion and source-role facts of `GordieHowe.Generated.Falcon512.Ring.Carrier.QROMParams.Program.program` (export
`5d775ae1`) or read off its shape facts (`GordieHowe.Generated.Falcon512.Ring.Carrier.QROMParams.ShapeFacts`:
the values' kinds and the predicates' bodies), and domain `A`'s field Goldilocks⁴
(`GordieHowe.Falcon512.EField`).
-/

namespace GordieHowe.Falcon512.Ring.Carrier.QROMParams

open Generated.Falcon512.Ring.Carrier.QROMParams.Program
open Generated.Falcon512.Ring.Carrier.QROMParams (interp)
open Generated.Falcon512.Ring.Carrier.QROMParams.ShapeFacts
open Generated.Falcon512.Ring.Carrier.QROMParams.Names (names)
open Ring RealizedProgram


/-- Every field of the program has characteristic `p`. -/
instance (n : ℕ) : ExpChar (interp.field n).K pGold :=
  inferInstanceAs (ExpChar GoldilocksExt4 pGold)

/-- Domain `A`'s field is Goldilocks⁴. -/
@[expose] instance : EField (interp 0) := inferInstanceAs (EField RealizedProgram.gold4)

/-- Domain `A` has the field recorded by the checked field table. -/
theorem domainField0_checked : program.domainField names.domainA = 0 :=
  Generated.Falcon512.Ring.Carrier.QROMParams.conditions.fieldTable.domainField_eq _ (by decide)

/-- **The table's selection** (`member.signer`): the program check's certificate
(`GordieHowe.RealizedProgram.TableSelect.ofSelections` at `Generated.Falcon512.Ring.Carrier.QROMParams.selections`): the
record `key.spectrum`, the rows `statement.ring`, the natural-order transform of length `512`. -/
@[expose] instance : FalconRingPowers program where
  toTableSelect := TableSelect.ofSelections (ir := program) (cs := Generated.Falcon512.Ring.Carrier.QROMParams.selections)
    Generated.Falcon512.Ring.Carrier.QROMParams.core.wellFormed
    Generated.Falcon512.Ring.Carrier.QROMParams.checked.selections ⟨0, by decide⟩ 0
    (by decide)

/-- The selection's identifiers. -/
instance : FalconRingSelect program := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The membership's facts at the names: `ψ = psiG`, `−1 = p − 1`. -/
@[expose] instance : FalconRingMember program where
  psi := psiG
  mOne := mOneG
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
      by rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.memberZero_val, RealizedProgram.constEntries_of_kind value_member_2ezero_kind]; rfl⟩
  table := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ringKind := value_statement_2ering_kind
  chalKind := value_statement_2ec_kind
  chal_ne_ring := by rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.statementC_val, Generated.Falcon512.Ring.Carrier.QROMParams.Names.statementRing_val]; decide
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
    rw [program.isSourceChal_iff_mem_sourceChallengeIds Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed,
      source_challenges, Generated.Falcon512.Ring.Carrier.QROMParams.Names.memberRingGamma_val]
    simp
  values_length := value_member_2eone_header.1
  privKinds := ⟨value_key_2espectrum_kind, value_member_2esigner_2eindex_kind, value_s2_kind⟩

-- The `decide +kernel` checks of this instance decide closed goals about literals: the named
-- generated facts (`…_kind`, `expr_…_eq`, `idx…_eq`) are rewritten into them first.
/-- The carrier's facts outside the membership. -/
instance : FalconCarrierBase program where
  sigE := .add (.add (.add (.leaf names.statementC) (.scale (.const mOneG) (.leaf names.signatureS1)))
    (.scale (.const mQG) (.leaf names.signatureEquationQ)))
    (.reindex [(0, 0, 512)] (.leaf names.signatureEquationOffset))
  nInv := 18410715272404008961
  psiInv := 4295002282146690441
  ringConsts := ⟨rfl, rfl⟩
  invConsts := ⟨rfl, rfl⟩
  sigE_eq := rfl
  sigELen := rfl
  sig := predicate_signature_2eequation_body
  inSourceSig := ⟨predicate_signature_2eequation_role.1,
    program.inSource_of_source predicate_signature_2eequation_role.2⟩
  const0 := ⟨RealizedProgram.isConstant_of_kind value_member_2ezero_kind,
    by rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureZero_val, RealizedProgram.constEntries_of_kind value_member_2ezero_kind]⟩
  sigFields := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact RealizedProgram.valueShape_field value_member_2ezero_header.2
    · exact RealizedProgram.valueShape_field value_signature_2eQ_header.2
    · exact RealizedProgram.valueShape_field value_signature_2eequation_2epublic0_header.2
    · exact RealizedProgram.valueShape_field value_signature_2elambda_header.2
    · exact RealizedProgram.valueShape_field value_signature_2eequation_2epublic1_header.2
  rChal_ne := by rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureRChal_val, Generated.Falcon512.Ring.Carrier.QROMParams.Names.memberRingGamma_val]; decide
  magS1 := predicate_magnitudes_2es1_body
  magS2 := predicate_magnitudes_2es2_body
  normSum := predicate_norm_2esum_body
  rQuot := predicate_signature_2eequation_2eq_body
  rMag1 := predicate_magnitudes_2emag1_body
  rMag2 := predicate_magnitudes_2emag2_body
  rLow2 := predicate_encoding_2elow2_body
  rBudget := predicate_encoding_2ebudget_body
  rNorm := predicate_norm_2ebound_body
  high2 := by
    obtain ⟨r, h, -⟩ := predicate_encoding_2ehigh2_body
    exact ⟨r, h⟩
  inSource := by
    intro q hq
    simp only [FalconRingCNames.carrierPreds, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨predicate_magnitudes_2es1_role.1, program.inSource_of_source predicate_magnitudes_2es1_role.2⟩
    · exact ⟨predicate_magnitudes_2es2_role.1, program.inSource_of_source predicate_magnitudes_2es2_role.2⟩
    · exact ⟨predicate_norm_2esum_role.1, program.inSource_of_source predicate_norm_2esum_role.2⟩
    · exact ⟨predicate_signature_2eequation_2eq_role.1, program.inSource_of_source predicate_signature_2eequation_2eq_role.2⟩
    · exact ⟨predicate_magnitudes_2emag1_role.1, program.inSource_of_source predicate_magnitudes_2emag1_role.2⟩
    · exact ⟨predicate_magnitudes_2emag2_role.1, program.inSource_of_source predicate_magnitudes_2emag2_role.2⟩
    · exact ⟨predicate_encoding_2elow2_role.1, program.inSource_of_source predicate_encoding_2elow2_role.2⟩
    · exact ⟨predicate_encoding_2ebudget_role.1, program.inSource_of_source predicate_encoding_2ebudget_role.2⟩
    · exact ⟨predicate_norm_2ebound_role.1, program.inSource_of_source predicate_norm_2ebound_role.2⟩
    · exact ⟨predicate_encoding_2ehigh2_role.1, program.inSource_of_source predicate_encoding_2ehigh2_role.2⟩
  consts := by
    exact ⟨RealizedProgram.isConstant_of_kind value_magnitudes_2emodulus_kind,
      by rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.magnitudesModulus_val, RealizedProgram.constEntries_of_kind value_magnitudes_2emodulus_kind]
         decide +kernel,
      RealizedProgram.isConstant_of_kind value_magnitudes_2ezero_kind,
      by rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.magnitudesZero_val, RealizedProgram.constEntries_of_kind value_magnitudes_2ezero_kind]
         decide +kernel,
      RealizedProgram.isConstant_of_kind value_encoding_2ebudget_2eoffset_kind,
      by rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.encodingBudgetOffset_val,
           RealizedProgram.constEntries_of_kind value_encoding_2ebudget_2eoffset_kind]
         decide +kernel,
      RealizedProgram.isConstant_of_kind value_member_2ezero_kind,
      by rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.normSumZero_val, RealizedProgram.constEntries_of_kind value_member_2ezero_kind]; rfl⟩
  qloConst := ⟨RealizedProgram.isConstant_of_kind value_signature_2eequation_2eoffset_kind,
    by rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureEquationOffset_val,
      RealizedProgram.constEntries_of_kind value_signature_2eequation_2eoffset_kind]; rfl⟩
  fields := by
    intro v hv
    change program.valueField v = 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact RealizedProgram.valueShape_field value_signature_2eequation_2eoffset_header.2
    · exact RealizedProgram.valueShape_field value_magnitudes_2emodulus_header.2
    · exact RealizedProgram.valueShape_field value_magnitudes_2ezero_header.2
    · exact RealizedProgram.valueShape_field value_signature_2es1_header.2
    · exact RealizedProgram.valueShape_field value_signature_2eequation_2eq_header.2
    · exact RealizedProgram.valueShape_field value_magnitudes_2emag1_header.2
    · exact RealizedProgram.valueShape_field value_magnitudes_2emag2_header.2
    · exact RealizedProgram.valueShape_field value_encoding_2elow2_header.2
    · exact RealizedProgram.valueShape_field value_encoding_2ebudget_2eoffset_header.2
    · exact RealizedProgram.valueShape_field value_norm_2esquares_header.2
    · exact RealizedProgram.valueShape_field value_member_2ezero_header.2
  sizes := ⟨RealizedProgram.valueShape_size value_signature_2es1_header.2, RealizedProgram.valueShape_size value_signature_2eequation_2eq_header.2, RealizedProgram.valueShape_size value_magnitudes_2emag1_header.2, RealizedProgram.valueShape_size value_magnitudes_2emag2_header.2, RealizedProgram.valueShape_size value_encoding_2elow2_header.2, RealizedProgram.valueShape_size value_norm_2esquares_header.2⟩
  sigSizes := ⟨RealizedProgram.valueShape_size value_signature_2eQ_header.2,
    RealizedProgram.valueShape_size value_signature_2eequation_2epublic0_header.2,
    RealizedProgram.valueShape_size value_signature_2elambda_header.2,
    RealizedProgram.valueShape_size value_signature_2eequation_2epublic1_header.2⟩
  privKinds := ⟨value_signature_2es1_kind, value_magnitudes_2emag2_kind, value_encoding_2elow2_kind⟩
  qPriv := value_signature_2eQ_kind
  quotBound := ⟨_, value_signature_2eequation_2eq_kind⟩
  ringCheck := by
    refine ⟨⟨"ring", 0, 65536, "falcon_ring_key_u16le", [512, 12289]⟩, ?_, ?_, rfl⟩
    · rw [statement_checks]
      simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
    · apply RealizedProgram.memberValue?_of_memberValuesB
        (ProgramData.memberValuesB_of_programOk GordieHoweCheck.Falcon512.Ring.Carrier.QROMParams.programOk) (k := 0)
      · rw [statement_checks]; rfl
      · rw [RealizedProgram.Structure.memberValueTab_eq, Generated.Falcon512.Ring.Carrier.QROMParams.Structure.memberValues_eq]; rfl
  chalCheck := by
    refine ⟨⟨"c", 65536, 1024, "falcon_challenge_canonical", [12289]⟩, ?_, ?_, rfl⟩
    · rw [statement_checks]
      simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
    · apply RealizedProgram.memberValue?_of_memberValuesB
        (ProgramData.memberValuesB_of_programOk GordieHoweCheck.Falcon512.Ring.Carrier.QROMParams.programOk) (k := 1)
      · rw [statement_checks]; rfl
      · rw [RealizedProgram.Structure.memberValueTab_eq, Generated.Falcon512.Ring.Carrier.QROMParams.Structure.memberValues_eq]; rfl
  rPow :=
    { consts := ⟨isConstant_of_kind value_member_2eone_kind,
        by rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.memberOne_val, constEntries_of_kind value_member_2eone_kind]; rfl⟩
      kind := value_signature_2er_kind
      chalField := challenge_signature_2er_full.2.2.1
      fields := ⟨valueShape_field value_member_2eone_header.2, valueShape_field value_signature_2er_header.2⟩
      sizes := ⟨valueShape_size value_member_2eone_header.2, valueShape_size value_signature_2er_header.2⟩
      values_pos := value_member_2eone_header.1 }
  chalR := ⟨challenge_signature_2er_full.2.2.2, challenge_signature_2er_full.2.1⟩
  isSourceChal_iff := fun j => by
    rw [program.isSourceChal_iff_mem_sourceChallengeIds Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed,
      source_challenges, Generated.Falcon512.Ring.Carrier.QROMParams.Names.memberRingGamma_val, Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureRChal_val]
    simp
  pwKind := value_signature_2eequation_2epublic0_definition
  lamKind := value_signature_2elambda_definition
  rnKind := value_signature_2eequation_2epublic1_definition
  refsOrdered := Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.refsOrdered
  exprs_pos := by rw [exprs_length]; decide
  powPw := by
    rw [powSym_congr (agreesBelow_replica expr_table_holds.2 (by decide +kernel)) _ _ _
      (by decide +kernel)]
    decide +kernel
  pow256 := by
    rw [powSym_congr (agreesBelow_replica expr_table_holds.2 (by decide +kernel)) _ _ _
      (by decide +kernel)]
    decide +kernel

/-! ## Honest source and completion facts -/

/-- The finite role schema is unchanged; cell ownership comes from checked facts. -/
instance : FalconRingRoleFacts program where
  roles := by decide +kernel
  privCell := by
    intro p hp
    simp only [roleTable, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨a, ha, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_key_2espectrum_header.1 value_key_2espectrum_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_member_2esigner_2eindex_header.1 value_member_2esigner_2eindex_kind
    · change a ∈ carrierRoles program at ha
      rw [carrierRoles, Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureEquationQDigits_val, Generated.Falcon512.Ring.Carrier.QROMParams.Names.mag1Digits_val,
        Generated.Falcon512.Ring.Carrier.QROMParams.Names.normBoundDigits_val] at ha
      simp only [List.mapIdx_cons, List.mapIdx_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_s2_header.1 value_s2_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_signature_2es1_header.1 value_signature_2es1_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_signature_2eQ_header.1 value_signature_2eQ_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_magnitudes_2emag2_header.1 value_magnitudes_2emag2_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv value_encoding_2elow2_header.1 value_encoding_2elow2_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv
          value_range_2esignature_2eequation_2eq_2ed0_header.1
          value_range_2esignature_2eequation_2eq_2ed0_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv
          value_range_2esignature_2eequation_2eq_2ed1_header.1
          value_range_2esignature_2eequation_2eq_2ed1_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv
          value_range_2esignature_2eequation_2eq_2ed2_header.1
          value_range_2esignature_2eequation_2eq_2ed2_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv
          value_range_2emagnitudes_2emag1_2ed0_header.1
          value_range_2emagnitudes_2emag1_2ed0_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv
          value_range_2emagnitudes_2emag1_2ed1_header.1
          value_range_2emagnitudes_2emag1_2ed1_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv
          value_range_2enorm_2ebound_2ed0_header.1
          value_range_2enorm_2ebound_2ed0_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv
          value_range_2enorm_2ebound_2ed1_header.1
          value_range_2enorm_2ebound_2ed1_kind
      · exact Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.privCellB_of_kind_priv
          value_range_2enorm_2ebound_2ed2_header.1
          value_range_2enorm_2ebound_2ed2_kind

/-- The source strategy reads the complete checked statement and cell summaries. -/
instance : FalconRingSource program where
  wf := Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed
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
    have hcheck := cellB_of_completionB Generated.Falcon512.Ring.Carrier.QROMParams.conditions.completion hv
    obtain ⟨nr, hn, hm⟩ := cellNodeInB_spec (cellNodeInB_of_cellB program hcheck hc
        (linkSiteOf?_eq_none program Generated.Falcon512.Ring.Carrier.QROMParams.noLinksOk))
    change (_, nr.name) ∈ Generated.Falcon512.Ring.Carrier.QROMParams.Honest.nodes at hm
    rw [Generated.Falcon512.Ring.Carrier.QROMParams.Honest.nodes_eq] at hm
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
        (ProgramData.memberValuesB_of_programOk GordieHoweCheck.Falcon512.Ring.Carrier.QROMParams.programOk) (k := 0)
      · rw [statement_checks]; rfl
      · rw [Structure.memberValueTab_eq, Generated.Falcon512.Ring.Carrier.QROMParams.Structure.memberValues_eq]; rfl
    · refine ⟨Or.inr ?_, by decide⟩
      apply memberValue?_of_memberValuesB
        (ProgramData.memberValuesB_of_programOk GordieHoweCheck.Falcon512.Ring.Carrier.QROMParams.programOk) (k := 1)
      · rw [statement_checks]; rfl
      · rw [Structure.memberValueTab_eq, Generated.Falcon512.Ring.Carrier.QROMParams.Structure.memberValues_eq]; rfl

/-- The realization fields, sizes and ownership follow from named checked metadata. -/
instance : FalconCarrierHonest program where
  refsOrdered := Generated.Falcon512.Ring.Carrier.QROMParams.conditions.wellFormed.refsOrdered
  quotKind := ⟨_, _, _, rfl, value_signature_2eequation_2eq_kind⟩
  mag1Kind := ⟨_, _, rfl, value_magnitudes_2emag1_kind⟩
  sqKind := ⟨_, _, _, rfl, value_norm_2esquares_kind⟩
  fields := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact valueShape_field value_signature_2eequation_2eq_header.2
    · exact valueShape_field value_magnitudes_2emag1_header.2
    · exact valueShape_field value_norm_2esquares_header.2
  roleFields := by
    intro p hp
    rw [carrierRoles, Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureEquationQDigits_val, Generated.Falcon512.Ring.Carrier.QROMParams.Names.mag1Digits_val,
      Generated.Falcon512.Ring.Carrier.QROMParams.Names.normBoundDigits_val] at hp
    simp only [List.mapIdx_cons, List.mapIdx_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact valueShape_field value_s2_header.2
    · exact valueShape_field value_signature_2es1_header.2
    · exact valueShape_field value_signature_2eQ_header.2
    · exact valueShape_field value_magnitudes_2emag2_header.2
    · exact valueShape_field value_encoding_2elow2_header.2
    · exact valueShape_field value_range_2esignature_2eequation_2eq_2ed0_header.2
    · exact valueShape_field value_range_2esignature_2eequation_2eq_2ed1_header.2
    · exact valueShape_field value_range_2esignature_2eequation_2eq_2ed2_header.2
    · exact valueShape_field value_range_2emagnitudes_2emag1_2ed0_header.2
    · exact valueShape_field value_range_2emagnitudes_2emag1_2ed1_header.2
    · exact valueShape_field value_range_2enorm_2ebound_2ed0_header.2
    · exact valueShape_field value_range_2enorm_2ebound_2ed1_header.2
    · exact valueShape_field value_range_2enorm_2ebound_2ed2_header.2
  digitSizes := by
    refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
    · rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureEquationQDigits_val] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact valueShape_size value_range_2esignature_2eequation_2eq_2ed0_header.2
      · exact valueShape_size value_range_2esignature_2eequation_2eq_2ed1_header.2
      · exact valueShape_size value_range_2esignature_2eequation_2eq_2ed2_header.2
    · rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.mag1Digits_val] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact valueShape_size value_range_2emagnitudes_2emag1_2ed0_header.2
      · exact valueShape_size value_range_2emagnitudes_2emag1_2ed1_header.2
    · rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.normBoundDigits_val] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact valueShape_size value_range_2enorm_2ebound_2ed0_header.2
      · exact valueShape_size value_range_2enorm_2ebound_2ed1_header.2
      · exact valueShape_size value_range_2enorm_2ebound_2ed2_header.2
  lens := by refine ⟨?_, ?_, ?_⟩ <;> rw [values_length] <;> decide
  bound := Generated.Falcon512.Ring.Carrier.QROMParams.conditions.derivable.elim fun _ hD => hD.bound
  cover := by
    intro q hq hs
    rw [predicates_length] at hq
    have hreal : ∀ r ∈ names.realizationPreds.map RealizedProgram.Id.val, q ≠ r := by
      intro r hr h
      subst h
      simp only [Generated.Falcon512.Ring.Carrier.QROMParams.Names.realizationPreds_val, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [program.inSource_of_realization predicate_range_2emagnitudes_2emag1_2etop_role.2] at hs
        contradiction
      · rw [program.inSource_of_realization
          predicate_range_2eencoding_2ebudget_2ereconstruct_role.2] at hs
        contradiction
      · rw [program.inSource_of_realization predicate_range_2eencoding_2ebudget_2etop_role.2] at hs
        contradiction
      · rw [program.inSource_of_realization predicate_range_2enorm_2ebound_2etop_role.2] at hs
        contradiction
      · rw [program.inSource_of_realization predicate_encoding_2ehigh2_2eq_role.2] at hs
        contradiction
    simp only [Generated.Falcon512.Ring.Carrier.QROMParams.Names.realizationPreds_val, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hreal
    simp only [FalconRingCNames.carrierPreds, shape_reads, List.mem_cons, List.not_mem_nil,
      or_false]
    omega


end GordieHowe.Falcon512.Ring.Carrier.QROMParams
