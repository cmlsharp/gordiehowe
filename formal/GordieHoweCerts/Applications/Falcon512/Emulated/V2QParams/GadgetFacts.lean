-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.SourceRoleFacts
public import GordieHoweCerts.Applications.Falcon512.Emulated.HonestFull
public import GordieHowe.Language.Honest.SourceRoles
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2QParams.Frontend.HashFacts
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2QParams.Frontend.AlgebraFacts
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2QParams.Frontend.Redraw

@[expose] public section

/-!
# GordieHowe: the gadget facts of `Falcon512.Emulated.V2QParams`

The program's instances of the honest strategy's classes, from its checked shape facts and source
roles: the hash's, the selection's and domain `A`'s facts, the operands of every cross-field
`equal`, the realization's predicates, the route's copy at the second draw and the committed source
cells' classes (`FalconEHonestFull`).
-/

namespace GordieHowe.Falcon512.Emulated.V2QParams

open RealizedProgram
open Generated.Falcon512.Emulated.V2QParams.Program
open Generated.Falcon512.Emulated.V2QParams.ShapeFacts
open Generated.Falcon512.Emulated.V2QParams.Names (names aValues_val
  mag1Digits_val normBoundDigits_val)
open HashShapeFacts

/-- The honest hash facts of the program of `Falcon512.Emulated.V2QParams`. -/
instance : FalconHHonest program where
  words_checks := words_checks
  state_checks := ⟨isBitsB_of_kind value_h2p_2eshake_2estate_kind, Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_h2p_2eshake_2estate_2ewords_header.1 value_h2p_2eshake_2estate_2ewords_kind,
    valueShape_field value_h2p_2eshake_2estate_header.2, valueShape_field value_h2p_2eshake_2estate_2ewords_header.2, valueShape_size value_h2p_2eshake_2estate_header.2, valueShape_size value_h2p_2eshake_2estate_2ewords_header.2, valueType_nodeName value_h2p_2eshake_2estate_2ewords_type.2⟩
  buf_checks := ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_nonce_header.1 value_nonce_kind, Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_message_header.1 value_message_kind, Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_message_2ein_5fmessage_header.1 value_message_2ein_5fmessage_kind, valueShape_field value_nonce_header.2, valueShape_field value_message_header.2, valueShape_field value_message_2ein_5fmessage_header.2⟩

/-- The selection values of the program of `Falcon512.Emulated.V2QParams`. -/
instance : FalconHSelHonest program where
  sel_checks := ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_h2p_2eselect_2eraw_2ewords_header.1 value_h2p_2eselect_2eraw_2ewords_kind, Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_h2p_2eselect_2ecount_header.1 value_h2p_2eselect_2ecount_kind, Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_h2p_2eselect_2efull_header.1 value_h2p_2eselect_2efull_kind, isBitsB_of_kind value_h2p_2eselect_2eraw_kind,
    valueShape_field value_h2p_2eselect_2eraw_2ewords_header.2, valueShape_field value_h2p_2eselect_2eraw_header.2, valueShape_field value_h2p_2eselect_2ecount_header.2, valueShape_field value_h2p_2eselect_2efull_header.2, valueShape_size value_h2p_2eselect_2eraw_2ewords_header.2, valueShape_size value_h2p_2eselect_2eraw_header.2, valueShape_size value_h2p_2eselect_2ecount_header.2, valueShape_size value_h2p_2eselect_2efull_header.2,
    by decide +kernel, by decide +kernel, valueType_nodeName value_h2p_2eselect_2eraw_2ewords_type.2⟩

/-- The facts of honest domain `A` of the program of `Falcon512.Emulated.V2QParams`: the values'
roles, the bound values' digits, the committed cells, `c_A`'s check and `mac.equal`. -/
instance : FalconEHonest program where
  aSlotOf_roles := by decide +kernel
  mag1Kind := ⟨_, _, mag1Digits_val, value_magnitudes_2emag1_kind⟩
  sqKind := ⟨_, _, _, normBoundDigits_val, value_norm_2esquares_kind⟩
  bound := Generated.Falcon512.Emulated.V2QParams.conditions.derivable.elim fun _ hD => hD.bound
  a_cells := by
    intro v hv
    simp only [AValues, aValues_val, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_crossing_2ec_5fA_header.1 value_crossing_2ec_5fA_kind, valueShape_field value_crossing_2ec_5fA_header.2⟩
    · exact ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_s2_header.1 value_s2_kind, valueShape_field value_s2_header.2⟩
    · exact ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_signature_2es1_header.1 value_signature_2es1_kind, valueShape_field value_signature_2es1_header.2⟩
    · exact ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_magnitudes_2emag2_header.1 value_magnitudes_2emag2_kind, valueShape_field value_magnitudes_2emag2_header.2⟩
    · exact ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_encoding_2elow2_header.1 value_encoding_2elow2_kind, valueShape_field value_encoding_2elow2_header.2⟩
    · exact ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_range_2emagnitudes_2emag1_2ed0_header.1 value_range_2emagnitudes_2emag1_2ed0_kind, valueShape_field value_range_2emagnitudes_2emag1_2ed0_header.2⟩
    · exact ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_range_2emagnitudes_2emag1_2ed1_header.1 value_range_2emagnitudes_2emag1_2ed1_kind, valueShape_field value_range_2emagnitudes_2emag1_2ed1_header.2⟩
    · exact ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_range_2enorm_2ebound_2ed0_header.1 value_range_2enorm_2ebound_2ed0_kind, valueShape_field value_range_2enorm_2ebound_2ed0_header.2⟩
    · exact ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_range_2enorm_2ebound_2ed1_header.1 value_range_2enorm_2ebound_2ed1_kind, valueShape_field value_range_2enorm_2ebound_2ed1_header.2⟩
    · exact ⟨Generated.Falcon512.Emulated.V2QParams.conditions.wellFormed.privCellB_of_kind_priv value_range_2enorm_2ebound_2ed2_header.1 value_range_2enorm_2ebound_2ed2_kind, valueShape_field value_range_2enorm_2ebound_2ed2_header.2⟩
  digitSizes := by
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · simp only [mag1Digits_val, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact valueShape_size value_range_2emagnitudes_2emag1_2ed0_header.2
      · exact valueShape_size value_range_2emagnitudes_2emag1_2ed1_header.2
    · simp only [normBoundDigits_val, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact valueShape_size value_range_2enorm_2ebound_2ed0_header.2
      · exact valueShape_size value_range_2enorm_2ebound_2ed1_header.2
      · exact valueShape_size value_range_2enorm_2ebound_2ed2_header.2
  lens := ⟨value_magnitudes_2emag1_header.1, value_norm_2esquares_header.1⟩
  caBody := predicate_crossing_2ec_5fA_2eboolean_body
  macBody := by
    obtain ⟨real, h⟩ := PredBody.exists_real_of_eq_cross predicate_mac_2eequal_body
    exact ⟨_, real, h, by decide⟩
  rawField := valueShape_field value_h2p_2eselect_2eraw_header.2

/-- The values of the program of `Falcon512.Emulated.V2QParams` are distinct where the honest
valuation reads them. -/
instance : FalconEValues program where
  not_hash_a := by
    unfold AValues SelCells
    decide +kernel

/-! ## The honest strategy's program facts -/

private theorem source_cell_role {v : ℕ} (hlt : v < program.values.length)
    (hs : program.IsSourceValue v) (hp : program.privCellB v = true) :
    ∃ r ∈ Generated.Falcon512.Emulated.V2QParams.SourceRoles.roles, r.value = v := by
  have hk : (program.value v).needsSourceRole = true := by
    simp only [Value.needsSourceRole, show (program.value v).role = .source from hs, decide_true,
      Bool.true_and]
    rw [kind_of_privCellB hp]
  obtain ⟨r, hr⟩ := Generated.Falcon512.Emulated.V2QParams.SourceRoleFacts.rolesOk.covered v hlt hk
  obtain ⟨hm, he⟩ := sourceRoleTable_mem hr
  exact ⟨r, hm, he⟩

/-- **The realization's predicates** are no source predicates: each is a realization's, or the
type check of a value that is not a source value (`NameFacts.realizationPreds_mem_iff`). -/
theorem realPreds : ∀ q ∈ names.realizationPreds.map Id.val,
    program.inSource (program.predicate q) = false := by
  intro q hq
  rcases (Generated.Falcon512.Emulated.V2QParams.NameFacts.realizationPreds_mem_iff.1 hq).2 with
    ⟨_, ho⟩ | ⟨_, hv, hs⟩
  · exact program.inSource_of_realization ho
  · exact program.inSource_of_type_not_source hv hs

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
        (AValues program).contains v)) = true := by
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
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_nonce_header.2, valueShape_node value_nonce_header.2, AValues, aValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_message_header.2, valueShape_node value_message_header.2, AValues, aValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_message_2ein_5fmessage_header.2, valueShape_node value_message_2ein_5fmessage_header.2, AValues, aValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_h2p_2eshake_2estate_2ewords_header.2, valueShape_node value_h2p_2eshake_2estate_2ewords_header.2, AValues, aValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_h2p_2eselect_2eraw_2ewords_header.2, valueShape_node value_h2p_2eselect_2eraw_2ewords_header.2, AValues, aValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_h2p_2eselect_2ecount_header.2, valueShape_node value_h2p_2eselect_2ecount_header.2, AValues, aValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_h2p_2eselect_2efull_header.2, valueShape_node value_h2p_2eselect_2efull_header.2, AValues, aValues_val]
    · rw [hl] at hp; have hk := kind_of_privCellB hp; erw [value_statement_2ehhat_kind] at hk; cases hk
    · rw [hl] at hp; have hk := kind_of_privCellB hp; erw [value_key_2ecoefficients_kind] at hk; cases hk
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_crossing_2ec_5fA_header.2, valueShape_node value_crossing_2ec_5fA_header.2, AValues, aValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_s2_header.2, valueShape_node value_s2_header.2, AValues, aValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_signature_2es1_header.2, valueShape_node value_signature_2es1_header.2, AValues, aValues_val]
    · rw [hl] at hp; have hk := kind_of_privCellB hp; erw [value_magnitudes_2emag1_kind] at hk; cases hk
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_magnitudes_2emag2_header.2, valueShape_node value_magnitudes_2emag2_header.2, AValues, aValues_val]
    · rw [hl] at hp ⊢; simp [shape_reads, valueShape_field value_encoding_2elow2_header.2, valueShape_node value_encoding_2elow2_header.2, AValues, aValues_val]
    · rw [hl] at hp; have hk := kind_of_privCellB hp; erw [value_norm_2esquares_kind] at hk; cases hk

end Facts

/-- The program's statement bounds: `statement.hhat` and the key's coefficients below `q`. -/
theorem bounds : program.declaredRanges =
    [((names.statementHhat : ℕ), 12289), ((names.keyCoefficients : ℕ), 12289)] :=
  statement_ranges

/-- **The honest-strategy facts of the program of `Falcon512.Emulated.V2QParams`**: the operands of
every cross-field `equal`, the realization's predicates, the committed source cells' classes. -/
noncomputable instance : FalconEHonestFull program
    (RealizedProgram.primeNodesOf Generated.Falcon512.Emulated.V2QParams.Params.params program) where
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
  secondDraw_routes q hq := by
    simp only [shape_reads, List.map_cons, List.map_nil, List.mem_singleton] at hq
    subst hq
    exact ⟨_, copyMatches⟩
  predicates_length := Generated.Falcon512.Emulated.V2QParams.ShapeFacts.predicates_length
  checks_list := statement_checks
  cell_classes := Facts.cell_classes

end GordieHowe.Falcon512.Emulated.V2QParams
