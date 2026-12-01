-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Emulated.HonestValues
public import GordieHoweCerts.Applications.Falcon512.Emulated.QROMParams.GadgetFacts
public import GordieHowe.Language.Honest.SourceRoles

public section

/-!
# Emulated Falcon witness meanings for checked source roles

Checked role placement and coverage select source coordinates. The lemmas below identify each
role's witness component with the existing honest value.
-/

namespace GordieHowe.Falcon512.Emulated.QROMParams

open RealizedProgram
open Generated.Falcon512.Emulated.QROMParams.Program (program)
open Generated.Falcon512.Emulated.QROMParams.SourceRoleFacts
open Generated.Falcon512.Emulated.QROMParams.ShapeFacts
open Generated.Falcon512.Emulated.QROMParams.Names (names roleSlots)
open HashShapeFacts
open Native (HonestIn)

local notation "classifier" => Generated.Falcon512.Emulated.QROMParams.SourceRoles.classifier

/-- **Every round's words have their declared hash role.** Closed data. -/
theorem role_words_lookup : ∀ (p : Fin 11) (t : Fin 24),
    Generated.Falcon512.Emulated.QROMParams.SourceRoles.classifier.lookup (names.wordsVal p t) =
      some (SourceRole.hashWord, (roleSlots.hashRoundSlots.get p t : ℕ)) := by
  rw [Generated.Falcon512.Emulated.QROMParams.SourceRoles.classifier_eq]
  decide +kernel

/-- **The checked source roles read the honest values at every source coordinate.** -/
theorem role_source_coordinates {FH FA : FieldInterp} [HField FH] [EField FA]
    [FalconHConsts program FH] [FalconSelField program FH FA] {i : HonestIn}
    {s : SourceValues (falconInterpOf FH FA 0).K
      (falconInterpOf FH FA (SelectShape.field program names.selShape)).K}
    (hsv : HonestSourceValues program FH FA i s) (x : program.Valuation (falconInterpOf FH FA))
    (c : ∀ k, (program.layout (falconInterpOf FH FA)).Ch k)
    {v j : ℕ} (hs : program.IsSourceValue v) (hc : program.ExecCoord v j)
    (hpad : ∀ u < program.values.length, program.IsSourceValue u →
      (program.value u).kind.isPadCopy = false) :
    s.valuation (program := program) (I := falconInterpOf FH FA) classifier v j =
      program.execOf (falconInterpOf FH FA) (honestVal program FH FA i) v j := by
  have hk := hc.source_kind hs hpad
  obtain ⟨r, hr⟩ := rolesOk.exec_covered hc hs hpad
  obtain ⟨hm, hv⟩ := sourceRoleTable_mem hr
  subst v
  rcases role_value_cases r hm with ho | hl
  · obtain ⟨⟨p, t⟩, hw⟩ := Option.isSome_iff_exists.1 ho
    have he := FalconHNames.wordsVal_of_wordsOwner? names.toFalconHNames hw
    rw [← he]
    rw [SourceValues.valuation_of_lookup _ (role_words_lookup p t),
      execOf_of_priv _ (word_facts p t).2.1]
    exact hsv.meaning_round j p t
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_nonce_lookup, execOf_of_priv _ value_nonce_kind]
      exact hsv.meaning_nonce j
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_message_lookup, execOf_of_priv _ value_message_kind]
      exact hsv.meaning_message j
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_message_2ein_5fmessage_lookup, execOf_of_priv _ value_message_2ein_5fmessage_kind]
      exact hsv.meaning_flags j
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_h2p_2eshake_2estate_2ewords_lookup, execOf_of_priv _ value_h2p_2eshake_2estate_2ewords_kind]
      exact hsv.meaning_state j
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_h2p_2eselect_2eraw_2ewords_lookup, execOf_of_priv _ value_h2p_2eselect_2eraw_2ewords_kind]
      exact hsv.meaning_raw j
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_h2p_2eselect_2ecount_lookup, execOf_of_priv _ value_h2p_2eselect_2ecount_kind]
      exact hsv.meaning_count j
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_h2p_2eselect_2efull_lookup, execOf_of_priv _ value_h2p_2eselect_2efull_kind]
      exact hsv.meaning_full j
    · rw [hl] at hk
      erw [value_statement_2ehhat_kind] at hk
      simp only [Kind.isBound, Bool.false_eq_true, reduceCtorEq, or_self] at hk
      exact False.elim hk.2.2
    · rw [hl] at hk
      erw [value_key_2ecoefficients_kind] at hk
      simp only [Kind.isBound, Bool.false_eq_true, reduceCtorEq, or_self] at hk
      exact False.elim hk.2.2
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_crossing_2ec_5fA_lookup, execOf_of_priv _ value_crossing_2ec_5fA_kind]
      exact hsv.meaning_algebra j (v := names.crossingCA) (slot := AlgebraSlot.cA)
        (by simp [aSlotRoles])
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_s2_lookup, execOf_of_priv _ value_s2_kind]
      exact hsv.meaning_algebra j (v := names.s2) (slot := AlgebraSlot.s2)
        (by simp [aSlotRoles])
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_signature_2es1_lookup, execOf_of_priv _ value_signature_2es1_kind]
      exact hsv.meaning_algebra j (v := names.signatureS1) (slot := AlgebraSlot.s1)
        (by simp [aSlotRoles])
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_magnitudes_2emag1_lookup]
      exact hsv.meaning_mag1 j x c (by
        have hsz := hk.2.1
        erw [valueShape_size value_magnitudes_2emag1_header.2] at hsz
        exact hsz)
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_magnitudes_2emag2_lookup, execOf_of_priv _ value_magnitudes_2emag2_kind]
      exact hsv.meaning_algebra j (v := names.magnitudesMag2) (slot := AlgebraSlot.mag2)
        (by simp [aSlotRoles])
    · rw [hl] at hk ⊢
      erw [SourceValues.valuation_of_lookup _ role_encoding_2elow2_lookup, execOf_of_priv _ value_encoding_2elow2_kind]
      exact hsv.meaning_algebra j (v := names.encodingLow2) (slot := AlgebraSlot.low2)
        (by simp [aSlotRoles])
    · rw [hl] at hk ⊢
      have hj0 : j = 0 := by
        have hsz := hk.2.1
        erw [valueShape_size value_norm_2esquares_header.2] at hsz
        exact Nat.lt_one_iff.1 hsz
      subst j
      erw [SourceValues.valuation_of_lookup _ role_norm_2esquares_lookup]
      exact hsv.meaning_squares x c

end GordieHowe.Falcon512.Emulated.QROMParams
