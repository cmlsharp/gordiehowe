-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Frontend.Hash
public import GordieHoweCerts.Applications.Falcon512.Emulated.QROMParams.Frontend.Facts
public import GordieHowe.Language.RealizedProgram.Kinds

@[expose] public section

/-!
# GordieHowe frontend: the Keccak trace's facts of `Falcon512.Emulated.QROMParams`

The program facts of `h2p.shake` (`FalconHHashData`, `FalconHHash`) for
`GordieHowe.Generated.Falcon512.Emulated.QROMParams.Program.program` at its names, read through its checked shape facts.
-/

namespace GordieHowe.Falcon512.Emulated.QROMParams

open Generated.Falcon512.Emulated.QROMParams.Program
open Generated.Falcon512.Emulated.QROMParams.ShapeFacts
open Generated.Falcon512.Emulated.QROMParams.Names (names)
open RealizedProgram
open HashShapeFacts
open GordieHowe.Bits GordieHowe.Keccak GordieHowe.KeccakTrace

/-- The constant states: all ones, all zeros. -/
theorem const_states :
    program.constEntries names.keccakOnesState = List.replicate 1600 1 ∧
      program.constEntries names.keccakZerosState = List.replicate 1600 0 ∧
      program.isConstant names.keccakOnesState = true ∧
      program.isConstant names.keccakZerosState = true ∧
      program.valueField names.keccakOnesState = 0 ∧ program.valueField names.keccakZerosState = 0 := by
  simp only [shape_reads]
  refine ⟨?_, ?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er0_2econstant_2eleft_2esecond_2efirst_2esecond_2efirst_2efirst_kind, isConstant_of_kind value_h2p_2eshake_2eblocks_2er0_2econstant_2eright_kind, valueShape_field value_h2p_2eshake_2eblocks_2er0_2econstant_2eleft_2esecond_2efirst_2esecond_2efirst_2efirst_header.2, valueShape_field value_h2p_2eshake_2eblocks_2er0_2econstant_2eright_header.2⟩
  · rw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er0_2econstant_2eleft_2esecond_2efirst_2esecond_2efirst_2efirst_kind]; decide +kernel
  · rw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er0_2econstant_2eright_kind]; decide +kernel

/-- The round constants' states: the bits of `rc t` in lane `(0, 0)`. -/
theorem const_rc :
    ∀ t : Fin 24, program.constEntries (names.rcLeaf t) =
      List.ofFn (fun j : Fin 1600 => if (j : ℕ) < 64 ∧ (rc t).testBit j then 1 else 0) ∧
      program.isConstant (names.rcLeaf t) = true ∧ program.valueField (names.rcLeaf t) = 0 := by
  intro t
  fin_cases t
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er0_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er0_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er0_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er1_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er1_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er1_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er2_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er2_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er2_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er3_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er3_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er3_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er4_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er4_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er4_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er5_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er5_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er5_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er6_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er6_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er6_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er7_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er7_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er7_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er8_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er8_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er8_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er9_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er9_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er9_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er10_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er10_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er10_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er11_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er11_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er11_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er12_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er12_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er12_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er13_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er13_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er13_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er14_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er14_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er14_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er15_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er15_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er15_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er16_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er16_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er16_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er17_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er17_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er17_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er18_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er18_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er18_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er19_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er19_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er19_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er6_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er6_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er6_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er21_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er21_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er21_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er5_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er5_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er5_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel
  · refine ⟨?_, isConstant_of_kind value_h2p_2eshake_2eblocks_2er23_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er23_2econstant_2eleft_2esecond_2esecond_header.2⟩
    erw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er23_2econstant_2eleft_2esecond_2esecond_kind]
    decide +kernel

/-- Facts of the absorbed block's selector and the squeezes' inputs, decided. -/
theorem squeezeIn_facts : FalconHSqueezeInFacts program := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [shape_reads]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact valueShape_size value_h2p_2eshake_2epadding_2emin_2econstant_2eleft_2esecond_header.2
  · exact isConstant_of_kind value_h2p_2eshake_2epadding_2emin_2econstant_2eleft_2esecond_kind
  · exact isConstant_of_kind value_h2p_2eshake_2epadding_2emax_2econstant_2eright_kind
  · exact valueShape_field value_h2p_2eshake_2epadding_2emin_2econstant_2eleft_2esecond_header.2
  · exact valueShape_field value_h2p_2eshake_2epadding_2emax_2econstant_2eright_header.2
  · rw [constEntries_of_kind value_h2p_2eshake_2epadding_2emin_2econstant_2eleft_2esecond_kind]; rfl
  · rw [constEntries_of_kind value_h2p_2eshake_2epadding_2emax_2econstant_2eright_kind]; rfl
  · exact predicate_h2p_2eshake_2epadding_2eoutput_role.1
  · exact program.inSource_of_source predicate_h2p_2eshake_2epadding_2eoutput_role.2
  · exact expr_lt_of_ne_default (by rw [expr_h2p_2eshake_2esqueeze_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq]; intro hc; cases hc)

/-- Facts of the flags and the padding predicates, decided. -/
theorem flag_facts : FalconHFlagFacts program := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [shape_reads]
  · exact ⟨value_message_2ein_5fmessage_header.1, valueShape_role value_message_2ein_5fmessage_header.2, valueShape_typeSource value_message_2ein_5fmessage_header.2, value_message_2ein_5fmessage_type.2⟩
  · exact valueShape_size value_message_2ein_5fmessage_header.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact isConstant_of_kind value_h2p_2eshake_2epadding_2emonotone_2econstant_2eright_kind
  · exact valueShape_field value_h2p_2eshake_2epadding_2emonotone_2econstant_2eright_header.2
  · rw [constEntries_of_kind value_h2p_2eshake_2epadding_2emonotone_2econstant_2eright_kind]; decide +kernel
  · intro p hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨predicate_h2p_2eshake_2epadding_2emonotone_role.1, program.inSource_of_source predicate_h2p_2eshake_2epadding_2emonotone_role.2⟩
    · exact ⟨predicate_h2p_2eshake_2epadding_2emax_role.1, program.inSource_of_source predicate_h2p_2eshake_2epadding_2emax_role.2⟩
    · exact ⟨predicate_h2p_2eshake_2epadding_2emin_role.1, program.inSource_of_source predicate_h2p_2eshake_2epadding_2emin_role.2⟩
    · exact ⟨predicate_h2p_2eshake_2epadding_2esuffix_role.1, program.inSource_of_source predicate_h2p_2eshake_2epadding_2esuffix_role.2⟩
    · exact ⟨predicate_h2p_2eshake_2epadding_2ezeros_role.1, program.inSource_of_source predicate_h2p_2eshake_2epadding_2ezeros_role.2⟩

/-- Facts of the absorbed block and the padding's constants, decided. -/
theorem absorb_facts : FalconHAbsorbFacts program := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [shape_reads]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact valueShape_size value_nonce_header.2
  · exact valueShape_size value_message_header.2
  · exact valueShape_size value_h2p_2eshake_2epadding_2emax_2econstant_2eright_header.2
  · rw [constEntries_of_kind value_h2p_2eshake_2eblocks_2er0_2econstant_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_2eshared_2efirst_2efirst_2esecond_kind]; decide +kernel
  · rw [constEntries_of_kind value_h2p_2eshake_2epadding_2esuffix_2econstant_2eleft_2esecond_2efirst_2eshared_2efirst_2esecond_2efirst_kind, constEntries_of_kind value_h2p_2eselect_2eroute_2econstant_2eleft_2esecond_2efirst_2esecond_2efirst_kind]; decide +kernel
  · rw [constEntries_of_kind value_h2p_2eshake_2epadding_2esuffix_2econstant_2eleft_2esecond_2esecond_kind, constEntries_of_kind value_h2p_2eselect_2eroute_2econstant_2eleft_2esecond_2efirst_2esecond_2efirst_kind]; decide +kernel
  · rw [constEntries_of_kind value_h2p_2eshake_2epadding_2esuffix_2econstant_2eright_kind]; decide +kernel
  · rw [constEntries_of_kind value_h2p_2eshake_2epadding_2ezeros_2econstant_2eleft_2esecond_2esecond_2esecond_kind]; decide +kernel
  · rw [constEntries_of_kind value_h2p_2eshake_2epadding_2ezeros_2econstant_2eleft_2esecond_2esecond_2esecond_kind, constEntries_of_kind value_h2p_2eselect_2eroute_2econstant_2eleft_2esecond_2efirst_2esecond_2efirst_kind]; decide +kernel
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨isConstant_of_kind value_h2p_2eshake_2eblocks_2er0_2econstant_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_2eshared_2efirst_2efirst_2esecond_kind, valueShape_field value_h2p_2eshake_2eblocks_2er0_2econstant_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_2eshared_2efirst_2efirst_2esecond_header.2⟩
    · exact ⟨isConstant_of_kind value_h2p_2eshake_2epadding_2esuffix_2econstant_2eleft_2esecond_2efirst_2eshared_2efirst_2esecond_2efirst_kind, valueShape_field value_h2p_2eshake_2epadding_2esuffix_2econstant_2eleft_2esecond_2efirst_2eshared_2efirst_2esecond_2efirst_header.2⟩
    · exact ⟨isConstant_of_kind value_h2p_2eshake_2epadding_2esuffix_2econstant_2eleft_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2epadding_2esuffix_2econstant_2eleft_2esecond_2esecond_header.2⟩
    · exact ⟨isConstant_of_kind value_h2p_2eshake_2epadding_2esuffix_2econstant_2eright_kind, valueShape_field value_h2p_2eshake_2epadding_2esuffix_2econstant_2eright_header.2⟩
    · exact ⟨isConstant_of_kind value_h2p_2eshake_2epadding_2ezeros_2econstant_2eleft_2esecond_2esecond_2esecond_kind, valueShape_field value_h2p_2eshake_2epadding_2ezeros_2econstant_2eleft_2esecond_2esecond_2esecond_header.2⟩

/-- The `h2p.shake` facts of the program of `Falcon512.Emulated.QROMParams`, read through its checked
shape facts. -/
instance : FalconHHashData program where
  keccakMaps := keccakMaps_rom
  roundShapes := roundShapes
  round_facts := round_facts
  const_states := const_states
  const_rc := const_rc

/-- The `h2p.shake` facts of the program of `Falcon512.Emulated.QROMParams`. -/
instance falconHHash : FalconHHash program where
  expr_squeezeIn :=
    ⟨expr_h2p_2eshake_2epadding_2eoutput_2eshape_2eleft_2efirst_2efirst_2eshared_2efirst_2efirst_eq,
      expr_h2p_2eshake_2epadding_2eoutput_2eshape_2eleft_2efirst_2efirst_eq,
      expr_h2p_2eshake_2epadding_2eoutput_2eshape_2eleft_2esecond_2esecond_2efirst_eq,
      expr_h2p_2eshake_2esqueeze_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq,
      predicate_h2p_2eshake_2epadding_2eoutput_body⟩
  absorbLastOutput_eq := rfl
  squeezeIn_facts := squeezeIn_facts
  pred_padding :=
    ⟨predicate_h2p_2eshake_2epadding_2emonotone_body, predicate_h2p_2eshake_2epadding_2emax_body,
      predicate_h2p_2eshake_2epadding_2emin_body, predicate_h2p_2eshake_2epadding_2esuffix_body,
      predicate_h2p_2eshake_2epadding_2ezeros_body⟩
  flag_facts := flag_facts
  absorb_facts := absorb_facts
  expr_absorb :=
    ⟨expr_h2p_2eshake_2epadding_2esuffix_2eshape_2eleft_2esecond_2efirst_2eshared_2efirst_2efirst_2efirst_2efirst_2eshared_2efirst_eq, expr_h2p_2eshake_2epadding_2esuffix_2eshape_2eleft_2esecond_2efirst_2eshared_2efirst_2efirst_2efirst_2efirst_eq, expr_h2p_2eshake_2eblocks_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq, expr_h2p_2eshake_2epadding_2esuffix_2eshape_2eleft_2efirst_2efirst_eq, expr_h2p_2eshake_2epadding_2esuffix_2eshape_2eleft_2esecond_2efirst_eq⟩
  expr_stream :=
    expr_h2p_2eselect_2eroute_2eshape_2eleft_2efirst_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_2eshared_2eargument_2e0_eq
  selectStreamIdx_entry := idx_stream_entry rfl
  view_sizes := ⟨valueShape_size value_h2p_2eshake_2estate_header.2, valueShape_size value_h2p_2eshake_2eout_2ep1_header.2, valueShape_size value_h2p_2eshake_2eout_2ep2_header.2, valueShape_size value_h2p_2eshake_2eout_2ep3_header.2, valueShape_size value_h2p_2eshake_2eout_2ep4_header.2, valueShape_size value_h2p_2eshake_2eout_2ep5_header.2, valueShape_size value_h2p_2eshake_2eout_2ep6_header.2, valueShape_size value_h2p_2eshake_2eout_2ep7_header.2, valueShape_size value_h2p_2eshake_2eout_2ep8_header.2, valueShape_size value_h2p_2eshake_2eout_2ep9_header.2, valueShape_size value_h2p_2eshake_2eout_2ep10_header.2⟩
  viewVal_zero := rfl
  view_kinds := by
    intro k
    fin_cases k
    · exact ⟨value_h2p_2eshake_2eout_2ep1_kind, (word_facts 1 23).1, (word_facts 1 23).2.1⟩
    · exact ⟨value_h2p_2eshake_2eout_2ep2_kind, (word_facts 2 23).1, (word_facts 2 23).2.1⟩
    · exact ⟨value_h2p_2eshake_2eout_2ep3_kind, (word_facts 3 23).1, (word_facts 3 23).2.1⟩
    · exact ⟨value_h2p_2eshake_2eout_2ep4_kind, (word_facts 4 23).1, (word_facts 4 23).2.1⟩
    · exact ⟨value_h2p_2eshake_2eout_2ep5_kind, (word_facts 5 23).1, (word_facts 5 23).2.1⟩
    · exact ⟨value_h2p_2eshake_2eout_2ep6_kind, (word_facts 6 23).1, (word_facts 6 23).2.1⟩
    · exact ⟨value_h2p_2eshake_2eout_2ep7_kind, (word_facts 7 23).1, (word_facts 7 23).2.1⟩
    · exact ⟨value_h2p_2eshake_2eout_2ep8_kind, (word_facts 8 23).1, (word_facts 8 23).2.1⟩
    · exact ⟨value_h2p_2eshake_2eout_2ep9_kind, (word_facts 9 23).1, (word_facts 9 23).2.1⟩
    · exact ⟨value_h2p_2eshake_2eout_2ep10_kind, (word_facts 10 23).1, (word_facts 10 23).2.1⟩
  view_sel := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun k => ?_⟩
    fin_cases k
    · have h := word_facts 1 23
      exact ⟨valueShape_field value_h2p_2eshake_2eout_2ep1_header.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1, valueShape_size value_h2p_2eshake_2eout_2ep1_header.2⟩
    · have h := word_facts 2 23
      exact ⟨valueShape_field value_h2p_2eshake_2eout_2ep2_header.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1, valueShape_size value_h2p_2eshake_2eout_2ep2_header.2⟩
    · have h := word_facts 3 23
      exact ⟨valueShape_field value_h2p_2eshake_2eout_2ep3_header.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1, valueShape_size value_h2p_2eshake_2eout_2ep3_header.2⟩
    · have h := word_facts 4 23
      exact ⟨valueShape_field value_h2p_2eshake_2eout_2ep4_header.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1, valueShape_size value_h2p_2eshake_2eout_2ep4_header.2⟩
    · have h := word_facts 5 23
      exact ⟨valueShape_field value_h2p_2eshake_2eout_2ep5_header.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1, valueShape_size value_h2p_2eshake_2eout_2ep5_header.2⟩
    · have h := word_facts 6 23
      exact ⟨valueShape_field value_h2p_2eshake_2eout_2ep6_header.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1, valueShape_size value_h2p_2eshake_2eout_2ep6_header.2⟩
    · have h := word_facts 7 23
      exact ⟨valueShape_field value_h2p_2eshake_2eout_2ep7_header.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1, valueShape_size value_h2p_2eshake_2eout_2ep7_header.2⟩
    · have h := word_facts 8 23
      exact ⟨valueShape_field value_h2p_2eshake_2eout_2ep8_header.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1, valueShape_size value_h2p_2eshake_2eout_2ep8_header.2⟩
    · have h := word_facts 9 23
      exact ⟨valueShape_field value_h2p_2eshake_2eout_2ep9_header.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1, valueShape_size value_h2p_2eshake_2eout_2ep9_header.2⟩
    · have h := word_facts 10 23
      exact ⟨valueShape_field value_h2p_2eshake_2eout_2ep10_header.2, h.2.2.2.2.1, h.2.2.2.2.2.2.1, valueShape_size value_h2p_2eshake_2eout_2ep10_header.2⟩
  buf_facts :=
    ⟨⟨value_nonce_header.1, valueShape_role value_nonce_header.2, valueShape_typeSource value_nonce_header.2, value_nonce_type.2⟩,
      ⟨value_message_header.1, valueShape_role value_message_header.2, valueShape_typeSource value_message_header.2, value_message_type.2⟩⟩

end GordieHowe.Falcon512.Emulated.QROMParams
