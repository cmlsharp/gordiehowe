-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource.ShapeFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource.Names

public section

namespace GordieHowe.MLDSA44.Emulated.V2CarrierSource.DigitFacts
open RealizedProgram
open Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource
open Program (program)
open ShapeFacts
open Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource.Names

/-- The checked completion records supply the bound-value facts. -/
private theorem bound_records : program.BoundRecs Cert.gens := by
  intro v hv hb
  exact program.boundRecsV_sound (boundRecsV_of_completionB checked.completion hv) hb

/-- The checked completion predicates supply the generated-digit facts. -/
private theorem digit_lookups : program.DigitLookupsC Cert.gens := by
  intro q hq d rec N r hb hk hn
  exact digitLookupCB_noComm (digitLookupCB_of_completionB checked.completion hq) hb hk hn

/-- The `w` bound expression's digits are committed cells with the witness size and field. -/
theorem w_cells {u : Nat} (hu : u ∈ names.signatureWDigits.map RealizedProgram.Id.val) :
    program.privCellB u = true ∧ (program.value u).size = 1024 ∧ program.valueField u = 0 := by
  have hf : program.valueField names.signatureW = 0 :=
    valueShape_field value_signature_2ew_header.2
  have hsz : (program.value names.signatureW).size = 1024 :=
    valueShape_size value_signature_2ew_header.2
  rw [signatureW_val] at hf hsz
  have hfield : 0 < program.fields.length := by
    have h := valueField_lt core.wellFormed value_signature_2ew_header.1
    rwa [hf] at h
  have hchar : program.charOf 0 = 18446744069414584321 :=
    (core.model.registered.characteristic 0 hfield).symm
  have h := bound_digit_cells bound_records digit_lookups value_signature_2ew_header.1
    value_signature_2ew_kind (fun rest c v he => by
      -- The leading digit's weight: the base to the number of digits less one.
      have hc : c = names.signatureWBase ^ (names.signatureWDigits.length - 1) := by
        simp only [Expr.add.injEq, Expr.scale.injEq, Coef.const.injEq, Expr.leaf.injEq] at he
        rw [signatureWBase_val, signatureWDigits_val]
        exact he.2.1.symm
      rw [hc, signatureWBase_val, signatureWDigits_val, hf, hchar]
      decide) u (by simpa only [Expr.directNodes.eq_1, Expr.directNodes.eq_2,
        Expr.directNodes.eq_4, Coef.nodes.eq_1, List.nil_append, List.cons_append, List.nil_append,
        signatureWDigits_val, List.map_cons, List.map_nil] using hu)
  simpa only [hsz, hf] using h

/-- The checked `z` bound digits are committed cells with the witness size and field. -/
theorem z_cells {u : Nat} (hu : u ∈ names.zDigits.map RealizedProgram.Id.val) :
    program.privCellB u = true ∧ (program.value u).size = 1024 ∧ program.valueField u = 0 := by
  have hf : program.valueField names.z = 0 :=
    valueShape_field value_z_header.2
  have hsz : (program.value names.z).size = 1024 :=
    valueShape_size value_z_header.2
  rw [z_val] at hf hsz
  have h := bound_offset_digit_cells bound_records digit_lookups value_z_header.1
    value_z_kind u (by simpa only [Expr.directNodes.eq_1, Expr.directNodes.eq_2,
      Expr.directNodes.eq_4, Coef.nodes.eq_1, List.nil_append, List.cons_append, List.nil_append,
      zDigits_val, List.map_cons, List.map_nil] using hu)
  simpa only [hsz, hf] using h

/-- The checked `offset` bound digits are committed cells with the witness size and field. -/
theorem offset_cells {u : Nat} (hu : u ∈ names.hintOffsetDigits.map RealizedProgram.Id.val) :
    program.privCellB u = true ∧ (program.value u).size = 1024 ∧ program.valueField u = 0 := by
  have hf : program.valueField names.hintOffset = 0 :=
    valueShape_field value_hint_2eoffset_header.2
  have hsz : (program.value names.hintOffset).size = 1024 :=
    valueShape_size value_hint_2eoffset_header.2
  rw [hintOffset_val] at hf hsz
  have hfield : 0 < program.fields.length := by
    have h := valueField_lt core.wellFormed value_hint_2eoffset_header.1
    rwa [hf] at h
  have hchar : program.charOf 0 = 18446744069414584321 :=
    (core.model.registered.characteristic 0 hfield).symm
  have h := bound_digit_cells bound_records digit_lookups value_hint_2eoffset_header.1
    value_hint_2eoffset_kind (fun rest c v he => by
      have hc : c = names.hintOffsetBase := by
        simp only [Expr.add.injEq, Expr.scale.injEq, Coef.const.injEq, Expr.leaf.injEq] at he
        rw [hintOffsetBase_val]
        exact he.2.1.symm
      rw [hc, hintOffsetBase_val, hf, hchar]
      decide) u (by simpa only [Expr.directNodes.eq_1, Expr.directNodes.eq_2,
        Expr.directNodes.eq_4, Coef.nodes.eq_1, List.nil_append, List.cons_append, List.nil_append,
        hintOffsetDigits_val, List.map_cons, List.map_nil] using hu)
  simpa only [hsz, hf] using h

/-- The checked `slack` bound digits are committed cells with the witness size and field. -/
theorem slack_cells {u : Nat} (hu : u ∈ names.hintSlackDigits.map RealizedProgram.Id.val) :
    program.privCellB u = true ∧ (program.value u).size = 1024 ∧ program.valueField u = 0 := by
  have hf : program.valueField names.hintSlack = 0 :=
    valueShape_field value_hint_2eslack_header.2
  have hsz : (program.value names.hintSlack).size = 1024 :=
    valueShape_size value_hint_2eslack_header.2
  rw [hintSlack_val] at hf hsz
  have hfield : 0 < program.fields.length := by
    have h := valueField_lt core.wellFormed value_hint_2eslack_header.1
    rwa [hf] at h
  have hchar : program.charOf 0 = 18446744069414584321 :=
    (core.model.registered.characteristic 0 hfield).symm
  have h := bound_digit_cells bound_records digit_lookups value_hint_2eslack_header.1
    value_hint_2eslack_kind (fun rest c v he => by
      have hc : c = names.hintSlackBase := by
        simp only [Expr.add.injEq, Expr.scale.injEq, Coef.const.injEq, Expr.leaf.injEq] at he
        rw [hintSlackBase_val]
        exact he.2.1.symm
      rw [hc, hintSlackBase_val, hf, hchar]
      decide) u (by simpa only [Expr.directNodes.eq_1, Expr.directNodes.eq_2,
        Expr.directNodes.eq_4, Coef.nodes.eq_1, List.nil_append, List.cons_append, List.nil_append,
        hintSlackDigits_val, List.map_cons, List.map_nil] using hu)
  simpa only [hsz, hf] using h

end GordieHowe.MLDSA44.Emulated.V2CarrierSource.DigitFacts
