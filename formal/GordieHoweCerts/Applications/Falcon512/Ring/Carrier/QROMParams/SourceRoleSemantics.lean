-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Ring.Carrier.SourceRoles
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.QROMParams.Facts
public import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.QROMParams.SourceRoleFacts

public section

/-!
# Carrier witness meanings for the checked source roles

The metadata checker certifies placement and coverage. These proofs separately connect each
checked tag and slot to the existing honest-value specification, including values bound to
generated digits. No honest predicate, statement check or charged event is changed.
-/

namespace GordieHowe.Falcon512.Ring.Carrier.QROMParams
open RealizedProgram _root_.GordieHowe.Falcon512.Ring
open Generated.Falcon512.Ring.Carrier.QROMParams.Program (program)
open Generated.Falcon512.Ring.Carrier.QROMParams (interp)
open Generated.Falcon512.Ring.Carrier.QROMParams.SourceRoleFacts
open Generated.Falcon512.Ring.Carrier.QROMParams.Names (names)
variable {msgLen : Nat} {G : Signer msgLen}

local notation "classifier" => Generated.Falcon512.Ring.Carrier.QROMParams.SourceRoles.classifier

private theorem role_spectrum (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier names.keySpectrum j =
      program.execOf interp (honestVal program interp y) names.keySpectrum j := by
  conv_lhs => rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.keySpectrum_val, SourceValues.valuation_of_lookup _ role_key_2espectrum_lookup]
  have hp := (FalconRingMember.privKinds (program := program)).1
  rw [RealizedProgram.execOf_of_priv _ hp]
  exact (honestVal_spec y j).symm

private theorem role_selection (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier names.memberSignerIndex j =
      program.execOf interp (honestVal program interp y) names.memberSignerIndex j := by
  conv_lhs => rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.memberSignerIndex_val, SourceValues.valuation_of_lookup _ role_member_2esigner_2eindex_lookup]
  have hp : (program.value names.memberSignerIndex).kind = .priv :=
    (FalconRingMember.privKinds (program := program)).2.1
  rw [RealizedProgram.execOf_of_priv _ hp]
  exact (honestVal_bit y j).symm

private theorem role_s2 (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier names.s2 j =
      program.execOf interp (honestVal program interp y) names.s2 j := by
  conv_lhs => rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.s2_val, SourceValues.valuation_of_lookup _ role_s2_lookup]
  have hp := (FalconRingMember.privKinds (program := program)).2.2
  rw [RealizedProgram.execOf_of_priv _ hp]
  exact (honestVal_nat (program := program) (I := interp) y
    (v := names.s2) (r := .s2) (by change ((names.s2 : ℕ), NatRole.s2) ∈ carrierRoles program; simp [carrierRoles]) j).symm

private theorem role_s1 (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier names.signatureS1 j =
      program.execOf interp (honestVal program interp y) names.signatureS1 j := by
  conv_lhs => rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureS1_val, SourceValues.valuation_of_lookup _ role_signature_2es1_lookup]
  have hp := (FalconCarrierBase.privKinds (program := program)).1
  rw [RealizedProgram.execOf_of_priv _ hp]
  exact (honestVal_nat (program := program) (I := interp) y
    (v := names.signatureS1) (r := .s1) (by change ((names.signatureS1 : ℕ), NatRole.s1) ∈ carrierRoles program; simp [carrierRoles]) j).symm

private theorem role_mag2 (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier names.magnitudesMag2 j =
      program.execOf interp (honestVal program interp y) names.magnitudesMag2 j := by
  conv_lhs => rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.magnitudesMag2_val, SourceValues.valuation_of_lookup _ role_magnitudes_2emag2_lookup]
  have hp := (FalconCarrierBase.privKinds (program := program)).2.1
  rw [RealizedProgram.execOf_of_priv _ hp]
  exact (honestVal_nat (program := program) (I := interp) y
    (v := names.magnitudesMag2) (r := .mag2) (by change ((names.magnitudesMag2 : ℕ), NatRole.mag2) ∈ carrierRoles program; simp [carrierRoles]) j).symm

private theorem role_low2 (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier names.encodingLow2 j =
      program.execOf interp (honestVal program interp y) names.encodingLow2 j := by
  conv_lhs => rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.encodingLow2_val, SourceValues.valuation_of_lookup _ role_encoding_2elow2_lookup]
  have hp := (FalconCarrierBase.privKinds (program := program)).2.2
  rw [RealizedProgram.execOf_of_priv _ hp]
  exact (honestVal_nat (program := program) (I := interp) y
    (v := names.encodingLow2) (r := .low2) (by change ((names.encodingLow2 : ℕ), NatRole.low2) ∈ carrierRoles program; simp [carrierRoles]) j).symm

private theorem role_high (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier names.signatureQ j =
      program.execOf interp (honestVal program interp y) names.signatureQ j := by
  conv_lhs => rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureQ_val, SourceValues.valuation_of_lookup _ role_signature_2eQ_lookup]
  have hp := FalconRandomPoint.qPriv (program := program)
  rw [RealizedProgram.execOf_of_priv _ hp]
  exact (honestVal_nat (program := program) (I := interp) y
    (v := names.signatureQ) (r := .high) (by change ((names.signatureQ : ℕ), NatRole.high) ∈ carrierRoles program; simp [carrierRoles]) j).symm

private theorem role_quotient (y : RingIn G) {j : Nat} (hj : j < 512) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier names.signatureEquationQ j =
      program.execOf interp (honestVal program interp y) names.signatureEquationQ j := by
  conv_lhs => rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureEquationQ_val, SourceValues.valuation_of_lookup _ role_signature_2eequation_2eq_lookup]
  have hf := FalconCarrierHonest.fields (program := program) names.signatureEquationQ (by simp)
  apply (castElt_inj_of_eq hf).1
  rw [castElt_castElt_of_eq hf.symm, carrier_execOf_quot (program := program) (I := interp) y hj]
  rfl

private theorem role_mag1 (y : RingIn G) {j : Nat} (hj : j < 512) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier names.magnitudesMag1 j =
      program.execOf interp (honestVal program interp y) names.magnitudesMag1 j := by
  conv_lhs => rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.magnitudesMag1_val, SourceValues.valuation_of_lookup _ role_magnitudes_2emag1_lookup]
  have hf := FalconCarrierHonest.fields (program := program) names.magnitudesMag1 (by simp)
  apply (castElt_inj_of_eq hf).1
  rw [castElt_castElt_of_eq hf.symm, carrier_execOf_mag1 (program := program) (I := interp) y hj]
  rfl

private theorem role_squares (y : RingIn G) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier names.normSquares 0 =
      program.execOf interp (honestVal program interp y) names.normSquares 0 := by
  conv_lhs => rw [Generated.Falcon512.Ring.Carrier.QROMParams.Names.normSquares_val, SourceValues.valuation_of_lookup _ role_norm_2esquares_lookup]
  have hf := FalconCarrierHonest.fields (program := program) names.normSquares (by simp)
  apply (castElt_inj_of_eq hf).1
  rw [castElt_castElt_of_eq hf.symm, carrier_execOf_squares (program := program) (I := interp) y]
  rfl

/-- **Every source execution coordinate reads its unchanged honest witness value.**
The no-pad-copy premise is supplied by the existing completion certificate. -/
theorem role_source_coordinates (y : RingIn G) {v j : Nat}
    (hs : program.IsSourceValue v) (hc : program.ExecCoord v j)
    (hpad : ∀ u < program.values.length, program.IsSourceValue u →
      (program.value u).kind.isPadCopy = false) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation (program := program) classifier v j =
      program.execOf interp (honestVal program interp y) v j := by
  have hk := hc.source_kind hs hpad
  obtain ⟨r, hr⟩ := rolesOk.exec_covered hc hs hpad
  obtain ⟨hm, hv⟩ := sourceRoleTable_mem hr
  rw [Generated.Falcon512.Ring.Carrier.QROMParams.SourceRoles.roles_eq] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only at hv
    subst hv
    rw [Generated.Falcon512.Ring.Carrier.QROMParams.ShapeFacts.value_statement_2ering_kind] at hk
    simp only [Kind.isBound, Bool.false_eq_true, reduceCtorEq, or_self] at hk
    exact False.elim hk.2.2
  · dsimp only at hv
    subst hv
    rw [Generated.Falcon512.Ring.Carrier.QROMParams.ShapeFacts.value_statement_2ec_kind] at hk
    simp only [Kind.isBound, Bool.false_eq_true, reduceCtorEq, or_self] at hk
    exact False.elim hk.2.2
  · dsimp only at hv
    subst hv
    exact role_spectrum y j
  · dsimp only at hv
    subst hv
    exact role_selection y j
  · dsimp only at hv
    subst hv
    exact role_s2 y j
  · dsimp only at hv
    subst hv
    exact role_s1 y j
  · dsimp only at hv
    subst hv
    exact role_quotient y (by
      have h := hk.2.1
      rwa [← Generated.Falcon512.Ring.Carrier.QROMParams.Names.signatureEquationQ_val, (FalconCarrierBase.sizes (program := program)).2.1] at h)
  · dsimp only at hv
    subst hv
    exact role_high y j
  · dsimp only at hv
    subst hv
    exact role_mag1 y (by
      have h := hk.2.1
      rwa [← Generated.Falcon512.Ring.Carrier.QROMParams.Names.magnitudesMag1_val, (FalconCarrierBase.sizes (program := program)).2.2.1] at h)
  · dsimp only at hv
    subst hv
    exact role_mag2 y j
  · dsimp only at hv
    subst hv
    exact role_low2 y j
  · dsimp only at hv
    subst hv
    have hj : j < 1 := by
      have h := hk.2.1
      rwa [← Generated.Falcon512.Ring.Carrier.QROMParams.Names.normSquares_val, (FalconCarrierBase.sizes (program := program)).2.2.2.2.2] at h
    have : j = 0 := by omega
    subst j
    exact role_squares y

end GordieHowe.Falcon512.Ring.Carrier.QROMParams
