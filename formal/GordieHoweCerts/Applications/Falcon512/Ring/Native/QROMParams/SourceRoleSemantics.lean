-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Ring.Native.SourceRoles
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.QROMParams.Facts
public import GordieHoweCerts.Generated.Falcon512.Ring.Native.QROMParams.SourceRoleFacts

public section

/-!
# Native ring witness meanings for checked source roles

Checked role placement and coverage select source coordinates. The lemmas below identify each
role's witness value with the existing honest-value specification.
-/

namespace GordieHowe.Falcon512.Ring.Native.QROMParams
open RealizedProgram _root_.GordieHowe.Falcon512.Ring
open Generated.Falcon512.Ring.Native.QROMParams.Program (program)
open Generated.Falcon512.Ring.Native.QROMParams (interp)
open Generated.Falcon512.Ring.Native.QROMParams.SourceRoleFacts
open Generated.Falcon512.Ring.Native.QROMParams.ShapeFacts
open Generated.Falcon512.Ring.Native.QROMParams.Names (names)
local notation "classifier" => Generated.Falcon512.Ring.Native.QROMParams.SourceRoles.classifier

variable {msgLen : Nat} {G : Signer msgLen}
private theorem role_keySpectrum (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.keySpectrum j =
      program.execOf interp (honestVal program interp y) names.keySpectrum j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.keySpectrum_val, Native.SourceValues.valuation_of_lookup _ role_key_2espectrum_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_key_2espectrum_kind]
  exact (honestVal_spec y j).symm

private theorem role_memberSignerIndex (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.memberSignerIndex j =
      program.execOf interp (honestVal program interp y) names.memberSignerIndex j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.memberSignerIndex_val, Native.SourceValues.valuation_of_lookup _ role_member_2esigner_2eindex_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_member_2esigner_2eindex_kind]
  exact (honestVal_bit y j).symm

private theorem role_s2 (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.s2 j =
      program.execOf interp (honestVal program interp y) names.s2 j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.s2_val, Native.SourceValues.valuation_of_lookup _ role_s2_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_s2_kind]
  exact (honestVal_nat (program := program) (I := interp) y (v := names.s2) (r := .s2) (by change ((names.s2 : ℕ), NatRole.s2) ∈ nativeRoles program; decide) j).symm

private theorem role_signatureS1 (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.signatureS1 j =
      program.execOf interp (honestVal program interp y) names.signatureS1 j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.signatureS1_val, Native.SourceValues.valuation_of_lookup _ role_signature_2es1_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_signature_2es1_kind]
  exact (honestVal_nat (program := program) (I := interp) y (v := names.signatureS1) (r := .s1) (by change ((names.signatureS1 : ℕ), NatRole.s1) ∈ nativeRoles program; decide) j).symm

private theorem role_signatureQ (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.signatureQ j =
      program.execOf interp (honestVal program interp y) names.signatureQ j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.signatureQ_val, Native.SourceValues.valuation_of_lookup _ role_signature_2eQ_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_signature_2eQ_kind]
  exact (honestVal_nat (program := program) (I := interp) y (v := names.signatureQ) (r := .quot) (by change ((names.signatureQ : ℕ), NatRole.quot) ∈ nativeRoles program; decide) j).symm

private theorem role_normA (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.normA j =
      program.execOf interp (honestVal program interp y) names.normA j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.normA_val, Native.SourceValues.valuation_of_lookup _ role_norm_2ea_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_norm_2ea_kind]
  exact (honestVal_nat (program := program) (I := interp) y (v := names.normA) (r := .a) (by change ((names.normA : ℕ), NatRole.a) ∈ nativeRoles program; decide) j).symm

private theorem role_normSq (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.normSq j =
      program.execOf interp (honestVal program interp y) names.normSq j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.normSq_val, Native.SourceValues.valuation_of_lookup _ role_norm_2esq_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_norm_2esq_kind]
  exact (honestVal_nat (program := program) (I := interp) y (v := names.normSq) (r := .sq) (by change ((names.normSq : ℕ), NatRole.sq) ∈ nativeRoles program; decide) j).symm

private theorem role_normCc (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.normCc j =
      program.execOf interp (honestVal program interp y) names.normCc j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.normCc_val, Native.SourceValues.valuation_of_lookup _ role_norm_2ecc_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_norm_2ecc_kind]
  exact (honestVal_nat (program := program) (I := interp) y (v := names.normCc) (r := .cc) (by change ((names.normCc : ℕ), NatRole.cc) ∈ nativeRoles program; decide) j).symm

private theorem role_normNd (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.normNd j =
      program.execOf interp (honestVal program interp y) names.normNd j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.normNd_val, Native.SourceValues.valuation_of_lookup _ role_norm_2end_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_norm_2end_kind]
  exact (honestVal_nat (program := program) (I := interp) y (v := names.normNd) (r := .nd) (by change ((names.normNd : ℕ), NatRole.nd) ∈ nativeRoles program; decide) j).symm

private theorem role_normNc (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.normNc j =
      program.execOf interp (honestVal program interp y) names.normNc j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.normNc_val, Native.SourceValues.valuation_of_lookup _ role_norm_2enc_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_norm_2enc_kind]
  exact (honestVal_nat (program := program) (I := interp) y (v := names.normNc) (r := .nc) (by change ((names.normNc : ℕ), NatRole.nc) ∈ nativeRoles program; decide) j).symm

private theorem role_normD (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.normD j =
      program.execOf interp (honestVal program interp y) names.normD j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.normD_val, Native.SourceValues.valuation_of_lookup _ role_norm_2eD_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_norm_2eD_kind]
  exact (honestVal_nat (program := program) (I := interp) y (v := names.normD) (r := .D) (by change ((names.normD : ℕ), NatRole.D) ∈ nativeRoles program; decide) j).symm

private theorem role_normDc (y : RingIn G) (j : Nat) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier names.normDc j =
      program.execOf interp (honestVal program interp y) names.normDc j := by
  rw [Generated.Falcon512.Ring.Native.QROMParams.Names.normDc_val, Native.SourceValues.valuation_of_lookup _ role_norm_2eDc_lookup]
  rw [RealizedProgram.execOf_of_priv _ value_norm_2eDc_kind]
  exact (honestVal_nat (program := program) (I := interp) y (v := names.normDc) (r := .Dc) (by change ((names.normDc : ℕ), NatRole.Dc) ∈ nativeRoles program; decide) j).symm

/-- **Every checked source execution coordinate reads its existing honest witness value.**
The no-pad-copy premise is supplied by the completion certificate. -/
theorem role_source_coordinates (y : RingIn G) {v j : Nat}
    (hs : program.IsSourceValue v) (hc : program.ExecCoord v j)
    (hpad : ∀ u < program.values.length, program.IsSourceValue u →
      (program.value u).kind.isPadCopy = false) :
    (⟨specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1, y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd, y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation (program := program) classifier v j =
      program.execOf interp (honestVal program interp y) v j := by
  have hk := hc.source_kind hs hpad
  obtain ⟨r, hr⟩ := rolesOk.exec_covered hc hs hpad
  obtain ⟨hm, hv⟩ := sourceRoleTable_mem hr
  rw [Generated.Falcon512.Ring.Native.QROMParams.SourceRoles.roles_eq] at hm
  simp only [ List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only at hv
    subst hv
    rw [value_statement_2ering_kind] at hk
    simp only [Kind.isBound, Bool.false_eq_true, reduceCtorEq, or_self] at hk
    exact False.elim hk.2.2
  · dsimp only at hv
    subst hv
    rw [value_statement_2ec_kind] at hk
    simp only [Kind.isBound, Bool.false_eq_true, reduceCtorEq, or_self] at hk
    exact False.elim hk.2.2
  · dsimp only at hv
    subst hv
    exact role_keySpectrum y j
  · dsimp only at hv
    subst hv
    exact role_memberSignerIndex y j
  · dsimp only at hv
    subst hv
    exact role_s2 y j
  · dsimp only at hv
    subst hv
    exact role_signatureS1 y j
  · dsimp only at hv
    subst hv
    exact role_signatureQ y j
  · dsimp only at hv
    subst hv
    exact role_normA y j
  · dsimp only at hv
    subst hv
    exact role_normSq y j
  · dsimp only at hv
    subst hv
    exact role_normCc y j
  · dsimp only at hv
    subst hv
    exact role_normNd y j
  · dsimp only at hv
    subst hv
    exact role_normNc y j
  · dsimp only at hv
    subst hv
    exact role_normD y j
  · dsimp only at hv
    subst hv
    exact role_normDc y j

end GordieHowe.Falcon512.Ring.Native.QROMParams
