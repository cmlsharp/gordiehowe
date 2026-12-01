-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.ROMParams.Frontend.Cross
public import GordieHoweCerts.Applications.MLDSA44.Emulated.Frontend.Algebra

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Emulated.ROMParams`, domain `A`

Domain `A` of the emulated frontend (`GordieHowe.MLDSA44.Emulated.algebraSound`,
`GordieHoweCerts/Applications/MLDSA44/Emulated/Frontend/Algebra.lean`) at the emulated program at the ROM parameters: its digit
layout (`layout`) and its program facts (`GordieHowe.MLDSA44.Emulated.MldsaEAlgebra`, decided here).
-/

namespace GordieHowe.MLDSA44.Emulated.ROMParams

open Generated.MLDSA44.Emulated.ROMParams.Names

open Generated.MLDSA44.Emulated.ROMParams.Program

/-- **The digit layout of `MLDSA44.Emulated.ROMParams`**: `w'`, `z + 130993`, the offset and the
slack in digits (`signatureWDigits`, `zDigits`, `hintOffsetDigits`, `hintSlackDigits`), each in the
digit base from the names (`signatureWBase`, `zBase`, `hintOffsetBase`, `hintSlackBase`); the
offset's and the slack's bound `names.offsetBound`. -/
def layout : Emulated.MldsaELayout where
  w := ⟨names.signatureWBase, names.signatureWDigits.map RealizedProgram.Id.val⟩
  z := ⟨names.zBase, names.zDigits.map RealizedProgram.Id.val⟩
  offset := ⟨names.hintOffsetBase, names.hintOffsetDigits.map RealizedProgram.Id.val⟩
  slack := ⟨names.hintSlackBase, names.hintSlackDigits.map RealizedProgram.Id.val⟩
  offsetBound := names.offsetBound

/-- The emulated program at the ROM parameters has domain `A`'s facts. -/
instance : Emulated.MldsaEAlgebra program where
  domainA_field := by shape_decide
  domainH_field := by shape_decide
  layout := layout
  offsetBound_lt := by decide
  lenWeight := by shape_decide
  lenSigL := by shape_decide
  hintW1Bound_body :=
      Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.predicate_hint_2ew1_5fbound_body
  hintDecompose_body :=
      Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.predicate_hint_2edecompose_body
  hintInterval_body :=
      Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.predicate_hint_2einterval_body
  signatureWRange_body :=
      Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.predicate_signature_2ew_body
  normZ_body := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.predicate_norm_2ez_body
  hintOffsetRange_body :=
      Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.predicate_hint_2eoffset_body
  hintSlackRange_body := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.predicate_hint_2eslack_body
  hintWeight_body :=
      Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.predicate_hint_5fweight_2eweight_body
  signatureRelationSource_body := by
    obtain ⟨r, h, -⟩ := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.predicate_signature_2erelation_2esource_body
    exact ⟨r, h⟩
  challengeSupport_eq := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.expr_signature_2erelation_2eshape_2eleft_2efirst_2esecond_2efirst_2efirst_eq
  challengeSign_eq := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.expr_signature_2erelation_2eshape_2eleft_2esecond_2efirst_2efirst_eq
  useHintHS_eq := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_2eshared_2esecond_2eshared_2efirst_eq
  useHintHMinusHS_eq := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.expr_hint_2edecompose_2eshape_2eleft_2efirst_2eshared_2efirst_2efirst_2esecond_2efirst_2efirst_2efirst_2efirst_2esecond_2efirst_eq
  useHintIsZero_eq := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_2eshared_2efirst_2esecond_eq
  useHintIsTop_eq := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_2eshared_2esecond_eq
  useHintEndpoint_eq := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_eq
  decomposeResidual_eq := Generated.MLDSA44.Emulated.ROMParams.ShapeFacts.expr_hint_2edecompose_2eshape_2eleft_2efirst_eq
  constBitsBroadcastIdx_eq := by decide +kernel
  aFixedCells_eq := Generated.MLDSA44.Emulated.ROMParams.Names.aFixedCells_eq
  algebraPreds_eq := Generated.MLDSA44.Emulated.ROMParams.Names.algebraPreds_eq
  fixed_nodup := aFixedCells_nodup
  constBroadcastIdx_eq := by decide +kernel
  challengeSupportIdx_eq := by decide +kernel
  challengeSignIdx_eq := by decide +kernel
  inSource_A := by
    shape_decide
  lensA := by
    shape_decide
  boolChecks := by
    shape_decide
  constsA := by
    shape_decide
  constsU := by
    shape_decide
  refsA := by shape_decide
  lensU := by
    shape_decide
  valsU := by
    shape_decide
  sigData := by
    shape_decide
  boundZW := by
    shape_decide

/-- **Domain `A`'s obligation** (`Emulated.algebraSound`). -/
theorem algebraSound : AlgebraSound := Emulated.algebraSound

end GordieHowe.MLDSA44.Emulated.ROMParams
