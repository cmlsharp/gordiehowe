-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Native.Frontend.Algebra
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Frontend.Shape

@[expose] public section

/-!
# GordieHowe frontend: the native source of `MLDSA44.Ring.Carrier.V2QParams`

The native ML-DSA frontend at the native source program of the ML-DSA-44 ring carrier at the V2Q parameters
(`GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Program.program`): the program facts of domain `A`
(`MldsaABase`, `MldsaACross`, `MldsaAAlgebra`), decided here (domain `H`'s are in
`GordieHoweCerts/Applications/MLDSA44/Ring/Carrier/V2QParams/NativeSource/Frontend/Shape.lean`); domain `A` over
`F_q^11` (`MldsaQField fq11`), domain `H` over `GF(2^256)`.
-/

namespace GordieHowe.MLDSA44.Native.V2QCarrierSource

open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Program (program)
open GordieHowe.MLDSA44.Native.ROMParams

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has these facts. -/
instance : MldsaABase program where
  projReads := by shape_decide

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has these facts. -/
instance : MldsaACross program where
  macEqualRight_lt := by shape_decide
  macEqualRight_eq :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_mac_2eequal_2eshape_2eright_eq
  macEqualRightIdx_entry _ ht := RealizedProgram.IndexMap.entry_ofSegs_run_id ht
  hintW1_len := by shape_decide
  challengeC_len := by shape_decide
  macEqualLeft_len := by shape_decide
  domainA_field := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.core.fieldTable.domainField_eq
    Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.domainA (by decide)
  macEqual_src := by shape_decide
  cross := ⟨_, Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_mac_2eequal_body⟩

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has these facts. -/
instance : MldsaAAlgebra program where
  keyAHat_kind := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.value_key_2ea_5fhat_kind
  keyT1_kind := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.value_key_2et1_kind
  lenWeight := by shape_decide
  signatureRelation_body :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_signature_2erelation_body
  hintW1Bound_body :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_hint_2ew1_5fbound_body
  hintDecompose_body :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_hint_2edecompose_body
  hintInterval_body := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_hint_2einterval_body
  normZ_body := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_norm_2ez_body
  hintOffsetRange_body :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_hint_2eoffset_body
  hintSlackRange_body := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_hint_2eslack_body
  hintWeight_body :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_hint_5fweight_2eweight_body
  challengeSupport_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_signature_2erelation_2eshape_2eleft_2efirst_2esecond_2efirst_2efirst_eq
  challengeSign_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_signature_2erelation_2eshape_2eleft_2esecond_2efirst_2efirst_eq
  useHintHS_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_2eshared_2esecond_2eshared_2efirst_eq
  useHintHMinusHS_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_hint_2edecompose_2eshape_2eleft_2efirst_2efirst_2esecond_2efirst_2efirst_2efirst_2efirst_2esecond_2efirst_eq
  useHintIsZero_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_2eshared_2efirst_2esecond_eq
  useHintIsTop_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_2eshared_2esecond_eq
  useHintEndpoint_eq :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_eq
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
  refsA := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]; shape_decide
  challengeSupportIdx_eq := by decide +kernel
  challengeSignIdx_eq := by decide +kernel
  constBitsBroadcastIdx_eq := by decide +kernel
  constBroadcastIdx_eq := by decide +kernel
  lensU := by
    shape_decide
  valsU := by
    shape_decide
  sigData := by
    shape_decide

end GordieHowe.MLDSA44.Native.V2QCarrierSource
