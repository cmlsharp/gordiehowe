-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2QParams
public import GordieHowe.Applications.MLDSA44.Ring.RingBase
public import GordieHowe.Applications.Ring.Instance.MLDSAScheme
public import GordieHowe.Applications.Configuration.RingArgument
public import GordieHowe.Applications.Ring.MLDSALoopBound
public import GordieHowe.Applications.Ring.BaseSignerFacts
public import GordieHowe.Applications.MLDSA.Regularity.WeightTail44

@[expose] public section

/-!
# GordieHowe: the ML-DSA-44 ring signature of `MLDSA44.Ring.Native.V2QParams`

The ring signature `ofBase (mldsaBaseSigner mldsa44 P maxAttempts bmsg) PS adm` (BKM06
Definition 1, `GordieHowe/Applications/Ring/Instance/MLDSAScheme.lean`, `mldsaSchemeArg`) at the
FIPS 204 signer `P = prims (Spec.expandS mldsa44) (Spec.expandMask mldsa44)` (`fipsPrims`), whose
proof system `PS` is the sealed argument of a configuration of
`GordieHoweCerts/Applications/MLDSA44/Ring/Native/V2QParams.lean` (`Configuration.ringArgument`)
read at the ring statements of the base signer (`GordieHowe.MLDSA44.Ring.ringVerifies` at
`schemeVerifies`), and its completeness and anonymity headlines, each an instance of a generic
ring theorem over a non-interactive argument at the properties of the sealed argument
(`Configuration.RingArgument.ringArgumentFacts`). The unforgeability headlines are in
`GordieHoweCerts/Applications/MLDSA44/Ring/Native/V2QParams/RingForger.lean`.

* **The statements verify ML-DSA-44 signatures**: `schemeVerifies msgLen` (the configuration's
  relation `ringRel64 msgLen` at its own witnesses, the honest input of a pair of the ring relation
  the pair, `RingIn`), and `ringStmtVerifies` at the base signer.
* **The scheme** `scheme msgLen maxAttempts bmsg` at `configurationAt msgLen`'s sealed argument
  (`ringArg`, its acceptance decided by `ringDec`) at the configuration's honest strategy; its two
  shapes: `convertedScheme maxAttempts` (`bmsg = convertedMsg`, `0 ‖ 0 ‖ m`, at
  `configuration`) and `bindingScheme maxAttempts` (`bmsg = bindingMsg`,
  `0 ‖ 0 ‖ (m ‖ encode R)`, at `bindingConfiguration`), which binds the ring
  (`bindsRing_bindingMsg`).
* **The headlines**: `convertedScheme.completeWithin`, `bindingScheme.completeWithin` (at every
  number of attempts, refusal at most the per-message refusal term `mldsaRefuseMsg`, left symbolic,
  rejection at most the sealed argument's completeness error `ringCompletenessError` at no
  queries: the base signer has correctness error `0`, `mldsaBaseSigner_correctWithin_zero_concrete`,
  and the honest strategy none, `strategy_err`); `convertedScheme.anonAdvantage_le`,
  `bindingScheme.anonAdvantage_le` (at every number of attempts, refusal at most `n` times the
  worst-message refusal term `mldsaRefuseAvg`, left symbolic, at the sealed setting's `wiError 0`).
  The per-key forms `convertedScheme.completeAtWithin`, `bindingScheme.completeAtWithin` (refusal
  at most `1`) remain.
-/

namespace GordieHowe.MLDSA44.Ring.Native.V2QParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
  GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Ring GordieHowe.RingSignature
  GordieHowe.Configuration
open Generated.MLDSA44.Ring.Native.V2QParams.Program (program)
open Generated.MLDSA44.Ring.Native.V2QParams (interp ProofSystems)
open scoped NNReal ENNReal

attribute [local instance] _root_.MLDSA.Concrete.concreteNTTRingOps

/-- **The equality of the statements of `configurationAt msgLen`, decided computably**: the ring
statements' (`RStmt msgLen`); the extractors of the sealed argument read it. -/
instance (priority := high) configurationAt_decEq (msgLen : ℕ) :
    DecidableEq (configurationAt msgLen).Stmt :=
  inferInstanceAs (DecidableEq (RStmt msgLen))

/-! ## The configuration's honest strategy -/

variable (msgLen : ℕ)

/-- **The honest strategy of `configurationAt msgLen` has completeness error `0`**
(`honestStrategy_delta`). -/
theorem strategy_err : (configurationAt msgLen).err (configurationAt msgLen).strategy = 0 :=
  honestStrategy_delta

/-! The named objects of `bindingConfiguration`'s sealed argument (`Binding.sealedSetting`,
`Binding.sealedExtractor`, …) and the properties of its sealed argument
(`Binding.ringArgumentFacts`), as instances of the families `GordieHowe.Configuration.Sealed` and
`GordieHowe.Configuration.RingArgument`, so the binding route's extractor (`bindingExtractor`)
reads the configuration's own objects, which have compiled code. Their statements name the
instances of the enclosing namespace (`ringIop (2 + ringMsgLen)`, `ringTranscript …`). -/

instantiate_config GordieHowe.MLDSA44.Ring.Native.V2QParams.Binding
  from [GordieHowe.Configuration.Sealed]
    (C : RealizedProgram.ProofSystem Generated.MLDSA44.Ring.Native.V2QParams.Params.params
      Generated.MLDSA44.Ring.Native.V2QParams.Program.program
      Generated.MLDSA44.Ring.Native.V2QParams.interp) =>
    (R := bindingConfiguration) (F := bindingConfigurationFacts) (C := C) at proofSystem

instantiate_config GordieHowe.MLDSA44.Ring.Native.V2QParams.Binding
  from [GordieHowe.Configuration.RingArgument]
    (C : RealizedProgram.ProofSystem Generated.MLDSA44.Ring.Native.V2QParams.Params.params
      Generated.MLDSA44.Ring.Native.V2QParams.Program.program
      Generated.MLDSA44.Ring.Native.V2QParams.interp) =>
    (R := bindingConfiguration) (F := bindingConfigurationFacts)
    (SF := bindingConfigurationSealedFacts) (C := C)

/-! ## The statements verify ML-DSA-44 signatures -/

/-- **The ring statements of `configurationAt msgLen` verify ML-DSA-44 signatures** for the ring
relation on the supported rings (`GordieHowe.Ring.SchemeVerifies` at `ringAdm`): statements checked
by `ringOk`; a witness of the configuration's relation (`ringRel64 msgLen`) is a ring witness; the
honest input of a pair of the ring relation is the pair (`RingIn`), whose program statement is the
frontend's (`Native.relH`). -/
def schemeVerifies :
    SchemeVerifies (MLDSA44.Ring.scheme msgLen) 64 (ringRel64 msgLen)
      (ringHonestRel msgLen
        (Native.relH (msgLen := msgLen) program RealizedProgram.fq11 RealizedProgram.gf256))
      ringAdm where
  check := ringOk
  wit _ w := w
  sound _ _ _ h := h
  input x w h := ⟨x, w, h⟩
  check_eq_true x w h := RingIn.ringOk_x ⟨x, w, h⟩
  input_mem x w h := ⟨RingIn.ringOk_x ⟨x, w, h⟩, rfl⟩

/-! ## The base signer and the scheme -/

/-- **The FIPS 204 signer's primitives at ML-DSA-44**: the concrete primitives with FIPS 204's
`ExpandS` and `ExpandMask` (Algorithms 33, 34), `concretePrimitivesFIPS mldsa44`
(`prims_fips`). -/
abbrev fipsPrims : _root_.MLDSA.Primitives _root_.MLDSA.mldsa44 :=
  prims (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
    (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)

/-- The keys of the FIPS 204 signer at ML-DSA-44. -/
abbrev FipsKey : Type := _root_.MLDSA.PublicKey _root_.MLDSA.mldsa44 fipsPrims

variable (C : ProofSystems) (hmsg : msgLen ≤ 2 ^ 19)

/-- **The sealed argument of `configurationAt msgLen`** at its honest strategy
(`Configuration.ringArgument`). -/
noncomputable abbrev ringArg :=
  (configurationAt msgLen).ringArgument (configurationAt_facts hmsg) C
    (configurationAt msgLen).strategy

/-- **The decision of `ringArg`'s acceptance** (`Configuration.ringDec`). -/
noncomputable abbrev ringDecAt :=
  (configurationAt msgLen).ringDec (configurationAt_facts hmsg)
    (configurationAt_sealedFacts msgLen) C (configurationAt msgLen).strategy

variable {RMsg : Type} [Fintype RMsg] [DecidableEq RMsg]

/-- **The ML-DSA-44 base signer of the scheme**: the FIPS 204 hedged signer with at most
`maxAttempts` attempts on the base message `bmsg R m` (`mldsaBaseSigner` at `fipsPrims`, the type
of `mldsaOnArg`), on the oracle of `ringArg msgLen C hmsg`. The oracle's sizes enter only its type,
so its code does not read the configuration. -/
abbrev baseSigner (maxAttempts : ℕ) (bmsg : KeyRing FipsKey 64 → RMsg → _root_.MLDSA.Bytes msgLen) :
    BaseSigner (Bits ((configurationAt msgLen).ringQueryBits (configurationAt_facts hmsg) C))
      (XOut ((configurationAt msgLen).ringDigestLen (configurationAt_facts hmsg) C)
        ((configurationAt msgLen).ringAnswerExtra (configurationAt_facts hmsg) C)) 64
      (GordieHowe.MLDSA.mldsaSchemeT _root_.MLDSA.mldsa44 fipsPrims msgLen) RMsg :=
  mldsaBaseSigner _root_.MLDSA.mldsa44 fipsPrims maxAttempts bmsg

/-- **The supported rings of the base signer are decidable** (`adm`). -/
instance (maxAttempts : ℕ) (bmsg : KeyRing FipsKey 64 → RMsg → _root_.MLDSA.Bytes msgLen) :
    @DecidablePred (KeyRing (baseSigner msgLen C hmsg maxAttempts bmsg).PK 64)
      (adm (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
        (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)) :=
  fun R => (inferInstance : DecidablePred (adm (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
    (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44))) R

/-- **The ring statements of the base signer verify its signatures** on the supported rings
`adm` (`GordieHowe.MLDSA44.Ring.ringVerifies` at `schemeVerifies msgLen`). -/
noncomputable abbrev ringStmtVerifies (maxAttempts : ℕ)
    (bmsg : KeyRing FipsKey 64 → RMsg → _root_.MLDSA.Bytes msgLen) :=
  MLDSA44.Ring.ringVerifies (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
    (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)
    (Bits ((configurationAt msgLen).ringQueryBits (configurationAt_facts hmsg) C))
    (XOut ((configurationAt msgLen).ringDigestLen (configurationAt_facts hmsg) C)
      ((configurationAt msgLen).ringAnswerExtra (configurationAt_facts hmsg) C))
    maxAttempts bmsg (schemeVerifies msgLen)

/-- **The ML-DSA-44 ring signature of `MLDSA44.Ring.Native.V2QParams`** at the base message `bmsg`:
`mldsaSchemeArg` (`ofBase (baseSigner msgLen C maxAttempts bmsg) PS adm`) with `PS` the sealed
argument `ringArg msgLen C` read at the base signer's ring statements (`ringStmtVerifies`), on the
supported rings `adm`. -/
noncomputable abbrev scheme (maxAttempts : ℕ)
    (bmsg : KeyRing FipsKey 64 → RMsg → _root_.MLDSA.Bytes msgLen) :=
  mldsaSchemeArg _root_.MLDSA.mldsa44 fipsPrims maxAttempts (ringArg msgLen C hmsg)
    (ringDecAt msgLen C hmsg) (ringStmtVerifies msgLen C hmsg maxAttempts bmsg)

variable {msgLen}

/-- **The converted ML-DSA-44 ring signature** (`bmsg = convertedMsg`: the `32`-byte ring message
as the representative `0 ‖ 0 ‖ m`), at `configuration`. -/
noncomputable abbrev convertedScheme (maxAttempts : ℕ) :=
  scheme (2 + 32) C msgLen_le maxAttempts
    (convertedMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
      (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44))

/-- **The ring-binding ML-DSA-44 ring signature** (`bmsg = bindingMsg`: the representative
`0 ‖ 0 ‖ (m ‖ encode R)` of the `32`-byte ring message followed by the ring's bytes), at
`bindingConfiguration`. -/
noncomputable abbrev bindingScheme (maxAttempts : ℕ) :=
  scheme (2 + ringMsgLen) C bindingLen_le maxAttempts
    (bindingMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
      (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44))

/-! ## The base signer's facts -/

variable (msgLen) in
/-- **The base signer has correctness error `0`** (`mldsaBaseSigner_correctWithin_zero_concrete`
at the approved parameter set ML-DSA-44). -/
theorem baseSigner_correctWithin (maxAttempts : ℕ)
    (bmsg : KeyRing FipsKey 64 → RMsg → _root_.MLDSA.Bytes msgLen) :
    (baseSigner msgLen C hmsg maxAttempts bmsg).CorrectWithin 0 :=
  mldsaBaseSigner_correctWithin_zero_concrete GordieHowe.MLDSA.Regularity.isApproved_mldsa44
    (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44) maxAttempts bmsg

/-! ## The headlines -/

/-- **Completeness of the converted ML-DSA-44 ring signature, averaged over honest rings**
(`completeWithin_ofBase` at `refuseWithin_mldsaRefuseMsg` and the completeness of the sealed
argument read at ring statements, `Argument.CompleteFor.comap`): at every number of attempts,
`convertedScheme` refuses with probability at most the per-message refusal term `mldsaRefuseMsg` at
`convertedMsg` (left symbolic) and is rejected with probability at most the sealed argument's
completeness error `ringCompletenessError` at the configuration's honest strategy (completeness
error `0`, `strategy_err`) and `0` oracle queries of the base signer: the base signer has
correctness error `0` (`baseSigner_correctWithin`). -/
@[headline]
theorem convertedScheme.completeWithin (maxAttempts : ℕ) :
    (convertedScheme proofSystem maxAttempts).CompleteWithin
      (mldsaRefuseMsg _root_.MLDSA.mldsa44 fipsPrims maxAttempts
        (convertedMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
          (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)))
      (configuration.ringCompletenessError configurationFacts proofSystem configuration.strategy 0) := by
  have h : (convertedScheme proofSystem maxAttempts).CompleteWithin _ _ :=
    completeWithin_ofBase _ _ _ (refuseWithin_mldsaRefuseMsg _ _ _ _ _)
      (baseSigner_correctWithin _ proofSystem msgLen_le maxAttempts _)
      (NARG.QROM.Argument.CompleteFor.comap _ _
        (ringStmtVerifies (2 + 32) proofSystem msgLen_le maxAttempts
          (convertedMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
            (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)))
        (RingArgument.ringArgumentFacts (configurationAt (2 + 32)) (configurationAt_facts msgLen_le)
          (configurationAt_sealedFacts _) proofSystem (configurationAt (2 + 32)).strategy
          (fun _ => false) none).complete)
  rwa [zero_add] at h

/-- **Completeness of the ring-binding ML-DSA-44 ring signature, averaged over honest rings**
(`completeWithin_ofBase` at `refuseWithin_mldsaRefuseMsg` and the completeness of the sealed
argument read at ring statements): the bound of `convertedScheme.completeWithin` for
`bindingScheme` at `bindingMsg`, at `bindingConfiguration`. -/
@[headline]
theorem bindingScheme.completeWithin (maxAttempts : ℕ) :
    (bindingScheme proofSystem maxAttempts).CompleteWithin
      (mldsaRefuseMsg _root_.MLDSA.mldsa44 fipsPrims maxAttempts
        (bindingMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
          (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)))
      (bindingConfiguration.ringCompletenessError bindingConfigurationFacts proofSystem
        bindingConfiguration.strategy 0) := by
  have h : (bindingScheme proofSystem maxAttempts).CompleteWithin _ _ :=
    completeWithin_ofBase _ _ _ (refuseWithin_mldsaRefuseMsg _ _ _ _ _)
      (baseSigner_correctWithin _ proofSystem bindingLen_le maxAttempts _)
      (NARG.QROM.Argument.CompleteFor.comap _ _
        (ringStmtVerifies (2 + ringMsgLen) proofSystem bindingLen_le maxAttempts
          (bindingMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
            (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)))
        (RingArgument.ringArgumentFacts (configurationAt (2 + ringMsgLen))
          (configurationAt_facts bindingLen_le)
          (configurationAt_sealedFacts _) proofSystem (configurationAt (2 + ringMsgLen)).strategy
          (fun _ => false) none).complete)
  rwa [zero_add] at h

/-- **Completeness per key of the converted ML-DSA-44 ring signature** (`completeAtWithin_ofBase` at
`BaseSigner.refuseAtWithin_one`): at every number of attempts, every key and every supported ring
holding it, `convertedScheme` refuses with probability at most `1` and is rejected with probability
at most the base signer's correctness error `0` plus the sealed argument's completeness error at
`0` oracle queries. -/
theorem convertedScheme.completeAtWithin (maxAttempts : ℕ) :
    (convertedScheme C maxAttempts).CompleteAtWithin 1
      (0 + configuration.ringCompletenessError configurationFacts C configuration.strategy 0) :=
  completeAtWithin_ofBase _ _ _ (BaseSigner.refuseAtWithin_one _ _)
    (baseSigner_correctWithin _ C msgLen_le _ _)
    (NARG.QROM.Argument.CompleteFor.comap _ _
      (ringStmtVerifies (2 + 32) C msgLen_le maxAttempts
        (convertedMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
          (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)))
      (RingArgument.ringArgumentFacts (configurationAt (2 + 32)) (configurationAt_facts msgLen_le)
          (configurationAt_sealedFacts _) C (configurationAt (2 + 32)).strategy
          (fun _ => false) none).complete)

/-- **Completeness per key of the ring-binding ML-DSA-44 ring signature**
(`completeAtWithin_ofBase` at `BaseSigner.refuseAtWithin_one`): as
`convertedScheme.completeAtWithin`, for `bindingScheme`. -/
theorem bindingScheme.completeAtWithin (maxAttempts : ℕ) :
    (bindingScheme C maxAttempts).CompleteAtWithin 1
      (0 + bindingConfiguration.ringCompletenessError bindingConfigurationFacts C
        bindingConfiguration.strategy 0) :=
  completeAtWithin_ofBase _ _ _ (BaseSigner.refuseAtWithin_one _ _)
    (baseSigner_correctWithin _ C bindingLen_le _ _)
    (NARG.QROM.Argument.CompleteFor.comap _ _
      (ringStmtVerifies (2 + ringMsgLen) C bindingLen_le maxAttempts
        (bindingMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
          (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)))
      (RingArgument.ringArgumentFacts (configurationAt (2 + ringMsgLen))
          (configurationAt_facts bindingLen_le)
          (configurationAt_sealedFacts _) C (configurationAt (2 + ringMsgLen)).strategy
          (fun _ => false) none).complete)

/-- **Anonymity against full key exposure (BKM06 Definition 4, `Q` adaptive challenges) of the
converted ML-DSA-44 ring signature** (`anonAdvantage_ofBase_le_of_pubOfCoins_avg` at
`refuseAvgWithin_toNNReal_mldsaRefuseAvg` and the witness indistinguishability of the sealed
argument, `Argument.pubWI_ringProofSystem`): at every number of attempts, every anonymity adversary
(any oracle view, at most `t` queries) has advantage at most
`Q · wiError 0 (Q · |AnonRequest|) + Q · n · mldsaRefuseAvg` at the sealed setting (the honest
strategy has no completeness error, `strategy_err`; the base signer has correctness error `0` and
refuses with probability at most the worst-message refusal term `mldsaRefuseAvg` averaged over the
keys, left symbolic). -/
@[headline]
theorem convertedScheme.anonAdvantage_le (maxAttempts : ℕ) {n : ℕ}
    {Vw : OracleView _ _} {t : ℕ}
    (A : AnonAdversary (convertedScheme proofSystem maxAttempts) n Vw t) (Q : ℕ) :
    anonAdvantage A Q ≤
      Q * (Sealed.setting configuration configurationFacts proofSystem).model.wiError 0
          (Q * Fintype.card (AnonRequest (convertedScheme proofSystem maxAttempts) n)) +
        Q * n * (mldsaRefuseAvg _root_.MLDSA.mldsa44 fipsPrims maxAttempts).toReal := by
  have hwi := (RingArgument.ringArgumentFacts (configurationAt (2 + 32))
          (configurationAt_facts msgLen_le)
          (configurationAt_sealedFacts _) proofSystem (configurationAt (2 + 32)).strategy
          (fun _ => false) none).wi
  rw [strategy_err] at hwi
  exact (anonAdvantage_ofBase_le_of_pubOfCoins_avg (mldsaBaseSigner_oracleFree _ _ _ _)
    (NARG.QROM.Argument.pubWI_ringProofSystem _ _
      (ringStmtVerifies (2 + 32) proofSystem msgLen_le maxAttempts
        (convertedMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
          (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44))) hwi (SPBCS.wiError_nonneg 0))
    (RingScheme.validChallengeBound_le_card _ _) (BaseSigner.pubOfCoins_unique _) (εc := 0)
    (by simpa using baseSigner_correctWithin _ proofSystem msgLen_le maxAttempts _)
    (refuseAvgWithin_toNNReal_mldsaRefuseAvg _ _ _ _ _) A Q).trans_eq
    (by simp only [NNReal.coe_zero, mul_zero, add_zero, ENNReal.coe_toNNReal_eq_toReal])

/-- **Anonymity against full key exposure (BKM06 Definition 4, `Q` adaptive challenges) of the
ring-binding ML-DSA-44 ring signature** (`anonAdvantage_ofBase_le_of_pubOfCoins_avg` at
`refuseAvgWithin_toNNReal_mldsaRefuseAvg` and the witness indistinguishability of the sealed
argument): the bound of `convertedScheme.anonAdvantage_le` for `bindingScheme`, at
`bindingConfiguration`. -/
@[headline]
theorem bindingScheme.anonAdvantage_le (maxAttempts : ℕ) {n : ℕ}
    {Vw : OracleView _ _} {t : ℕ}
    (A : AnonAdversary (bindingScheme proofSystem maxAttempts) n Vw t) (Q : ℕ) :
    anonAdvantage A Q ≤
      Q * (Sealed.setting bindingConfiguration bindingConfigurationFacts proofSystem).model.wiError 0
          (Q * Fintype.card (AnonRequest (bindingScheme proofSystem maxAttempts) n)) +
        Q * n * (mldsaRefuseAvg _root_.MLDSA.mldsa44 fipsPrims maxAttempts).toReal := by
  have hwi := (RingArgument.ringArgumentFacts (configurationAt (2 + ringMsgLen))
          (configurationAt_facts bindingLen_le)
          (configurationAt_sealedFacts _) proofSystem (configurationAt (2 + ringMsgLen)).strategy
          (fun _ => false) none).wi
  rw [strategy_err] at hwi
  exact (anonAdvantage_ofBase_le_of_pubOfCoins_avg (mldsaBaseSigner_oracleFree _ _ _ _)
    (NARG.QROM.Argument.pubWI_ringProofSystem _ _
      (ringStmtVerifies (2 + ringMsgLen) proofSystem bindingLen_le maxAttempts
        (bindingMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
          (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44))) hwi (SPBCS.wiError_nonneg 0))
    (RingScheme.validChallengeBound_le_card _ _) (BaseSigner.pubOfCoins_unique _) (εc := 0)
    (by simpa using baseSigner_correctWithin _ proofSystem bindingLen_le maxAttempts _)
    (refuseAvgWithin_toNNReal_mldsaRefuseAvg _ _ _ _ _) A Q).trans_eq
    (by simp only [NNReal.coe_zero, mul_zero, add_zero, ENNReal.coe_toNNReal_eq_toReal])

end GordieHowe.MLDSA44.Ring.Native.V2QParams
