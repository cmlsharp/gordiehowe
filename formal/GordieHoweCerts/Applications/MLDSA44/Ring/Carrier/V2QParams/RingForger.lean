-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.RingScheme
public import GordieHowe.Applications.Ring.RingSignsStdFacts
public import GordieHowe.Applications.Ring.ArgumentExtractor
public import GordieHowe.Applications.Ring.RingForgerZK

@[expose] public section

/-!
# The ML-DSA-44 ring signatures of `MLDSA44.Ring.Carrier.V2QParams` from MU-EUF-CMA^corr

The unforgeability headlines of the ring signatures of
`GordieHoweCerts/Applications/MLDSA44/Ring/Carrier/V2QParams/RingScheme.lean`, each an instance of a
generic ring theorem over a non-interactive argument
(`GordieHowe/Applications/Ring/RingForgerGames.lean`,
`GordieHowe/Applications/Ring/RingForgerZK.lean`) at the sealed argument of the configuration
(`Configuration.ringArgument`) and its properties (`Configuration.RingArgument.ringArgumentFacts`).

- `bindingBase`, `bindingV`, `bindingPS`, `bindingQ'`, `bindingExtractor`: the base signer, the
  statement map and the proof system of `bindingScheme`, the number of multi-user requests of the
  reduction (`ringStdRequests`) and the binding route's extractor (`Argument.ringExtractor` at the
  sealed argument's knowledge bound and the list extractor `SPBCS.dbExtractBitsList`).
- `bindingScheme.insiderForgeProb_le`, `bindingScheme.jointForgeProb_le`
  (`insiderForgeProb_le_muEufProbWithin_std`, `jointForgeProb_le_muEufProbWithin_std` at
  `bindsRing_bindingMsg` and `bindingExtractor`): the forgery probability of BKM06 Definition 7 and
  of the joint-security game against `bindingScheme` is at most the success probability of the
  binding route's base-scheme forger in the base scheme's standard game `SignOracle.std`, with at
  most `Q` signing and corruption requests, plus the read verifier's knowledge error at the sealed
  argument's database bound `ringDbBound`, at the default fallback forgery (the `_of` forms for
  every fallback forgery).
- `convertedBase`, `convertedV`, `convertedV_zkFacts`: the base signer, the statement map and the
  facts of the zero-knowledge route of `convertedScheme` (the statement map is injective,
  `convertedMsg_injective`, and no statement of the empty ring is honest, `ringOk` needs `64` keys);
  `convertedSim`, `convertedExtL`: the sealed simulator and the list extractor.
- `convertedScheme.insiderForgeProb_le`
  (`RingSignature.Insider.insiderForgeProb_le_zk_muEufProb_refuseAvg` at
  `Configuration.RingArgument.ringArgumentFacts`): the forgery probability of BKM06 Definition 7
  against `convertedScheme`, at every number of attempts, is at most the success of the
  zero-knowledge route's multi-user forger `zkForger`, plus the sealed setting's zero-knowledge
  error at completeness error `0`, the sealed simulation-extraction error, the read verifier's
  knowledge error at `ringDbBound`, `2Q · 0` and `Q · n · mldsaRefuseAvg` (the worst-message refusal
  term, left symbolic), at the default fallback forgery; `convertedScheme.insiderForgeProb_le_of`
  for every fallback forgery.
-/

namespace GordieHowe.MLDSA44.Ring.Carrier.V2QParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
  GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Ring GordieHowe.RingSignature
  GordieHowe.Configuration
open Generated.MLDSA44.Ring.Carrier.V2QParams.Program (program)
open Generated.MLDSA44.Ring.Carrier.V2QParams (interp ProofSystems)
open scoped NNReal ENNReal

attribute [local instance] _root_.MLDSA.Concrete.concreteNTTRingOps

variable (C : ProofSystems)

/-! ## The ring-binding scheme -/

/-- **The base signer of `bindingScheme`**: `baseSigner` at the ring-binding base message
`bindingMsg`. -/
noncomputable abbrev bindingBase (maxAttempts : ℕ) :=
  baseSigner (2 + ringMsgLen) C bindingLen_le maxAttempts
    (bindingMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
      (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44))

/-- **The statement map of `bindingScheme`** (`ringStmtVerifies` at `bindingMsg`). -/
noncomputable abbrev bindingV (maxAttempts : ℕ) :=
  ringStmtVerifies (2 + ringMsgLen) C bindingLen_le maxAttempts
    (bindingMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
      (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44))

/-- **The proof system of `bindingScheme`**: the sealed argument of `bindingConfiguration` read at
the ring statements of the ring-binding base signer. -/
noncomputable abbrev bindingPS (maxAttempts : ℕ) :=
  (ringArg (2 + ringMsgLen) C bindingLen_le).ringProofSystem (ringDecAt (2 + ringMsgLen) C bindingLen_le)
    (bindingV C maxAttempts).stmt (bindingV C maxAttempts).check (bindingV C maxAttempts).input

/-- **The number of multi-user requests of the reduction** for `bindingScheme`: `ringStdRequests`
at the read verifier, for `Q` requests and the schedule bound `S`, `w`, `P`. -/
noncomputable abbrev bindingQ' (maxAttempts Q S w P : ℕ) : ℕ :=
  ringStdRequests (bindingBase C maxAttempts) (bindingPS C maxAttempts)
    (NARG.Verifier.comap (ringArg (2 + ringMsgLen) C bindingLen_le).verifier
      (bindingV C maxAttempts).stmt (bindingV C maxAttempts).check)
    Q S w P

/-- **The default multi-user forgery of `bindingBase`**, an explicit computable value: the public key
`(ρ, t₁) = (0, 0)`, the all-zero base message and the default signature; the fallback forgery of the
binding-route headlines. -/
instance bindingBase_inhabited (maxAttempts : ℕ) : Inhabited (bindingBase C maxAttempts).MUForgery :=
  ⟨(⟨Vector.replicate _ 0, Vector.replicate _ (show fipsPrims.Power2High from (0 : _root_.MLDSA.Rq))⟩,
    default, (MLDSA44.Ring.sigEquiv _ _).symm default)⟩

/-- **The binding route's extractor of `bindingScheme`** (`Argument.ringExtractor` at `bindingV`):
the sealed argument's list database extractor (`SPBCS.dbExtractBitsList` at the sealed extractor)
with the knowledge bound of the sealed argument (`Binding.ringArgumentFacts`, the instance of
`Configuration.RingArgument.ringArgumentFacts` at `bindingConfiguration`) at the database bound
`ringDbBound`, the default claim `c₀` and the fallback forgery `f₀`. -/
noncomputable def bindingExtractor (maxAttempts : ℕ)
    (c₀ : RingSignature.RingStmt (bindingBase C maxAttempts) ×
      NARG.Claim (RStmt (2 + ringMsgLen))
        (Sealed.setting bindingConfiguration bindingConfigurationFacts C).model.SealedProof)
    (f₀ : (bindingBase C maxAttempts).MUForgery) :=
  (ringArg (2 + ringMsgLen) C bindingLen_le).ringExtractor
    (ringDecAt (2 + ringMsgLen) C bindingLen_le) (bindingV C maxAttempts)
    ((Binding.sealedSetting C).model.dbExtractBitsList (Binding.sealedExtractor C))
    (fun x D => SPBCS.coe_dbExtractBitsList _ _ x D)
    (Binding.ringArgumentFacts C (configurationAt (2 + ringMsgLen)).strategy
      (fun _ => false) none).knowledge.some c₀ f₀

/-- **Unforgeability with respect to insider corruption (BKM06 Definition 7) of the ring-binding
ML-DSA-44 ring signature from the standard MU-EUF-CMA^corr game**
(`insiderForgeProb_le_muEufProbWithin_std` at `bindsRing_bindingMsg` and `bindingExtractor`): at
every number of attempts, for an adversary with the schedule bound `S`, `w`, `P` (`hS`), the
forgery probability is at most the success probability of the binding route's base-scheme forger
`insiderStdForger` at `bindingExtractor` in the base scheme's own game (`SignOracle.std`), with
`bindingQ'` requests and at most `Q` signing and corruption requests, plus the read verifier's
knowledge error at the sealed argument's database bound `ringDbBound` and
`ringSignQueries + kq` queries. This holds for every fallback forgery `f₀`; the headline
`bindingScheme.insiderForgeProb_le` is its instance at `default`. -/
theorem bindingScheme.insiderForgeProb_le_of (maxAttempts : ℕ) {n t : ℕ}
    (c₀ : RingSignature.RingStmt (bindingBase proofSystem maxAttempts) ×
      NARG.Claim (RStmt (2 + ringMsgLen))
        (Sealed.setting bindingConfiguration bindingConfigurationFacts proofSystem).model.SealedProof)
    (f₀ : (bindingBase proofSystem maxAttempts).MUForgery)
    (A : InsiderAdversary (bindingScheme proofSystem maxAttempts) n (OracleView.queriesOnly _ _) t)
    {S w P : ℕ} (hS : GameAdversary.ScheduleLE A S w P) (Q : ℕ) :
    insiderForgeProb A Q ≤
      Signature.muEufProbWithin
          (insiderStdForger (bindingExtractor proofSystem maxAttempts c₀ f₀) A Q S w P)
          (bindingQ' proofSystem maxAttempts Q S w P) Q +
        NARG.QROM.Verifier.knowledgeError
          (NARG.Verifier.comap (ringArg (2 + ringMsgLen) proofSystem bindingLen_le).verifier
            (bindingV proofSystem maxAttempts).stmt (bindingV proofSystem maxAttempts).check)
          (bindingConfiguration.ringDbBound bindingConfigurationFacts proofSystem)
          (ringSignQueries (bindingBase proofSystem maxAttempts) (bindingPS proofSystem maxAttempts) t Q +
            (ringArg (2 + ringMsgLen) proofSystem bindingLen_le).verifier.kq) :=
  GordieHowe.insiderForgeProb_le_muEufProbWithin_std (bindsRing_bindingMsg _ _ maxAttempts)
    (mldsaBaseSigner_oracleFree _ _ _ _) (mldsaBaseSigner_ringSignsStd _ _ _ _)
    (bindingExtractor proofSystem maxAttempts c₀ f₀) A hS Q

/-- **Unforgeability with respect to insider corruption (BKM06 Definition 7) of the ring-binding
ML-DSA-44 ring signature from the standard MU-EUF-CMA^corr game**: the bound of
`bindingScheme.insiderForgeProb_le_of` at the default fallback forgery. -/
@[headline]
theorem bindingScheme.insiderForgeProb_le (maxAttempts : ℕ) {n t : ℕ}
    (c₀ : RingSignature.RingStmt (bindingBase proofSystem maxAttempts) ×
      NARG.Claim (RStmt (2 + ringMsgLen))
        (Sealed.setting bindingConfiguration bindingConfigurationFacts proofSystem).model.SealedProof)
    (A : InsiderAdversary (bindingScheme proofSystem maxAttempts) n (OracleView.queriesOnly _ _) t)
    {S w P : ℕ} (hS : GameAdversary.ScheduleLE A S w P) (Q : ℕ) :
    insiderForgeProb A Q ≤
      Signature.muEufProbWithin
          (insiderStdForger (bindingExtractor proofSystem maxAttempts c₀ default) A Q S w P)
          (bindingQ' proofSystem maxAttempts Q S w P) Q +
        NARG.QROM.Verifier.knowledgeError
          (NARG.Verifier.comap (ringArg (2 + ringMsgLen) proofSystem bindingLen_le).verifier
            (bindingV proofSystem maxAttempts).stmt (bindingV proofSystem maxAttempts).check)
          (bindingConfiguration.ringDbBound bindingConfigurationFacts proofSystem)
          (ringSignQueries (bindingBase proofSystem maxAttempts) (bindingPS proofSystem maxAttempts) t Q +
            (ringArg (2 + ringMsgLen) proofSystem bindingLen_le).verifier.kq) :=
  bindingScheme.insiderForgeProb_le_of maxAttempts c₀ default A hS Q

/-- **Joint-security unforgeability of the ring-binding ML-DSA-44 ring signature from the standard
MU-EUF-CMA^corr game** (`jointForgeProb_le_muEufProbWithin_std` at `bindsRing_bindingMsg` and
`bindingExtractor`): the bound of `bindingScheme.insiderForgeProb_le_of` for the joint-security
game, with the binding route's forger `jointStdForger`. This holds for every fallback forgery `f₀`;
the headline `bindingScheme.jointForgeProb_le` is its instance at `default`. -/
theorem bindingScheme.jointForgeProb_le_of (maxAttempts : ℕ) {n t : ℕ}
    (c₀ : RingSignature.RingStmt (bindingBase proofSystem maxAttempts) ×
      NARG.Claim (RStmt (2 + ringMsgLen))
        (Sealed.setting bindingConfiguration bindingConfigurationFacts proofSystem).model.SealedProof)
    (f₀ : (bindingBase proofSystem maxAttempts).MUForgery)
    (A : JointAdversary (bindingBase proofSystem maxAttempts) (bindingPS proofSystem maxAttempts)
      (adm (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
        (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)) n (OracleView.queriesOnly _ _) t)
    {S w P : ℕ} (hS : GameAdversary.ScheduleLE A S w P) (Q : ℕ) :
    jointForgeProb A Q ≤
      Signature.muEufProbWithin
          (jointStdForger (bindingExtractor proofSystem maxAttempts c₀ f₀) A Q S w P)
          (bindingQ' proofSystem maxAttempts Q S w P) Q +
        NARG.QROM.Verifier.knowledgeError
          (NARG.Verifier.comap (ringArg (2 + ringMsgLen) proofSystem bindingLen_le).verifier
            (bindingV proofSystem maxAttempts).stmt (bindingV proofSystem maxAttempts).check)
          (bindingConfiguration.ringDbBound bindingConfigurationFacts proofSystem)
          (ringSignQueries (bindingBase proofSystem maxAttempts) (bindingPS proofSystem maxAttempts) t Q +
            (ringArg (2 + ringMsgLen) proofSystem bindingLen_le).verifier.kq) :=
  GordieHowe.jointForgeProb_le_muEufProbWithin_std (bindsRing_bindingMsg _ _ maxAttempts)
    (mldsaBaseSigner_oracleFree _ _ _ _) (mldsaBaseSigner_ringSignsStd _ _ _ _)
    (bindingExtractor proofSystem maxAttempts c₀ f₀) A hS Q

/-- **Joint-security unforgeability of the ring-binding ML-DSA-44 ring signature from the standard
MU-EUF-CMA^corr game**: the bound of `bindingScheme.jointForgeProb_le_of` at the default fallback
forgery. -/
@[headline]
theorem bindingScheme.jointForgeProb_le (maxAttempts : ℕ) {n t : ℕ}
    (c₀ : RingSignature.RingStmt (bindingBase proofSystem maxAttempts) ×
      NARG.Claim (RStmt (2 + ringMsgLen))
        (Sealed.setting bindingConfiguration bindingConfigurationFacts proofSystem).model.SealedProof)
    (A : JointAdversary (bindingBase proofSystem maxAttempts) (bindingPS proofSystem maxAttempts)
      (adm (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
        (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44)) n (OracleView.queriesOnly _ _) t)
    {S w P : ℕ} (hS : GameAdversary.ScheduleLE A S w P) (Q : ℕ) :
    jointForgeProb A Q ≤
      Signature.muEufProbWithin
          (jointStdForger (bindingExtractor proofSystem maxAttempts c₀ default) A Q S w P)
          (bindingQ' proofSystem maxAttempts Q S w P) Q +
        NARG.QROM.Verifier.knowledgeError
          (NARG.Verifier.comap (ringArg (2 + ringMsgLen) proofSystem bindingLen_le).verifier
            (bindingV proofSystem maxAttempts).stmt (bindingV proofSystem maxAttempts).check)
          (bindingConfiguration.ringDbBound bindingConfigurationFacts proofSystem)
          (ringSignQueries (bindingBase proofSystem maxAttempts) (bindingPS proofSystem maxAttempts) t Q +
            (ringArg (2 + ringMsgLen) proofSystem bindingLen_le).verifier.kq) :=
  bindingScheme.jointForgeProb_le_of maxAttempts c₀ default A hS Q

/-! ## The converted scheme -/

/-- **The base signer of `convertedScheme`**: `baseSigner` at the converted base message
`convertedMsg`. -/
noncomputable abbrev convertedBase (maxAttempts : ℕ) :=
  baseSigner (2 + 32) C msgLen_le maxAttempts
    (convertedMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
      (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44))

/-- The ring messages of `convertedBase` (`32` bytes) are inhabited. -/
instance (maxAttempts : ℕ) : Nonempty (convertedBase C maxAttempts).Msg :=
  ⟨(default : _root_.MLDSA.Bytes 32)⟩

/-- The signatures of `convertedBase` are inhabited (`nonempty_bsig`). -/
instance (maxAttempts : ℕ) : Nonempty (convertedBase C maxAttempts).BSig :=
  nonempty_bsig _ _ _ _

/-- **The statement map of `convertedScheme`** (`ringStmtVerifies` at `convertedMsg`). -/
noncomputable abbrev convertedV (maxAttempts : ℕ) :=
  ringStmtVerifies (2 + 32) C msgLen_le maxAttempts
    (convertedMsg (GordieHowe.MLDSA.Spec.expandS _root_.MLDSA.mldsa44)
      (GordieHowe.MLDSA.Spec.expandMask _root_.MLDSA.mldsa44))

/-- **The facts of the zero-knowledge route at `convertedV`**: the test of the statements of the
empty ring (`MLDSA44.Ring.ringVerifies_emptyRingTest`), the injectivity of the statement map
(`MLDSA44.Ring.ringVerifies_stmt_injective`) and no honest statement of the empty ring
(`MLDSA44.Ring.not_mem_of_nil`). -/
noncomputable def convertedV_zkFacts (maxAttempts : ℕ) : (convertedV C maxAttempts).ZKFacts :=
  ⟨MLDSA44.Ring.ringVerifies_emptyRingTest _ _ _ _ _,
    ringVerifies_stmt_injective _ _ _ _ _ (convertedMsg_injective _ _),
    not_mem_of_nil _ _ _ _ _ fun _ _ h => h.1⟩

/-- **The sealed simulator of `configuration`** (`sealedSimulatorQROM`, the instance of
`Configuration.Sealed.simulatorQROM`), the zero-knowledge route's simulator, with compiled code.

Running time: that of `sealedSimulatorQROM` (its Running time paragraph). This running time is
argued there, not proved in Lean. -/
abbrev convertedSim :=
  sealedSimulatorQROM C

/-- **The list database extractor of `configuration`'s sealed argument**
(`SPBCS.dbExtractBitsList` at the sealed extractor), the zero-knowledge route's extractor. -/
noncomputable abbrev convertedExtL :=
  (sealedSetting C).model.dbExtractBitsList (sealedExtractor C)

/-- **The sealed proofs of `configuration` are inhabited**
(`Configuration.Sealed.nonempty_sealedProof` at the ring statement `default`). -/
instance convertedSealedProof_nonempty :
    Nonempty (Sealed.setting configuration configurationFacts C).model.SealedProof :=
  haveI : Nonempty configuration.Stmt := ⟨(default : RStmt (2 + 32))⟩
  Sealed.nonempty_sealedProof configuration configurationFacts C

/-- **The default multi-user forgery of `convertedBase`**, an explicit computable value; the
fallback forgery of the converted forgery headlines. -/
instance convertedBase_inhabited (maxAttempts : ℕ) : Inhabited (convertedBase C maxAttempts).MUForgery :=
  ⟨(⟨Vector.replicate _ 0, Vector.replicate _ (show fipsPrims.Power2High from (0 : _root_.MLDSA.Rq))⟩,
    default, (MLDSA44.Ring.sigEquiv _ _).symm default)⟩

/-- **Unforgeability with respect to insider corruption (BKM06 Definition 7) of the converted
ML-DSA-44 ring signature from zero knowledge, simulation extraction and MU-EUF-CMA^corr**
(`RingSignature.Insider.insiderForgeProb_le_zk_muEufProb_refuseAvg` at
`Configuration.RingArgument.ringArgumentFacts`; no ring-binding base message needed): at every
number of attempts, for `convertedScheme` and an adversary with the schedule bound `S`, `w`, `P'`
(`hS`), the forgery probability is at most the success of the zero-knowledge route's multi-user
forger `zkForger` (no refusals predicted, public value `()`) with `zkQ'` requests, plus the sealed
setting's zero-knowledge error at completeness error `0` (`strategy_err`), the sealed
simulation-extraction error `Sealed.simExtractionErrorQROM`, the sealed verifier's knowledge error
at `ringDbBound` and `t + Q · q + kq` queries, `2Q · 0` (the base signer's correctness error) and
`Q · n · mldsaRefuseAvg` (left symbolic). This holds for every fallback forgery `f₀`; the headline
`convertedScheme.insiderForgeProb_le` is its instance at `default`. -/
theorem convertedScheme.insiderForgeProb_le_of (maxAttempts : ℕ)
    {n t : ℕ} (A : InsiderAdversary (convertedScheme proofSystem maxAttempts) n (OracleView.queriesOnly _ _) t)
    [NeZero n] (Q : ℕ) (f₀ : (convertedBase proofSystem maxAttempts).MUForgery)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') :
    insiderForgeProb A Q ≤
      Signature.muEufProb
          (Insider.zkForger A (wit := (convertedV proofSystem maxAttempts).wit)
            (convertedBase proofSystem maxAttempts).noRefusal unitPub Q
            (Insider.zkPsim (convertedV_zkFacts proofSystem maxAttempts).emptyTest
              (convertedSim proofSystem) none)
            (convertedExtL proofSystem) (ringArg (2 + 32) proofSystem msgLen_le).verifier.kq f₀)
          (Insider.zkQ' A (convertedV_zkFacts proofSystem maxAttempts).emptyTest
            (convertedSim proofSystem) none Q S w P') +
        ENNReal.ofReal ((Sealed.setting configuration configurationFacts proofSystem).model.zkError
          0 t Q) +
        Sealed.simExtractionErrorQROM configuration configurationFacts proofSystem t Q +
        (ringArg (2 + 32) proofSystem msgLen_le).verifier.knowledgeError
          (configuration.ringDbBound configurationFacts proofSystem)
          (t + Q * (convertedScheme proofSystem maxAttempts).q +
            (ringArg (2 + 32) proofSystem msgLen_le).verifier.kq) +
        2 * Q * 0 + Q * (n * mldsaRefuseAvg _root_.MLDSA.mldsa44 fipsPrims maxAttempts) := by
  have facts := RingArgument.ringArgumentFacts (configurationAt (2 + 32))
    (configurationAt_facts msgLen_le)
    (configurationAt_sealedFacts _) proofSystem (configurationAt (2 + 32)).strategy
    (convertedV_zkFacts proofSystem maxAttempts).emptyTest.isNil none
  rw [strategy_err] at facts
  exact RingSignature.Insider.insiderForgeProb_le_zk_muEufProb_refuseAvg A
    (convertedV_zkFacts proofSystem maxAttempts).emptyTest (mldsaBaseSigner_oracleFree _ _ _ _)
    (BaseSigner.pubOfCoins_unique _) (refuseAvgWithin_mldsaRefuseAvg _ _ _ _ _)
    (baseSigner_correctWithin _ proofSystem msgLen_le _ _)
    (convertedV_zkFacts proofSystem maxAttempts).zkRingHyps facts
    _ (fun x D => SPBCS.coe_dbExtractBitsList _ _ x D) Q f₀ hS

/-- **Unforgeability with respect to insider corruption (BKM06 Definition 7) of the converted
ML-DSA-44 ring signature from zero knowledge, simulation extraction and MU-EUF-CMA^corr**: the bound
of `convertedScheme.insiderForgeProb_le_of` at the default fallback forgery. -/
@[headline]
theorem convertedScheme.insiderForgeProb_le (maxAttempts : ℕ)
    {n t : ℕ} (A : InsiderAdversary (convertedScheme proofSystem maxAttempts) n (OracleView.queriesOnly _ _) t)
    [NeZero n] (Q : ℕ) {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') :
    insiderForgeProb A Q ≤
      Signature.muEufProb
          (Insider.zkForger A (wit := (convertedV proofSystem maxAttempts).wit)
            (convertedBase proofSystem maxAttempts).noRefusal unitPub Q
            (Insider.zkPsim (convertedV_zkFacts proofSystem maxAttempts).emptyTest
              (convertedSim proofSystem) none)
            (convertedExtL proofSystem) (ringArg (2 + 32) proofSystem msgLen_le).verifier.kq
              (default : (convertedBase proofSystem maxAttempts).MUForgery))
          (Insider.zkQ' A (convertedV_zkFacts proofSystem maxAttempts).emptyTest
            (convertedSim proofSystem) none Q S w P') +
        ENNReal.ofReal ((Sealed.setting configuration configurationFacts proofSystem).model.zkError
          0 t Q) +
        Sealed.simExtractionErrorQROM configuration configurationFacts proofSystem t Q +
        (ringArg (2 + 32) proofSystem msgLen_le).verifier.knowledgeError
          (configuration.ringDbBound configurationFacts proofSystem)
          (t + Q * (convertedScheme proofSystem maxAttempts).q +
            (ringArg (2 + 32) proofSystem msgLen_le).verifier.kq) +
        2 * Q * 0 + Q * (n * mldsaRefuseAvg _root_.MLDSA.mldsa44 fipsPrims maxAttempts) :=
  convertedScheme.insiderForgeProb_le_of maxAttempts A Q default hS

end GordieHowe.MLDSA44.Ring.Carrier.V2QParams
