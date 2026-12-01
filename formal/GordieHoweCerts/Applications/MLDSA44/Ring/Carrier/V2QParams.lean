-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.Certified
public import GordieHowe.Applications.MLDSA44.Ring.Tableaux
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.Facts
public import GordieHowe.ProofSystem.Program.HonestReady
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.Relations
public import GordieHowe.ProofSystem.Program.Transcript.MergeSetting
public import GordieHowe.ProofSystem.Program.ForkJoinComap
public import GordieHowe.Applications.Configuration.Certified
public import GordieHowe.Applications.Configuration.CertifiedSealed
public import GordieHowe.Applications.Configuration.Sealed
public import GordieHowe.ProofSystem.Program.EndToEnd

@[expose] public section

/-!
# GordieHowe: the statements of `MLDSA44.Ring.Carrier.V2QParams` under spBCS

The ML-DSA-44 ring carrier at the V2Q parameters as configurations under spBCS
(`GordieHowe/Applications/Configuration.lean`): `configurationAt msgLen` at `msgLen`-byte message
representatives (the IOP with forked domains `ringIop msgLen`, its transcript
`ringTranscript msgLen`, `48`-byte Fiat–Shamir salts, the ring relation
`GordieHowe.MLDSA44.Ring.ringRel64 msgLen` with the witness read at the statement's program statement
(`ringWit`), the honest prover, the honest strategy `honestStrategy`, and the figures), its
facts with granted points and its sealed facts; `configuration` at the converted base messages'
length `34` (`GordieHowe.MLDSA44.Ring.convertedMsg`: `0 ‖ 0 ‖ m` for a `32`-byte ring message),
with the instances of the templates of the families `Sealed`, `Common`,
`GordieHowe.Configuration.ZeroKnowledgeQROM` and `GordieHowe.Configuration.AdaptiveCompleteness` at
its sealed argument; `bindingConfiguration` at the ring-binding base messages' length
`2 + ringMsgLen`. The ring signatures are in
`GordieHoweCerts/Applications/MLDSA44/Ring/Carrier/V2QParams/RingScheme.lean` and
`RingForger.lean`, at the configurations' sealed arguments.

The configurations are `GordieHowe.Configuration.ofCertifiedWith` at the generated certified data
(`GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.certified`), the source program's soundness
(`source`) and the frontend (`frontend`).

The figures (`GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.figures`): at most `1320` rounds,
trees of at most `4189` leaves, `141` queried leaves, `4620` verifier queries, round errors at most
`402417 / 2^260`, `2641` digests per input, `8285` positions and `48`-byte digests; the loads are
checked with granted points, and the argument is sealed.

The Fiat–Shamir label is the carrier's, `gordiehowe:ml-dsa-44-private-ring-carrier`
(`GordieHowe.MLDSA44.Ring.labelCarrier`), the C++ carrier relation's name.

* **The honest relation** (`ringHonestRel msgLen relH`): statements that pass the check and whose
  program statement is the strategy's; `mem_ringHonestRel`: an honest input's statement is an
  honest statement.

Circuit enforcement and honest-input acceptance are established by the generated certificates.
-/

namespace GordieHowe.MLDSA44.Ring.Carrier.V2QParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
  GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Configuration
open Generated.MLDSA44.Ring.Carrier.V2QParams.Program (program)
open Generated.MLDSA44.Ring.Carrier.V2QParams (interp ProofSystems certified figures_eq figures
  conditions)
open scoped NNReal ENNReal

/-! ## The frontend -/

variable {msgLen : ℕ} in
/-- **The honest relation of `MLDSA44.Ring.Carrier.V2QParams`**: the program statement of an honest
input is the frontend's statement of its ring statement. -/
abbrev relH : Set (program.Valuation interp × RingIn msgLen) :=
  Carrier.relH program RealizedProgram.gold4 RealizedProgram.gf256

/-- **The source program's execution of `MLDSA44.Ring.Carrier.V2QParams`** at ready data of its honest strategy. -/
noncomputable def sourceExec {msgLen : ℕ} (R : certified.Ready) :
    program.SourceExecution interp (relH (msgLen := msgLen)) :=
  let E := Carrier.sourceExecution program RealizedProgram.gold4 RealizedProgram.gf256
    conditions.model.registered
    conditions.model.lawful R.facts.committed R.facts.boundNoCopy
    R.roles R.oneNodes conditions.model.bitNodes
    (Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.noFieldForm rfl)
  let val := fun y : RingIn msgLen => roleVal program RealizedProgram.gold4 RealizedProgram.gf256 y
        Generated.MLDSA44.Ring.Carrier.V2QParams.SourceRoles.classifier
  E.withValues val R.facts.committed.sourceValid R.facts.committed.srcNoMessage
    (fun x y _ c => RealizedProgram.agreeOnSourceVals_execEnv_of_values x _ _ (E.late y c) c
      fun _v hs _j hc => (role_coordinates y hs hc R.facts.committed.srcNoPadCopy).symm)
    (fun _ _ _ _ _ => RealizedProgram.packFreeAt_of_noGamma R.roles.noGamma _)

/-- **The execution has no completeness event.** -/
theorem sourceExec_δ {msgLen : ℕ} (R : certified.Ready) :
    ∑ k, (sourceExec (msgLen := msgLen) R).δ k = 0 := by
  rw [sourceExec, RealizedProgram.SourceExecution.withValues_δ, Carrier.sourceExecution_δ]
  simp

/-- **The ring statement's writes have at most `2^20` bytes** at message representatives of at
most `2^19` bytes (`length_ser_stmtCodecN_le`). -/
theorem stmtCodec_ser_le {msgLen : ℕ} (hmsg : msgLen ≤ 2 ^ 19) (x : RStmt msgLen) :
    ((stmtCodecN msgLen 64).ser x).length ≤ 2 ^ 20 :=
  (length_ser_stmtCodecN_le x).trans (by omega)

/-- The label has at most `2^10` bytes. -/
theorem labelCarrier_le : labelCarrier.length ≤ 2 ^ 10 :=
  Nat.le_of_ble_eq_true rfl

/-- **The frontend of `MLDSA44.Ring.Carrier.V2QParams`** at `msgLen`-byte message representatives
(`Configuration.FrontendWith`): the ring statements (`RStmt msgLen`, `stmtCodecN msgLen 64`) read
as their program statements (`Carrier.stmtOf`) and checked (`ringOk`), the ring relation
(`ringRel64`) at the ring witness (`ringWit`), the honest inputs (`RingIn msgLen` at their ring
statements) with the execution `sourceExec`, and the carrier's label `labelCarrier`. -/
noncomputable def frontend (msgLen : ℕ) :
    Configuration.FrontendWith certified source (RStmt msgLen) (GordieHowe.Ring.RingWit (scheme msgLen))
      (RingIn msgLen) where
  codec := stmtCodecN msgLen 64
  stmtOf := Carrier.stmtOf (program := program) (I := interp)
  rel := ringRel64 msgLen
  witnessMap := ringWit
  relH := relH (msgLen := msgLen)
  exec := sourceExec
  stmtOfHonest y := y.x
  label := labelCarrier
  ok := ringOk

/-- **The facts of `frontend`** at message representatives of at most `2^19` bytes: the ring
statement's writes (`stmtCodec_ser_le`), the label (`labelCarrier_le`), the witness map
(`ringStmtRel_sound`), the execution (`sourceExec_δ`) and the honest inputs' statements
(`RingIn.ringOk_x`). -/
theorem frontendFacts {msgLen : ℕ} (hmsg : msgLen ≤ 2 ^ 19) : (frontend msgLen).Facts :=
  ⟨stmtCodec_ser_le hmsg, labelCarrier_le, fun x f h => ringStmtRel_sound x f h.1 h,
    sourceExec_δ, fun y => ⟨y.ringOk_x, rfl⟩⟩

instantiate_config GordieHowe.MLDSA44.Ring.Carrier.V2QParams
  from [GordieHowe.Configuration.CertifiedHonest] {msgLen : ℕ} => (cp := certified) (src := source)
    (F := (frontend msgLen).toFrontend)

instantiate_config GordieHowe.MLDSA44.Ring.Carrier.V2QParams
  from [GordieHowe.Configuration.CertifiedFrontWith]
  renaming forkIop → ringIop, forkIopSound → ringIopSound, forkTranscript → ringTranscript
  folding [ringStmtRel] (msgLen : ℕ) => (cp := certified) (src := source) (F := (frontend msgLen))

/-- **The honest strategy's completeness errors are `0`.** -/
theorem honestStrategy_delta {msgLen : ℕ} : ∑ k, (honestStrategy (msgLen := msgLen)).δ k = 0 :=
  sourceExec_δ (msgLen := msgLen) completionReady

/-- **An honest input's statement is an honest statement**: it passes the check and its program
statement is the input's. -/
theorem mem_ringHonestRel {msgLen : ℕ} (y : RingIn msgLen) :
    (y.x, y) ∈ ringHonestRel msgLen (relH (msgLen := msgLen)) :=
  ⟨y.ringOk_x, rfl⟩

/-- The converted base messages' length `2 + 32` is within the setting's `2^19` bytes. -/
theorem msgLen_le : 2 + 32 ≤ 2 ^ 19 := by norm_num

/-- The ring-binding base messages' length `2 + ringMsgLen` is within the setting's `2^19`
bytes. -/
theorem bindingLen_le : 2 + ringMsgLen ≤ 2 ^ 19 := by norm_num

/-! ## The configurations -/

variable (msgLen : ℕ) in
/-- **`MLDSA44.Ring.Carrier.V2QParams` as a configuration under spBCS** at `msgLen`-byte message
representatives (module docstring, `Configuration.ofCertifiedWith`): the QROM parameter set
`ParamSet.qrom` (`48`-byte salts and the quantum query cap `2 ^ 100`). The converted ring signature
reads it at `2 + 32` (`configuration`), the ring-binding one at `2 + ringMsgLen`
(`bindingConfiguration`). -/
noncomputable def configurationAt : Configuration :=
  .ofCertifiedWith certified source (frontend msgLen) .qrom

variable {msgLen} in
/-- **The facts of `configurationAt msgLen` with granted points** at message representatives of at
most `2^19` bytes (`Configuration.ofCertifiedWith_grantedFacts`): the frontend's
(`frontendFacts`). -/
theorem configurationAt_facts (hmsg : msgLen ≤ 2 ^ 19) : (configurationAt msgLen).GrantedFacts :=
  Configuration.ofCertifiedWith_grantedFacts certified source (frontendFacts hmsg)
    (Nat.le_of_ble_eq_true rfl)

variable (msgLen) in
/-- **The sealed facts of `configurationAt msgLen`** (`Configuration.ofCertifiedWith_sealedFacts`):
the program's figures are sealed. -/
theorem configurationAt_sealedFacts : (configurationAt msgLen).SealedFacts :=
  Configuration.ofCertifiedWith_sealedFacts certified source (frontend msgLen) .qrom _ rfl

/-- **The configuration of the converted ring signature**: `configurationAt (2 + 32)`. -/
noncomputable abbrev configuration : Configuration := configurationAt (2 + 32)

/-- **The facts of `configuration`** (`configurationAt_facts` at `msgLen_le`). -/
theorem configurationFacts : configuration.GrantedFacts := configurationAt_facts msgLen_le

/-- **The sealed facts of `configuration`.** -/
theorem configurationSealedFacts : configuration.SealedFacts := configurationAt_sealedFacts _

/-- **The configuration of the ring-binding ring signature**: `configurationAt (2 + ringMsgLen)`. -/
noncomputable abbrev bindingConfiguration : Configuration := configurationAt (2 + ringMsgLen)

/-- **The facts of `bindingConfiguration`** (`configurationAt_facts` at `bindingLen_le`). -/
theorem bindingConfigurationFacts : bindingConfiguration.GrantedFacts :=
  configurationAt_facts bindingLen_le

/-- **The sealed facts of `bindingConfiguration`.** -/
theorem bindingConfigurationSealedFacts : bindingConfiguration.SealedFacts :=
  configurationAt_sealedFacts _

/-! The named objects of the sealed argument as named instances (`sealedSetting`,
`sealedExtractor`, `sealedVerifierQROM`, `sealedVerifierROM`, …), so the instances below read
them, and their code the configuration's own definitions, not the record. -/

instantiate_config GordieHowe.MLDSA44.Ring.Carrier.V2QParams
  from [GordieHowe.Configuration.Sealed]
    (C : RealizedProgram.ProofSystem Generated.MLDSA44.Ring.Carrier.V2QParams.Params.params
      Generated.MLDSA44.Ring.Carrier.V2QParams.Program.program
      Generated.MLDSA44.Ring.Carrier.V2QParams.interp) =>
    (R := configuration) (F := configurationFacts) (C := C) at proofSystem

instantiate_config GordieHowe.MLDSA44.Ring.Carrier.V2QParams
  from [GordieHowe.Configuration.Common, GordieHowe.Configuration.ZeroKnowledgeQROM,
    GordieHowe.Configuration.AdaptiveCompleteness] folding [ringStmtRel]
    (C : RealizedProgram.ProofSystem Generated.MLDSA44.Ring.Carrier.V2QParams.Params.params
      Generated.MLDSA44.Ring.Carrier.V2QParams.Program.program
      Generated.MLDSA44.Ring.Carrier.V2QParams.interp) =>
    (R := configuration) (F := configurationFacts) (C := C)
    (S := Configuration.Sealed.setting configuration configurationFacts C)
    (Pf := (Configuration.Common.argument
      (Configuration.Sealed.setting configuration configurationFacts C)).SealedProof)
    (E := Configuration.Sealed.extractor configuration C)
    (knowledgeFacts := Configuration.KnowledgeFacts.sealed configuration configurationFacts
      configurationSealedFacts C)
    (completenessFacts := Configuration.CompletenessFacts.sealed configuration configurationFacts
      configurationSealedFacts C)
    (privacyFacts := Configuration.PrivacyFacts.sealed configuration configurationFacts
      configurationSealedFacts C)
    (simExtractionFacts := Configuration.SimExtractionFacts.sealed configuration configurationFacts
      configurationSealedFacts C) at proofSystem

end GordieHowe.MLDSA44.Ring.Carrier.V2QParams
