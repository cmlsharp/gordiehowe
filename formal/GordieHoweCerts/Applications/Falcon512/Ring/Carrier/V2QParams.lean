-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.V2QParams.SourceRoleSemantics
public import GordieHowe.ProofSystem.Program.HonestReady
public import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.V2QParams.Certified
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.V2QParams.Relations
public import GordieHowe.ProofSystem.Program.Transcript.MergeSetting
public import GordieHowe.ProofSystem.Program.ForkJoinComap
public import GordieHowe.Applications.Configuration.Certified
public import GordieHowe.Applications.Configuration.CertifiedSealed
public import GordieHowe.Applications.Configuration.Sealed
public import GordieHowe.ProofSystem.Program.EndToEnd

@[expose] public section

/-!
# GordieHowe: the statements of `Falcon512.Ring.Carrier.V2QParams` under spBCS

The Falcon ring carrier at the V2Q parameters as configurations under spBCS
(`GordieHowe/Applications/Configuration.lean`): `configurationAt G` at a signer `G` of
`msgLen`-byte messages (the IOP with forked domains `ringIop G`, its transcript `ringTranscript G`,
`48`-byte Fiat–Shamir salts, the ring signature relation `FalconRing.ringRel64 G` with the witness
read at the statement's program statement and the signature encoded with the statement's salt, the
honest prover, the honest strategy `honestStrategy G`, and the figures), its facts with granted
points at messages of at most `2^19` bytes and its sealed facts; `configuration G` at a signer of
`32`-byte messages, with the instances of the templates of the families `Sealed`, `Common`,
`GordieHowe.Configuration.ZeroKnowledgeQROM` and `GordieHowe.Configuration.AdaptiveCompleteness` at
its sealed argument, each abstracted over `G`. The ring signatures are in
`GordieHoweCerts/Applications/Falcon512/Ring/Carrier/V2QParams/RingScheme.lean` and
`RingForger.lean`, at the sealed arguments of `configurationAt G`.

The configurations are `GordieHowe.Configuration.ofCertifiedWith` at the generated certified data
(`GordieHowe.Generated.Falcon512.Ring.Carrier.V2QParams.certified`), the source program's soundness
(`source`) and the frontend (`frontend`).

The figures (`GordieHowe.Generated.Falcon512.Ring.Carrier.V2QParams.figures`): at most `555`
rounds, trees of at most `2304` leaves, `74` queried leaves, `2075` verifier queries, round errors
at most `141393 / 2^260`, `557` digests per input, `2304` positions and `48`-byte digests; the
loads are checked with granted points, and the argument is sealed.

The Fiat–Shamir label is the carrier's, `gordiehowe:falcon-ring-carrier` (`label`), the C++ carrier
relation's name.

The honest strategy (`honestStrategy`): `GordieHowe.RealizedProgram.HonestStrategy.ofCompletionReady`
at the carriers' execution of the source program (`GordieHowe.Falcon512.Ring.carrierSourceExecution`:
the honest values of a ring statement and a witness of the ring relation), with no completeness
event (`δ = 0`), on the pairs of the ring relation (`GordieHowe.Falcon512.Ring.RingIn`), at their
statements; the realization's facts come from the checks (`completionReady`).

No statement has a compiler-trust hypothesis: the configuration's definitions are generic over the
program's proof systems (`ProofSystems`), and its statements are instantiated at `proofSystem`,
whose sources enforce the circuits' entries and accept the honest inputs by the certificates
(`GordieHoweCerts/Generated/Falcon512/Ring/Carrier/V2QParams/Certified.lean`).
-/

namespace GordieHowe.Falcon512.Ring.Carrier.V2QParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
  GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Ring GordieHowe.Configuration
open Generated.Falcon512.Ring.Carrier.V2QParams.Program (program)
open Generated.Falcon512.Ring.Carrier.V2QParams (interp certified conditions)
open _root_.GordieHowe.Falcon512.Ring.Native (CoreWit scheme)
open _root_.GordieHowe.Falcon512.Ring (RingIn relH)
open scoped NNReal ENNReal

/-! ## The frontend -/

/-- **The source program's execution through checked source roles** of
`Falcon512.Ring.Carrier.V2QParams` at ready data of its honest strategy. -/
noncomputable def sourceExec {msgLen : ℕ} {G : Signer msgLen} (R : certified.Ready) :
    program.SourceExecution interp (relH G program interp) :=
  let E := Ring.carrierSourceExecution program interp _ conditions.model.registered
    conditions.model.lawful R.facts.committed R.facts.boundNoCopy R.roles
    R.oneNodes conditions.model.bitNodes
      (Generated.Falcon512.Ring.Carrier.V2QParams.conditions.noFieldForm rfl)
  let val := fun y : Ring.RingIn G =>
    (⟨Ring.specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      Carrier.quot y.normIn, Carrier.mag1 y.normIn, Carrier.mag2 y.normIn,
      Carrier.squares y.normIn, Carrier.high y.normIn⟩ : Carrier.SourceValues (interp 0).K).valuation
        (program := program) Generated.Falcon512.Ring.Carrier.V2QParams.SourceRoles.classifier
  E.withValues val
    R.facts.committed.sourceValid R.facts.committed.srcNoMessage
    (fun x y _ c => RealizedProgram.agreeOnSourceVals_execEnv_of_values x _ _ (E.late y c) c
      fun _v hs _j hc => (role_source_coordinates y hs hc R.facts.committed.srcNoPadCopy).symm)
    (fun _ _ _ _ _ => RealizedProgram.packFreeAt_of_noGamma R.roles.noGamma _)

/-- **The execution has no completeness event.** -/
theorem sourceExec_δ {msgLen : ℕ} {G : Signer msgLen} (R : certified.Ready) :
    ∑ k, (sourceExec (G := G) R).δ k = 0 := by
  rw [sourceExec, RealizedProgram.SourceExecution.withValues_δ,
    Ring.carrierSourceExecution_δ (I := interp)]
  simp

/-- **The ring statement's writes have at most `2^20` bytes** at messages of at most `2^19` bytes
(`Native.length_ser_stmtCodecN_le`). -/
theorem stmtCodec_ser_le {msgLen : ℕ} {G : Signer msgLen} (hmsg : msgLen ≤ 2 ^ 19)
    (x : Ring.RStmt G) : ((Native.stmtCodecN G 64).ser x).length ≤ 2 ^ 20 :=
  (Native.length_ser_stmtCodecN_le x).trans (by omega)

/-- The label has at most `2^10` bytes. -/
theorem label_le : label.length ≤ 2 ^ 10 :=
  Nat.le_of_ble_eq_true rfl

/-- **The frontend of `Falcon512.Ring.Carrier.V2QParams`** at the signer `G` of `msgLen`-byte
messages (`Configuration.FrontendWith`): the ring statements (`Ring.RStmt G`,
`Native.stmtCodecN G 64`) read as their program statements (`Ring.stmtOf`) and checked
(`Ring.ringOk`), the ring relation (`Ring.ringRel64 G`) at the extracted signature with the
statement's salt, the honest inputs (`RingIn G` at their ring statements) with the execution
`sourceExec`, and the carrier's label `label`. -/
noncomputable def frontend {msgLen : ℕ} (G : Signer msgLen) :
    Configuration.FrontendWith certified source (Ring.RStmt G) (RingWit (scheme G)) (RingIn G) where
  codec := Native.stmtCodecN G 64
  stmtOf := Ring.stmtOf
  rel := Ring.ringRel64 G
  witnessMap x w := (w (Ring.stmtOf x)).withSalt (G := G) x.pub
  relH := relH G program interp
  exec := sourceExec
  stmtOfHonest y := y.x
  label := label
  ok := Ring.ringOk

/-- **The facts of `frontend`** at messages of at most `2^19` bytes: the ring statement's writes
(`stmtCodec_ser_le`), the label (`label_le`), the witness map (`mem_ringRel64`), the execution
(`sourceExec_δ`) and the honest inputs' statements (`RingIn.ringOk_x`). -/
theorem frontendFacts {msgLen : ℕ} (G : Signer msgLen) (hmsg : msgLen ≤ 2 ^ 19) :
    (frontend G).Facts :=
  ⟨stmtCodec_ser_le hmsg, label_le, fun _ _ h => mem_ringRel64 h, sourceExec_δ,
    fun y => ⟨y.ringOk_x, rfl⟩⟩

instantiate_config GordieHowe.Falcon512.Ring.Carrier.V2QParams
  from [GordieHowe.Configuration.CertifiedHonest] {msgLen : ℕ} (G : Signer msgLen) =>
    (cp := certified) (src := source) (F := (frontend G).toFrontend)

instantiate_config GordieHowe.Falcon512.Ring.Carrier.V2QParams
  from [GordieHowe.Configuration.CertifiedFrontWith]
  renaming forkIop → ringIop, forkIopSound → ringIopSound, forkTranscript → ringTranscript
  folding [ringStmtRel] {msgLen : ℕ} (G : Signer msgLen) =>
    (cp := certified) (src := source) (F := (frontend G))

/-- **The honest strategy's completeness errors are `0`.** -/
theorem honestStrategy_delta {msgLen : ℕ} (G : Signer msgLen) :
    ∑ k, (honestStrategy G).δ k = 0 :=
  sourceExec_δ (G := G) completionReady

/-- **An honest input's statement is an honest statement**: it passes the check and its program
statement is the input's. -/
theorem mem_ringHonestRel {msgLen : ℕ} {G : Signer msgLen} (y : RingIn G) :
    (y.x, y) ∈ ringHonestRel G (relH G program interp) :=
  ⟨y.ringOk_x, rfl⟩

/-! ## The configurations -/

/-- **`Falcon512.Ring.Carrier.V2QParams` as a configuration under spBCS** at the signer `G` of
`msgLen`-byte messages (module docstring, `Configuration.ofCertifiedWith`): the QROM parameter set
`ParamSet.qrom` (`48`-byte salts and the quantum query cap `2 ^ 100`). The converted ring
signature reads it at the ring message's signer, the ring-binding one at a signer of
`ringMsgLen`-byte messages. -/
noncomputable def configurationAt {msgLen : ℕ} (G : Signer msgLen) : Configuration :=
  .ofCertifiedWith certified source (frontend G) .qrom

/-- **The facts of `configurationAt G` with granted points** at messages of at most `2^19` bytes
(`Configuration.ofCertifiedWith_grantedFacts`): the frontend's (`frontendFacts`). -/
theorem configurationAt_facts {msgLen : ℕ} (G : Signer msgLen) (hmsg : msgLen ≤ 2 ^ 19) :
    (configurationAt G).GrantedFacts :=
  Configuration.ofCertifiedWith_grantedFacts certified source (frontendFacts G hmsg)
    (Nat.le_of_ble_eq_true rfl)

/-- **The sealed facts of `configurationAt G`** (`Configuration.ofCertifiedWith_sealedFacts`): the
program's figures are sealed. -/
theorem configurationAt_sealedFacts {msgLen : ℕ} (G : Signer msgLen) :
    (configurationAt G).SealedFacts :=
  Configuration.ofCertifiedWith_sealedFacts certified source (frontend G) .qrom _ rfl

/-- **The configuration at a signer of `32`-byte messages**: `configurationAt G`. -/
noncomputable abbrev configuration (G : Signer 32) : Configuration := configurationAt G

/-- **The facts of `configuration G`** (`configurationAt_facts` at `32 ≤ 2^19`). -/
theorem configurationFacts (G : Signer 32) : (configuration G).GrantedFacts :=
  configurationAt_facts G (by norm_num)

/-- **The sealed facts of `configuration G`.** -/
theorem configurationSealedFacts (G : Signer 32) : (configuration G).SealedFacts :=
  configurationAt_sealedFacts G

/-! The named objects of the sealed argument as named instances (`sealedSetting`,
`sealedExtractor`, `sealedVerifierQROM`, `sealedVerifierROM`, …), so the instances below read
them, and their code the configuration's own definitions, not the record. -/

instantiate_config GordieHowe.Falcon512.Ring.Carrier.V2QParams
  from [GordieHowe.Configuration.Sealed] {G : Signer 32}
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Ring.Carrier.V2QParams.Params.params
      Generated.Falcon512.Ring.Carrier.V2QParams.Program.program
      Generated.Falcon512.Ring.Carrier.V2QParams.interp) =>
    (R := configuration G) (F := configurationFacts G) (C := C) at proofSystem

instantiate_config GordieHowe.Falcon512.Ring.Carrier.V2QParams
  from [GordieHowe.Configuration.Common, GordieHowe.Configuration.ZeroKnowledgeQROM,
    GordieHowe.Configuration.AdaptiveCompleteness] folding [ringStmtRel] {G : Signer 32}
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Ring.Carrier.V2QParams.Params.params
      Generated.Falcon512.Ring.Carrier.V2QParams.Program.program
      Generated.Falcon512.Ring.Carrier.V2QParams.interp) =>
    (R := configuration G) (F := configurationFacts G) (C := C)
    (S := Configuration.Sealed.setting (configuration G) (configurationFacts G) C)
    (Pf := (Configuration.Common.argument
      (Configuration.Sealed.setting (configuration G) (configurationFacts G) C)).SealedProof)
    (E := Configuration.Sealed.extractor (configuration G) C)
    (knowledgeFacts := Configuration.KnowledgeFacts.sealed (configuration G) (configurationFacts G)
      (configurationSealedFacts G) C)
    (completenessFacts := Configuration.CompletenessFacts.sealed (configuration G)
      (configurationFacts G) (configurationSealedFacts G) C)
    (privacyFacts := Configuration.PrivacyFacts.sealed (configuration G) (configurationFacts G)
      (configurationSealedFacts G) C)
    (simExtractionFacts := Configuration.SimExtractionFacts.sealed (configuration G)
      (configurationFacts G) (configurationSealedFacts G) C) at proofSystem

end GordieHowe.Falcon512.Ring.Carrier.V2QParams
