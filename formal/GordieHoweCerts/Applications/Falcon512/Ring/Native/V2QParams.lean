-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Ring.Native.V2QParams.SourceRoleSemantics
public import GordieHowe.ProofSystem.Program.HonestReady
public import GordieHoweCerts.Generated.Falcon512.Ring.Native.V2QParams.Certified
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.V2QParams.Relations
public import GordieHowe.ProofSystem.Program.Transcript.MergeSetting
public import GordieHowe.ProofSystem.Program.ForkJoinComap
public import GordieHowe.Applications.Configuration.Certified
public import GordieHowe.Applications.Configuration.CertifiedSealed
public import GordieHowe.Applications.Configuration.Sealed
public import GordieHowe.Applications.Configuration.RingArgument
public import GordieHowe.ProofSystem.Program.EndToEnd

@[expose] public section

/-!
# GordieHowe: the statements of `Falcon512.Ring.Native.V2QParams` under spBCS

The native Falcon ring at the V2Q parameters as configurations under spBCS
(`GordieHowe/Applications/Configuration.lean`), at every signer `G : Signer msgLen`:
`configurationAt G` (the IOP with forked domains `ringIop msgLen G`, its transcript
`ringTranscript msgLen G`, `48`-byte Fiat–Shamir salts, the ring signature relation
`FalconRing.ringRel64 G` with the witness read at the statement's program statement and the
signature encoded with the statement's salt, the honest prover, the honest strategy
`honestStrategy G`, and the figures), its facts with granted points at messages of at most
`2^19` bytes (`configurationAt_facts`) and its sealed facts (`configurationAt_sealedFacts`), with
the instances of the templates of the families `Sealed`, `Common`,
`GordieHowe.Configuration.ZeroKnowledgeQROM`, `GordieHowe.Configuration.AdaptiveCompleteness` and
`GordieHowe.Configuration.RingArgument` at its sealed argument, each abstracted over `G` and the
message-length bound. The ring signatures are in
`GordieHoweCerts/Applications/Falcon512/Ring/Native/V2QParams/RingScheme.lean` and
`RingForger.lean`, at the configurations' sealed arguments.

The configurations are `GordieHowe.Configuration.ofCertifiedWith` at the generated certified data
(`GordieHowe.Generated.Falcon512.Ring.Native.V2QParams.certified`), the source program's soundness
(`source`) and the frontend (`frontend`).

The figures (`GordieHowe.Generated.Falcon512.Ring.Native.V2QParams.figures`): at most `612` rounds,
trees of at most `3354` leaves, `63` queried leaves, `2047` verifier queries, round errors at most
`40 / 2^260`, `615` digests per input, `3354` positions and `48`-byte digests; the loads are
checked with granted points, and the argument is sealed.

The honest strategy (`honestStrategy`): `GordieHowe.RealizedProgram.HonestStrategy.ofCompletionReady`
at the native Falcon rings' execution of the source program (`GordieHowe.Falcon512.Ring.sourceExecution`:
the honest values of a ring statement and a witness of the ring relation), with no completeness
event (`δ = 0`), on the pairs of the ring relation (`GordieHowe.Falcon512.Ring.RingIn`), at their
statements; the realization's facts come from the checks (`completionReady`).

Circuit enforcement and honest-input acceptance are established by the generated certificates.
-/

namespace GordieHowe.Falcon512.Ring.Native.V2QParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking GordieHowe.SPBCS
  GordieHowe.QROM SPBCS.Configurations GordieHowe.Ring GordieHowe.Configuration
open Generated.Falcon512.Ring.Native.V2QParams.Program (program)
open Generated.Falcon512.Ring.Native.V2QParams (interp certified)
open Generated.Falcon512.Ring.Native.V2QParams (conditions)
open Native (CoreWit scheme)
open Ring (RingIn relH)
open scoped NNReal ENNReal

/-! ## The frontend -/

/-- **The source program's execution of `Falcon512.Ring.Native.V2QParams`** at ready data of its
honest strategy. -/
noncomputable def sourceExec {msgLen : ℕ} {G : Signer msgLen} (R : certified.Ready) :
    program.SourceExecution interp (relH G program interp) :=
  let E := Ring.sourceExecution program interp _ conditions.model.registered conditions.model.lawful
    R.facts.committed R.facts.boundNoCopy R.roles
    R.oneNodes conditions.model.bitNodes
      (Generated.Falcon512.Ring.Native.V2QParams.conditions.noFieldForm rfl)
  let val := fun y : Ring.RingIn G =>
    (⟨Ring.specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd,
      y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation
        (program := program) Generated.Falcon512.Ring.Native.V2QParams.SourceRoles.classifier
  E.withValues val
    R.facts.committed.sourceValid R.facts.committed.srcNoMessage
    (fun x y _ c => RealizedProgram.agreeOnSourceVals_execEnv_of_values x _ _ (E.late y c) c
      fun _v hs _j hc => (role_source_coordinates y hs hc R.facts.committed.srcNoPadCopy).symm)
    (fun _ _ _ _ _ => RealizedProgram.packFreeAt_of_noGamma R.roles.noGamma _)

/-- **The execution has no completeness event.** -/
theorem sourceExec_δ {msgLen : ℕ} {G : Signer msgLen} (R : certified.Ready) :
    ∑ k, (sourceExec (G := G) R).δ k = 0 := by
  rw [sourceExec, RealizedProgram.SourceExecution.withValues_δ, Ring.sourceExecution_δ (I := interp)]
  simp

/-- **The ring statement's writes have at most `2^20` bytes** at messages of at most `2^19` bytes
(`Native.length_ser_stmtCodecN_le`). -/
theorem stmtCodec_ser_le {msgLen : ℕ} {G : Signer msgLen} (hmsg : msgLen ≤ 2 ^ 19)
    (x : Ring.RStmt G) : ((Native.stmtCodecN G 64).ser x).length ≤ 2 ^ 20 :=
  (Native.length_ser_stmtCodecN_le x).trans (by omega)

/-- The label has at most `2^10` bytes. -/
theorem label_le : Native.label.length ≤ 2 ^ 10 :=
  Nat.le_of_ble_eq_true rfl

/-- **The frontend of `Falcon512.Ring.Native.V2QParams`** at the signer `G`
(`Configuration.FrontendWith`): the ring statements (`Ring.RStmt G`, `Native.stmtCodecN G 64`) read
as their program statements (`Ring.stmtOf`) and checked (`Ring.ringOk`), the ring relation
(`Ring.ringRel64 G`) at the extracted signature with the statement's salt, the honest inputs
(`RingIn G` at their ring statements) with the execution `sourceExec`, and the label
`Native.label`. -/
noncomputable def frontend {msgLen : ℕ} (G : Signer msgLen) :
    Configuration.FrontendWith certified source (Ring.RStmt G) (RingWit (scheme G)) (RingIn G) where
  codec := Native.stmtCodecN G 64
  stmtOf := Ring.stmtOf
  rel := Ring.ringRel64 G
  witnessMap x w := (w (Ring.stmtOf x)).withSalt (G := G) x.pub
  relH := relH G program interp
  exec := sourceExec
  stmtOfHonest y := y.x
  label := Native.label
  ok := Ring.ringOk

/-- **The facts of `frontend`** at messages of at most `2^19` bytes: the ring statement's writes
(`stmtCodec_ser_le`), the label (`label_le`), the witness map (`mem_ringRel64`), the execution
(`sourceExec_δ`) and the honest inputs' statements (`RingIn.ringOk_x`). -/
theorem frontendFacts {msgLen : ℕ} {G : Signer msgLen} (hmsg : msgLen ≤ 2 ^ 19) :
    (frontend G).Facts :=
  ⟨stmtCodec_ser_le hmsg, label_le, fun _ _ h => mem_ringRel64 h, sourceExec_δ,
    fun y => ⟨y.ringOk_x, rfl⟩⟩

instantiate_config GordieHowe.Falcon512.Ring.Native.V2QParams
  from [GordieHowe.Configuration.CertifiedHonest] {msgLen : ℕ} (G : Signer msgLen) =>
    (cp := certified) (src := source) (F := (frontend G).toFrontend)

instantiate_config GordieHowe.Falcon512.Ring.Native.V2QParams
  from [GordieHowe.Configuration.CertifiedFrontWith]
  renaming forkIop → ringIop, forkIopSound → ringIopSound, forkTranscript → ringTranscript
  folding [ringStmtRel] {msgLen : ℕ} (G : Signer msgLen) =>
    (cp := certified) (src := source) (F := (frontend G))

/-- **The honest strategy's completeness errors are `0`.** -/
theorem honestStrategy_delta {msgLen : ℕ} {G : Signer msgLen} :
    ∑ k, (honestStrategy G).δ k = 0 :=
  sourceExec_δ (G := G) completionReady

/-! ## The configurations -/

/-- **`Falcon512.Ring.Native.V2QParams` as a configuration under spBCS** at the signer `G` (module
docstring, `Configuration.ofCertifiedWith`): the QROM parameter set `ParamSet.qrom` (`48`-byte salts
and the quantum query cap `2 ^ 100`). The converted ring signature reads it at a signer of every
message length, the ring-binding one at a signer of `ringMsgLen`-byte messages. -/
noncomputable def configurationAt {msgLen : ℕ} (G : Signer msgLen) : Configuration :=
  .ofCertifiedWith certified source (frontend G) .qrom

/-- **The facts of `configurationAt G` with granted points** at messages of at most `2^19` bytes
(`Configuration.ofCertifiedWith_grantedFacts`): the frontend's (`frontendFacts`). -/
theorem configurationAt_facts {msgLen : ℕ} {G : Signer msgLen} (hmsg : msgLen ≤ 2 ^ 19) :
    (configurationAt G).GrantedFacts :=
  Configuration.ofCertifiedWith_grantedFacts certified source (frontendFacts hmsg)
    (Nat.le_of_ble_eq_true rfl)

/-- **The sealed facts of `configurationAt G`** (`Configuration.ofCertifiedWith_sealedFacts`): the
program's figures are sealed. -/
theorem configurationAt_sealedFacts {msgLen : ℕ} (G : Signer msgLen) :
    (configurationAt G).SealedFacts :=
  Configuration.ofCertifiedWith_sealedFacts certified source (frontend G) .qrom _ rfl

/-- **The equality of the statements of `configurationAt G`, decided computably**: the ring
statements' (`Ring.RStmt G`); the extractors of the sealed argument read it. -/
instance (priority := high) configurationAt_decEq {msgLen : ℕ} (G : Signer msgLen) :
    DecidableEq (configurationAt G).Stmt :=
  inferInstanceAs (DecidableEq (Ring.RStmt G))

/-! The named objects of the sealed argument as named instances (`sealedSetting`,
`sealedExtractor`, `sealedVerifierQROM`, `sealedVerifierROM`, …) and the properties of the sealed
argument (`ringArgumentFacts`), so the instances below and the extractors and simulators of the
ring signatures read them, and their code the configuration's own definitions, not the record. -/

instantiate_config GordieHowe.Falcon512.Ring.Native.V2QParams
  from [GordieHowe.Configuration.Sealed] {msgLen : ℕ} (G : Signer msgLen)
    (hmsg : msgLen ≤ 2 ^ 19)
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Ring.Native.V2QParams.Params.params
      Generated.Falcon512.Ring.Native.V2QParams.Program.program
      Generated.Falcon512.Ring.Native.V2QParams.interp) =>
    (R := configurationAt G) (F := configurationAt_facts hmsg) (C := C) at proofSystem

instantiate_config GordieHowe.Falcon512.Ring.Native.V2QParams
  from [GordieHowe.Configuration.Common, GordieHowe.Configuration.ZeroKnowledgeQROM,
    GordieHowe.Configuration.AdaptiveCompleteness] folding [ringStmtRel] {msgLen : ℕ}
    (G : Signer msgLen) (hmsg : msgLen ≤ 2 ^ 19)
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Ring.Native.V2QParams.Params.params
      Generated.Falcon512.Ring.Native.V2QParams.Program.program
      Generated.Falcon512.Ring.Native.V2QParams.interp) =>
    (R := configurationAt G) (F := configurationAt_facts hmsg) (C := C)
    (S := Configuration.Sealed.setting (configurationAt G) (configurationAt_facts hmsg) C)
    (Pf := (Configuration.Common.argument
      (Configuration.Sealed.setting (configurationAt G) (configurationAt_facts hmsg) C)).SealedProof)
    (E := Configuration.Sealed.extractor (configurationAt G) C)
    (knowledgeFacts := Configuration.KnowledgeFacts.sealed (configurationAt G)
      (configurationAt_facts hmsg) (configurationAt_sealedFacts G) C)
    (completenessFacts := Configuration.CompletenessFacts.sealed (configurationAt G)
      (configurationAt_facts hmsg) (configurationAt_sealedFacts G) C)
    (privacyFacts := Configuration.PrivacyFacts.sealed (configurationAt G)
      (configurationAt_facts hmsg) (configurationAt_sealedFacts G) C)
    (simExtractionFacts := Configuration.SimExtractionFacts.sealed (configurationAt G)
      (configurationAt_facts hmsg) (configurationAt_sealedFacts G) C) at proofSystem

instantiate_config GordieHowe.Falcon512.Ring.Native.V2QParams
  from [GordieHowe.Configuration.RingArgument] {msgLen : ℕ} (G : Signer msgLen)
    (hmsg : msgLen ≤ 2 ^ 19)
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Ring.Native.V2QParams.Params.params
      Generated.Falcon512.Ring.Native.V2QParams.Program.program
      Generated.Falcon512.Ring.Native.V2QParams.interp) =>
    (R := configurationAt G) (F := configurationAt_facts hmsg)
    (SF := configurationAt_sealedFacts G) (C := C)

end GordieHowe.Falcon512.Ring.Native.V2QParams
