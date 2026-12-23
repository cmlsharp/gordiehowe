-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Emulated.V2Params.GadgetFacts
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2Params.SourceRoleSemantics
public import GordieHowe.ProofSystem.Program.HonestReady
public import GordieHoweCerts.Generated.Falcon512.Emulated.V2Params.Certified
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2Params.Relations
public import GordieHowe.ProofSystem.Program.Transcript.MergeSetting
public import GordieHowe.ProofSystem.Program.ForkJoinComap
public import GordieHowe.Applications.Configuration.Certified
public import GordieHowe.Applications.Configuration.CertifiedSealed
public import GordieHowe.Applications.Configuration.Sealed
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2Params.ProgramFacts
public import GordieHowe.ProofSystem.Program.EndToEnd

@[expose] public section

/-!
# GordieHowe: the statements of `Falcon512.Emulated.V2Params` under spBCS

The emulated Falcon-512 proof of possession at the V2 parameters as a configuration
under spBCS (`GordieHowe/Applications/Configuration.lean`): the record `configuration` (the IOP
with forked domains, its transcript, `32`-byte Fiat–Shamir salts, the Falcon-512
proof-of-possession relation at the key `keyWitRel` with the witness read at the key's statement
values, the honest prover, the honest strategy and the figures), its facts with granted points
`configurationFacts`, its sealed facts `configurationSealedFacts`, and the instances of the
templates of the families `Common`, `GordieHowe.Configuration.SimExtractionROM`,
`GordieHowe.Configuration.ZeroKnowledgeROM`, `GordieHowe.Configuration.AdaptiveCompleteness` and
`GordieHowe.Configuration.PaperRelation` at the configuration's sealed argument
(`GordieHowe/Applications/Configuration/Sealed.lean`: `KnowledgeFacts.sealed`,
`CompletenessFacts.sealed`, `PrivacyFacts.sealed`, `SimExtractionFacts.sealed`,
`SimExtractionROMFacts.sealed`).

The configuration is `GordieHowe.Configuration.ofCertified` at the generated certified data
(`GordieHowe.Generated.Falcon512.Emulated.V2Params.certified`), the source program's soundness at
the selection's squared error (`source`) and the frontend (`frontend`).

The figures: at most `1233` rounds, trees of at most `3710` leaves, `81` queried leaves, `3526`
verifier queries, round errors at most `122880 / 2^140`, summed round errors at most
`errorSumBound / 2^140`, `2468` digests per input, `6782` positions and `32`-byte digests; the
loads are checked with granted points (`GordieHowe.Configuration.GrantedFacts`), and the argument
is sealed.

The honest strategy: `GordieHowe.RealizedProgram.HonestStrategy.ofCompletionReady` at the
execution of the source program (`sourceExecution`), with no completeness event (`δ = 0`), on the
honest inputs `Native.HonestIn` (a valid Falcon-512 honest input with a message of at most `32`
bytes, at its key).

No statement has a compiler-trust hypothesis: the configuration's definitions are generic over the
program's proof systems (`ProofSystems`), and its statements are instantiated at `proofSystem`.
-/

namespace GordieHowe.Falcon512.Emulated.V2Params

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
  GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Configuration
open Generated.Falcon512.Emulated.V2Params.Program (program)
open Generated.Falcon512.Emulated.V2Params (interp certified conditions)
open Generated.Falcon512.Emulated.V2Params.Names (names)
open scoped NNReal ENNReal

/-! ## The frontend -/

/-- **The source program's execution of `Falcon512.Emulated.V2Params`** at ready data of its honest
strategy. -/
def sourceExec (R : certified.Ready) :
    program.SourceExecution interp (relH program RealizedProgram.gf128 RealizedProgram.gold2) :=
  let E := sourceExecution program RealizedProgram.gf128 RealizedProgram.gold2 _
    conditions.wellFormed conditions.model.registered
    conditions.model.lawful R.facts.committed R.facts.boundNoCopy
    R.roles R.oneNodes conditions.model.bitNodes
    (conditions.noFieldForm rfl)
  E.withValues
    (fun i => (honestSourceValues program RealizedProgram.gf128 RealizedProgram.gold2 i).valuation
      (I := interp) (program := program)
      Generated.Falcon512.Emulated.V2Params.SourceRoles.classifier)
    R.facts.committed.sourceValid R.facts.committed.srcNoMessage
    (fun x i _ c => RealizedProgram.agreeOnSourceVals_execEnv_of_values x _ _ (E.late i c) c
      fun _v hs _j hc => (role_source_coordinates
        (honestSourceValues_spec program RealizedProgram.gf128 RealizedProgram.gold2 i) x c hs hc
          R.facts.committed.srcNoPadCopy).symm)
    (fun _ _ _ _ _ => RealizedProgram.packFreeAt_of_noGamma R.roles.noGamma _)

/-- The execution has no completeness event. -/
theorem sourceExec_δ (R : certified.Ready) : ∑ k, (sourceExec R).δ k = 0 := by
  rw [sourceExec, RealizedProgram.SourceExecution.withValues_δ, sourceExecution_δ]
  simp

/-- **The statement's writes have at most `2^20` bytes.** -/
theorem stmtCodec_ser_le (pk : PublicKey) : (falconKeyCodec.ser pk).length ≤ 2 ^ 20 := by
  change (falconKeyWrites pk).length ≤ _
  rw [falconKeyWrites_length]
  norm_num

/-- The label has at most `2^10` bytes. -/
theorem label_le : label.length ≤ 2 ^ 10 :=
  Nat.le_of_ble_eq_true rfl

/-- **The frontend of `Falcon512.Emulated.V2Params`** (`Configuration.Frontend`): the statements
`PublicKey` with the codec `falconKeyCodec`, read as their statement values (`stmtOf`), the relation
`keyWitRel`, the honest inputs `Native.HonestIn` at
`relH program RealizedProgram.gf128 RealizedProgram.gold2` with the execution `sourceExec`, and the
label `label`. -/
def frontend :
    Configuration.Frontend certified source PublicKey VarWitness Native.HonestIn where
  codec := falconKeyCodec
  stmtOf := stmtOf
  rel := keyWitRel
  witnessMap s w := w (stmtOf s)
  relH := relH program RealizedProgram.gf128 RealizedProgram.gold2
  exec := sourceExec
  stmtOfHonest y := y.y.pk
  label := label

/-- **The facts of `frontend`**: the statement's writes (`stmtCodec_ser_le`), the label
(`label_le`), the witness map, the execution (`sourceExec_δ`) and the honest inputs' statements. -/
theorem frontendFacts : frontend.Facts :=
  ⟨stmtCodec_ser_le, label_le, (fun _ _ h => mem_keyWitRel h), sourceExec_δ,
    fun _ => rfl⟩

instantiate_config GordieHowe.Falcon512.Emulated.V2Params
  from [GordieHowe.Configuration.CertifiedHonest, GordieHowe.Configuration.CertifiedFront]
  folding [keyRel] (cp := certified) (src := source) (F := frontend)

open Generated.Falcon512.Emulated.V2Params (data packingsOk checked) in
open RealizedProgram (figErrorSum) in
/-- **The summed round errors within `errorSumBound / 2^errorExp`**: the summed round errors
rounded up (`figErrorSum`) are the numeric calculation (`ProgramData.figErrorSum_eq_errorSumN`),
within the bound by `errorSumN_le`. -/
theorem errorSumOk :
    figErrorSum certified.ready certified.sourceErrors certified.figures.errorExp ≤
      errorSumBound :=
  (le_of_eq (ProgramData.figErrorSum_eq_errorSumN data packingsOk checked.figures
    conditions.toCoreConditions data.figs.errorExp)).trans errorSumN_le

/-! ## The configuration -/

/-- **`Falcon512.Emulated.V2Params` as a configuration under spBCS** (module docstring,
`Configuration.ofCertified`): the ROM parameter set `ParamSet.rom` (`32`-byte salts and the
quantum query cap `2 ^ 40`). -/
noncomputable def configuration : Configuration :=
  .ofCertified certified source frontend .rom (errorSum := errorSumBound)

/-- **The facts of `configuration` with granted points** (`Configuration.ofCertified_grantedFacts`):
the frontend's (`frontendFacts`) and the summed round errors (`errorSumOk`). -/
theorem configurationFacts : configuration.GrantedFacts :=
  Configuration.ofCertified_grantedFacts certified source frontendFacts (Nat.le_of_ble_eq_true rfl)
    (hsum := Configuration.CertifiedFront.sumRoundError_le_of certified source frontend errorSumOk)
    (hsr := Nat.le_of_ble_eq_true rfl)

/-- **The sealed facts of `configuration`** (`Configuration.ofCertified_sealedFacts`): the program's
figures are sealed. -/
theorem configurationSealedFacts : configuration.SealedFacts :=
  Configuration.ofCertified_sealedFacts certified source frontend .rom errorSumBound rfl

/-- **The honest inputs of the supported pairs of the paper's relation**
(`Configuration.HonestOf` at `Falcon512.Native.keySupportedRel`: the pairs of `keyWitRel` whose
`HashToPoint` succeeds within the H circuit's `717` samples, `Falcon512.PoP.relSupported`): every
such pair has the honest input `Native.HonestIn.ofRel` at its key. -/
def honestOfRel : configuration.HonestOf where
  rel := Native.keySupportedRel
  rel_subset _ h := h.1
  honestOf x w hp := Native.HonestIn.ofRel x w hp
  stmtOfHonest_honestOf _ _ _ := rfl

/-! The sealed setting, extractor and verifiers as named instances (`sealedSetting`,
`sealedExtractor`, `sealedVerifierQROM`, `sealedVerifierROM`), so the instances below read them,
and their code the configuration's own definitions, not the record. -/

instantiate_config GordieHowe.Falcon512.Emulated.V2Params
  from [GordieHowe.Configuration.Sealed]
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Emulated.V2Params.Params.params
      Generated.Falcon512.Emulated.V2Params.Program.program
      Generated.Falcon512.Emulated.V2Params.interp) =>
    (R := configuration) (F := configurationFacts) (C := C) at proofSystem

instantiate_config GordieHowe.Falcon512.Emulated.V2Params
  from [GordieHowe.Configuration.Common, GordieHowe.Configuration.SimExtractionROM,
    GordieHowe.Configuration.ZeroKnowledgeROM, GordieHowe.Configuration.AdaptiveCompleteness,
    GordieHowe.Configuration.PaperRelation] folding [keyRel]
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Emulated.V2Params.Params.params
      Generated.Falcon512.Emulated.V2Params.Program.program
      Generated.Falcon512.Emulated.V2Params.interp) =>
    (R := configuration) (F := configurationFacts) (B := honestOfRel) (C := C)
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
      configurationSealedFacts C)
    (simExtractionROMFacts := Configuration.SimExtractionROMFacts.sealed configuration
      configurationFacts configurationSealedFacts C) at proofSystem

/-! ## The headlines

Knowledge soundness in the ROM, completeness, everlasting zero knowledge in the ROM, unconditional
witness indistinguishability and weak online simulation extractability in the ROM (at the
configuration's own error and at its figures), at the configuration's sealed argument.

The family `Common` is instantiated whole, so this file also has the instances of its unsealed
objects `simulator`, `simQueries`, `simExtractionErrorROM` and `simExtractionErrorROMAtFigures`.
No statement here reads them: the sealed statements read `sealedSimulator`, `sealedSimQueries`,
`sealedSimExtractionErrorROM` and `sealedSimExtractionErrorROMAtFigures`.
The zero-knowledge and the simulation-extraction statements name the same simulator,
`sealedSimulator`, as at an unsealed configuration. -/

attribute [headline]
  knowledge_soundness_rom_at
  completeness
  everlasting_zero_knowledge_rom
  unconditional_witness_indistinguishability
  weak_online_simulation_extractability_rom
  weak_online_simulation_extractability_rom_at_figures

end GordieHowe.Falcon512.Emulated.V2Params
