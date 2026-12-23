-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.V2Params.Facts
public import GordieHowe.ProofSystem.Program.HonestReady
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2Params.Certified
public import GordieHoweCerts.Applications.MLDSA44.Emulated.V2Params.Relations
public import GordieHowe.ProofSystem.Program.Transcript.MergeSetting
public import GordieHowe.ProofSystem.Program.ForkJoinComap
public import GordieHowe.Applications.Configuration.Certified
public import GordieHowe.Applications.Configuration.CertifiedSealed
public import GordieHowe.Applications.Configuration.Sealed
public import GordieHoweCerts.Applications.MLDSA44.Emulated.V2Params.ProgramFacts
public import GordieHowe.ProofSystem.Program.EndToEnd

@[expose] public section

/-!
# GordieHowe: the statements of `MLDSA44.Emulated.V2Params` under spBCS

The emulated ML-DSA-44 proof of possession at the V2 parameters as a configuration under spBCS
(`GordieHowe/Applications/Configuration.lean`): the record `configuration` (the IOP with forked
domains, its transcript, `32`-byte Fiat–Shamir salts, the ML-DSA-44 proof-of-possession relation at
the key `keyWitRel` with the witness read at the key's statement values, the honest prover, the
honest strategy and the figures), its facts with granted points `configurationFacts`, its sealed
facts `configurationSealedFacts`, and the instances of the templates of the families `Common`,
`GordieHowe.Configuration.SimExtractionROM`, `GordieHowe.Configuration.ZeroKnowledgeROM`,
`GordieHowe.Configuration.AdaptiveCompleteness` and `GordieHowe.Configuration.PaperRelation` at the
configuration's sealed argument (`GordieHowe/Applications/Configuration/Sealed.lean`:
`KnowledgeFacts.sealed`, `CompletenessFacts.sealed`, `PrivacyFacts.sealed`,
`SimExtractionFacts.sealed`, `SimExtractionROMFacts.sealed`).

The configuration is `GordieHowe.Configuration.ofCertified` at the generated certified data
(`GordieHowe.Generated.MLDSA44.Emulated.V2Params.certified`), the source program's soundness at
SampleInBall's squared errors (`source`) and the frontend (`frontend`).

The figures: at most `1350` rounds, trees of at most `3285` leaves, `81` queried leaves, `3759`
verifier queries, round errors at most `122880 / 2^140`, summed round errors at most
`5819160 / 2^140`, `2701` digests per input, `6357` positions and `32`-byte digests; the loads are
checked with granted points (`GordieHowe.Configuration.GrantedFacts`), and the argument is sealed.

The honest strategy: `GordieHowe.RealizedProgram.HonestStrategy.ofCompletionReady` at the
execution of the source program (`GordieHowe.MLDSA44.Emulated.sourceExecution`), with no
completeness event (`δ = 0`), on the honest inputs `GordieHowe.MLDSA44.HonestInput`.

No statement has a compiler-trust hypothesis: the configuration's definitions are generic over the
program's proof systems (`ProofSystems`), and its statements are instantiated at `proofSystem`.
-/

namespace GordieHowe.MLDSA44.Emulated.V2Params

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
open GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Configuration
open Generated.MLDSA44.Emulated.V2Params.Program (program)
open Generated.MLDSA44.Emulated.V2Params (interp certified conditions)
open MLDSA44 (HonestInput)
open scoped NNReal ENNReal

/-! ## The frontend -/

/-- **The honest relation of `MLDSA44.Emulated.V2Params`**: the statement is the input's key's. -/
abbrev relH : Set (program.Valuation interp × HonestInput) :=
  Emulated.relH program RealizedProgram.gold2 RealizedProgram.gf128

/-- **The source program's execution of `MLDSA44.Emulated.V2Params`** at ready data of its honest
strategy. -/
noncomputable def sourceExec (R : certified.Ready) :
    program.SourceExecution interp relH :=
  Emulated.sourceExecution program RealizedProgram.gold2 RealizedProgram.gf128 R.facts.committed
    R.facts.boundNoCopy R.roles R.oneNodes
    conditions.model.bitNodes (conditions.noFieldForm rfl)

/-- The execution has no completeness event. -/
theorem sourceExec_δ (R : certified.Ready) : ∑ k, (sourceExec R).δ k = 0 := by
  rw [sourceExec, Emulated.sourceExecution_δ]
  simp

/-- **The statement's writes have at most `2^20` bytes.** -/
theorem stmtCodec_ser_le (x : KeyStmt) : (keyStmtCodec.ser x).length ≤ 2 ^ 20 := by
  change ((MLDSA44.PoP.StatementWrites.keyContext 0).pre x.1).length ≤ _
  rw [MLDSA44.PoP.StatementWrites.keyContext_pre_length]
  norm_num

/-- The label has at most `2^10` bytes. -/
theorem label_le : label.length ≤ 2 ^ 10 :=
  Nat.le_of_ble_eq_true rfl

/-- **The frontend of `MLDSA44.Emulated.V2Params`** (`Configuration.Frontend`): the statements
`KeyStmt` with the codec `keyStmtCodec`, read as their statement values (`stmtOf`), the relation
`keyWitRel`, the honest inputs `HonestInput` at `relH` with the execution `sourceExec`, and the
label `label`. -/
noncomputable def frontend :
    Configuration.Frontend certified source KeyStmt MLDSA44.VarWitness HonestInput where
  codec := keyStmtCodec
  stmtOf := stmtOf
  rel := keyWitRel
  witnessMap s w := w (stmtOf s)
  relH := relH
  exec := sourceExec
  stmtOfHonest := keyStmtOf
  label := label

/-- **The facts of `frontend`**: the statement's writes (`stmtCodec_ser_le`), the label
(`label_le`), the witness map, the execution (`sourceExec_δ`) and the honest inputs' statements. -/
theorem frontendFacts : frontend.Facts :=
  ⟨stmtCodec_ser_le, label_le, (fun _ _ h => mem_keyWitRel h), sourceExec_δ,
    fun y => stmtOf_eq (keyStmtOf y)⟩

instantiate_config GordieHowe.MLDSA44.Emulated.V2Params
  from [GordieHowe.Configuration.CertifiedHonest, GordieHowe.Configuration.CertifiedFront]
  folding [keyRel] (cp := certified) (src := source) (F := frontend)

open Generated.MLDSA44.Emulated.V2Params (data packingsOk checked) in
open RealizedProgram (figErrorSum) in
/-- **The summed round errors within `5819160 / 2^errorExp`**: the summed round errors rounded up
(`figErrorSum`) are the numeric calculation (`ProgramData.figErrorSum_eq_errorSumN`), within the
bound by `errorSumN_le`. -/
theorem errorSumOk :
    figErrorSum certified.ready certified.sourceErrors certified.figures.errorExp ≤ 5819160 :=
  (le_of_eq (ProgramData.figErrorSum_eq_errorSumN data packingsOk checked.figures
    conditions.toCoreConditions data.figs.errorExp)).trans errorSumN_le

/-! ## The configuration -/

/-- **`MLDSA44.Emulated.V2Params` as a configuration under spBCS** (module docstring,
`Configuration.ofCertified`): the ROM parameter set `ParamSet.rom` (`32`-byte salts and the quantum
query cap `2 ^ 40`). -/
noncomputable def configuration : Configuration :=
  .ofCertified certified source frontend .rom (errorSum := 5819160)

/-- **The facts of `configuration` with granted points** (`Configuration.ofCertified_grantedFacts`):
the frontend's (`frontendFacts`) and the summed round errors (`errorSumOk`). -/
theorem configurationFacts : configuration.GrantedFacts :=
  Configuration.ofCertified_grantedFacts certified source frontendFacts (Nat.le_of_ble_eq_true rfl)
    (hsum := Configuration.CertifiedFront.sumRoundError_le_of certified source frontend errorSumOk)
    (hsr := Nat.le_of_ble_eq_true rfl)

/-- **The sealed facts of `configuration`** (`Configuration.ofCertified_sealedFacts`): the program's
figures are sealed. -/
theorem configurationSealedFacts : configuration.SealedFacts :=
  Configuration.ofCertified_sealedFacts certified source frontend .rom 5819160 rfl

/-- **The honest inputs of the paper's relation** (`Configuration.HonestOf` at `keyWitRel`, the
paper's relation `MLDSA44.PoP.relUpTo 32` at the key): every pair has the honest input
`MLDSA44.HonestInput.ofRel` at its statement; no pair of the relation is excluded. -/
def honestOfRel : configuration.HonestOf where
  rel := keyWitRel
  rel_subset _ h := h
  honestOf x w hp := MLDSA44.HonestInput.ofRel x.1 w hp
  stmtOfHonest_honestOf _ _ _ := rfl

/-! The named objects of the sealed argument as named instances (`sealedSetting`,
`sealedExtractor`, `sealedVerifierQROM`, `sealedVerifierROM`, `sealedCoinLaw`, `sealedSimulator`,
`sealedSimulatorQROM`, `sealedHonestCoins`, `sealedHonestProof`, `sealedRejects`,
`sealedSimQueries`, `sealedSimExtractionErrorROM`, `sealedSimExtractionErrorROMAtFigures`,
`sealedExtractionErrorROM`), so the instances below read them, and their code the configuration's
own definitions, not the record. -/

instantiate_config GordieHowe.MLDSA44.Emulated.V2Params
  from [GordieHowe.Configuration.Sealed]
    (C : RealizedProgram.ProofSystem Generated.MLDSA44.Emulated.V2Params.Params.params
      Generated.MLDSA44.Emulated.V2Params.Program.program
      Generated.MLDSA44.Emulated.V2Params.interp) =>
    (R := configuration) (F := configurationFacts) (C := C) at proofSystem

instantiate_config GordieHowe.MLDSA44.Emulated.V2Params
  from [GordieHowe.Configuration.Common, GordieHowe.Configuration.SimExtractionROM,
    GordieHowe.Configuration.ZeroKnowledgeROM, GordieHowe.Configuration.AdaptiveCompleteness,
    GordieHowe.Configuration.PaperRelation] folding [keyRel]
    (C : RealizedProgram.ProofSystem Generated.MLDSA44.Emulated.V2Params.Params.params
      Generated.MLDSA44.Emulated.V2Params.Program.program
      Generated.MLDSA44.Emulated.V2Params.interp) =>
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

end GordieHowe.MLDSA44.Emulated.V2Params
