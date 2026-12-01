-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Emulated.QROMParams.GadgetFacts
public import GordieHoweCerts.Applications.Falcon512.Emulated.QROMParams.SourceRoleSemantics
public import GordieHowe.ProofSystem.Program.HonestReady
public import GordieHoweCerts.Generated.Falcon512.Emulated.QROMParams.Certified
public import GordieHoweCerts.Applications.Falcon512.Emulated.QROMParams.Relations
public import GordieHowe.ProofSystem.Program.Transcript.MergeSetting
public import GordieHowe.ProofSystem.Program.ForkJoinComap
public import GordieHowe.Applications.Configuration.Certified
public import GordieHowe.ProofSystem.Program.EndToEnd

@[expose] public section

/-!
# GordieHowe: the statements of `Falcon512.Emulated.QROMParams` under spBCS

The emulated Falcon-512 proof of possession at the QROM parameters as a configuration under spBCS
(`GordieHowe/Applications/Configuration.lean`): the record `configuration` (the IOP with forked domains
`forkIop`, its transcript `forkTranscript`, `48`-byte Fiat–Shamir salts, the Falcon-512
proof-of-possession relation at the key `keyWitRel` with the witness read at the key's statement
values, the honest prover, the honest strategy `honestStrategy`, and the figures), its facts
`configurationFacts`, and the instances of the templates of the families `Common`,
`GordieHowe.Configuration.ZeroKnowledgeQROM`, `GordieHowe.Configuration.AdaptiveCompleteness` and
`GordieHowe.Configuration.PaperRelation`.

The configuration is `GordieHowe.Configuration.ofCertified` at the generated certified data
(`GordieHowe.Generated.Falcon512.Emulated.QROMParams.certified`), the source program's soundness (`source`) and the
frontend (`frontend`): its IOP, transcript, honest strategy and honest relation are the instances
of the generic templates (`GordieHowe.Configuration.CertifiedSource`,
`GordieHowe.Configuration.CertifiedHonest`, `GordieHowe.Configuration.CertifiedFront`).

The figures: at most `2092` rounds, every round's load within `2^-2650`, trees of at most `4069`
leaves, `329` queried leaves, `8466` verifier queries (`2 · 2092 + 5 + 329 · 13`), round errors at
most `16484193 / 2^260`, `4188` digests per input (`2 · 2092 + 3 + 1`), the quantum query cap `2^100` and the classical query cap `2^64`, `7141` positions (`4069 + 3072`) and `48`-byte digests.

The honest strategy (`honestStrategy`):
`GordieHowe.RealizedProgram.HonestStrategy.ofCompletionReady` at the execution of the source
program (`sourceExecution`), with no completeness event (`δ = 0`), on the honest inputs
`Native.HonestIn` (a valid Falcon-512 honest input with a message of at most `32` bytes, at its
key).

No statement has a compiler-trust hypothesis: the configuration's definitions are generic over the
program's proof systems (`ProofSystems`), and its statements are instantiated at `proofSystem`,
whose sources enforce the circuits' entries and accept the honest inputs by the certificates
(`GordieHoweCerts/Applications/Falcon512/Emulated/QROMParams/Certified.lean`).
-/

namespace GordieHowe.Falcon512.Emulated.QROMParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Configuration
open Generated.Falcon512.Emulated.QROMParams.Program (program)
open Generated.Falcon512.Emulated.QROMParams (interp certified conditions)
open Generated.Falcon512.Emulated.QROMParams.Names (names)
open scoped NNReal ENNReal

/-! ## The frontend -/

/-- **The source program's execution of `Falcon512.Emulated.QROMParams`** at ready data of its honest strategy. -/
def sourceExec (R : certified.Ready) :
    program.SourceExecution interp (relH program RealizedProgram.gf256 RealizedProgram.gold4) :=
  let E := sourceExecution program RealizedProgram.gf256 RealizedProgram.gold4 _
    conditions.wellFormed conditions.model.registered
    conditions.model.lawful R.facts.committed R.facts.boundNoCopy
    R.roles R.oneNodes conditions.model.bitNodes
    (conditions.noFieldForm rfl)
  E.withValues
    (fun i => (honestSourceValues program RealizedProgram.gf256 RealizedProgram.gold4 i).valuation
      (I := interp) (program := program)
      Generated.Falcon512.Emulated.QROMParams.SourceRoles.classifier)
    R.facts.committed.sourceValid R.facts.committed.srcNoMessage
    (fun x i _ c => RealizedProgram.agreeOnSourceVals_execEnv_of_values x _ _ (E.late i c) c
      fun _v hs _j hc => (role_source_coordinates
        (honestSourceValues_spec program RealizedProgram.gf256 RealizedProgram.gold4 i) x c hs hc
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

/-- **The frontend of `Falcon512.Emulated.QROMParams`** (`Configuration.Frontend`): the statements `PublicKey` with the codec
`falconKeyCodec`, read as their statement values (`stmtOf`), the relation `keyWitRel`, the honest
inputs `Native.HonestIn` at `relH program RealizedProgram.gf256 RealizedProgram.gold4` with the execution `sourceExec`, and the label `label`. -/
def frontend :
    Configuration.Frontend certified source PublicKey VarWitness Native.HonestIn where
  codec := falconKeyCodec
  stmtOf := stmtOf
  rel := keyWitRel
  witnessMap s w := w (stmtOf s)
  relH := relH program RealizedProgram.gf256 RealizedProgram.gold4
  exec := sourceExec
  stmtOfHonest y := y.y.pk
  label := label

/-- **The facts of `frontend`**: the statement's writes (`stmtCodec_ser_le`), the label
(`label_le`), the witness map, the execution (`sourceExec_δ`) and the honest inputs' statements. -/
theorem frontendFacts : frontend.Facts :=
  ⟨stmtCodec_ser_le, label_le, (fun _ _ h => mem_keyWitRel h), sourceExec_δ,
    fun _ => rfl⟩

instantiate_config GordieHowe.Falcon512.Emulated.QROMParams
  from [GordieHowe.Configuration.CertifiedHonest, GordieHowe.Configuration.CertifiedFront]
  folding [keyRel] (cp := certified) (src := source) (F := frontend)

/-! ## The configuration -/

/-- **`Falcon512.Emulated.QROMParams` as a configuration under spBCS** (module docstring,
`Configuration.ofCertified`): the QROM parameter set `ParamSet.qrom` (`48`-byte salts and the quantum query cap `2 ^ 100`). -/
noncomputable def configuration : Configuration :=
  .ofCertified certified source frontend .qrom

/-- **The facts of `configuration`** (`Configuration.ofCertified_facts`): the frontend's
(`frontendFacts`) and the generated loads' check (`GordieHowe.RuntimeInputs.FiguresFacts.loads`). -/
theorem configurationFacts : configuration.Facts :=
  Configuration.ofCertified_facts certified source frontendFacts (Nat.le_of_ble_eq_true rfl)
    (conditions.fullFacts.figures.loads rfl)

/-- **The honest inputs of the supported pairs of the paper's relation**
(`Configuration.HonestOf` at `Falcon512.Native.keySupportedRel`: the pairs of `keyWitRel` whose
`HashToPoint` succeeds within the H circuit's `717` samples, `Falcon512.PoP.relSupported`): every
such pair has the honest input `Native.HonestIn.ofRel` at its key. -/
def honestOfRel : configuration.HonestOf where
  rel := Native.keySupportedRel
  rel_subset _ h := h.1
  honestOf x w hp := Native.HonestIn.ofRel x w hp
  stmtOfHonest_honestOf _ _ _ := rfl

instantiate_config GordieHowe.Falcon512.Emulated.QROMParams
  from [GordieHowe.Configuration.Common, GordieHowe.Configuration.SimExtractionROM,
    GordieHowe.Configuration.ZeroKnowledgeQROM,
    GordieHowe.Configuration.AdaptiveCompleteness,
    GordieHowe.Configuration.PaperRelation] folding [keyRel]
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Emulated.QROMParams.Params.params
      Generated.Falcon512.Emulated.QROMParams.Program.program
      Generated.Falcon512.Emulated.QROMParams.interp) =>
    (R := configuration) (F := configurationFacts) (B := honestOfRel) (C := C)
    (S := Configuration.Common.setting configuration configurationFacts C)
    (Pf := (Configuration.Common.argument
      (Configuration.Common.setting configuration configurationFacts C)).NIProof)
    (E := Configuration.Common.extractor configuration configurationFacts C)
    (knowledgeFacts :=
      Configuration.KnowledgeFacts.published configuration configurationFacts C rfl)
    (completenessFacts :=
      Configuration.CompletenessFacts.published configuration configurationFacts C rfl)
    (privacyFacts :=
      Configuration.PrivacyFacts.published configuration configurationFacts C rfl)
    (simExtractionFacts :=
      Configuration.SimExtractionFacts.published configuration configurationFacts C rfl)
    (simExtractionROMFacts :=
      Configuration.SimExtractionROMFacts.published configuration configurationFacts C rfl)
    at proofSystem

end GordieHowe.Falcon512.Emulated.QROMParams
