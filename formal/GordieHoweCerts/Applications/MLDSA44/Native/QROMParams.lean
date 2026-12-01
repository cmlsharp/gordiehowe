-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.Facts
public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.SourceRoleSemantics
public import GordieHowe.ProofSystem.Program.HonestReady
public import GordieHoweCerts.Generated.MLDSA44.Native.QROMParams.Certified
public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.Relations
public import GordieHowe.ProofSystem.Program.Transcript.MergeSetting
public import GordieHowe.ProofSystem.Program.ForkJoinComap
public import GordieHowe.Applications.Configuration.Certified
public import GordieHowe.ProofSystem.Program.EndToEnd

@[expose] public section

/-!
# GordieHowe: the statements of `MLDSA44.Native.QROMParams` under spBCS

The native ML-DSA-44 proof of possession at the QROM parameters as a configuration under spBCS
(`GordieHowe/Applications/Configuration.lean`): the record `configuration` (the IOP with forked domains
`forkIop`, its transcript `forkTranscript`, `48`-byte Fiat–Shamir salts, the ML-DSA-44
proof-of-possession relation at the key `keyWitRel` with the witness read at the key's statement
values, the honest prover, the honest strategy `honestStrategy`, and the figures), its facts
`configurationFacts`, and the instances of the templates of the families `Common`, `GordieHowe.Configuration.ZeroKnowledgeQROM`,
`GordieHowe.Configuration.AdaptiveCompleteness` and `GordieHowe.Configuration.PaperRelation`.

The configuration is `GordieHowe.Configuration.ofCertified` at the generated certified data
(`GordieHowe.Generated.MLDSA44.Native.QROMParams.certified`), the source program's soundness (`source`) and the
frontend (`frontend`): its IOP, transcript, honest strategy and honest relation are the instances
of the generic templates (`GordieHowe.Configuration.CertifiedSource`,
`GordieHowe.Configuration.CertifiedHonest`, `GordieHowe.Configuration.CertifiedFront`).

The figures: at most `2269` rounds, every round's load within `2^-990`, trees of at most `4069`
leaves, `272` queried leaves, `8078` verifier queries (`2 · 2269 + 4 + 272 · 13`), round errors at
most `13358901 / 2^260`, `4541` digests per input (`2 · 2269 + 2 + 1`), the quantum query cap `2^100` and the classical query cap `2^64`, `7568` positions (`3499 + 4069`) and `48`-byte digests.

The honest strategy (`honestStrategy`): `GordieHowe.RealizedProgram.HonestStrategy.ofCompletionReady` at the execution of the
source program (`GordieHowe.MLDSA44.Native.sourceExecution`, at the facts of the program at the QROM parameters), with no completeness
event (`δ = 0`), on the honest inputs `GordieHowe.MLDSA44.HonestInput` (a valid ML-DSA-44 honest input
with a message of at most `32` bytes, at its key); the realization's facts come from the checks
(`completionReady`).

No statement has a compiler-trust hypothesis: the configuration's definitions are generic over the
program's proof systems (`ProofSystems`), and its statements are instantiated at `proofSystem`,
whose sources enforce the circuits' entries and accept the honest inputs by the certificates
(`GordieHoweCerts/Applications/MLDSA44/Native/QROMParams/Certified.lean`).
-/

namespace GordieHowe.MLDSA44.Native.QROMParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Configuration
open Generated.MLDSA44.Native.QROMParams.Program (program)
open Generated.MLDSA44.Native.QROMParams (interp certified conditions)
open RealizedProgram (fq11)
open MLDSA44 (HonestInput)
open scoped NNReal ENNReal

/-! ## The frontend -/

open RealizedProgram GordieHowe.Keccak GordieHowe.KeccakTrace

/-- **The statement of an honest input**: its key and context, whose `ExpandA` finishes within the
byte budget since its signature verifies. -/
def keyStmtOf (i : MLDSA44.HonestInput) : KeyStmt :=
  ⟨i.y.pk, i.valid.verify.expandA⟩

/-- **The source program's execution of `MLDSA44.Native.QROMParams`** at ready data of its honest strategy. -/
noncomputable def sourceExec (R : certified.Ready) :
    program.SourceExecution interp (Native.relH program fq11 RealizedProgram.gf256) :=
  let E := Native.sourceExecution program RealizedProgram.fq11 RealizedProgram.gf256 R.facts.committed
    R.facts.boundNoCopy R.roles R.oneNodes conditions.model.bitNodes (conditions.noFieldForm rfl)
  let val := fun i : MLDSA44.HonestInput =>
    Native.sourceVal (program := program)
      (honestAlgebraInputs RealizedProgram.fq11 i)
      (honestHashInputs program RealizedProgram.gf256 i.y)
      (honestSelectionInputs program RealizedProgram.fq11 RealizedProgram.gf256 i)
      Generated.MLDSA44.Native.QROMParams.SourceRoles.classifier
  E.withValues val R.facts.committed.sourceValid R.facts.committed.srcNoMessage
    (fun x y _ c => agreeOnSourceVals_execEnv_of_values x _ _ (E.late y c) c
      fun _v hs _j hc => by
        change (Native.sourceExecution program RealizedProgram.fq11 RealizedProgram.gf256 R.facts.committed
          R.facts.boundNoCopy R.roles R.oneNodes conditions.model.bitNodes
          (conditions.noFieldForm rfl)).val y _v _j = _
        rw [Native.sourceExecution_val]
        exact (SourceRoleSemantics.role_source_coordinates y hs hc
          R.facts.committed.srcNoPadCopy).symm)
    (fun _ _ _ _ _ => packFreeAt_of_noGamma R.roles.noGamma _)

/-- The execution has no completeness event. -/
theorem sourceExec_δ (R : certified.Ready) : ∑ k, (sourceExec R).δ k = 0 := by
  rw [sourceExec, RealizedProgram.SourceExecution.withValues_δ, Native.sourceExecution_δ]
  simp

/-- **The statement's writes have at most `2^20` bytes.** -/
theorem stmtCodec_ser_le (x : KeyStmt) : (keyStmtCodec.ser x).length ≤ 2 ^ 20 := by
  change ((MLDSA44.PoP.StatementWrites.keyContext 0).pre x.1).length ≤ _
  rw [MLDSA44.PoP.StatementWrites.keyContext_pre_length]
  norm_num

/-- The label has at most `2^10` bytes. -/
theorem label_le : label.length ≤ 2 ^ 10 :=
  Nat.le_of_ble_eq_true rfl

/-- **The frontend of `MLDSA44.Native.QROMParams`** (`Configuration.Frontend`): the statements `KeyStmt` with the codec
`keyStmtCodec`, read as their statement values (`stmtOf`), the relation `keyWitRel`, the honest
inputs `MLDSA44.HonestInput` at `Native.relH program fq11 RealizedProgram.gf256` with the execution `sourceExec`, and the label `label`. -/
noncomputable def frontend :
    Configuration.Frontend certified source KeyStmt MLDSA44.VarWitness MLDSA44.HonestInput where
  codec := keyStmtCodec
  stmtOf := stmtOf
  rel := keyWitRel
  witnessMap s w := w (stmtOf s)
  relH := Native.relH program fq11 RealizedProgram.gf256
  exec := sourceExec
  stmtOfHonest := keyStmtOf
  label := label

/-- **The facts of `frontend`**: the statement's writes (`stmtCodec_ser_le`), the label
(`label_le`), the witness map, the execution (`sourceExec_δ`) and the honest inputs' statements. -/
theorem frontendFacts : frontend.Facts :=
  ⟨stmtCodec_ser_le, label_le, (fun _ _ h => mem_keyWitRel h), sourceExec_δ,
    fun y => stmtOf_eq (keyStmtOf y)⟩

instantiate_config GordieHowe.MLDSA44.Native.QROMParams
  from [GordieHowe.Configuration.CertifiedHonest, GordieHowe.Configuration.CertifiedFront]
  folding [keyRel] (cp := certified) (src := source) (F := frontend)

/-! ## The configuration -/

/-- **`MLDSA44.Native.QROMParams` as a configuration under spBCS** (module docstring,
`Configuration.ofCertified`): the QROM parameter set `ParamSet.qrom` (`48`-byte salts and the quantum query cap `2 ^ 100`). -/
noncomputable def configuration : Configuration :=
  .ofCertified certified source frontend .qrom

/-- **The facts of `configuration`** (`Configuration.ofCertified_facts`): the frontend's
(`frontendFacts`) and the generated loads' check (`GordieHowe.RuntimeInputs.FiguresFacts.loads`). -/
theorem configurationFacts : configuration.Facts :=
  Configuration.ofCertified_facts certified source frontendFacts (Nat.le_of_ble_eq_true rfl)
    (conditions.fullFacts.figures.loads rfl)

/-- **The honest inputs of the paper's relation** (`Configuration.HonestOf` at `keyWitRel`, the
paper's relation `MLDSA44.PoP.relUpTo 32` at the key): every pair has the honest input
`MLDSA44.HonestInput.ofRel` at its statement; no pair of the relation is excluded. -/
def honestOfRel : configuration.HonestOf where
  rel := keyWitRel
  rel_subset _ h := h
  honestOf x w hp := MLDSA44.HonestInput.ofRel x.1 w hp
  stmtOfHonest_honestOf _ _ _ := rfl

instantiate_config GordieHowe.MLDSA44.Native.QROMParams
  from [GordieHowe.Configuration.Common, GordieHowe.Configuration.SimExtractionROM,
    GordieHowe.Configuration.ZeroKnowledgeQROM,
    GordieHowe.Configuration.AdaptiveCompleteness,
    GordieHowe.Configuration.PaperRelation] folding [keyRel]
    (C : RealizedProgram.ProofSystem Generated.MLDSA44.Native.QROMParams.Params.params
      Generated.MLDSA44.Native.QROMParams.Program.program
      Generated.MLDSA44.Native.QROMParams.interp) =>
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

end GordieHowe.MLDSA44.Native.QROMParams
