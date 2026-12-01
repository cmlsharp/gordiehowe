-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Native.ROMParams.GadgetFacts
public import GordieHoweCerts.Applications.Falcon512.Native.ROMParams.SourceRoleSemantics
public import GordieHowe.ProofSystem.Program.HonestReady
public import GordieHoweCerts.Generated.Falcon512.Native.ROMParams.Certified
public import GordieHoweCerts.Applications.Falcon512.Native.ROMParams.Relations
public import GordieHowe.ProofSystem.Program.Transcript.MergeSetting
public import GordieHowe.ProofSystem.Program.ForkJoinComap
public import GordieHowe.Applications.Configuration.Certified
public import GordieHoweCerts.Applications.Falcon512.Native.ROMParams.ErrorSum
public import GordieHowe.ProofSystem.Program.EndToEnd

@[expose] public section

/-!
# GordieHowe: the statements of `Falcon512.Native.ROMParams` under spBCS

The native Falcon-512 proof of possession at the ROM parameters as a configuration under spBCS
(`GordieHowe/Applications/Configuration.lean`): the record `configuration` (the IOP with forked domains
`forkIop`, its transcript `forkTranscript`, `32`-byte Fiat–Shamir salts, the Falcon-512
proof-of-possession relation at the key `keyWitRel` with the witness read at the key's statement
values, the honest prover, the honest strategy `honestStrategy`, and the figures), its facts
`configurationFacts`, and the instances of the templates of the families `Common`, `GordieHowe.Configuration.ZeroKnowledgeROM`,
`GordieHowe.Configuration.AdaptiveCompleteness` and `GordieHowe.Configuration.PaperRelation`.

The configuration is `GordieHowe.Configuration.ofCertified` at the generated certified data
(`GordieHowe.Generated.Falcon512.Native.ROMParams.certified`), the source program's soundness (`source`) and the
frontend (`frontend`): its IOP, transcript, honest strategy and honest relation are the instances
of the generic templates (`GordieHowe.Configuration.CertifiedSource`,
`GordieHowe.Configuration.CertifiedHonest`, `GordieHowe.Configuration.CertifiedFront`).

The figures: at most `2357` rounds, every round's load within `2^-2780`, trees of at most `3604`
leaves, `153` queried leaves, `6711` verifier queries (`2 · 2357 + 8 + 153 · 13`), round errors at
most `3586440187 / 2^140`, `4721` digests per input (`2 · 2357 + 6 + 1`), the quantum query cap `2^40` and the classical query cap `2^64`, `5298` positions (`3604 + 1694`) and `32`-byte digests.

The realization step's derivations (`RealizedProgram.Derivable`) include the MAC `mac.equal` with
its H predicate `mac.H`, its tail `mac` in the grouped form (four groups of sixteen chunks, two
base-`64` quotient digits per group, Boolean residues, the final one-digit quotient `mac.final.q`),
and `signature.equation` in the field form (its field equation a row of the program,
`RealizedProgram.DerivationsValid.fieldRows`).

The honest strategy (`honestStrategy`): `GordieHowe.RealizedProgram.HonestStrategy.ofCompletionReady` at the execution of the
source program (`sourceExecution`), with no completeness event (`δ = 0`), on the honest inputs
`HonestIn` (a valid Falcon-512 honest input with a message of at most `32` bytes, at its key);
the realization's facts come from the checks (`completionReady`).

No statement has a compiler-trust hypothesis: the configuration's definitions are generic over the
program's proof systems (`ProofSystems`), and its statements are instantiated at `proofSystem`,
whose sources enforce the circuits' entries and accept the honest inputs by the certificates
(`GordieHoweCerts/Applications/Falcon512/Native/ROMParams/Certified.lean`).
-/

namespace GordieHowe.Falcon512.Native.ROMParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Configuration
open Generated.Falcon512.Native.ROMParams.Program (program)
open Generated.Falcon512.Native.ROMParams (interp certified conditions)
open Generated.Falcon512.Native.ROMParams.Names (names)
open scoped NNReal ENNReal

/-! ## The frontend -/

/-- **The source program's execution of `Falcon512.Native.ROMParams`** at ready data of its honest strategy. -/
def sourceExec (R : certified.Ready) :
    program.SourceExecution interp (relH program RealizedProgram.gf128 RealizedProgram.fq9) :=
  let E := sourceExecution program RealizedProgram.gf128 RealizedProgram.fq9 _
    conditions.wellFormed conditions.model.registered conditions.model.lawful R.facts.committed
    R.facts.boundNoCopy R.roles R.oneNodes conditions.model.bitNodes
  let s : HonestIn → Native.SourceValues (interp 0).K
      (interp (RealizedProgram.SelectShape.field program names.selShape)).K := fun i =>
    { hash :=
        { nonce := fun j => if h : j < 320 then
            hBlock RealizedProgram.gf128 i.y ⟨j / 8, by omega⟩ ⟨j % 8, by omega⟩ else 0
          message := fun j => if h : j < 768 then
            hBlock RealizedProgram.gf128 i.y ⟨40 + j / 8, by omega⟩ ⟨j % 8, by omega⟩ else 0
          flags := fun j => if j < 40 + i.L then 1 else 0
          state := fun j => RealizedProgram.stateWords HField.packing
            (hStarts RealizedProgram.gf128 i.y 1) j
          rounds := fun p t j => RealizedProgram.stateWords HField.packing
            (GordieHowe.KeccakTrace.iterRounds (hStarts RealizedProgram.gf128 i.y p) (t + 1)) j
          roundSlots := Generated.Falcon512.Native.ROMParams.Names.roleSlots.hashRoundSlots }
      rawSamples := fun j => PackedClaim.pack (HField.packing (FH := RealizedProgram.gf128)) fun b =>
        decide (Bits.constBit (K := RealizedProgram.gf128.K)
          (if h : j < 512 then i.y.samples ⟨j, h⟩ else 0) b = 1)
      counts := fun j => if h : j < 717 then
        (hRoute program RealizedProgram.gf128 RealizedProgram.fq9 i.y ⟨j, h⟩).count_enc else 0
      full := fun j => if h : j < 205 then
        (hRoute program RealizedProgram.gf128 RealizedProgram.fq9 i.y ⟨512 + j, by omega⟩).full else 0
      crossing := slotNat i.y AlgebraSlot.cA
      s2 := slotNat i.y AlgebraSlot.s2
      s1 := slotNat i.y AlgebraSlot.s1
      magnitudes := slotNat i.y AlgebraSlot.a
      squareDigits := slotNat i.y AlgebraSlot.sq
      columnCarries := slotNat i.y AlgebraSlot.cc
      batchDigits := slotNat i.y AlgebraSlot.nd
      batchCarries := slotNat i.y AlgebraSlot.nc
      finalDigits := slotNat i.y AlgebraSlot.D
      finalCarries := slotNat i.y AlgebraSlot.Dc }
  E.withValues
    (fun i => (s i).valuation (program := program)
      Generated.Falcon512.Native.ROMParams.SourceRoles.classifier)
    R.facts.committed.sourceValid R.facts.committed.srcNoMessage
    (fun x i _ c => RealizedProgram.agreeOnSourceVals_execEnv_of_values x _ _ (E.late i c) c
      fun _v hs _j hc => (role_source_coordinates
        (⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, rfl, fun _ => rfl,
          fun _ => rfl, fun _ => rfl, fun slot j hslot => by
            interval_cases slot <;> rfl⟩ : Native.HonestSourceValues program RealizedProgram.gf128
              RealizedProgram.fq9 i (s i)) hs hc R.facts.committed.srcNoPadCopy).symm)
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

/-- **The frontend of `Falcon512.Native.ROMParams`** (`Configuration.Frontend`): the statements `PublicKey` with the codec
`falconKeyCodec`, read as their statement values (`stmtOf`), the relation `keyWitRel`, the honest
inputs `HonestIn` at `relH program RealizedProgram.gf128 RealizedProgram.fq9` with the execution `sourceExec`, and the label `label`. -/
def frontend :
    Configuration.Frontend certified source PublicKey VarWitness HonestIn where
  codec := falconKeyCodec
  stmtOf := stmtOf
  rel := keyWitRel
  witnessMap s w := w (stmtOf s)
  relH := relH program RealizedProgram.gf128 RealizedProgram.fq9
  exec := sourceExec
  stmtOfHonest y := y.y.pk
  label := label

/-- **The facts of `frontend`**: the statement's writes (`stmtCodec_ser_le`), the label
(`label_le`), the witness map, the execution (`sourceExec_δ`) and the honest inputs' statements. -/
theorem frontendFacts : frontend.Facts :=
  ⟨stmtCodec_ser_le, label_le, (fun _ _ h => mem_keyWitRel h), sourceExec_δ,
    fun _ => rfl⟩

instantiate_config GordieHowe.Falcon512.Native.ROMParams
  from [GordieHowe.Configuration.CertifiedHonest, GordieHowe.Configuration.CertifiedFront]
  folding [keyRel] (cp := certified) (src := source) (F := frontend)

open Generated.Falcon512.Native.ROMParams (data packingsOk checked) in
open RealizedProgram (figErrorSum) in
/-- **The summed round errors within `6048129423 / 2^errorExp`**: the summed round errors rounded up
(`figErrorSum`) are the numeric calculation (`ProgramData.figErrorSum_eq_errorSumN`), within
the bound by `errorSumN_le`. -/
theorem errorSumOk :
    figErrorSum certified.ready certified.sourceErrors certified.figures.errorExp ≤ 6048129423 :=
  (le_of_eq (ProgramData.figErrorSum_eq_errorSumN data packingsOk checked.figures
    conditions.toCoreConditions data.figs.errorExp)).trans errorSumN_le

/-! ## The configuration -/

/-- **`Falcon512.Native.ROMParams` as a configuration under spBCS** (module docstring,
`Configuration.ofCertified`): the ROM parameter set `ParamSet.rom` (`32`-byte salts and the quantum query cap `2 ^ 40`). -/
noncomputable def configuration : Configuration :=
  .ofCertified certified source frontend .rom (errorSum := 6048129423)

/-- **The facts of `configuration`** (`Configuration.ofCertified_facts`): the frontend's
(`frontendFacts`) and the generated loads' check (`GordieHowe.RuntimeInputs.FiguresFacts.loads`). -/
theorem configurationFacts : configuration.Facts :=
  Configuration.ofCertified_facts certified source frontendFacts (Nat.le_of_ble_eq_true rfl)
    (conditions.fullFacts.figures.loads rfl)
    (hsum := Configuration.CertifiedFront.sumRoundError_le_of certified source frontend errorSumOk)
    (hsr := Nat.le_of_ble_eq_true rfl)

/-- **The honest inputs of the supported pairs of the paper's relation**
(`Configuration.HonestOf` at `Falcon512.Native.keySupportedRel`: the pairs of `keyWitRel` whose
`HashToPoint` succeeds within the H circuit's `717` samples, `Falcon512.PoP.relSupported`): every
such pair has the honest input `HonestIn.ofRel` at its key. -/
def honestOfRel : configuration.HonestOf where
  rel := Native.keySupportedRel
  rel_subset _ h := h.1
  honestOf x w hp := Falcon512.Native.HonestIn.ofRel x w hp
  stmtOfHonest_honestOf _ _ _ := rfl

instantiate_config GordieHowe.Falcon512.Native.ROMParams
  from [GordieHowe.Configuration.Common, GordieHowe.Configuration.SimExtractionROM,
    GordieHowe.Configuration.ZeroKnowledgeROM,
    GordieHowe.Configuration.AdaptiveCompleteness,
    GordieHowe.Configuration.PaperRelation] folding [keyRel]
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Native.ROMParams.Params.params
      Generated.Falcon512.Native.ROMParams.Program.program
      Generated.Falcon512.Native.ROMParams.interp) =>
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

end GordieHowe.Falcon512.Native.ROMParams
