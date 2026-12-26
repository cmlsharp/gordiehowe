-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Ring.Native.QROMParams
public import GordieHowe.Applications.Falcon512.Ring.RingBase
public import GordieHowe.Applications.Falcon512.Ring.RingEncoding
public import GordieHowe.Applications.Ring.Instance.SPBCSTranscript

@[expose] public section

/-!
# GordieHowe: the Falcon-512 ring signature of `Falcon512.Ring.Native.QROMParams`

The ring signature `ofBase (falconBaseSigner G bmsg) PS adm64` (BKM06 Definition 1,
`GordieHowe/Model/RingSignature/Base.lean`) whose proof system `PS` is the configuration's compiled
program (`GordieHoweCerts/Applications/Falcon512/Ring/Native/QROMParams.lean`) read at the ring statements of
the base signer (`Ring.StmtVerifiesRing.proofSystem` at `Falcon512.Ring.ringVerifies`), and its
completeness, anonymity and unforgeability headlines, each an instance of a generic ring theorem
over a non-interactive argument at the spBCS argument of the configuration's transcript
(`GordieHowe/Applications/Ring/Instance/SPBCSTranscript.lean`).

The configuration's IOP, transcript and honest strategy are stated at a Falcon signer with
`32`-byte messages. The program statement `Ring.stmtOf` holds the message only through the
coefficients of `HashToPoint(r ‖ m)`, and the transcript writes the ring statement with the
statement codec `Native.stmtCodecN`. The definitions are restated here at a signer
`G : Signer msgLen` of every message length (`ringIop`, `ringIopSound`, `ringTranscript`,
`ringHonestStrategy`), equal to the configuration's at `msgLen = 32` (`ringIop_eq`,
`ringTranscript_eq`, `ringHonestStrategy_eq`). The setting's facts hold at `msgLen ≤ 2^19`, with
the statement writes within `2^20` bytes (`ringTranscript_bounds`).

* **The setting**: `ringTranscript_bounds`, `ringMergeBounds` (at `msgLen ≤ 2^19`),
  `ringFigures` (the configuration's figures), `ringProofFormat` (proofs in the format `max 3258 127`).
* **The honest prover** `ringHonest G C`: the configuration's at the honest strategy
  `ringHonestStrategy G` (its completeness errors sum to `0`: `ringHonestStrategy_delta`), without
  completeness error (`ringHonest_errorBound`), at the proof system's acceptance of the honest
  inputs (`accept`, proved from the certificate at `proofSystem`: `GordieHoweCerts/Generated/Falcon512/Ring/Native/QROMParams/Certified.lean`).
* **The scheme** `scheme G C hmsg bmsg` on the base signer `baseSigner G C bmsg` at any base
  message `bmsg` of the ring and a ring message; its two shapes: `convertedScheme G C hmsg`
  (`bmsg R m = m`, converted signatures) and `bindingScheme C G` (`bmsg = encodeRingMsg`, the
  message followed by the ring, at `ringMsgLen`, which binds the ring: `bindsRing_encodeRingMsg`).
* **The headlines**: `convertedScheme.completeAtWithin`, `bindingScheme.completeAtWithin`
  (`completeAtWithin_ofBase` at the completeness of the argument read at ring statements,
  `Argument.CompleteFor.comap` of `ProofSystemTranscript.completeFor_toArgument`: refusal `0`,
  rejection at most the signer's correctness error plus spBCS's terms) and their averaged forms
  `convertedScheme.completeWithin`, `bindingScheme.completeWithin` (`completeWithin_ofBase` at
  `RefuseAtWithin.refuseWithin`); `convertedScheme.anonAdvantage_le`,
  `bindingScheme.anonAdvantage_le` (`anonAdvantage_ofBase_le_of_pubOfCoins` at
  `Argument.pubWI_ringProofSystem` of `ProofSystemTranscript.witnessIndistinguishable_toArgument`:
  the salt is read off the coins for a signer carrying it, `Signer.CarriesSalt`, satisfiable by
  `exists_carriesSalt`; no refusal; at most `card (AnonRequest …)` valid challenges).
* **The zero-knowledge bound** `convertedScheme.insiderForgeProb_le_zkForgerTerm`
  (`RingSignature.Insider.insiderForgeProb_le_zk` at `StmtVerifiesRing.ringArgumentFacts`:
  unforgeability of `convertedScheme` with no ring-binding message, by zero knowledge and simulation
  extraction: the extraction forger's term, `zkError 0 t Q`, the simulation-extraction and knowledge
  errors at the slot constant and `2Q · εc`, for a signer carrying the salt). Its form by
  MU-EUF-CMA^corr, `convertedScheme.insiderForgeProb_le`, is the unforgeability headline of
  `convertedScheme`.
* **The extraction-forger bounds** `bindingScheme.insiderForgeProb_le_extractionSuccess`,
  `bindingScheme.jointForgeProb_le_extractionSuccess` (`insiderForgeProb_le_of_knowledgeBound`,
  `jointForgeProb_le_of_knowledgeBound` at `StmtVerifiesRing.knowledgeBound`: the extraction
  forger's success plus spBCS's knowledge error at the slot constant, `ksErrorSlot`, at the
  configuration's largest round error). Their forms by MU-EUF-CMA^corr,
  `bindingScheme.insiderForgeProb_le_muEufProbWithin` and
  `bindingScheme.jointForgeProb_le_muEufProbWithin`, are the unforgeability headlines.
-/

namespace GordieHowe.Falcon512.Ring.Native.QROMParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
  GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Ring GordieHowe.RingSignature
open Generated.Falcon512.Ring.Native.QROMParams.Program (program)
open Generated.Falcon512.Ring.Native.QROMParams (interp ready ProofSystems figures figures_eq
  certified)
open Generated.Falcon512.Ring.Native.QROMParams (conditions)
open _root_.GordieHowe.Falcon512.Ring.Native (CoreWit)
open scoped NNReal ENNReal

variable {msgLen : ℕ} (G : Signer msgLen) (C : ProofSystems)

/-! ## The IOP, its transcript and the setting at every message length -/

/-- **The configuration's multi-circuit IOP with forked domains at the ring statements of `G`**
(`forkIop` at every message length): the generic per-field domain proofs with the proof system's
application phase, the statement read as its program statement and checked
(`RealizedProgram.ProofSystem.IOP.comapWith Ring.stmtOf Ring.ringOk`). -/
abbrev ringIop : RealizedProgram.ProofSystem.IOP (Ring.RStmt G)
    (program.Valuation interp → CoreWit) (Ring.ringStmtRelOf G program interp) :=
  C.fieldIopWith ready (forkLowering C) Ring.stmtOf Ring.ringOk

/-- The soundness data of `ringIop` (`forkIopSound` at every message length;
`RealizedProgram.ProofSystem.fieldIopSoundWith`). -/
noncomputable abbrev ringIopSound : (ringIop G C).Sound :=
  C.fieldIopSoundWith ready Ring.stmtOf Ring.ringOk (.of_rbr source_rbr_knowledge_soundness
    (program.roundError_final interp _))

/-- **The configuration's transcript at the ring statements of `G`** (`forkTranscript` at every
message length): the label, `figures.k`-byte digests, the ring statement's writes
(`Native.stmtCodecN` at `64` keys), the branch name, the phase's and the domain's codecs and
readers. The largest grant of a round is `grantMax`. -/
abbrev ringTranscript : ProofSystemTranscript (ringIop G C) :=
  C.fieldForkTranscriptWith ready (forkLowering C) Ring.stmtOf
    (certified.numbers.fits C.enforce)
    Ring.ringOk Native.label figures.k (_root_.GordieHowe.Falcon512.Ring.Native.stmtCodecN G 64)
    (fun a => certified.branchName a.1) (program.appWrites certified.fieldBytes certified.msgB_le)
    (program.appReaders certified.samplerReaders (fun _ => certified.chalLoadMax)
      certified.chalLoad_le) certified.grantMax

/-- **At `32`-byte messages `ringIop` is the configuration's IOP.** -/
theorem ringIop_eq (G : Signer 32) : ringIop G C = forkIop G C :=
  rfl

/-- **At `32`-byte messages `ringTranscript` is the configuration's transcript.** -/
theorem ringTranscript_eq (G : Signer 32) : ringTranscript G C = forkTranscript G C :=
  rfl

variable [Fintype G.KeyCoins] [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins]
  [DecidableEq G.SignCoins] [Nonempty G.SignCoins]

variable {G} in
omit [Fintype G.KeyCoins] [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins]
  [DecidableEq G.SignCoins] [Nonempty G.SignCoins] in
/-- **The facts the setting is built from** at messages of at most `2^19` bytes (`hmsg`): the
statement writes within `2^20` bytes, the label and the branch name, the rest from the generated
check (`RealizedProgram.ProgramFigures.Check.transcriptWith_bounds`). -/
theorem ringTranscript_bounds (hmsg : msgLen ≤ 2 ^ 19) : (ringTranscript G C).Bounds :=
  certified.figuresOk.transcriptWith_bounds Ring.ringOk (fun x =>
    (_root_.GordieHowe.Falcon512.Ring.Native.length_ser_stmtCodecN_le x).trans
      (by omega))
    (Nat.le_of_ble_eq_true rfl) (fun a => certified.branchName_le a.1)

variable {G} in
/-- **The setting's facts with `48`-byte salts** at messages of at most `2^19` bytes. -/
theorem ringMergeBounds (hmsg : msgLen ≤ 2 ^ 19) : (ringTranscript G C).MergeBounds 48 :=
  ⟨ringTranscript_bounds C hmsg, by norm_num⟩

omit [Fintype G.KeyCoins] [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins]
  [DecidableEq G.SignCoins] [Nonempty G.SignCoins] in
/-- **The figures of `ringIop`** (`RealizedProgram.ProgramFigures.Check.figuresWith`, the generated
figures),
the configuration's: at most `1038` rounds, trees of at most `3258` leaves, `127` queried leaves,
`3730` verifier queries and `3258` positions. -/
theorem ringFigures : (ringIop G C).Figures 1038 3258 127 3730 3258 :=
  by simpa only [figures_eq, show certified.figures = figures from rfl] using
    certified.figuresOk.figuresWith (B := C) (Lw := forkLowering C) (f := Ring.stmtOf) Ring.ringOk

variable {G} in
/-- **The proof format `max 3258 127`**: every tree has at most `3258` leaves and every query phase opens
at most `127` positions (`ringFigures`). -/
theorem ringProofFormat (hmsg : msgLen ≤ 2 ^ 19) :
    (ringTranscript G C).ProofFormat 48 (ringMergeBounds C hmsg) (max 3258 127) :=
  ProofSystemTranscript.formatBounds (ringMergeBounds C hmsg)
    (fun d => ((ringFigures G C).leaves_le d).trans (le_max_left _ _))
    fun ch => ((ringFigures G C).queries_le ch).trans (le_max_right _ _)

/-! ## The honest prover -/

/-- **The honest strategy at the ring statements of `G`** (`honestStrategy` at every message
length): `RealizedProgram.HonestStrategy.ofCompletionReady` at the execution
`Ring.sourceExecution`. -/
noncomputable def ringHonestStrategy :
    program.HonestStrategy interp (Ring.relH G program interp) :=
  let E := Ring.sourceExecution program interp _ conditions.model.registered
    conditions.model.lawful
    completionReady.facts.committed completionReady.facts.boundNoCopy completionReady.roles
    completionReady.oneNodes conditions.model.bitNodes
      (Generated.Falcon512.Ring.Native.QROMParams.conditions.noFieldForm rfl)
  let val := fun y : Ring.RingIn G =>
    (⟨Ring.specK program y, y.w.idx, y.normIn.nS2, y.normIn.nS1,
      y.normIn.nA, y.normIn.nSq, y.normIn.nCc, y.normIn.nNd,
      y.normIn.nNc, y.normIn.nD, y.normIn.nDc, nativeQuotN y.normIn⟩ : Native.SourceValues (interp 0).K).valuation
        (program := program) Generated.Falcon512.Ring.Native.QROMParams.SourceRoles.classifier
  RealizedProgram.HonestStrategy.ofCompletionReady completionReady
    (E.withValues val
    completionReady.facts.committed.sourceValid completionReady.facts.committed.srcNoMessage
    (fun x y _ c => RealizedProgram.agreeOnSourceVals_execEnv_of_values x _ _ (E.late y c) c
      fun _v hs _j hc => (role_source_coordinates y hs hc completionReady.facts.committed.srcNoPadCopy).symm)
    (fun _ _ _ _ _ => RealizedProgram.packFreeAt_of_noGamma completionReady.roles.noGamma _))

/-- **At `32`-byte messages `ringHonestStrategy` is the configuration's.** -/
theorem ringHonestStrategy_eq (G : Signer 32) : ringHonestStrategy G = honestStrategy G :=
  rfl

omit [Fintype G.KeyCoins] [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins]
  [DecidableEq G.SignCoins] [Nonempty G.SignCoins] in
/-- **The honest strategy's completeness errors are `0`.** -/
theorem ringHonestStrategy_delta : ∑ k, (ringHonestStrategy G).δ k = 0 := by
  rw [ringHonestStrategy, RealizedProgram.HonestStrategy.ofCompletionReady_δ, RealizedProgram.SourceExecution.withValues_δ, Ring.sourceExecution_δ (I := interp)]
  simp

/-- **The honest prover of `ringIop`** at the honest strategy `ringHonestStrategy G`
(`RealizedProgram.ProofSystem.fieldIopWithHonest`): the proof system's phased honest prover and the
forked domain's honest prover on the generic per-field domain proofs, read through the program
statement and checked. -/
noncomputable abbrev ringHonest :=
  C.fieldIopWithHonest (forkLowering C) (Ring.stmtOf (G := G))
    (Ring.ringOk (G := G)) (ringHonestStrategy G).toHonestCore

/-- **The honest prover has completeness error `0`**
(`RealizedProgram.ProofSystem.FieldBranches.errorBound_honestAt`, `HonestStrategy.complete`,
`ringHonestStrategy_delta`). -/
theorem ringHonest_errorBound :
    (ringHonest G C).app.ErrorBound fun _ => 0 := by
  have h := ((C.fieldBranches ready).errorBound_honestAt (forkLowering C)
    (C.fieldHonestDomains ready)
    (C.fieldForkHonestDomains ready) (ringHonestStrategy G).toHonestCore
    (ringHonestStrategy G).complete).comapWith (Ring.stmtOf (G := G)) (Ring.ringOk (G := G))
  rwa [ringHonestStrategy_delta] at h

/-! ## The scheme -/

variable {RMsg : Type} [Fintype RMsg] [DecidableEq RMsg]

/-- The Falcon-512 base signer of the scheme: `falconBaseSigner G bmsg` on the compiled oracle of
`ringTranscript G C` at `48`-byte salts. -/
abbrev baseSigner (bmsg : KeyRing _root_.GordieHowe.Falcon512.PublicKey 64 → RMsg →
    (Fin msgLen → UInt8)) :=
  falconBaseSigner («X» := Bits (queryBits (ringTranscript G C).k (2 * (ringTranscript G C).k) 48
      (2 ^ 40)))
    («Y» := XOut (ringTranscript G C).k (Configurations.fsExtraBytes + (ringTranscript G C).maxGrant))
    (N := 64) G bmsg

/-- **The Falcon-512 ring signature of `Falcon512.Ring.Native.QROMParams`** at the base message `bmsg`:
`ofBase (falconBaseSigner G bmsg) PS adm64` with `PS` the configuration's compiled
program read at the base signer's ring statements (`StmtVerifiesRing.proofSystem` at
`Falcon512.Ring.ringVerifies`, the honest prover `ringHonest G C`, proofs in the format `max 3258 127`),
on rings of exactly `64` keys. -/
noncomputable abbrev scheme (hmsg : msgLen ≤ 2 ^ 19)
    (bmsg : KeyRing _root_.GordieHowe.Falcon512.PublicKey 64 → RMsg →
      (Fin msgLen → UInt8)) :=
  ofBase (baseSigner G C bmsg)
    ((Falcon512.Ring.ringVerifies G bmsg _ _ program interp).proofSystem (ringHonest G C)
      (ringMergeBounds C hmsg) (ringProofFormat C hmsg)) Falcon512.Ring.adm64

/-- **The converted Falcon-512 ring signature** (`bmsg R m = m`): `scheme` at the ring message as
the base message. -/
noncomputable abbrev convertedScheme
    (hmsg : msgLen ≤ 2 ^ 19) :=
  scheme G C hmsg (RMsg := Fin msgLen → UInt8) fun _ m => m

/-- **The ring-binding Falcon-512 ring signature** (`bmsg = encodeRingMsg`: the `32`-byte message
followed by the ring, `ringMsgLen` bytes): `scheme` at a signer of `ringMsgLen`-byte messages. -/
noncomputable abbrev bindingScheme (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] :=
  scheme G C ringMsgLen_le encodeRingMsg

/-- **The base signer of `convertedScheme`**: `baseSigner` at the ring message as the base
message. -/
abbrev convertedBase := baseSigner G C (RMsg := Fin msgLen → UInt8) fun _ m => m

/-- **The base signer of `bindingScheme`**: `baseSigner` at the ring-binding base message
`encodeRingMsg`. -/
abbrev bindingBase (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] :=
  baseSigner G C encodeRingMsg

/-- **The setting of `convertedScheme`**: the grinding of the configuration's setting with merges at
the IOP's grinding points (`ProofSystemTranscript.grinding`), at `48`-byte Fiat–Shamir salts, for
messages of at most `2^19` bytes (`hmsg`). -/
abbrev convertedSetting (hmsg : msgLen ≤ 2 ^ 19) :=
  (ringTranscript G C).grinding 48 (ringMergeBounds C hmsg)

/-- **The non-interactive proofs of `convertedSetting`** (`SPBCS.NIProof` of its model, at the
transcript's digest length `k`, Merkle salts of `2k` bytes, `48`-byte Fiat–Shamir salts, `2^40`-byte
inputs and oracle answers of `k + fsExtraBytes + maxGrant` bytes). -/
noncomputable abbrev convertedNIProof (hmsg : msgLen ≤ 2 ^ 19) : Type :=
  SPBCS.NIProof (k := (ringTranscript G C).k) (kN := 2 * (ringTranscript G C).k) (kS := 48) (L := 2 ^ 40)
    (e := Configurations.fsExtraBytes + (ringTranscript G C).maxGrant) (convertedSetting G C hmsg).model

/-- **The canonical preimage table of `convertedSetting`** (`ProofSystemTranscript.preimages`):
the preimage samplers of the setting's challenge samplers, from which the zero-knowledge simulator
draws each round's stream at its simulated challenge. -/
abbrev convertedPreimages (hmsg : msgLen ≤ 2 ^ 19) : (convertedSetting G C hmsg).Preimages :=
  (ringTranscript G C).preimages 48 (ringMergeBounds C hmsg)

/-- **The setting of `bindingScheme`**: the grinding of the configuration's setting with merges
(`ProofSystemTranscript.grinding`) at `48`-byte Fiat–Shamir salts, for the ring-binding messages of
`ringMsgLen` bytes. -/
abbrev bindingSetting (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] :=
  (ringTranscript G C).grinding 48 (ringMergeBounds C ringMsgLen_le)

/-! ## The headlines -/

/-- **Completeness per key of the converted Falcon-512 ring signature**
(`completeAtWithin_ofBase`): for a Falcon signer whose base signer has correctness error
`εc` (`hc`), at every key and every ring of `64` keys holding it, `convertedScheme` refuses with
probability `0` (`falconBaseSigner_refuseAtWithin`) and is rejected with probability at most
`εc` plus spBCS's completeness error `ringCompletenessError` at the honest prover's completeness
error `0` and the base signer's `0` oracle queries. -/
@[headline]
theorem convertedScheme.completeAtWithin
    (hmsg : msgLen ≤ 2 ^ 19) {εc : ℝ≥0∞}
    (hc : (convertedBase G proofSystem).CorrectWithin εc) :
    (convertedScheme G proofSystem hmsg).CompleteAtWithin 0
      (εc + (convertedSetting G proofSystem hmsg).model.ringCompletenessError 0 0) := by
  have h : (convertedScheme G proofSystem hmsg).CompleteAtWithin 0 _ :=
    completeAtWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _) hc
      (NARG.QROM.Argument.CompleteFor.comap _ _
        (Falcon512.Ring.ringVerifies G (fun _ m => m) _ _ program interp)
        ((ringTranscript G proofSystem).completeFor_toArgument (ringProofFormat proofSystem hmsg)
          (ringHonest G proofSystem) (ringHonest_errorBound G proofSystem) _))
  rwa [ENNReal.coe_zero] at h

/-- **Completeness per key of the ring-binding Falcon-512 ring signature**
(`completeAtWithin_ofBase`): for a Falcon signer whose base signer has correctness error
`εc` (`hc`), at every key and every ring of `64` keys holding it, `bindingScheme` refuses with
probability `0` (`falconBaseSigner_refuseAtWithin`) and is rejected with probability at most
`εc` plus spBCS's completeness error `ringCompletenessError` at the honest prover's completeness
error `0` and the base signer's `0` oracle queries. -/
@[headline]
theorem bindingScheme.completeAtWithin (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] {εc : ℝ≥0∞}
    (hc : (bindingBase proofSystem G).CorrectWithin εc) :
    (bindingScheme proofSystem G).CompleteAtWithin 0
      (εc + (bindingSetting proofSystem G).model.ringCompletenessError 0 0) := by
  have h : (bindingScheme proofSystem G).CompleteAtWithin 0 _ :=
    completeAtWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _) hc
      (NARG.QROM.Argument.CompleteFor.comap _ _
        (Falcon512.Ring.ringVerifies G encodeRingMsg _ _ program interp)
        ((ringTranscript G proofSystem).completeFor_toArgument
          (ringProofFormat proofSystem ringMsgLen_le)
          (ringHonest G proofSystem) (ringHonest_errorBound G proofSystem) _))
  rwa [ENNReal.coe_zero] at h

/-- **Unforgeability with respect to insider corruption (BKM06 Definition 7) of the ring-binding
Falcon-512 ring signature** (`insiderForgeProb_le_of_knowledgeBound` at `bindsRing_encodeRingMsg`
and `StmtVerifiesRing.knowledgeBound`): the forgery probability of an adversary of BKM06 Definition
7 against `bindingScheme` (start input the honest public keys, the oracle by at most `t` queries,
`Q` requests) is at most the success probability of the extraction forger in MU-EUF-CMA^corr with
the ring-aware signing oracle plus spBCS's knowledge error at the slot constant (`ksErrorSlot`) at
the configuration's largest round error and `t + Q · q + kq` queries. -/
theorem bindingScheme.insiderForgeProb_le_extractionSuccess (G : Signer ringMsgLen)
    [Fintype G.KeyCoins] [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins]
    [DecidableEq G.SignCoins] [Nonempty G.SignCoins] {n t : ℕ}
    (A : InsiderAdversary (bindingScheme C G) n (OracleView.queriesOnly _ _) t) (Q : ℕ) :
    insiderForgeProb A Q ≤
      extractionSuccess (insiderRelay (bindingBase C G) _ _) A Q
          (compiledBy_spbcsComapProofSystem (bindingSetting C G).model _ _
            ((bindingSetting C G).bounds (ringProofFormat C ringMsgLen_le)) _ _ _ _ _)
          (StmtVerifiesRing.extractor (ringMergeBounds C ringMsgLen_le)
            (Falcon512.Ring.ringVerifies G encodeRingMsg _ _ program interp)) +
        (bindingSetting C G).model.ksErrorSlot (max 3258 127) (max 3258 127)
          (ringIopSound G C).error
          (t + Q * (bindingScheme C G).q) :=
  insiderForgeProb_le_of_knowledgeBound (bindsRing_encodeRingMsg G)
    (compiledBy_spbcsComapProofSystem (bindingSetting C G).model _ _
      ((bindingSetting C G).bounds (ringProofFormat C ringMsgLen_le)) _ _ _ _ _)
    (StmtVerifiesRing.knowledgeBound (ringHonest G C) (ringMergeBounds C ringMsgLen_le)
      (ringProofFormat C ringMsgLen_le) _ (ringIopSound G C)) (fun _ _ h => h) A Q

/-- **Joint-security unforgeability of the ring-binding Falcon-512 ring signature**
(`jointForgeProb_le_of_knowledgeBound` at `bindsRing_encodeRingMsg`): the bound of
`bindingScheme.insiderForgeProb_le_extractionSuccess` for the joint-security game, the extraction forger in
MU-EUF-CMA^corr with the ring-aware and the ordinary signing oracle. -/
theorem bindingScheme.jointForgeProb_le_extractionSuccess (G : Signer ringMsgLen)
    [Fintype G.KeyCoins] [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins]
    [DecidableEq G.SignCoins] [Nonempty G.SignCoins] {n t : ℕ}
    (A : JointAdversary (bindingBase C G)
      ((Falcon512.Ring.ringVerifies G encodeRingMsg _ _ program interp).proofSystem
        (ringHonest G C) (ringMergeBounds C ringMsgLen_le) (ringProofFormat C ringMsgLen_le))
      Falcon512.Ring.adm64 n (OracleView.queriesOnly _ _) t) (Q : ℕ) :
    jointForgeProb A Q ≤
      extractionSuccess (jointRelay (bindingBase C G) _ _) A Q
          (compiledBy_spbcsComapProofSystem (bindingSetting C G).model _ _
            ((bindingSetting C G).bounds (ringProofFormat C ringMsgLen_le)) _ _ _ _ _)
          (StmtVerifiesRing.extractor (ringMergeBounds C ringMsgLen_le)
            (Falcon512.Ring.ringVerifies G encodeRingMsg _ _ program interp)) +
        (bindingSetting C G).model.ksErrorSlot (max 3258 127) (max 3258 127)
          (ringIopSound G C).error
          (t + Q * (bindingScheme C G).q) :=
  jointForgeProb_le_of_knowledgeBound (bindsRing_encodeRingMsg G)
    (compiledBy_spbcsComapProofSystem (bindingSetting C G).model _ _
      ((bindingSetting C G).bounds (ringProofFormat C ringMsgLen_le)) _ _ _ _ _)
    (StmtVerifiesRing.knowledgeBound (ringHonest G C) (ringMergeBounds C ringMsgLen_le)
      (ringProofFormat C ringMsgLen_le) _ (ringIopSound G C)) (fun _ _ h => h) A Q

/-- **Completeness of the converted Falcon-512 ring signature, averaged over honest rings**
(`completeWithin_ofBase` at `RefuseAtWithin.refuseWithin` of
`falconBaseSigner_refuseAtWithin`): refusal `0`, rejection as in `convertedScheme.completeAtWithin`. -/
@[headline]
theorem convertedScheme.completeWithin
    (hmsg : msgLen ≤ 2 ^ 19) {εc : ℝ≥0∞}
    (hc : (convertedBase G proofSystem).CorrectWithin εc) :
    (convertedScheme G proofSystem hmsg).CompleteWithin 0
      (εc + (convertedSetting G proofSystem hmsg).model.ringCompletenessError 0 0) := by
  have h : (convertedScheme G proofSystem hmsg).CompleteWithin 0 _ :=
    completeWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _).refuseWithin hc
      (NARG.QROM.Argument.CompleteFor.comap _ _
        (Falcon512.Ring.ringVerifies G (fun _ m => m) _ _ program interp)
        ((ringTranscript G proofSystem).completeFor_toArgument (ringProofFormat proofSystem hmsg)
          (ringHonest G proofSystem) (ringHonest_errorBound G proofSystem) _))
  rwa [ENNReal.coe_zero] at h

/-- **Completeness of the ring-binding Falcon-512 ring signature, averaged over honest rings**
(`completeWithin_ofBase` at `RefuseAtWithin.refuseWithin` of
`falconBaseSigner_refuseAtWithin`): refusal `0`, rejection as in `bindingScheme.completeAtWithin`. -/
@[headline]
theorem bindingScheme.completeWithin (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] {εc : ℝ≥0∞}
    (hc : (bindingBase proofSystem G).CorrectWithin εc) :
    (bindingScheme proofSystem G).CompleteWithin 0
      (εc + (bindingSetting proofSystem G).model.ringCompletenessError 0 0) := by
  have h : (bindingScheme proofSystem G).CompleteWithin 0 _ :=
    completeWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _).refuseWithin hc
      (NARG.QROM.Argument.CompleteFor.comap _ _
        (Falcon512.Ring.ringVerifies G encodeRingMsg _ _ program interp)
        ((ringTranscript G proofSystem).completeFor_toArgument
          (ringProofFormat proofSystem ringMsgLen_le)
          (ringHonest G proofSystem) (ringHonest_errorBound G proofSystem) _))
  rwa [ENNReal.coe_zero] at h

/-- **Anonymity against full key exposure (BKM06 Definition 4, `Q` adaptive challenges) of the
converted Falcon-512 ring signature** (`anonAdvantage_ofBase_le_of_pubOfCoins`): for a
signer whose signatures carry the drawn salt (`hG`) and whose base signer has correctness error
`εc` (`hcorr`), every anonymity adversary (any oracle view, at most `t` queries) has advantage at
most `Q · wiError 0 (Q · |AnonRequest|) + 2Q · εc` (the honest prover has no completeness error and
the signer never refuses). -/
@[headline]
theorem convertedScheme.anonAdvantage_le
    (hmsg : msgLen ≤ 2 ^ 19) (hG : G.CarriesSalt) {εc : ℝ≥0}
    (hcorr : (convertedBase G proofSystem).CorrectWithin εc) {n : ℕ}
    {Vw : OracleView _ _} {t : ℕ}
    (A : AnonAdversary (convertedScheme G proofSystem hmsg) n Vw t) (Q : ℕ) :
    anonAdvantage A Q ≤
      Q * (convertedSetting G proofSystem hmsg).model.wiError 0
          (Q * Fintype.card (AnonRequest (convertedScheme G proofSystem hmsg) n)) +
        2 * Q * εc :=
  (anonAdvantage_ofBase_le_of_pubOfCoins (falconBaseSigner_oracleFree G _)
    (NARG.QROM.Argument.pubWI_ringProofSystem _ _
      (Falcon512.Ring.ringVerifies G (fun _ m => m) _ _ program interp)
      ((ringTranscript G proofSystem).witnessIndistinguishable_toArgument
        (ringProofFormat proofSystem hmsg) (ringHonest G proofSystem)
        (ringHonest_errorBound G proofSystem) _) (SPBCS.wiError_nonneg 0))
    (RingScheme.validChallengeBound_le_card _ _) (falconBaseSigner_pubOfCoins G _ hG) hcorr
    (fun H kc Rg m _ => falconBaseSigner_refusal_le_zero G _ H kc Rg _ m) A Q).trans_eq
    (by simp only [NNReal.coe_zero, mul_zero, add_zero])

/-- **Anonymity against full key exposure (BKM06 Definition 4, `Q` adaptive challenges) of the
ring-binding Falcon-512 ring signature** (`anonAdvantage_ofBase_le_of_pubOfCoins`): the
bound of `convertedScheme.anonAdvantage_le` for `bindingScheme`. -/
@[headline]
theorem bindingScheme.anonAdvantage_le (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] (hG : G.CarriesSalt) {εc : ℝ≥0}
    (hcorr : (bindingBase proofSystem G).CorrectWithin εc) {n : ℕ}
    {Vw : OracleView _ _} {t : ℕ}
    (A : AnonAdversary (bindingScheme proofSystem G) n Vw t) (Q : ℕ) :
    anonAdvantage A Q ≤
      Q * (bindingSetting proofSystem G).model.wiError 0
          (Q * Fintype.card (AnonRequest (bindingScheme proofSystem G) n)) +
        2 * Q * εc :=
  (anonAdvantage_ofBase_le_of_pubOfCoins (falconBaseSigner_oracleFree G _)
    (NARG.QROM.Argument.pubWI_ringProofSystem _ _
      (Falcon512.Ring.ringVerifies G encodeRingMsg _ _ program interp)
      ((ringTranscript G proofSystem).witnessIndistinguishable_toArgument
        (ringProofFormat proofSystem ringMsgLen_le) (ringHonest G proofSystem)
        (ringHonest_errorBound G proofSystem) _) (SPBCS.wiError_nonneg 0))
    (RingScheme.validChallengeBound_le_card _ _) (falconBaseSigner_pubOfCoins G _ hG) hcorr
    (fun H kc Rg m _ => falconBaseSigner_refusal_le_zero G _ H kc Rg _ m) A Q).trans_eq
    (by simp only [NNReal.coe_zero, mul_zero, add_zero])

/-- The converted base signer's messages are inhabited (`Falcon512.Ring.nonempty_msg`). -/
instance baseSigner_nonempty_msg :
    Nonempty (convertedBase G C).Msg :=
  Falcon512.Ring.nonempty_msg G _

/-- **Unforgeability with respect to insider corruption (BKM06 Definition 7) of the converted
Falcon-512 ring signature, by zero knowledge and simulation extraction**
(`RingSignature.Insider.insiderForgeProb_le_zk` at `StmtVerifiesRing.ringArgumentFacts`; no
ring-binding base message needed): for a signer
whose signatures carry the drawn salt (`hG`) and whose base signer has correctness error `εc`
(`hcorr`), the forgery probability of an adversary of BKM06 Definition 7 against `convertedScheme`
is at most the extraction forger's term (`zkRouteTerm`, refusals empty, public values the salts),
`zkError 0 t Q` (the honest prover has no completeness error), the simulation-extraction error
and spBCS's knowledge error at the slot constant at the configuration's largest round error, and
`2 Q εc`. `T`: the
preimage table of the joint simulator. -/
theorem convertedScheme.insiderForgeProb_le_zkForgerTerm
    (hmsg : msgLen ≤ 2 ^ 19) (hG : G.CarriesSalt) {εc : ℝ≥0∞}
    (hcorr : (convertedBase G C).CorrectWithin εc)
    (T : (convertedSetting G C hmsg).model.Preimages) {n t : ℕ}
    (A : InsiderAdversary (convertedScheme G C hmsg) n (OracleView.queriesOnly _ _) t)
    (Q : ℕ) :
    insiderForgeProb A Q ≤
      RingSignature.Insider.zkRouteTerm (ert := Falcon512.Ring.ringVerifies_emptyRingTest ..) A
          (Falcon512.Ring.ringVerifies G (fun _ m => m) _ _ program interp).wit
          (fun _ _ _ _ => False) Prod.fst
          ((ringTranscript G C).viewEncoder 48 (ringMergeBounds C hmsg)) id
          (RealizedProgram.ProofSystem.IOP.simulator
            (C.fieldIopWithSimData (forkLowering C) (Ring.stmtOf (G := G))
              (Ring.ringOk (G := G))))
          T (ringIop G C).extractor Q +
        ENNReal.ofReal ((convertedSetting G C hmsg).model.zkError 0
          t Q) +
        (convertedSetting G C hmsg).model.simExtractionErrorSlot
          (kqOf (ringIop G C).merges (ringIop G C).rounds (max 3258 127) (max 3258 127))
          (maxError (ringIopSound G C).error)
          ((convertedSetting G C hmsg).model.niGrindSimulatorProg
            ((ringTranscript G C).setting 48 (ringMergeBounds C hmsg)).layout
            ((ringTranscript G C).viewEncoder 48 (ringMergeBounds C hmsg)).toViewRead
            (max 3258 127) ((ringTranscript G C).grindSearch 48 (ringMergeBounds C hmsg)) id
            (RealizedProgram.ProofSystem.IOP.simulator
              (C.fieldIopWithSimData (forkLowering C) (Ring.stmtOf (G := G))
                (Ring.ringOk (G := G)))) T).q t Q +
        (convertedSetting G C hmsg).model.ksErrorSlot (max 3258 127) (max 3258 127)
          (ringIopSound G C).error
          (t + Q * (convertedScheme G C hmsg).q) +
        2 * Q * εc :=
  let zkf : (Falcon512.Ring.ringVerifies G (fun _ m => m) _ _ program interp).ZKFacts :=
    ⟨Falcon512.Ring.ringVerifies_emptyRingTest .., Falcon512.Ring.ringVerifies_stmt_injective G _ _ _
      program interp fun _ => Function.injective_id,
      Falcon512.Ring.not_mem_ringHonestRelOf_nil G _ program interp⟩
  have facts := StmtVerifiesRing.ringArgumentFacts (ringHonest G C) (ringMergeBounds C hmsg)
    (ringProofFormat C hmsg) _ (ringHonest_errorBound G C) (ringIopSound G C) zkf T
  RingSignature.Insider.insiderForgeProb_le_zk A zkf.emptyTest (falconBaseSigner_oracleFree G _)
    (falconBaseSigner_pubOfCoins G _ hG) (falconBaseSigner_refusalOfCoins G _) hcorr
    zkf.zkRingHyps facts.covers facts.zk facts.se facts.knowledge.some Q

end GordieHowe.Falcon512.Ring.Native.QROMParams
