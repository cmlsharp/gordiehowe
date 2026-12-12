-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.V2QParams
public import GordieHowe.Applications.Falcon512.Ring.RingBase
public import GordieHowe.Applications.Falcon512.Ring.RingEncoding
public import GordieHowe.Applications.Configuration.RingArgument
public import GordieHowe.Applications.Ring.BaseSignerFacts

@[expose] public section

/-!
# GordieHowe: the Falcon-512 ring signature of `Falcon512.Ring.Carrier.V2QParams`

The ring signature `ofBase (falconBaseSigner G bmsg) PS adm64` (BKM06 Definition 1,
`GordieHowe/Model/RingSignature/Base.lean`) whose proof system `PS` is the sealed argument of a
configuration of `GordieHoweCerts/Applications/Falcon512/Ring/Carrier/V2QParams.lean`
(`Configuration.ringArgument` at `configurationAt G`) read at the ring statements of the base signer
(`Argument.ringProofSystem` at `ringStmtVerifies`), and its completeness and anonymity headlines,
each an instance of a generic ring theorem over a non-interactive argument at the properties of the
sealed argument (`Configuration.RingArgument.ringArgumentFacts`). The unforgeability headlines are
in `GordieHoweCerts/Applications/Falcon512/Ring/Carrier/V2QParams/RingForger.lean`.

The configuration `configurationAt G` is stated at a signer `G` of every message length; its facts
hold at `msgLen ≤ 2^19`.

* **The statements verify Falcon-512 signatures**: `schemeVerifies G` (the configuration's
  relation `Ring.ringRel64 G` at its own witnesses, the honest input of a pair of the ring relation
  the pair, `RingIn`), and `ringStmtVerifies` at the base signer.
* **The scheme** `scheme G C hmsg bmsg` at `configurationAt G`'s sealed argument (`ringArg`, its
  acceptance decided by `ringDecAt`) at the configuration's honest strategy, on the base signer
  `baseSigner G C hmsg bmsg` at any base message `bmsg` of the ring and a ring message; its two
  shapes: `convertedScheme G C hmsg` (`bmsg R m = m`, converted signatures) and `bindingScheme C G`
  (`bmsg = encodeRingMsg`, the message followed by the ring, at `ringMsgLen`, which binds the ring:
  `bindsRing_encodeRingMsg`).
* **The headlines**: `convertedScheme.completeAtWithin`, `bindingScheme.completeAtWithin`
  (`completeAtWithin_ofBase` at the completeness of the sealed argument read at ring statements,
  `Argument.CompleteFor.comap`: refusal `0`, rejection at most the signer's correctness error plus
  the sealed argument's completeness error `ringCompletenessError` at the configuration's honest
  strategy) and their averaged forms `convertedScheme.completeWithin`,
  `bindingScheme.completeWithin` (`completeWithin_ofBase` at `RefuseAtWithin.refuseWithin`);
  `convertedScheme.anonAdvantage_le`, `bindingScheme.anonAdvantage_le`
  (`anonAdvantage_ofBase_le_of_pubOfCoins` at `Argument.pubWI_ringProofSystem` of the sealed
  argument's witness indistinguishability: the salt is read off the coins for a signer carrying it,
  `Signer.CarriesSalt`; no refusal; at most `card (AnonRequest …)` valid challenges, at the sealed
  setting's `wiError 0`).
-/

namespace GordieHowe.Falcon512.Ring.Carrier.V2QParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
  GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Ring GordieHowe.RingSignature
  GordieHowe.Configuration
open Generated.Falcon512.Ring.Carrier.V2QParams.Program (program)
open Generated.Falcon512.Ring.Carrier.V2QParams (interp ProofSystems)
open _root_.GordieHowe.Falcon512.Ring.Native (CoreWit)
open _root_.GordieHowe.Falcon512.Ring (RingIn relH)
open scoped NNReal ENNReal

/-- **The equality of the statements of `configurationAt G`, decided computably**: the ring
statements' (`Ring.RStmt G`); the extractors of the sealed argument read it. -/
instance (priority := high) configurationAt_decEq {msgLen : ℕ} (G : Signer msgLen) :
    DecidableEq (configurationAt G).Stmt :=
  inferInstanceAs (DecidableEq (Ring.RStmt G))

/-! ## The configuration's honest strategy -/

variable {msgLen : ℕ} (G : Signer msgLen)

/-- **The honest strategy of `configurationAt G` has completeness error `0`**
(`honestStrategy_delta`). -/
theorem strategy_err : (configurationAt G).err (configurationAt G).strategy = 0 :=
  honestStrategy_delta G

/-! The named objects of the sealed argument of `configurationAt G` at messages of at most `2^19`
bytes (`At.sealedSetting`, `At.sealedExtractor`, `At.sealedSimulatorQROM`, …) and the properties
of its sealed argument (`At.ringArgumentFacts`), as instances of the families
`GordieHowe.Configuration.Sealed` and `GordieHowe.Configuration.RingArgument`, so the routes'
extractors and simulators read the configuration's own objects, which have compiled code. Their
statements name the instances of the enclosing namespace (`ringIop G`, `ringTranscript G`). -/

instantiate_config GordieHowe.Falcon512.Ring.Carrier.V2QParams.At
  from [GordieHowe.Configuration.Sealed] {msgLen : ℕ} (G : Signer msgLen)
    (hmsg : msgLen ≤ 2 ^ 19)
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Ring.Carrier.V2QParams.Params.params
      Generated.Falcon512.Ring.Carrier.V2QParams.Program.program
      Generated.Falcon512.Ring.Carrier.V2QParams.interp) =>
    (R := configurationAt G) (F := configurationAt_facts G hmsg) (C := C) at proofSystem

instantiate_config GordieHowe.Falcon512.Ring.Carrier.V2QParams.At
  from [GordieHowe.Configuration.RingArgument] {msgLen : ℕ} (G : Signer msgLen)
    (hmsg : msgLen ≤ 2 ^ 19)
    (C : RealizedProgram.ProofSystem Generated.Falcon512.Ring.Carrier.V2QParams.Params.params
      Generated.Falcon512.Ring.Carrier.V2QParams.Program.program
      Generated.Falcon512.Ring.Carrier.V2QParams.interp) =>
    (R := configurationAt G) (F := configurationAt_facts G hmsg)
    (SF := configurationAt_sealedFacts G) (C := C)

/-! ## The statements verify Falcon-512 signatures -/

/-- **The ring statements of `configurationAt G` verify Falcon-512 signatures** for the ring
relation on rings of `64` keys (`GordieHowe.Ring.SchemeVerifies` at `Ring.ringAdm64`): statements
checked by `Ring.ringOk`; a witness of the configuration's relation (`Ring.ringRel64 G`) is a ring
witness; the honest input of a pair of the ring relation is the pair (`RingIn`), whose program
statement is the frontend's (`relH`). -/
def schemeVerifies :
    SchemeVerifies (Native.scheme G) 64 (Ring.ringRel64 G)
      (ringHonestRel G (relH G program interp)) Ring.ringAdm64 where
  check := Ring.ringOk
  wit _ w := w
  sound _ _ _ h := h
  input x w h := ⟨x, w, h⟩
  check_eq_true x w h := RingIn.ringOk_x (G := G) ⟨x, w, h⟩
  input_mem x w h := ⟨RingIn.ringOk_x (G := G) ⟨x, w, h⟩, rfl⟩

/-! ## The base signer and the scheme -/

variable (C : ProofSystems) (hmsg : msgLen ≤ 2 ^ 19)

/-- **The sealed argument of `configurationAt G`** at its honest strategy
(`Configuration.ringArgument`). -/
noncomputable abbrev ringArg :=
  (configurationAt G).ringArgument (configurationAt_facts G hmsg) C (configurationAt G).strategy

/-- **The decision of `ringArg`'s acceptance** (`Configuration.ringDec`). -/
noncomputable abbrev ringDecAt :=
  (configurationAt G).ringDec (configurationAt_facts G hmsg) (configurationAt_sealedFacts G) C
    (configurationAt G).strategy

variable [Fintype G.KeyCoins] [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins]
  [DecidableEq G.SignCoins] [Nonempty G.SignCoins]

variable {RMsg : Type} [Fintype RMsg] [DecidableEq RMsg]

/-- **The Falcon-512 base signer of the scheme**: `falconBaseSigner G bmsg` on the oracle of
`ringArg G C hmsg`. -/
abbrev baseSigner (bmsg : KeyRing _root_.GordieHowe.Falcon512.PublicKey 64 → RMsg →
    (Fin msgLen → UInt8)) :=
  falconBaseSigner
    («X» := Bits ((configurationAt G).ringQueryBits (configurationAt_facts G hmsg) C))
    («Y» := XOut ((configurationAt G).ringDigestLen (configurationAt_facts G hmsg) C)
      ((configurationAt G).ringAnswerExtra (configurationAt_facts G hmsg) C))
    (N := 64) G bmsg

/-- **The ring statements of the base signer verify its signatures** on rings of exactly `64` keys
(`SchemeView.stmtVerifiesRing` at `schemeVerifies G`). -/
noncomputable abbrev ringStmtVerifies (bmsg : KeyRing _root_.GordieHowe.Falcon512.PublicKey 64 →
    RMsg → (Fin msgLen → UInt8)) :=
  (Falcon512.Ring.schemeView G bmsg
    (Bits ((configurationAt G).ringQueryBits (configurationAt_facts G hmsg) C))
    (XOut ((configurationAt G).ringDigestLen (configurationAt_facts G hmsg) C)
      ((configurationAt G).ringAnswerExtra (configurationAt_facts G hmsg) C))).stmtVerifiesRing
    (schemeVerifies G) Falcon512.Ring.adm64_iff

/-- **The Falcon-512 ring signature of `Falcon512.Ring.Carrier.V2QParams`** at the base message
`bmsg`: `ofBase (baseSigner G C hmsg bmsg) PS adm64` with `PS` the sealed argument
`ringArg G C hmsg` read at the base signer's ring statements (`ringStmtVerifies`), on rings of
exactly `64` keys. -/
noncomputable abbrev scheme (bmsg : KeyRing _root_.GordieHowe.Falcon512.PublicKey 64 → RMsg →
    (Fin msgLen → UInt8)) :=
  ofBase (baseSigner G C hmsg bmsg)
    ((ringArg G C hmsg).ringProofSystem (ringDecAt G C hmsg) (ringStmtVerifies G C hmsg bmsg).stmt
      (ringStmtVerifies G C hmsg bmsg).check (ringStmtVerifies G C hmsg bmsg).input)
    Falcon512.Ring.adm64

/-- **The converted Falcon-512 ring signature** (`bmsg R m = m`): `scheme` at the ring message as
the base message. -/
noncomputable abbrev convertedScheme :=
  scheme G C hmsg (RMsg := Fin msgLen → UInt8) fun _ m => m

/-- **The ring-binding Falcon-512 ring signature** (`bmsg = encodeRingMsg`: the `32`-byte message
followed by the ring, `ringMsgLen` bytes): `scheme` at a signer of `ringMsgLen`-byte messages. -/
noncomputable abbrev bindingScheme (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] :=
  scheme G C ringMsgLen_le encodeRingMsg

/-- **The base signer of `convertedScheme`**: `baseSigner` at the ring message as the base
message. -/
abbrev convertedBase := baseSigner G C hmsg (RMsg := Fin msgLen → UInt8) fun _ m => m

/-- **The base signer of `bindingScheme`**: `baseSigner` at the ring-binding base message
`encodeRingMsg`. -/
abbrev bindingBase (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] :=
  baseSigner G C ringMsgLen_le encodeRingMsg

/-! ## The headlines -/

omit [Fintype G.KeyCoins] [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins]
  [DecidableEq G.SignCoins] in
/-- **Completeness per key of the converted Falcon-512 ring signature**
(`completeAtWithin_ofBase` at the completeness of the sealed argument read at ring statements,
`Argument.CompleteFor.comap`): for a Falcon signer whose base signer has correctness error `εc`
(`hc`), at every key and every ring of `64` keys holding it, `convertedScheme` refuses with
probability `0` (`falconBaseSigner_refuseAtWithin`) and is rejected with probability at most `εc`
plus the sealed argument's completeness error `ringCompletenessError` at the configuration's honest
strategy (completeness error `0`, `strategy_err`) and the base signer's `0` oracle queries. -/
@[headline]
theorem convertedScheme.completeAtWithin {εc : ℝ≥0∞}
    (hc : (convertedBase G proofSystem hmsg).CorrectWithin εc) :
    (convertedScheme G proofSystem hmsg).CompleteAtWithin 0
      (εc + (configurationAt G).ringCompletenessError (configurationAt_facts G hmsg) proofSystem
        (configurationAt G).strategy 0) :=
  completeAtWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _) hc
    (NARG.QROM.Argument.CompleteFor.comap _ _ (ringStmtVerifies G proofSystem hmsg fun _ m => m)
      (RingArgument.ringArgumentFacts (configurationAt G) (configurationAt_facts G hmsg)
        (configurationAt_sealedFacts G) proofSystem (configurationAt G).strategy
        (fun _ => false) none).complete)

/-- **Completeness per key of the ring-binding Falcon-512 ring signature**
(`completeAtWithin_ofBase`): the bound of `convertedScheme.completeAtWithin` for `bindingScheme`. -/
@[headline]
theorem bindingScheme.completeAtWithin (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] {εc : ℝ≥0∞}
    (hc : (bindingBase proofSystem G).CorrectWithin εc) :
    (bindingScheme proofSystem G).CompleteAtWithin 0
      (εc + (configurationAt G).ringCompletenessError (configurationAt_facts G ringMsgLen_le)
        proofSystem (configurationAt G).strategy 0) :=
  completeAtWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _) hc
    (NARG.QROM.Argument.CompleteFor.comap _ _
      (ringStmtVerifies G proofSystem ringMsgLen_le encodeRingMsg)
      (RingArgument.ringArgumentFacts (configurationAt G) (configurationAt_facts G ringMsgLen_le)
        (configurationAt_sealedFacts G) proofSystem (configurationAt G).strategy
        (fun _ => false) none).complete)

omit [DecidableEq G.KeyCoins] [DecidableEq G.SignCoins] in
/-- **Completeness of the converted Falcon-512 ring signature, averaged over honest rings**
(`completeWithin_ofBase` at `RefuseAtWithin.refuseWithin` of
`falconBaseSigner_refuseAtWithin`): refusal `0`, rejection as in
`convertedScheme.completeAtWithin`. -/
@[headline]
theorem convertedScheme.completeWithin {εc : ℝ≥0∞}
    (hc : (convertedBase G proofSystem hmsg).CorrectWithin εc) :
    (convertedScheme G proofSystem hmsg).CompleteWithin 0
      (εc + (configurationAt G).ringCompletenessError (configurationAt_facts G hmsg) proofSystem
        (configurationAt G).strategy 0) :=
  completeWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _).refuseWithin hc
    (NARG.QROM.Argument.CompleteFor.comap _ _ (ringStmtVerifies G proofSystem hmsg fun _ m => m)
      (RingArgument.ringArgumentFacts (configurationAt G) (configurationAt_facts G hmsg)
        (configurationAt_sealedFacts G) proofSystem (configurationAt G).strategy
        (fun _ => false) none).complete)

/-- **Completeness of the ring-binding Falcon-512 ring signature, averaged over honest rings**
(`completeWithin_ofBase` at `RefuseAtWithin.refuseWithin` of
`falconBaseSigner_refuseAtWithin`): refusal `0`, rejection as in
`bindingScheme.completeAtWithin`. -/
@[headline]
theorem bindingScheme.completeWithin (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] {εc : ℝ≥0∞}
    (hc : (bindingBase proofSystem G).CorrectWithin εc) :
    (bindingScheme proofSystem G).CompleteWithin 0
      (εc + (configurationAt G).ringCompletenessError (configurationAt_facts G ringMsgLen_le)
        proofSystem (configurationAt G).strategy 0) :=
  completeWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _).refuseWithin hc
    (NARG.QROM.Argument.CompleteFor.comap _ _
      (ringStmtVerifies G proofSystem ringMsgLen_le encodeRingMsg)
      (RingArgument.ringArgumentFacts (configurationAt G) (configurationAt_facts G ringMsgLen_le)
        (configurationAt_sealedFacts G) proofSystem (configurationAt G).strategy
        (fun _ => false) none).complete)

omit [DecidableEq G.KeyCoins] in
/-- **Anonymity against full key exposure (BKM06 Definition 4, `Q` adaptive challenges) of the
converted Falcon-512 ring signature** (`anonAdvantage_ofBase_le_of_pubOfCoins` at the witness
indistinguishability of the sealed argument, `Argument.pubWI_ringProofSystem`): for a signer whose
signatures carry the drawn salt (`hG`) and whose base signer has correctness error `εc` (`hcorr`),
every anonymity adversary (any oracle view, at most `t` queries) has advantage at most
`Q · wiError 0 (Q · |AnonRequest|) + 2Q · εc` at the sealed setting (the honest strategy has no
completeness error, `strategy_err`, and the signer never refuses). -/
@[headline]
theorem convertedScheme.anonAdvantage_le (hG : G.CarriesSalt) {εc : ℝ≥0}
    (hcorr : (convertedBase G proofSystem hmsg).CorrectWithin εc) {n : ℕ}
    {Vw : OracleView _ _} {t : ℕ}
    (A : AnonAdversary (convertedScheme G proofSystem hmsg) n Vw t) (Q : ℕ) :
    anonAdvantage A Q ≤
      Q * (Sealed.setting (configurationAt G) (configurationAt_facts G hmsg)
          proofSystem).model.wiError 0
          (Q * Fintype.card (AnonRequest (convertedScheme G proofSystem hmsg) n)) +
        2 * Q * εc := by
  have hwi := (RingArgument.ringArgumentFacts (configurationAt G) (configurationAt_facts G hmsg)
    (configurationAt_sealedFacts G) proofSystem (configurationAt G).strategy
    (fun _ => false) none).wi
  rw [strategy_err] at hwi
  exact (anonAdvantage_ofBase_le_of_pubOfCoins (falconBaseSigner_oracleFree G _)
    (NARG.QROM.Argument.pubWI_ringProofSystem _ _
      (ringStmtVerifies G proofSystem hmsg fun _ m => m) hwi (SPBCS.wiError_nonneg 0))
    (RingScheme.validChallengeBound_le_card _ _) (falconBaseSigner_pubOfCoins G _ hG) hcorr
    (fun H kc Rg m _ => falconBaseSigner_refusal_le_zero G _ H kc Rg _ m) A Q).trans_eq
    (by simp only [NNReal.coe_zero, mul_zero, add_zero])

/-- **Anonymity against full key exposure (BKM06 Definition 4, `Q` adaptive challenges) of the
ring-binding Falcon-512 ring signature** (`anonAdvantage_ofBase_le_of_pubOfCoins`): the bound of
`convertedScheme.anonAdvantage_le` for `bindingScheme`. -/
@[headline]
theorem bindingScheme.anonAdvantage_le (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] (hG : G.CarriesSalt) {εc : ℝ≥0}
    (hcorr : (bindingBase proofSystem G).CorrectWithin εc) {n : ℕ}
    {Vw : OracleView _ _} {t : ℕ}
    (A : AnonAdversary (bindingScheme proofSystem G) n Vw t) (Q : ℕ) :
    anonAdvantage A Q ≤
      Q * (Sealed.setting (configurationAt G) (configurationAt_facts G ringMsgLen_le)
          proofSystem).model.wiError 0
          (Q * Fintype.card (AnonRequest (bindingScheme proofSystem G) n)) +
        2 * Q * εc := by
  have hwi := (RingArgument.ringArgumentFacts (configurationAt G)
    (configurationAt_facts G ringMsgLen_le) (configurationAt_sealedFacts G) proofSystem
    (configurationAt G).strategy (fun _ => false) none).wi
  rw [strategy_err] at hwi
  exact (anonAdvantage_ofBase_le_of_pubOfCoins (falconBaseSigner_oracleFree G _)
    (NARG.QROM.Argument.pubWI_ringProofSystem _ _
      (ringStmtVerifies G proofSystem ringMsgLen_le encodeRingMsg) hwi (SPBCS.wiError_nonneg 0))
    (RingScheme.validChallengeBound_le_card _ _) (falconBaseSigner_pubOfCoins G _ hG) hcorr
    (fun H kc Rg m _ => falconBaseSigner_refusal_le_zero G _ H kc Rg _ m) A Q).trans_eq
    (by simp only [NNReal.coe_zero, mul_zero, add_zero])

/-- The converted base signer's messages are inhabited (`Falcon512.Ring.nonempty_msg`). -/
instance baseSigner_nonempty_msg :
    Nonempty (convertedBase G C hmsg).Msg :=
  Falcon512.Ring.nonempty_msg G _

end GordieHowe.Falcon512.Ring.Carrier.V2QParams
