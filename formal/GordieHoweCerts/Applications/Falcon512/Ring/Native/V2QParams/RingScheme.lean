-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Ring.Native.V2QParams
public import GordieHowe.Applications.Falcon512.Ring.RingBase
public import GordieHowe.Applications.Falcon512.Ring.RingEncoding
public import GordieHowe.Applications.Ring.ArgumentRing
public import GordieHowe.Applications.Ring.BaseSignerFacts
public import GordieHowe.Applications.Ring.Instance.SPBCSTranscript

@[expose] public section

/-!
# GordieHowe: the Falcon-512 ring signature of `Falcon512.Ring.Native.V2QParams`

The ring signature `ofBase (falconBaseSigner G bmsg) PS adm64` (BKM06 Definition 1,
`GordieHowe/Model/RingSignature/Base.lean`) whose proof system `PS` is the sealed argument of a
configuration of `GordieHoweCerts/Applications/Falcon512/Ring/Native/V2QParams.lean`
(`Configuration.ringArgument` at `configurationAt G`) read at the ring statements of the base
signer (`Argument.ringProofSystem` at `ringStmtVerifies`), and its completeness and anonymity
headlines, each an instance of a generic ring theorem over a non-interactive argument at the
properties of the sealed argument (`ringArgumentFacts`, the instance of
`Configuration.RingArgument.ringArgumentFacts`). The unforgeability headlines are in
`GordieHoweCerts/Applications/Falcon512/Ring/Native/V2QParams/RingForger.lean`.

* **The statements verify Falcon-512 signatures**: `schemeVerifies G` (the configuration's relation
  `Ring.ringRel64 G` at its own witnesses, the honest input of a pair of the ring relation the pair,
  `RingIn`), and `ringStmtVerifies` at the base signer (`Falcon512.Ring.schemeView`).
* **The scheme** `scheme G C hmsg bmsg` at `configurationAt G`'s sealed argument (`ringArg`, its
  acceptance decided by `ringDecAt`) at the configuration's honest strategy; its two shapes:
  `convertedScheme G C hmsg` (`bmsg R m = m`) and `bindingScheme C G` (`bmsg = encodeRingMsg`, the
  message followed by the ring, at `ringMsgLen`, which binds the ring: `bindsRing_encodeRingMsg`).
* **The headlines**: `convertedScheme.completeAtWithin`, `bindingScheme.completeAtWithin`
  (`completeAtWithin_ofBase` at the completeness of the sealed argument read at ring statements,
  `Argument.CompleteFor.comap`: refusal `0`, rejection at most the signer's correctness error plus
  the sealed argument's completeness error `ringCompletenessError`) and their averaged forms
  `convertedScheme.completeWithin`, `bindingScheme.completeWithin`;
  `convertedScheme.anonAdvantage_le`, `bindingScheme.anonAdvantage_le`
  (`anonAdvantage_ofBase_le_of_pubOfCoins` at `Argument.pubWI_ringProofSystem` of the sealed
  argument's witness indistinguishability: the salt is read off the coins for a signer carrying it,
  `Signer.CarriesSalt`; no refusal; at most `card (AnonRequest …)` valid challenges).
-/

namespace GordieHowe.Falcon512.Ring.Native.V2QParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
  GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Ring GordieHowe.RingSignature
  GordieHowe.Configuration
open Generated.Falcon512.Ring.Native.V2QParams.Program (program)
open Generated.Falcon512.Ring.Native.V2QParams (interp ProofSystems)
open _root_.GordieHowe.Falcon512.Ring.Native (CoreWit)
open scoped NNReal ENNReal

variable {msgLen : ℕ} (G : Signer msgLen)

/-! ## The configuration's honest strategy -/

/-- **The honest strategy of `configurationAt G` has completeness errors summing to `0`**
(`honestStrategy_delta`), the strategy's error `err` the sealed argument's instances read. -/
theorem strategy_err : ∑ k, (configurationAt G).strategy.δ k = 0 :=
  honestStrategy_delta

/-! ## The statements verify Falcon-512 signatures -/

/-- **The ring statements of `configurationAt G` verify Falcon-512 signatures** for the ring
relation on rings of `64` keys (`GordieHowe.Ring.SchemeVerifies` at `ringAdm64`): statements checked
by `ringOk`; a witness of the configuration's relation (`Ring.ringRel64 G`) is a ring witness; the
honest input of a pair of the ring relation is the pair (`RingIn`), whose program statement is the
frontend's (`Ring.relH`). -/
def schemeVerifies :
    SchemeVerifies (Native.scheme G) 64 (Ring.ringRel64 G)
      (ringHonestRel G (Ring.relH G program interp)) Falcon512.Ring.ringAdm64 where
  check := Ring.ringOk
  wit _ w := w
  sound _ _ _ h := h
  input x w h := ⟨x, w, h⟩
  check_eq_true x w h := Ring.RingIn.ringOk_x (G := G) ⟨x, w, h⟩
  input_mem x w h := ⟨Ring.RingIn.ringOk_x (G := G) ⟨x, w, h⟩, rfl⟩

/-! ## The base signer and the scheme -/

variable (C : ProofSystems) (hmsg : msgLen ≤ 2 ^ 19)

/-- **The sealed argument of `configurationAt G`** at its honest strategy
(`Configuration.ringArgument`). -/
noncomputable abbrev ringArg :=
  (configurationAt G).ringArgument (configurationAt_facts hmsg) C (configurationAt G).strategy

/-- **The decision of `ringArg`'s acceptance** (`Configuration.ringDec`). -/
noncomputable abbrev ringDecAt :=
  (configurationAt G).ringDec (configurationAt_facts hmsg) (configurationAt_sealedFacts G) C
    (configurationAt G).strategy

variable {RMsg : Type} [Fintype RMsg] [DecidableEq RMsg]

/-- **The Falcon-512 base signer of the scheme**: `falconBaseSigner G bmsg` on the oracle of
`ringArg G C hmsg`. -/
abbrev baseSigner (bmsg : KeyRing _root_.GordieHowe.Falcon512.PublicKey 64 → RMsg →
    (Fin msgLen → UInt8)) :=
  falconBaseSigner («X» := Bits ((configurationAt G).ringQueryBits (configurationAt_facts hmsg) C))
    («Y» := XOut ((configurationAt G).ringDigestLen (configurationAt_facts hmsg) C)
      ((configurationAt G).ringAnswerExtra (configurationAt_facts hmsg) C))
    (N := 64) G bmsg

/-- **The ring statements of the base signer verify its signatures** on rings of `64` keys
(`Falcon512.Ring.schemeView`'s `stmtVerifiesRing` at `schemeVerifies G`). -/
noncomputable abbrev ringStmtVerifies
    (bmsg : KeyRing _root_.GordieHowe.Falcon512.PublicKey 64 → RMsg → (Fin msgLen → UInt8)) :=
  (Falcon512.Ring.schemeView G bmsg
    (Bits ((configurationAt G).ringQueryBits (configurationAt_facts hmsg) C))
    (XOut ((configurationAt G).ringDigestLen (configurationAt_facts hmsg) C)
      ((configurationAt G).ringAnswerExtra (configurationAt_facts hmsg) C))).stmtVerifiesRing
    (schemeVerifies G) Falcon512.Ring.adm64_iff

/-- **The Falcon-512 ring signature of `Falcon512.Ring.Native.V2QParams`** at the base message
`bmsg`: `ofBase (baseSigner G C hmsg bmsg) PS adm64` with `PS` the sealed argument `ringArg G C hmsg`
read at the base signer's ring statements (`ringStmtVerifies`), on rings of exactly `64` keys. -/
noncomputable abbrev scheme
    (bmsg : KeyRing _root_.GordieHowe.Falcon512.PublicKey 64 → RMsg → (Fin msgLen → UInt8)) :=
  ofBase (baseSigner G C hmsg bmsg)
    ((ringArg G C hmsg).ringProofSystem (ringDecAt G C hmsg)
      (ringStmtVerifies G C hmsg bmsg).stmt (ringStmtVerifies G C hmsg bmsg).check
      (ringStmtVerifies G C hmsg bmsg).input) Falcon512.Ring.adm64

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

variable [Fintype G.KeyCoins] [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins]
  [DecidableEq G.SignCoins] [Nonempty G.SignCoins]

/-- **Completeness per key of the converted Falcon-512 ring signature**
(`completeAtWithin_ofBase` at the completeness of the sealed argument read at ring statements,
`Argument.CompleteFor.comap`): for a Falcon signer whose base signer has correctness error `εc`
(`hc`), at every key and every ring of `64` keys holding it, `convertedScheme` refuses with
probability `0` (`falconBaseSigner_refuseAtWithin`) and is rejected with probability at most `εc`
plus the sealed argument's completeness error `ringCompletenessError` at the configuration's honest
strategy and the base signer's `0` oracle queries. -/
@[headline]
theorem convertedScheme.completeAtWithin {εc : ℝ≥0∞}
    (hc : (convertedBase G proofSystem hmsg).CorrectWithin εc) :
    (convertedScheme G proofSystem hmsg).CompleteAtWithin 0
      (εc + (configurationAt G).ringCompletenessError (configurationAt_facts hmsg) proofSystem
        (configurationAt G).strategy 0) := by
  have h : (convertedScheme G proofSystem hmsg).CompleteAtWithin 0 _ :=
    completeAtWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _) hc
      (NARG.QROM.Argument.CompleteFor.comap _ _ (ringStmtVerifies G proofSystem hmsg fun _ m => m)
        (ringArgumentFacts G hmsg proofSystem (configurationAt G).strategy (fun _ => false)
          none).complete)
  exact h

/-- **Completeness per key of the ring-binding Falcon-512 ring signature**
(`completeAtWithin_ofBase`): the bound of `convertedScheme.completeAtWithin` for `bindingScheme`. -/
@[headline]
theorem bindingScheme.completeAtWithin (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] {εc : ℝ≥0∞}
    (hc : (bindingBase proofSystem G).CorrectWithin εc) :
    (bindingScheme proofSystem G).CompleteAtWithin 0
      (εc + (configurationAt G).ringCompletenessError (configurationAt_facts ringMsgLen_le)
        proofSystem (configurationAt G).strategy 0) := by
  have h : (bindingScheme proofSystem G).CompleteAtWithin 0 _ :=
    completeAtWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _) hc
      (NARG.QROM.Argument.CompleteFor.comap _ _
        (ringStmtVerifies G proofSystem ringMsgLen_le encodeRingMsg)
        (ringArgumentFacts G ringMsgLen_le proofSystem (configurationAt G).strategy
          (fun _ => false) none).complete)
  exact h

/-- **Completeness of the converted Falcon-512 ring signature, averaged over honest rings**
(`completeWithin_ofBase` at `RefuseAtWithin.refuseWithin` of `falconBaseSigner_refuseAtWithin`):
refusal `0`, rejection as in `convertedScheme.completeAtWithin`. -/
@[headline]
theorem convertedScheme.completeWithin {εc : ℝ≥0∞}
    (hc : (convertedBase G proofSystem hmsg).CorrectWithin εc) :
    (convertedScheme G proofSystem hmsg).CompleteWithin 0
      (εc + (configurationAt G).ringCompletenessError (configurationAt_facts hmsg) proofSystem
        (configurationAt G).strategy 0) := by
  have h : (convertedScheme G proofSystem hmsg).CompleteWithin 0 _ :=
    completeWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _).refuseWithin hc
      (NARG.QROM.Argument.CompleteFor.comap _ _ (ringStmtVerifies G proofSystem hmsg fun _ m => m)
        (ringArgumentFacts G hmsg proofSystem (configurationAt G).strategy (fun _ => false)
          none).complete)
  exact h

/-- **Completeness of the ring-binding Falcon-512 ring signature, averaged over honest rings**
(`completeWithin_ofBase` at `RefuseAtWithin.refuseWithin` of `falconBaseSigner_refuseAtWithin`):
refusal `0`, rejection as in `bindingScheme.completeAtWithin`. -/
@[headline]
theorem bindingScheme.completeWithin (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] {εc : ℝ≥0∞}
    (hc : (bindingBase proofSystem G).CorrectWithin εc) :
    (bindingScheme proofSystem G).CompleteWithin 0
      (εc + (configurationAt G).ringCompletenessError (configurationAt_facts ringMsgLen_le)
        proofSystem (configurationAt G).strategy 0) := by
  have h : (bindingScheme proofSystem G).CompleteWithin 0 _ :=
    completeWithin_ofBase _ _ _ (falconBaseSigner_refuseAtWithin G _ _).refuseWithin hc
      (NARG.QROM.Argument.CompleteFor.comap _ _
        (ringStmtVerifies G proofSystem ringMsgLen_le encodeRingMsg)
        (ringArgumentFacts G ringMsgLen_le proofSystem (configurationAt G).strategy
          (fun _ => false) none).complete)
  exact h

/-- **Anonymity against full key exposure (BKM06 Definition 4, `Q` adaptive challenges) of the
converted Falcon-512 ring signature** (`anonAdvantage_ofBase_le_of_pubOfCoins` at the witness
indistinguishability of the sealed argument, `Argument.pubWI_ringProofSystem`): for a signer whose
signatures carry the drawn salt (`hG`) and whose base signer has correctness error `εc`
(`hcorr`), every anonymity adversary (any oracle view, at most `t` queries) has advantage at most
`Q · wiError 0 (Q · |AnonRequest|) + 2Q · εc` at the sealed setting (the honest strategy has no
completeness error, `strategy_err`, and the signer never refuses). -/
@[headline]
theorem convertedScheme.anonAdvantage_le (hG : G.CarriesSalt) {εc : ℝ≥0}
    (hcorr : (convertedBase G proofSystem hmsg).CorrectWithin εc) {n : ℕ}
    {Vw : OracleView _ _} {t : ℕ}
    (A : AnonAdversary (convertedScheme G proofSystem hmsg) n Vw t) (Q : ℕ) :
    anonAdvantage A Q ≤
      Q * (sealedSetting msgLen G hmsg proofSystem).model.wiError 0
          (Q * Fintype.card (AnonRequest (convertedScheme G proofSystem hmsg) n)) +
        2 * Q * εc := by
  have hwi := (ringArgumentFacts G hmsg proofSystem (configurationAt G).strategy (fun _ => false)
    none).wi
  rw [strategy_err] at hwi
  exact (anonAdvantage_ofBase_le_of_pubOfCoins (falconBaseSigner_oracleFree G _)
    (NARG.QROM.Argument.pubWI_ringProofSystem _ _ (ringStmtVerifies G proofSystem hmsg fun _ m => m)
      hwi (SPBCS.wiError_nonneg 0))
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
      Q * (sealedSetting ringMsgLen G ringMsgLen_le proofSystem).model.wiError 0
          (Q * Fintype.card (AnonRequest (bindingScheme proofSystem G) n)) +
        2 * Q * εc := by
  have hwi := (ringArgumentFacts G ringMsgLen_le proofSystem (configurationAt G).strategy
    (fun _ => false) none).wi
  rw [strategy_err] at hwi
  exact (anonAdvantage_ofBase_le_of_pubOfCoins (falconBaseSigner_oracleFree G _)
    (NARG.QROM.Argument.pubWI_ringProofSystem _ _
      (ringStmtVerifies G proofSystem ringMsgLen_le encodeRingMsg) hwi (SPBCS.wiError_nonneg 0))
    (RingScheme.validChallengeBound_le_card _ _) (falconBaseSigner_pubOfCoins G _ hG) hcorr
    (fun H kc Rg m _ => falconBaseSigner_refusal_le_zero G _ H kc Rg _ m) A Q).trans_eq
    (by simp only [NNReal.coe_zero, mul_zero, add_zero])

end GordieHowe.Falcon512.Ring.Native.V2QParams
