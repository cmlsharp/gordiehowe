-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Configuration.Sealed
public import GordieHowe.ProofSystem.Program.Transcript.RingArgument

@[expose] public section

/-!
# The argument of a sealed configuration, for the ring theorems

The properties the ring theorems read (`NARG.QROM.RingArgumentFacts`) at the sealed argument of a
configuration with sealed facts (the V2 and V2Q configurations): the transcript instance
`ProofSystemTranscript.sealedRingArgumentFacts` at the configuration's transcript, salt length,
proof bound `proofBound` and query figure `kq`. It reads the transcript lemmas directly; the fact
bundles of the configuration (`KnowledgeFacts`, `PrivacyFacts`) are not used.

- `Configuration.RingArgument.honestProver` (a template, instance `ringHonestProver`): the honest
  prover the sealed argument compiles.
- `Configuration.ringArgument R F C H`: the sealed argument at the strategy `H`;
  `Configuration.ringDec`: the decision of its verifier's acceptance.
- `Configuration.RingArgument.ringArgumentFacts` (a template, instance `ringArgumentFacts`): its
  `RingArgumentFacts` for the relation `rel` at the extractor `Sealed.extractor`, the honest inputs
  of `H`, the sealed simulator `Sealed.simulatorQROM`, at the errors of the strategy `err H` and the
  sealed simulation-extraction error `Sealed.simExtractionErrorQROM`.
-/

namespace GordieHowe.Configuration

open IOP IOP.ProtocolSpec IOP.SPTerm GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations
open RealizedProgram.ProofSystem.IOP (sealedHonest)
open Common
open scoped NNReal ENNReal

variable (R : Configuration) (F : R.GrantedFacts)

namespace RingArgument

/-- **The honest prover the sealed argument compiles at the strategy `H`**
(`Common.honestProver`). A template of the family `RingArgument`: its instance states its type at
the configuration's own IOP, so the instance of `ringArgumentFacts`, which reads the argument's
coins through it, states those coins at that IOP as well. -/
@[config_template ringHonestProver]
abbrev honestProver (C : R.ProofSystem) {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) : (R.iop C).Honest (R.sim C) Inp (R.hrel relH) :=
  Common.honestProver R F C H

end RingArgument

/-- **The sealed argument of the configuration at the strategy `H`**
(`ProofSystemTranscript.toArgumentSealed` at the transcript, the salt length `kS`, the proof bound
`proofBound`, the query figure `kq` and the honest prover `RingArgument.honestProver`). -/
noncomputable abbrev ringArgument (C : R.ProofSystem) {Inp : Type}
    {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) :=
  (R.T C).toArgumentSealed R.kS (F.hb C) (Sealed.proofFormat R F C)
    (RingArgument.honestProver R F C H) R.kq

/-- **The oracle inputs of the configuration's sealed argument**: `queryBits` of the sealed
setting's digest, Merkle-salt and Fiat–Shamir-salt lengths and input bound. -/
abbrev ringQueryBits (C : R.ProofSystem) : ℕ :=
  queryBits (Sealed.setting R F C).k (Sealed.setting R F C).kN (Sealed.setting R F C).kS
    (Sealed.setting R F C).L

/-- **The digest length of the configuration's sealed argument.** -/
abbrev ringDigestLen (C : R.ProofSystem) : ℕ :=
  (Sealed.setting R F C).k

/-- **The extra answer bytes of the configuration's sealed argument.** -/
abbrev ringAnswerExtra (C : R.ProofSystem) : ℕ :=
  (Sealed.setting R F C).e

/-- **The completeness error of the configuration's sealed argument** at the strategy `H` against
programs of `t` queries: the strategy's error, the setting's overrun, the key collisions of
`rounds + 1` rounds and `t / 2^(8 kS)`. -/
noncomputable abbrev ringCompletenessError (C : R.ProofSystem) {Inp : Type}
    {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) (t : ℕ) : ℝ≥0∞ :=
  (R.err H : ℝ≥0∞) + (setting R F C).model.overrun +
    SPBCS.keyCollision ((∑ q : (R.iop C).shape.term.Leaf, (R.iop C).rounds q.label) + 1)
      (R.T C).k + t / 2 ^ (8 * R.kS)

/-- **The database bound of the configuration's sealed argument** at `b` queries (the slot form):
`6 b² (maxError + (max 2 m + 1) b / 2^(8 k))` at the largest sealed round error. -/
noncomputable abbrev ringDbBound (C : R.ProofSystem) (b : ℕ) : ℝ≥0∞ :=
  6 * (b : ℝ≥0∞) ^ 2 * (maxError (R.sound C).sealedError +
    (((max 2 (R.iop C).m + 0 + 1) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * (Sealed.setting R F C).k))

/-- **The decision of the sealed argument's acceptance** (`SPBCS.decAcceptedQSealed` at the seal
leaf, which has a round, and the query budget `Sealed.queryBudget`). -/
def ringDec (SF : R.SealedFacts) (C : R.ProofSystem) {Inp : Type}
    {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) :
    ∀ h, DecidablePred ((ringArgument R F C H).verifier.Accepted h) :=
  fun h => (Sealed.setting R F C).model.decAcceptedQSealed (R.iop C).sealLeaf
    (R.iop C).sealRounds_sealLeaf_pos (Sealed.queryBudget F SF C) h

namespace RingArgument

/-- **The properties the ring theorems read, at the sealed argument of a configuration with sealed
facts** (`ProofSystemTranscript.sealedRingArgumentFacts` at the query budget
`Sealed.queryBudget`, the honest prover's completeness error `SealedFacts.errorBound` and the
soundness data `sound C`): completeness for the honest inputs of `H` at `ringCompletenessError`
(`err H + overrun + keyCollision (rounds + 1) k + T / 2^(8 kS)`), zero knowledge with
`Sealed.simulatorQROM` at `zkError (err H)`, simulation-sound extractability at the simulator
aborting on `isNil` with `p₀` and the knowledge bound for `rel` at the extractor
`Sealed.extractor` at the slot constant (`Sealed.simExtractionErrorQROM`, `ringDbBound`), and witness
indistinguishability at `wiError (err H)`.

A template of the family `RingArgument` (`@[config_template]`): an application instantiates it
(`instantiate_config … from [GordieHowe.Configuration.RingArgument]`), so its statement reads the
configuration's own objects (the record's projections reduced, `Sealed.setting` as the instance's
`sealedSetting`), whose extractor and simulator have compiled code. -/
@[config_template ringArgumentFacts]
theorem ringArgumentFacts (SF : R.SealedFacts) (C : R.ProofSystem) {Inp : Type}
    {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) (isNil : R.Stmt → Bool)
    (p₀ : (Sealed.setting R F C).model.SealedResponse R.proofBound) :
    NARG.QROM.RingArgumentFacts (ringArgument R F C H) R.rel (R.hrel relH)
      (Sealed.simulatorQROM R F C) isNil p₀
      ((Sealed.setting R F C).model.dbExtractBits (Sealed.extractor R C))
      (ringCompletenessError R F C H)
      ((Sealed.setting R F C).model.zkError (R.err H))
      (Sealed.simExtractionErrorQROM R F C)
      (ringDbBound R F C)
      ((Sealed.setting R F C).model.wiError (R.err H)) :=
  (R.T C).sealedRingArgumentFacts (R.sound C) F.witnessMap_mem (Sealed.queryBudget F SF C)
    (Sealed.proofFormat R F C) (RingArgument.honestProver R F C H) (SF.errorBound C H) isNil p₀

end RingArgument

end GordieHowe.Configuration
