-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.Transcript.MergeSetting
public import GordieHowe.ProofSystem.Program.Transcript.SealedGuarantees
public import GordieHowe.Applications.Ring.Instance.SPBCSArgument

@[expose] public section

/-!
# The argument of a configuration with forked domains, for the ring theorems

The spBCS argument at the setting with merges of a transcript (`SPBCS.toArgument`,
`GordieHowe/Applications/Ring/Instance/SPBCSArgument.lean`) and at its sealed setting
(`SPBCS.toArgumentSealed`), with the properties the ring theorems read
(`NARG.QROM.RingArgumentFacts`) at a query budget `kq` of the verifier's accepting runs. Nothing
about the proofs' lengths is fixed: the proof bound `pB` and `kq` are parameters (the published
applications take `kq = kqOf C.merges C.rounds pB pB`).

- `ProofSystemTranscript.toArgument`, `ProofSystemTranscript.jointSimulator`: the argument (the
  honest prover grinding with the honest search `grindSearch`) and its zero-knowledge simulator
  (`niGrindSimulatorProg` at the IOP's simulator without grinding, on the views with grinding of
  its views, and the canonical preimage samplers `preimages`); `jointSimulator_q`: its queries
  per proof query are `simQueries`.
- `ProofSystemTranscript.completeFor_toArgument`,
  `ProofSystemTranscript.witnessIndistinguishable_toArgument`: adaptive completeness at
  `ringCompletenessError errc` and choice-count witness indistinguishability at `wiError errc`, for
  an honest prover with completeness error `errc`.
- `ProofSystemTranscript.ringArgumentFacts`: `RingArgumentFacts` at the setting with merges, the
  knowledge relation `rel'` with the extractor's witness read by `g`, the honest inputs `relI`,
  the errors at the completeness error `errc` of the honest prover and the slot constant `m`
  (the domains' Merkle trees, `card_treeSig_eq`).
- `ProofSystemTranscript.toArgumentSealed`, `ProofSystemTranscript.sealedRingArgumentFacts`: the
  same at the sealed setting (the honest search `sealedGrindSearch`), with the sealed simulator
  `sealedSimulatorQROM` (`SPBCS.niSimulatorSealed` at the transcript, `sealedSimulatorQROM_eq`).
- `ProofSystemTranscript.card_treeSig_le_digestsPerInput`, `card_treeSig_le_digestsPerInput_sealed`:
  the trees are at most the digests of one chain input (the slot constant is at most the
  digests-per-input constant).
-/

namespace GordieHowe.SPBCS

open IOP IOP.ProtocolSpec IOP.SPTerm SPBCS GordieHowe.QROM RealizedProgram.ProofSystem
open RealizedProgram.ProofSystem.IOP (baseSealedHonest)
open scoped NNReal ENNReal

variable {Stmt W : Type} {rel : Set (Stmt × W)}

namespace ProofSystemTranscript

variable {C : RealizedProgram.ProofSystem.IOP Stmt W rel} {T : ProofSystemTranscript C} {kS : ℕ}
  {hb : T.MergeBounds kS}

/-! ### The slot constant and the digests per input -/

variable (T kS hb) in
/-- **The trees of the setting with merges are at most the digests of one chain input**: `m`
trees (`card_treeSig_eq`) among the `rounds · m` digests, the composite having a round
(`pos_rounds_pre`). -/
theorem card_treeSig_le_digestsPerInput :
    Fintype.card (T.model kS hb).TreeSig ≤ (T.model kS hb).senc.digestsPerInput := by
  rw [card_treeSig_eq T kS hb, show (T.model kS hb).senc.digestsPerInput = _ from
    Setting.digestsPerInput_grinding _ _ _ _]
  exact Nat.le_mul_of_pos_left _ (C.pos_rounds_pre.trans_le (Finset.single_le_sum
    (f := fun q : C.shape.term.Leaf => C.rounds q.label) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ C.preLeafT)))

/-- **The trees of the sealed setting are at most the digests of one chain input**: `m` trees
(`card_treeSig_sealed`) among the `(rounds + 1) · m` digests (`digestsPerInput_sealed`). -/
theorem card_treeSig_le_digestsPerInput_sealed :
    Fintype.card (T.sealedModel kS hb).TreeSig ≤ (T.sealedModel kS hb).senc.digestsPerInput := by
  rw [card_treeSig_sealed, digestsPerInput_sealed]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-! ### The unsealed argument -/

section Unsealed

variable (T kS hb)

/-- **The argument of the setting with merges** with `kq` verifier queries: `SPBCS.toArgument`
at the compiled model, the setting's layout, the compiled model's encoders and search, the honest
prover of `Hc` without grinding, proofs in the format `pB`. Its prover is the compiled grinding
prover of the setting's grinding (`prover`). -/
abbrev toArgument {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type}
    {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI) (kq : ℕ) :=
  (T.model kS hb).toArgument (T.setting kS hb).layout (T.encoders kS hb)
    (hf.withGrinding C.grind (T.grinding kS hb)) (T.grindSearch kS hb)
    (RealizedProgram.ProofSystem.IOP.honest Hc) kq

/-- **The zero-knowledge simulator of the setting with merges**: `niGrindSimulatorProg` at the
compiled model, the setting's layout, the compiled model's view laws and search, proofs in the
format `pB`, the IOP's simulator of `SD` without grinding and the preimage samplers `preimages`
(the program of `simulator`).

Running time: that of `SPBCS.niGrindSimulatorProg` (its Running time paragraph). This running time
is argued here, not proved in Lean. -/
abbrev jointSimulator (pB : ℕ) (SD : C.SimData) :=
  (T.model kS hb).niGrindSimulatorProg (T.setting kS hb).layout
    (T.viewEncoder kS hb).toViewRead pB (T.grindSearch kS hb) id
    (RealizedProgram.ProofSystem.IOP.simulator SD) (T.preimages kS hb)

variable {T kS hb}

/-- **The zero-knowledge simulator makes `simQueries` queries per proof query**: two per
position, one per chain input of the honest prover (`keyCount`) and one per branch
(`card_site`). -/
theorem jointSimulator_q (pB : ℕ) (SD : C.SimData) :
    (T.jointSimulator kS hb pB SD).q = T.simQueries kS hb := by
  rw [simQueries, ← C.card_site]
  rfl

/-- **Adaptive completeness of the argument of the setting with merges** for the honest inputs
`relI` (`SPBCS.completeFor_toArgument`), for an honest prover with completeness error `errc`
(`hE`), at spBCS's completeness error against a program with `t` queries
(`SPBCS.ringCompletenessError`). -/
theorem completeFor_toArgument {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type}
    {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI) {errc : ℝ≥0}
    (hE : Hc.app.ErrorBound fun _ => errc) (kq : ℕ) :
    (T.toArgument kS hb hf Hc kq).CompleteFor relI
      ((T.model kS hb).ringCompletenessError errc) :=
  SPBCS.completeFor_toArgument (T.colsIgnoreNonce kS hb) (T.viewEncoder kS hb) kq
    fun x y hy => ROM.probUniform_prod_le fun c =>
      RealizedProgram.ProofSystem.IOP.completeness_of_errorBound Hc hE c x y hy

/-- **Choice-count witness indistinguishability of the argument of the setting with merges** for
the honest inputs `relI` (`SPBCS.witnessIndistinguishable_toArgument`), for an honest prover with
completeness error `errc` (`hE`; zero knowledge by `hvzk_of_errorBound`), at `wiError errc`. -/
theorem witnessIndistinguishable_toArgument {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type}
    {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI) {errc : ℝ≥0}
    (hE : Hc.app.ErrorBound fun _ => errc) (kq : ℕ) :
    NARG.WitnessIndistinguishable (T.toArgument kS hb hf Hc kq).proofLaw relI
      ((T.grinding kS hb).wiError errc) :=
  SPBCS.witnessIndistinguishable_toArgument (T.colsIgnoreNonce kS hb) (T.viewEncoder kS hb) kq
    (RealizedProgram.ProofSystem.IOP.hvzk_of_errorBound Hc hE)

/-- **The properties the ring theorems read, at the argument of the setting with merges**
(`SPBCS.ringArgumentFacts_toArgument_slot` at the setting, `card_treeSig_eq`): for the soundness
data `Sd` (`IOP.Sound.causal_rbr`) at the relation `rel'` with the extractor's witness read by `g`
(`hg`), a query budget `kq` (`hkq`), proofs in the format `pB` (`hf`), and the honest prover `Hc`
with completeness error `errc` (`hE`; zero knowledge by `hvzk_of_errorBound`):
* completeness for `relI` at `ringCompletenessError errc`
  (`errc + overrun + keyCollisionBound + searchFailure + T / 2^(8 kS)`);
* zero knowledge with `jointSimulator` at `zkError errc`;
* simulation-sound extractability at `jointSimulator` aborting on `isNil` with `p₀`, and the
  knowledge bound, at the slot constant `m` and the largest round error;
* witness indistinguishability at `wiError errc`. -/
theorem ringArgumentFacts [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type}
    {rel' : Set (Stmt × W')} {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel')
    {kq : ℕ} (hkq : T.QueryBudget kS hb kq) {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type}
    {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI) {errc : ℝ≥0}
    (hE : Hc.app.ErrorBound fun _ => errc) (isNil : Stmt → Bool)
    (p₀ : (T.model kS hb).Response pB) :
    NARG.QROM.RingArgumentFacts (T.toArgument kS hb hf Hc kq) rel' relI
      (T.jointSimulator kS hb pB SD) isNil p₀
      ((T.model kS hb).dbExtractBits (C.extractor.mapWit g))
      ((T.model kS hb).ringCompletenessError errc)
      ((T.grinding kS hb).zkError errc)
      (fun tq Q => knowledgeError T.k (Configurations.fsExtraBytes + T.maxGrant)
        (kq + Q * (T.jointSimulator kS hb pB SD).q)
        (tq + Q * (T.jointSimulator kS hb pB SD).q + (kq + Q * (T.jointSimulator kS hb pB SD).q))
        C.m 0 (maxError Sd.error))
      (fun b => 6 * (b : ℝ≥0∞) ^ 2 * (maxError Sd.error +
        (((max 2 C.m + 0 + 1) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * T.k)))
      ((T.grinding kS hb).wiError errc) := by
  have h := SPBCS.ringArgumentFacts_toArgument_slot (M := T.model kS hb)
    (Λ := (T.setting kS hb).layout) (E := T.encoders kS hb)
    (hb := hf.withGrinding C.grind (T.grinding kS hb))
    (G := T.grindSearch kS hb) (honest := RealizedProgram.ProofSystem.IOP.honest Hc)
    (T.colsIgnoreNonce kS hb) (T.viewEncoder kS hb) hb.k_pos hkq (T.preimages kS hb)
    (RealizedProgram.ProofSystem.IOP.hvzk_of_errorBound Hc hE)
    (fun x y hy => ROM.probUniform_prod_le fun c =>
      RealizedProgram.ProofSystem.IOP.completeness_of_errorBound Hc hE c x y hy)
    (Sd.causal_rbr.mapWit hg) isNil p₀
  unfold SPBCS.simExtractionErrorSlot SPBCS.dbBoundSlot at h
  rw [card_treeSig_eq T kS hb] at h
  exact h

end Unsealed

/-! ### The sealed argument -/

section Sealed

variable (T kS hb)

/-- **The argument of the sealed setting** with `kq` verifier queries: `SPBCS.toArgumentSealed`
at the sealed compiled model, the seal leaf, the sealed setting's layout, the sealed compiled
model's encoders and search, the sealed honest prover of `Hc` without grinding, proofs in the
format `pB`. Its prover is `sealedProver`. -/
abbrev toArgumentSealed {pB : ℕ} (hf : T.sealedProofFormat kS hb pB) {I' : Type}
    {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI) (kq : ℕ) :=
  (T.sealedModel kS hb).toArgumentSealed C.sealLeaf (T.sealedSetting kS hb).layout
    (T.sealedEncoders kS hb) (hf.withGrinding C.sealedGrind (T.sealedGrinding kS hb))
    (T.sealedGrindSearch kS hb) (baseSealedHonest Hc) kq

variable {T kS hb}

/-- **The sealed simulator of the transcript is the record's sealed simulator**
(`SPBCS.niSimulatorSealed` at the seal leaf, the sealed setting's layout, the sealed compiled
model's search and view laws, the IOP's sealed simulator without grinding and the sealed preimage
samplers). -/
theorem sealedSimulatorQROM_eq {pB : ℕ} (hf : T.sealedProofFormat kS hb pB) (SD : C.SimData) :
    T.sealedSimulatorQROM kS hb hf SD =
      SPBCS.niSimulatorSealed C.sealLeaf (T.sealedSetting kS hb).layout
        (hf.withGrinding C.sealedGrind (T.sealedGrinding kS hb)) (T.sealedGrindSearch kS hb)
        (T.sealedViewEncoder kS hb) id (RealizedProgram.ProofSystem.IOP.sealedSimulator SD)
        (T.sealedPreimages kS hb) :=
  rfl

/-- **The properties the ring theorems read, at the argument of the sealed setting**
(`SPBCS.ringArgumentFacts_toArgumentSealed_slot` at the sealed setting, `card_treeSig_sealed`):
for the soundness data `Sd` (`IOP.Sound.causal_rbr_sealed`) at the relation `rel'` with the
extractor's witness read by `g` (`hg`), a query budget `kq` of the sealed verifier (`hkq`), proofs
in the format `pB` (`hf`), and the honest prover `Hc` with completeness error `errc` (`hE`; zero
knowledge by `sealedHVZK`):
* completeness for `relI` at the sealed setting's `ringCompletenessError errc`, from the
  completeness of the sealed composite without grinding (`completeness_sealed`);
* zero knowledge with the sealed simulator `sealedSimulatorQROM` at `zkError errc`;
* simulation-sound extractability at `sealedSimulatorQROM` aborting on `isNil` with `p₀`
  (`sealedSimQueries` queries per proof query), and the knowledge bound, at the slot constant `m`
  and the largest sealed round error;
* witness indistinguishability at `wiError errc`. -/
theorem sealedRingArgumentFacts [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type}
    {rel' : Set (Stmt × W')} {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel')
    {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) {pB : ℕ} (hf : T.sealedProofFormat kS hb pB)
    {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI)
    {errc : ℝ≥0} (hE : Hc.app.ErrorBound fun _ => errc) (isNil : Stmt → Bool)
    (p₀ : (T.sealedModel kS hb).SealedResponse pB) :
    NARG.QROM.RingArgumentFacts (T.toArgumentSealed kS hb hf Hc kq) rel' relI
      (T.sealedSimulatorQROM kS hb hf SD) isNil p₀
      ((T.sealedModel kS hb).dbExtractBits (C.sealedExtractor.mapWit g))
      ((T.sealedModel kS hb).ringCompletenessError errc)
      ((T.sealedGrinding kS hb).zkError errc)
      (fun tq Q => knowledgeError (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e
        (kq + Q * T.sealedSimQueries kS hb)
        (tq + Q * T.sealedSimQueries kS hb + (kq + Q * T.sealedSimQueries kS hb))
        C.m 0 (maxError Sd.sealedError))
      (fun b => 6 * (b : ℝ≥0∞) ^ 2 * (maxError Sd.sealedError +
        (((max 2 C.m + 0 + 1) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * (T.sealedSetting kS hb).k)))
      ((T.sealedGrinding kS hb).wiError errc) := by
  have h := SPBCS.ringArgumentFacts_toArgumentSealed_slot (M := T.sealedModel kS hb)
    (z := C.sealLeaf) (Λ := (T.sealedSetting kS hb).layout) (E := T.sealedEncoders kS hb)
    (hb := hf.withGrinding C.sealedGrind (T.sealedGrinding kS hb))
    (G := T.sealedGrindSearch kS hb) (honest := baseSealedHonest Hc)
    C.sealRounds_sealLeaf_pos (T.sealedColsIgnoreNonce kS hb) (T.sealedViewEncoder kS hb)
    hb.k_pos hkq (T.sealedPreimages kS hb)
    (sealedHVZK Hc hE)
    (fun x y hy => ROM.probUniform_prod_le fun c =>
      RealizedProgram.ProofSystem.IOP.completeness_sealed Hc hE c x y hy)
    (Sd.causal_rbr_sealed.mapWit hg) isNil p₀
  have hq : (T.sealedSimulatorQROM kS hb hf SD).q = T.sealedSimQueries kS hb :=
    sealedSimulatorQROM_q SD hf
  unfold SPBCS.simExtractionErrorSlot SPBCS.dbBoundSlot at h
  rw [card_treeSig_sealed (T := T) (kS := kS) (hb := hb), hq] at h
  exact h

end Sealed

end ProofSystemTranscript

end GordieHowe.SPBCS
