-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.Instance.ProgramBase
public import GordieHowe.Applications.Ring.RingForgerGames
public import GordieHowe.Applications.Ring.Instance.SPBCSInsider
public import GordieHowe.ProofSystem.Program.Transcript.RingArgument
public import GordieHowe.Model.NARG.VerifierComap

@[expose] public section

/-!
# The ring proof system of a compiled IOP over its own statements

The objects the ring applications name, at the spBCS argument of a transcript
(`SPBCS.ProofSystemTranscript.toArgument`,
`GordieHowe/ProofSystem/Program/Transcript/RingArgument.lean`) with the verifier's query count
`kqOf C.merges C.rounds pB pB`: a multi-circuit IOP `C` over statements `X₀` that do not depend on
the oracle, at a transcript `TD` of `C`, read at the ring statements of a base signer `B`
(`StmtVerifiesRing`). The base signer's oracle is the compiled
oracle of `TD`, so `B` is chosen after `TD`. The ring theorems are the generic ones over an
argument (`GordieHowe/Applications/Ring/ArgumentRing.lean`, `RingForgerGames.lean`,
`RingForgerZK.lean`); these objects enter them as instance data.

- `compiledBy_spbcsComapProofSystem`: the ring proof system of the spBCS argument is given by its
  compiled verifier read at ring statements (`Argument.compiledBy_ringProofSystem` at the spBCS
  argument).
- `StmtVerifiesRing.proofSystem V Hc hb hf`: the ring proof system of the argument
  (`Argument.ringProofSystem`), the honest prover `Hc` of `C`, proofs in the format `pB`,
  verification after the check `V.check`.
- `StmtVerifiesRing.verifier`, `StmtVerifiesRing.extractor`, `StmtVerifiesRing.extractorList`: the
  compiled verifier read at ring statements and the extractor of ring witnesses.
  `StmtVerifiesRing.knowledgeBound`: the knowledge bound of that verifier for the ring relation at
  every oracle at the slot constant (`SPBCS.knowledgeBound_toArgument_slot`, read at ring
  statements by `KnowledgeBound.comap`). `StmtVerifiesRing.ringExtractor`: the binding route's
  extractor.
- `StmtVerifiesRing.nonempty_niProof`, `IOP.Sound.rbrExtractor`, `StmtVerifiesRing.ringArgument`:
  the zero-knowledge route's data (the IOP's simulator with the setting's view encoder and a
  preimage table, the IOP's round-by-round extractor, the test of the statements of the empty
  ring, the fallback forgery). `StmtVerifiesRing.ringArgumentFacts`: the properties the
  zero-knowledge route reads (`NARG.QROM.RingArgumentFacts`) at that simulator, at the slot
  constant (`SPBCS.ringArgumentFacts_toArgument_slot`).
-/

namespace GordieHowe.Ring

open IOP GordieHowe.SPBCS GordieHowe.QROM Quantum RealizedProgram RealizedProgram.ProofSystem
  GordieHowe.RingSignature
open scoped NNReal ENNReal

/-! ### The comap proof system is given by its compiled verifier -/

section CompiledBy

open SPTerm

variable {k kN kS L e N : ℕ} {T : Signature.SchemeTypes} {RMsg : Type}
  {B : BaseSigner (Bits (queryBits k kN kS L)) (XOut k e) N T RMsg}
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X₀ Wit₀ : Type}
  {γ : GrindRoles nr} (M : SPBCS Mg (withGrindingP P γ) X₀ k kN kS L e) (Λ : SiteLayout Mg)
  {b : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)] (E : (j : ι) → (M.comp j).Encoder)
  {Vr : X₀ → FullTr P τ → Bool} {Qs : ∀ x, M.IOPQueries (withGrindingV Vr γ) x}
  (hb : M.FormatBounds Qs b b) (G : Internal.GrindSearch M) {R : Type} [Fintype R] [DecidableEq R]
  [Nonempty R]
  (honest : Wit₀ → R → CausalProver P τ X₀) (stmt : RingSignature.RingStmt B → X₀)
  (check : RingSignature.RingStmt B → Bool)
  (input : RingSignature.RingStmt B → RingSignature.RingWit B → Option Wit₀)

/-- **The spBCS argument read at ring statements is given by its compiled verifier read at ring
statements** (`NARG.Verifier.comap` of `M.qVerifier Qs b b`): `Argument.compiledBy_ringProofSystem`
at the spBCS argument with `kqOf Mg nr b b` verifier queries and the decision `decAcceptedQ`, with
the claims `(x, c)` for `c` the claim of `x` and the proof. -/
def compiledBy_spbcsComapProofSystem :
    ((M.toArgument Λ E hb G honest (kqOf Mg nr b b)).ringProofSystem (fun h => M.decAcceptedQ hb h)
      stmt check input).CompiledBy (NARG.Verifier.comap (M.qVerifier Qs b b) stmt check) :=
  (M.toArgument Λ E hb G honest (kqOf Mg nr b b)).compiledBy_ringProofSystem
    (fun h => M.decAcceptedQ hb h) stmt check input

end CompiledBy

/-! ### The proof system at a transcript of an IOP over its own statements -/

namespace StmtVerifiesRing

variable {X₀ W : Type} {rel₀ : Set (X₀ × W)} {C : RealizedProgram.ProofSystem.IOP X₀ W rel₀}
  {SD : C.SimData} {Inp : Type} {relI : Set (X₀ × Inp)} (Hc : C.Honest SD Inp relI)
  {TD : SPBCS.ProofSystemTranscript C} {kS : ℕ} (hb : TD.MergeBounds kS) {pB : ℕ}
  (hf : TD.ProofFormat kS hb pB) {N : ℕ}
  {T : Signature.SchemeTypes} {RMsg : Type}
  {B : BaseSigner (Bits (queryBits TD.k (2 * TD.k) kS (2 ^ 40)))
    (XOut TD.k (Configurations.fsExtraBytes + TD.maxGrant)) N T RMsg}
  {adm : KeyRing B.PK N → Prop} {W' : Type} {rel : Set (X₀ × W')}
  (V : StmtVerifiesRing rel relI B adm)

/-- **The proof system of `C` for the ring relation**: the ring proof system
(`Argument.ringProofSystem`) of the spBCS argument at the setting with merges of the transcript
`TD` (`ProofSystemTranscript.toArgument`) with `kqOf C.merges C.rounds pB pB` verifier queries, the
honest prover `Hc` of `C` (`RealizedProgram.ProofSystem.IOP.honest`) on the honest input of a ring
witness at the statement `V.stmt x`, proofs in the format `pB`, verification after the check
`V.check`, acceptance decided by `decAcceptedQ`. -/
abbrev proofSystem :
    RingSignature.ProofSystem (Bits (queryBits TD.k (2 * TD.k) kS (2 ^ 40)))
      (XOut TD.k (Configurations.fsExtraBytes + TD.maxGrant))
      (RingSignature.RingStmt B) (RingSignature.RingWit B)
      (transcriptPST TD kS hb pB Hc.Coins) :=
  (TD.toArgument kS hb hf Hc (kqOf C.merges C.rounds pB pB)).ringProofSystem
    (fun h => (TD.model kS hb).decAcceptedQ (hf.withGrinding C.grind (TD.grinding kS hb)) h)
    V.stmt V.check V.input

variable [DecidablePred adm]

variable [DecidableEq T.PK] [Fintype T.KeyCoins] [Nonempty T.KeyCoins] [Fintype T.Coins]
  [Nonempty T.Coins]

variable [Fintype T.PK] [Fintype RMsg] [DecidableEq RMsg] [Fintype T.BMsg]
  [DecidableEq T.BMsg] [Fintype T.BSig] [DecidableEq T.BSig] [Fintype T.Pub]
  [DecidableEq T.Pub] [DecidableEq T.KeyCoins] [DecidableEq T.Coins]

variable [Inhabited W] [DecidableEq X₀] (V₀ : StmtVerifiesRing rel₀ relI B adm)

omit [DecidableEq T.PK] [Fintype T.KeyCoins] [Nonempty T.KeyCoins] [Fintype T.Coins]
  [Nonempty T.Coins] in
/-- **The compiled verifier of the proof system, read at ring statements** (`NARG.Verifier.comap`
of spBCS's verifier at the setting with merges of `TD`, proofs in the format `pB`). -/
abbrev verifier :=
  NARG.Verifier.comap ((TD.model kS hb).qVerifier (TD.queries kS hb) pB pB)
    V₀.stmt V₀.check

omit [DecidableEq T.PK] [Fintype T.KeyCoins] [Nonempty T.KeyCoins] [Fintype T.Coins]
  [Nonempty T.Coins] in
/-- **The extractor of ring witnesses**: spBCS's database extractor at the extractor of `C`
(`RealizedProgram.ProofSystem.IOP.extractor`) on the statement `V₀.stmt x`, its witnesses read by
`V₀.wit x`.

Running time: one run of `SPBCS.dbExtractBits` (its paragraph) and one application of `V₀.stmt`
and of `V₀.wit` per witness. This running time is argued here, not proved in Lean. -/
abbrev extractor (x : RingSignature.RingStmt B)
    (D : DB (Bits (queryBits TD.k (2 * TD.k) kS (2 ^ 40)))
      (Out TD.k (Configurations.fsExtraBytes + TD.maxGrant))) :
    Multiset (RingSignature.RingWit B) :=
  ((TD.model kS hb).dbExtractBits C.extractor (V₀.stmt x) D).map (V₀.wit x)

omit [DecidableEq T.PK] [Fintype T.KeyCoins] [Nonempty T.KeyCoins] [Fintype T.Coins]
  [Nonempty T.Coins] in
/-- **The extractor of ring witnesses as a list**: `extractor` with the list extractor
`SPBCS.dbExtractBitsList` (the database's entries in the lexicographic order of their inputs).

Running time: one run of `SPBCS.dbExtractBitsList` (its paragraph) and one application of
`V₀.stmt` and of `V₀.wit` per witness. This running time is argued here, not proved in Lean. -/
abbrev extractorList (x : RingSignature.RingStmt B)
    (D : DB (Bits (queryBits TD.k (2 * TD.k) kS (2 ^ 40)))
      (Out TD.k (Configurations.fsExtraBytes + TD.maxGrant))) :
    List (RingSignature.RingWit B) :=
  ((TD.model kS hb).dbExtractBitsList C.extractor (V₀.stmt x) D).map (V₀.wit x)

omit [DecidablePred adm] [DecidableEq T.PK] [Fintype T.KeyCoins] [Nonempty T.KeyCoins]
  [Fintype T.Coins] [Nonempty T.Coins] [Fintype T.PK] [Fintype RMsg] [DecidableEq RMsg]
  [Fintype T.BMsg] [DecidableEq T.BMsg] [Fintype T.BSig] [DecidableEq T.BSig] [Fintype T.Pub]
  [DecidableEq T.Pub] [DecidableEq T.KeyCoins] [DecidableEq T.Coins] in
/-- **The list extractor read as multisets is `extractor`.** -/
theorem coe_comp_extractorList :
    (fun x D => (extractorList hb V₀ x D : Multiset (RingSignature.RingWit B))) =
      extractor hb V₀ := by
  funext x D
  rw [extractorList, extractor, ← Multiset.map_coe]
  exact congrArg _ (SPBCS.coe_dbExtractBitsList _ _ _ _)

omit [DecidableEq T.PK] [Fintype T.KeyCoins] [Nonempty T.KeyCoins] [Fintype T.Coins]
  [Nonempty T.Coins] in
/-- **The knowledge bound of the read verifier for the ring relation at every oracle**
(`ringRelAll`), at the slot constant: the knowledge bound of the spBCS argument's verifier
(`SPBCS.knowledgeBound_toArgument_slot`, CMS19 Proposition 8.12 and Lemmas 5.9–5.10) from causal
round-by-round knowledge soundness of `C` (`IOP.Sound.causal_rbr` of `Sd`), read at ring
statements (`KnowledgeBound.comap`) through the soundness map of `V₀`, at the database bound
`dbBoundSlot` of the largest round error. -/
noncomputable def knowledgeBound (Sd : C.Sound) :
    NARG.QROM.Verifier.KnowledgeBound (verifier hb (pB := pB) V₀) (ringRelAll B adm)
      (extractor hb V₀) ((TD.model kS hb).dbBoundSlot Sd.error) :=
  (knowledgeBound_toArgument_slot (Λ := (TD.setting kS hb).layout)
    (E := TD.encoders kS hb) (hb := hf.withGrinding C.grind (TD.grinding kS hb))
    (G := TD.grindSearch kS hb) (honest := RealizedProgram.ProofSystem.IOP.honest Hc) Sd.causal_rbr
    (hf.withGrinding C.grind (TD.grinding kS hb)).queriesAtMost).comap V₀.stmt V₀.check
    (ringRelAll B adm) V₀.wit V₀.mem_ringRelAll

end StmtVerifiesRing

/-! ### The binding route's extractor -/

namespace StmtVerifiesRing

variable {X₀ W : Type} {rel₀ : Set (X₀ × W)} {C : RealizedProgram.ProofSystem.IOP X₀ W rel₀}
  {SD : C.SimData} {Inp : Type} {relI : Set (X₀ × Inp)} (Hc : C.Honest SD Inp relI)
  {TD : SPBCS.ProofSystemTranscript C} {kS : ℕ} (hb : TD.MergeBounds kS) {pB : ℕ}
  (hf : TD.ProofFormat kS hb pB) {N : ℕ}
  {T : Signature.SchemeTypes} {RMsg : Type}
  {B : BaseSigner (Bits (queryBits TD.k (2 * TD.k) kS (2 ^ 40)))
    (XOut TD.k (Configurations.fsExtraBytes + TD.maxGrant)) N T RMsg}
  {adm : KeyRing B.PK N → Prop} [DecidablePred adm] [Inhabited W] [DecidableEq X₀]
  (V₀ : StmtVerifiesRing rel₀ relI B adm)

variable [Fintype T.PK] [DecidableEq T.PK] [Fintype RMsg] [DecidableEq RMsg] [Fintype T.BMsg]
  [DecidableEq T.BMsg] [Fintype T.BSig] [DecidableEq T.BSig] [Fintype T.Pub]
  [DecidableEq T.Pub] [Fintype T.KeyCoins] [DecidableEq T.KeyCoins] [Nonempty T.KeyCoins]
  [Fintype T.Coins] [DecidableEq T.Coins] [Nonempty T.Coins]

/-- **The binding-route extractor of a compiled IOP over its own statements**: the IOP's
extractor read at ring statements (`extractorList`) with the knowledge bound of the soundness data
`Sd` at the slot constant (`knowledgeBound`) for the ring relation at every oracle, and the
fallbacks `c₀`, `f₀`. -/
noncomputable def ringExtractor (Sd : C.Sound)
    (c₀ : RingSignature.RingStmt B × Claim X₀ (TD.model kS hb).NIProof)
    (f₀ : B.MUForgery) :
    (V₀.proofSystem Hc hb hf).RingExtractor (verifier hb (pB := pB) V₀) adm where
  rel := ringRelAll B adm
  ext := extractorList hb V₀
  β := (TD.model kS hb).dbBoundSlot Sd.error
  claim₀ := c₀
  forgery₀ := f₀
  compiled := compiledBy_spbcsComapProofSystem _ _ _ (hf.withGrinding C.grind (TD.grinding kS hb))
    _ _ V₀.stmt V₀.check V₀.input
  bound := by
    have K := knowledgeBound Hc hb hf V₀ Sd
    rw [← coe_comp_extractorList] at K
    exact K
  rel_sub := fun _ h => h

end StmtVerifiesRing

/-! ### The zero-knowledge route -/

namespace StmtVerifiesRing

variable {X₁ W : Type} [Inhabited W] [DecidableEq X₁] {rel₀ : Set (X₁ × W)}
  {C : RealizedProgram.ProofSystem.IOP X₁ W rel₀}
  {SD : C.SimData} {Inp : Type} [Fintype Inp] [DecidableEq Inp] {relI : Set (X₁ × Inp)}
  (Hc : C.Honest SD Inp relI)
  {TD : SPBCS.ProofSystemTranscript C} {kS : ℕ} (hb : TD.MergeBounds kS) {pB : ℕ}
  (hf : TD.ProofFormat kS hb pB) {N : ℕ}
  {T₁ : Signature.SchemeTypes} {RMsg₁ : Type}
  {B₁ : BaseSigner (Bits (queryBits TD.k (2 * TD.k) kS (2 ^ 40)))
    (XOut TD.k (Configurations.fsExtraBytes + TD.maxGrant)) N T₁ RMsg₁}
  {adm₁ : KeyRing B₁.PK N → Prop} [DecidablePred adm₁]
  (V : StmtVerifiesRing rel₀ relI B₁ adm₁)

variable [Fintype T₁.PK] [DecidableEq T₁.PK] [Fintype RMsg₁] [DecidableEq RMsg₁]
  [Fintype T₁.BSig] [DecidableEq T₁.BSig] [Fintype T₁.Pub] [DecidableEq T₁.Pub]
  [Fintype T₁.KeyCoins] [DecidableEq T₁.KeyCoins] [Nonempty T₁.KeyCoins] [Fintype T₁.Coins]
  [DecidableEq T₁.Coins] [Nonempty T₁.Coins]

omit [Inhabited W] [DecidableEq X₁] [Fintype Inp] [DecidableEq Inp] [DecidablePred adm₁]
  [Fintype T₁.PK] [DecidableEq T₁.PK] [Fintype RMsg₁] [DecidableEq RMsg₁] [Fintype T₁.BSig]
  [DecidableEq T₁.BSig] [Fintype T₁.Pub] [DecidableEq T₁.Pub] [Fintype T₁.KeyCoins]
  [DecidableEq T₁.KeyCoins] [Nonempty T₁.KeyCoins] [Fintype T₁.Coins] [DecidableEq T₁.Coins]
  [Nonempty T₁.Coins] in
variable (SD) in
include SD V in
/-- **The non-interactive proofs of the setting are inhabited**
(`SPBCS.ProofSystemTranscript.nonempty_niProof` at the simulator data `SD`): the IOP's statements
are inhabited by the statement `V.stmt` of the empty ring with some message and public value. -/
theorem nonempty_niProof [Nonempty B₁.Msg] [Nonempty B₁.Pub] :
    Nonempty (SPBCS.NIProof (k := TD.k) (kN := 2 * TD.k) (kS := kS) (L := 2 ^ 40)
      (e := Configurations.fsExtraBytes + TD.maxGrant) (TD.model kS hb)) :=
  haveI : Nonempty X₁ :=
    ⟨V.stmt ⟨⟨[], Nat.zero_le _⟩, Classical.arbitrary _, Classical.arbitrary _⟩⟩
  TD.nonempty_niProof SD kS hb

/-- **The round-by-round extractor of a sound IOP**: the IOP's extractor with the state function and
errors of the soundness data `S` (`IOP.Sound.causal_rbr`). -/
def _root_.GordieHowe.RealizedProgram.ProofSystem.IOP.Sound.rbrExtractor
    {Stmt W : Type} {rel : Set (Stmt × W)} {C : RealizedProgram.ProofSystem.IOP Stmt W rel}
    (S : C.Sound) [Inhabited W] : IOP.RBRKnowledgeExtractor rel C.verifier :=
  ⟨_, _, _, S.causal_rbr⟩

/-- **The zero-knowledge route's argument of a compiled IOP over its own statements**: the IOP's
simulator `IOP.simulator SD` on the views without grinding, with the compiled model's encoders
(`colsIgnoreNonce`) and view encoder and the preimages `T` (zero knowledge by
`IOP.hvzk_of_errorBound`), the IOP's extractor with the soundness data `Sd`
(`IOP.Sound.causal_rbr`), the statement-side test of the empty ring of `zkf`, and the fallback
forgery `f₀`. -/
def ringArgument {errc : ℝ≥0} (hE : Hc.app.ErrorBound fun _ => errc) (Sd : C.Sound)
    (zkf : V.ZKFacts) (T : (TD.model kS hb).Preimages) (f₀ : B₁.MUForgery) :
    RingSignature.Insider.RingArgument (TD.model kS hb) (TD.encoders kS hb)
      (TD.queries kS hb) (RealizedProgram.ProofSystem.IOP.honest Hc) V.stmt relI rel₀ id
      errc :=
  ⟨⟨TD.colsIgnoreNonce kS hb, _, TD.viewEncoder kS hb,
    RealizedProgram.ProofSystem.IOP.simulator SD, T,
    RealizedProgram.ProofSystem.IOP.hvzk_of_errorBound Hc hE⟩, Sd.rbrExtractor,
    zkf.emptyTest, f₀⟩

omit [Fintype Inp] [DecidableEq Inp] [DecidablePred adm₁] [Fintype T₁.PK] [DecidableEq T₁.PK]
  [Fintype RMsg₁] [DecidableEq RMsg₁] [Fintype T₁.BSig] [DecidableEq T₁.BSig] [Fintype T₁.Pub]
  [DecidableEq T₁.Pub] [Fintype T₁.KeyCoins] [DecidableEq T₁.KeyCoins] [Nonempty T₁.KeyCoins]
  [Fintype T₁.Coins] [DecidableEq T₁.Coins] [Nonempty T₁.Coins] in
/-- **The properties the zero-knowledge route reads, at the proof system of a compiled IOP over
its own statements** (`SPBCS.ringArgumentFacts_toArgument_slot` at the setting with merges of
`TD`, `kqOf C.merges C.rounds pB pB` verifier queries): for an honest prover with completeness
error `errc` (`hE`; zero knowledge by `IOP.hvzk_of_errorBound`), the soundness data `Sd` of `C`
and the preimage table `T`, `RingArgumentFacts` at the simulator with grinding of the IOP's
simulator (`niGrindSimulatorProg` at the honest search `grindSearch`) aborting with no proof on
`zkf`'s test of the empty ring, at the database extractor of the IOP's
extractor, with completeness at `ringCompletenessError errc`, zero knowledge at `zkError errc`,
simulation-sound extractability at `simExtractionErrorSlot`, the knowledge bound at
`dbBoundSlot` of the largest round error, and witness indistinguishability at `wiError errc`. -/
theorem ringArgumentFacts {errc : ℝ≥0} (hE : Hc.app.ErrorBound fun _ => errc) (Sd : C.Sound)
    (zkf : V.ZKFacts) (T : (TD.model kS hb).Preimages) :
    NARG.QROM.RingArgumentFacts (TD.toArgument kS hb hf Hc (kqOf C.merges C.rounds pB pB)) rel₀
      relI ((TD.model kS hb).niGrindSimulatorProg (TD.setting kS hb).layout
        (TD.viewEncoder kS hb).toViewRead pB (TD.grindSearch kS hb) id
        (RealizedProgram.ProofSystem.IOP.simulator SD) T)
      zkf.emptyTest.isNil none ((TD.model kS hb).dbExtractBits C.extractor)
      ((TD.model kS hb).ringCompletenessError errc)
      ((TD.model kS hb).zkError errc)
      ((TD.model kS hb).simExtractionErrorSlot (kqOf C.merges C.rounds pB pB)
        (maxError Sd.error)
        ((TD.model kS hb).niGrindSimulatorProg (TD.setting kS hb).layout
          (TD.viewEncoder kS hb).toViewRead pB (TD.grindSearch kS hb) id
          (RealizedProgram.ProofSystem.IOP.simulator SD) T).q)
      ((TD.model kS hb).dbBoundSlot Sd.error) ((TD.model kS hb).wiError errc) :=
  SPBCS.ringArgumentFacts_toArgument_slot (M := (TD.model kS hb))
    (Λ := (TD.setting kS hb).layout) (E := TD.encoders kS hb)
    (hb := hf.withGrinding C.grind (TD.grinding kS hb))
    (G := TD.grindSearch kS hb) (honest := RealizedProgram.ProofSystem.IOP.honest Hc)
    (TD.colsIgnoreNonce kS hb) (TD.viewEncoder kS hb) hb.k_pos
    (hf.withGrinding C.grind (TD.grinding kS hb)).queriesAtMost
    T
    (RealizedProgram.ProofSystem.IOP.hvzk_of_errorBound Hc hE)
    (fun x y hy => ROM.probUniform_prod_le fun c =>
      RealizedProgram.ProofSystem.IOP.completeness_of_errorBound Hc hE c x y hy)
    Sd.causal_rbr zkf.emptyTest.isNil none

end StmtVerifiesRing

end GordieHowe.Ring
