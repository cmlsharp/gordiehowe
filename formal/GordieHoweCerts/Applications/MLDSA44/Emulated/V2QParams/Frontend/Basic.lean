-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams.Names
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Native.V2QParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams.Reads
public import GordieHoweCerts.Applications.MLDSA44.Emulated.Frontend.Algebra
public import GordieHoweCerts.Applications.MLDSA44.Native.V2QParams.Frontend.Shape
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams.Certified
public import GordieHowe.ProofSystem.Program.FieldHonest
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams.ShapeFacts

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Emulated.V2QParams`

The emulated ML-DSA frontend (`GordieHowe.MLDSA44.Emulated`) at the emulated ML-DSA-44 program at
the quantum-sized V2 parameters (`GordieHowe.Generated.MLDSA44.Emulated.V2QParams.Program.program`):
it holds the native program's domain `H` under the renaming of its checked embedding data
(`MldsaEmbed`), its program facts (`MldsaEMain`, `MldsaECross`, `MldsaEAlgebra`) are decided here,
domain `A` is Goldilocks⁴ (`Emulated.instPrimeCastFieldGold4PGold`), domain `H` is `GF(2^256)`
(`gf256`).
-/

namespace GordieHowe.MLDSA44.Emulated.V2QParams

open Generated.MLDSA44.Emulated.V2QParams.Names

open Generated.MLDSA44.Emulated.V2QParams.Program (program)
open Generated.MLDSA44.Emulated.V2QParams (interp)
open GordieHowe.Bits IOP
open scoped NNReal ENNReal

/-- The native ML-DSA program at the quantum-sized V2 parameters, whose domain `H` the emulated one
holds. -/
abbrev nat : RealizedProgram := Generated.MLDSA44.Native.V2QParams.Program.program

/-- **The checked embedding data** of the native program's domain `H`. -/
abbrev embedData : RealizedProgram.EmbedData :=
  Generated.MLDSA44.Emulated.V2QParams.Shapes.embedding_native_2eH_data

/-- **The renaming**, the data's, with the challenges past its list placed past the emulated
program's challenges (`EmbedData.renamingFrom`), so that a native challenge past the list lands on
no emulated challenge. -/
abbrev σ : RealizedProgram.Renaming := embedData.renamingFrom program.challenges.length

/-- **The emulated predicate of each held native predicate**, from the data's pairs. -/
def heldPred (k : ℕ) : ℕ := (embedData.equals.lookup k).getD k

theorem holds : embedData.Holds program σ :=
  Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.embedding_native_2eH_holds σ
    (embedData.agrees_renamingFrom _)

/-- **The emulated program holds the native program's domain `H`** (`RealizedProgram.Embedding`). -/
theorem embedding : nat.Embedding program σ embedData.V embedData.R :=
  holds.embedding_at rfl rfl rfl

/-- **Native predicate `k` of domain `H` is emulated predicate `heldPred k`**, renamed. -/
theorem predCorr : ∀ k, (Generated.MLDSA44.Native.V2QParams.Names.names.hPreds.lo : ℕ) ≤ k → k ≤
    Generated.MLDSA44.Native.V2QParams.Names.names.hPreds.hi →
    nat.equalCorrB program σ embedData.V embedData.R (nat.predicate k).body
      (program.predicate (heldPred k)).body = true ∧
      heldPred k < program.predicates.length ∧
      program.inSource (program.predicate (heldPred k)) = true := by
  have hm : ∀ k ∈ Generated.MLDSA44.Native.V2QParams.Names.names.hPreds.toList, (k, heldPred k) ∈
      embedData.equals := by
    decide +kernel
  exact fun k h1 h2 => holds.equals_at rfl rfl rfl (hm k (RealizedProgram.IdRange.mem_toList.2 ⟨h1,
      h2⟩))

/-- **`tr` and the values the frontend reads by their node types are one identifier larger** at
this program. -/
theorem shift : ∀ v ∈ (Generated.MLDSA44.Native.V2QParams.Names.names.tr : ℕ) ::
    Generated.MLDSA44.Native.V2QParams.Names.names.hTypedValues.map RealizedProgram.Id.val,
    σ.val v = v + 1 := by
  decide +kernel

/-- **The values the frontend reads by their node types** are renamed to node-typed source
values. -/
theorem typedCorr : ∀ v ∈ Generated.MLDSA44.Native.V2QParams.Names.names.hTypedValues, (v : ℕ) ∈
    embedData.V ∧
    σ.val v < program.values.length ∧ program.IsSourceValue (σ.val v) ∧
    (program.value (σ.val v)).typeSource = .node := by
  intro v hv
  simp only [Generated.MLDSA44.Native.V2QParams.Names.hTypedValues_val, List.mem_cons,
      List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide +kernel, ?_⟩
    rw [shift _ (by decide +kernel)]
    simp only [Nat.reduceAdd]
    shape_decide

/-- **The native program's challenges keep their identifiers.** -/
theorem chalId : ∀ j < nat.challenges.length, σ.chal j = j := by
  have h : ∀ j < embedData.chals.length, embedData.chals.getD j j = j := by decide +kernel
  intro j hj
  have hj' : j < embedData.chals.length := by rw [← holds.chalCount]; exact hj
  rw [RealizedProgram.EmbedData.renamingFrom_chal_of_lt _ hj']
  exact h j hj'

/-- **The renaming keeps the challenges' order.** -/
theorem chalMono : Monotone σ.chal :=
  (RealizedProgram.EmbedData.renamingFrom_chal_strictMono (by decide +kernel)
    (by
      rw [Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.challenges_length]
      decide +kernel)).monotone

/-- **The renaming keeps every challenge's phase.** -/
theorem chalPhase : ∀ j, (program.challenge (σ.chal j)).phase = (nat.challenge j).phase :=
  holds.chalPhase_renamingFrom le_rfl

/-- **The emulated program at the quantum-sized V2 parameters holds the native program's domain
`H`.** -/
instance : Emulated.MldsaEmbed program where
  nat := nat
  natNames := Generated.MLDSA44.Native.V2QParams.Names.names
  σ := σ
  V := embedData.V
  R := embedData.R
  pred := heldPred
  embedding := embedding
  predCorr := predCorr
  typedCorr := typedCorr
  chalId := chalId
  chalPhase := chalPhase
  chalMono := chalMono
  readV := by decide +kernel
  held := embedData.equals
  pred_held := by decide +kernel

/-- **`tr` is a value of field `1` of the native program.** -/
theorem trField_nat :
    nat.valueField (Generated.MLDSA44.Native.V2QParams.Names.names.tr : ℕ) = 1 := by
  shape_decide

/-- **The native values the extractor reads read nothing from the run.** -/
theorem projReadsN_nat : ∀ v ∈ [Generated.MLDSA44.Native.V2QParams.Names.names.msg,
    Generated.MLDSA44.Native.V2QParams.Names.names.msgInMessage,
    Generated.MLDSA44.Native.V2QParams.Names.names.cTildeOut], nat.nodeReads nat.fuel v = [] := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  all_goals shape_decide

/-- The emulated program at the quantum-sized V2 parameters has the composition's facts. -/
instance : Emulated.MldsaEMain program where
  isSourceChal_iff := Generated.MLDSA44.Emulated.V2QParams.NameFacts.isSourceChal_iff
  selectDelta_mem := by decide
  memDelta_mem := by decide
  chalFacts := ⟨Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleSelectDelta_size,
    Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleSelectDelta_sampler,
    Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleSelectDelta_field,
    Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleMemDelta_size,
    Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleMemDelta_sampler,
    Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleMemDelta_field,
    Generated.MLDSA44.Native.V2QParams.NameFacts.sampleSelectDelta_field,
    Generated.MLDSA44.Native.V2QParams.NameFacts.sampleMemDelta_field⟩
  deltas := ⟨rfl, rfl⟩
  zh_kinds := by shape_decide
  trFields := ⟨trField_nat, by shape_decide⟩
  trLink := shift Generated.MLDSA44.Native.V2QParams.Names.names.tr List.mem_cons_self
  projReadsN := projReadsN_nat

/-- The emulated program at the quantum-sized V2 parameters has the crossing's facts. -/
instance : Emulated.MldsaECross program where
  macEqualRight_eq :=
      Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.expr_mac_2eequal_2eshape_2eright_eq
  macEqualRightIdx_entry _ ht := RealizedProgram.IndexMap.entry_ofSegs_run_id ht
  refsOrdered := Generated.MLDSA44.Emulated.V2QParams.conditions.wellFormed.refsOrdered
  macEqualLeft_ref := by decide +kernel
  crossData := by shape_decide
  cross := ⟨_, Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.predicate_mac_2eequal_body⟩

/-- **The digit layout of `MLDSA44.Emulated.V2QParams`**: `w'`, `z + 130993`, the offset and the
slack in digits (`signatureWDigits`, `zDigits`, `hintOffsetDigits`, `hintSlackDigits`), each in the
digit base from the names (`signatureWBase`, `zBase`, `hintOffsetBase`, `hintSlackBase`); the
offset's and the slack's bound `names.offsetBound`, the program's range of `hint.offset` and
`hint.slack`. -/
def layout : Emulated.MldsaELayout where
  w := ⟨names.signatureWBase, names.signatureWDigits.map RealizedProgram.Id.val⟩
  z := ⟨names.zBase, names.zDigits.map RealizedProgram.Id.val⟩
  offset := ⟨names.hintOffsetBase, names.hintOffsetDigits.map RealizedProgram.Id.val⟩
  slack := ⟨names.hintSlackBase, names.hintSlackDigits.map RealizedProgram.Id.val⟩
  offsetBound := names.offsetBound

/-- The emulated program at the quantum-sized V2 parameters has domain `A`'s facts. -/
instance : Emulated.MldsaEAlgebra program where
  domainA_field := by shape_decide
  domainH_field := by shape_decide
  layout := layout
  offsetBound_lt := by decide
  lenWeight := by shape_decide
  lenSigL := by shape_decide
  hintW1Bound_body :=
      Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.predicate_hint_2ew1_5fbound_body
  hintDecompose_body :=
      Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.predicate_hint_2edecompose_body
  hintInterval_body :=
      Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.predicate_hint_2einterval_body
  signatureWRange_body :=
      Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.predicate_signature_2ew_body
  normZ_body := Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.predicate_norm_2ez_body
  hintOffsetRange_body :=
      Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.predicate_hint_2eoffset_body
  hintSlackRange_body :=
      Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.predicate_hint_2eslack_body
  hintWeight_body :=
      Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.predicate_hint_5fweight_2eweight_body
  signatureRelationSource_body := by
    obtain ⟨r, h, -⟩ :=
      Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.predicate_signature_2erelation_2esource_body
    exact ⟨r, h⟩
  challengeSupport_eq := Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.expr_signature_2erelation_2eshape_2eleft_2efirst_2esecond_2efirst_2efirst_eq
  challengeSign_eq := Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.expr_signature_2erelation_2eshape_2eleft_2esecond_2efirst_2efirst_eq
  useHintHS_eq := Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_2eshared_2esecond_2eshared_2efirst_eq
  useHintHMinusHS_eq := Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.expr_hint_2edecompose_2eshape_2eleft_2efirst_2eshared_2efirst_2efirst_2esecond_2efirst_2efirst_2efirst_2efirst_2esecond_2efirst_eq
  useHintIsZero_eq := Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_2eshared_2efirst_2esecond_eq
  useHintIsTop_eq := Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_2eshared_2esecond_eq
  useHintEndpoint_eq := Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.expr_hint_2einterval_2eshape_2eright_2efirst_eq
  decomposeResidual_eq := Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.expr_hint_2edecompose_2eshape_2eleft_2efirst_eq
  constBitsBroadcastIdx_eq := by decide +kernel
  constBroadcastIdx_eq := by decide +kernel
  challengeSupportIdx_eq := by decide +kernel
  challengeSignIdx_eq := by decide +kernel
  aFixedCells_eq := Generated.MLDSA44.Emulated.V2QParams.Names.aFixedCells_eq
  algebraPreds_eq := Generated.MLDSA44.Emulated.V2QParams.Names.algebraPreds_eq
  fixed_nodup := aFixedCells_nodup
  inSource_A := by
    shape_decide
  lensA := by
    shape_decide
  boolChecks := by
    shape_decide
  constsA := by
    shape_decide
  constsU := by
    shape_decide
  refsA := by shape_decide
  lensU := by
    shape_decide
  valsU := by
    shape_decide
  sigData := by
    shape_decide
  boundZW := by
    shape_decide

/-- The native program's domain `H` facts at the emulated program's native program. -/
instance : MLDSA44.MldsaHHash (Emulated.MldsaEmbed.nat program) :=
  inferInstanceAs (MLDSA44.MldsaHHash nat)

/-- The native program's SampleInBall facts at the emulated program's native program. -/
instance : MLDSA44.MldsaHSample (Emulated.MldsaEmbed.nat program) :=
  inferInstanceAs (MLDSA44.MldsaHSample nat)

/-- The native program's constants over `GF(2^256)` at the emulated program's native program. -/
instance : MLDSA44.MldsaHConsts (Emulated.MldsaEmbed.nat program) RealizedProgram.gf256 :=
  inferInstanceAs (MLDSA44.MldsaHConsts nat RealizedProgram.gf256)

/-- **The round errors of SampleInBall's challenges** over `GF(2^256)`: `264/2^256` and
`295/2^256` at `h2c.sample.select.delta` and `h2c.sample.mem.delta` (`MLDSA44.sampleEpsOf`). -/
noncomputable def sampleEps (j : ℕ) : NNReal :=
  MLDSA44.sampleEpsOf names.sampleSelectDelta names.sampleMemDelta 256 j

/-- **The statement holds a key's preprocessing** (`Emulated.KeyOf`). -/
abbrev KeyOf (pk : MLDSA44.PublicKey44) (x : program.Valuation interp) : Prop :=
  Emulated.KeyOf pk x

/-- **The relation of the theorem at the realized program of `MLDSA44.Emulated.V2QParams`**
(`Emulated.rel`). -/
abbrev rel : Set (program.Valuation interp × MLDSA44.VarWitness) :=
  Emulated.rel

/-- **The witness extracted from a statement and a committed assignment** (`Emulated.proj`).

Running time: `Emulated.proj`'s paragraph (polynomial in the program's size).
This running time is argued here, not proved in Lean. -/
-- spec-side
def proj (x : program.Valuation interp) (a : program.Assignment interp) :
    MLDSA44.VarWitness :=
  Emulated.proj x a

/-- **The extractor of `Π_P₀`** for `MLDSA44.Emulated.V2QParams` (`RealizedProgram.sourceExtractor`
at `proj`).

Running time: one read of the transcript's first round and one call of `proj` (polynomial,
`proj`'s paragraph). This running time is argued here, not proved in Lean. -/
def sourceExtractor :
    Extractor (program.sourceSpec interp) (program.Valuation interp) MLDSA44.VarWitness :=
  program.sourceExtractor interp proj

/-- **The crossing wherever the source program holds** (`Emulated.CrossSound`). -/
abbrev CrossSound : Prop := Emulated.CrossSound (program := program)
  (F0 := RealizedProgram.gold4) (FH := RealizedProgram.gf256)

/-- **Domain `A`'s obligation** (`Emulated.AlgebraSound`). -/
abbrev AlgebraSound : Prop := Emulated.AlgebraSound (program := program)
  (F0 := RealizedProgram.gold4) (FH := RealizedProgram.gf256)

/-- **`mac.equal` gives the crossing** (`Emulated.crossSound`). -/
theorem crossSound : CrossSound := Emulated.crossSound

/-- **Domain `A`'s obligation** (`Emulated.algebraSound`). -/
theorem algebraSound : AlgebraSound := Emulated.algebraSound

/-- **SampleInBall's events** (`Emulated.sampleEvent`). -/
abbrev sampleEvent (j : ℕ) (e : program.Env interp) : Prop :=
  Emulated.sampleEvent j e

/-- **The challenge-use rule** (`Emulated.sampleEvent_use`). -/
theorem sampleEvent_use : RealizedProgram.ChallengeUseAt program interp sampleEvent :=
  Emulated.sampleEvent_use

/-- **The relation from the source program without an event** (`Emulated.sound_of_views`). -/
theorem sound_of_views (hx : CrossSound) (hA : AlgebraSound) :
    ∀ e : program.Env interp, program.StatementOk interp e.stmt → program.SourceSatAt e →
      (∀ j, program.IsSourceChal j → ¬ sampleEvent j e) → (e.stmt, proj e.stmt e.asg) ∈ rel :=
  Emulated.sound_of_views hx hA

/-- **Round-by-round knowledge soundness of `Π_P₀` for `MLDSA44.Emulated.V2QParams`**, given the
crossing and the algebra (`Emulated.rbr_of_views`): SampleInBall's events with errors
`264/2^256` and `295/2^256`. -/
theorem rbr_of_views (hx : CrossSound) (hA : AlgebraSound) :
    RBRKnowledgeSound rel (program.sourceVerifier interp) sourceExtractor
      (program.eventState interp rel proj sampleEvent sampleEvent_use (sound_of_views hx hA))
      (program.roundError interp sampleEps) :=
  Emulated.rbr_of_views hx hA

end GordieHowe.MLDSA44.Emulated.V2QParams
