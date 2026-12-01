-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.Frontend.Embed
public import GordieHoweCerts.Applications.MLDSA44.Frontend.Sample
public import GordieHoweCerts.Applications.MLDSA44.Frontend.Hash
public import GordieHowe.Applications.MLDSA44.Emulated.Rows
public import GordieHowe.Applications.MLDSA44.Names.Emulated

@[expose] public section

/-!
# GordieHowe frontend: an emulated ML-DSA program, the relation and the composition

The frontend of the theorem at the realized program, for the emulated ML-DSA-44 proof of possession
at the ROM parameters
(`GordieHowe.Generated.MLDSA44.Emulated.ROMParams.Program.program`, export `c825eb05`). Domain `H` is the
native program's up to a renaming (`GordieHoweCerts/Applications/MLDSA44/Emulated/ROMParams/Frontend/Embed.lean`), so the hash view and
SampleInBall's view are the native frontend's, read in the environment read as the native
program's (`pull`, `nat.reader (pull e)`); domain `A` is Goldilocks², in which every ML-DSA value is an integer:

* **The statement** (`KeyOf`): `key.a` (`4 × 4 × 256` coordinates) holds `A = ExpandA(ρ)`
  in coefficient form (`GordieHowe.MLDSA44.Emulated.Rows.aKeyOf`, the C++ `fill_public_key`),
  `key.t1`
  the coefficients of `t1`, each coordinate the cast of the coefficient; `tr` the
  bits of `tr = H(pk)`.
* **The relation** (`rel`): as the native one, at every key whose preprocessing the statement holds
  and whose `ExpandA` finishes within the byte budget.
* **The extractor** (`proj`, `extractor`): the message bytes and `c̃'` read off domain `H` (the
  native readings `lenOf`, `messageBytes`, `cTildeOf` at `nat.reader (pull e)`), `z` and `h` read from domain `A`,
  `z` as the integer its element is (`FieldInterp.coefInt`, `sigOf`).
* **The obligations** the composition leaves (`CrossSound`, `AlgebraSound`) and the composition
  (`mem_rel_of_source`, `rbr_of_views`), with the native hash view (`GordieHowe.MLDSA44.hashView`)
  and SampleInBall's view read through the renaming (`sampleEvent`, `sampleEvent_use`,
  `sampleEvent_bound`).
-/

namespace GordieHowe.MLDSA44.Emulated

open GordieHowe.Bits IOP
open scoped NNReal ENNReal

/-- **The program facts of an emulated program and its native program the emulated frontend's
composition reads** (`MldsaEmbed` and): the source challenges, the
challenges' fields, the kinds of `z` and `h`, the fields of `tr`, and the native values the
extractor reads reading nothing from the run. Each pair of programs instantiates it by `decide`. -/
class MldsaEMain (program : RealizedProgram) [N : MldsaENames program] extends MldsaEmbed program
    where
  /-- **The source program's challenges are the members of `sourceChallenges`.** -/
  isSourceChal_iff : ∀ {j : ℕ}, program.IsSourceChal j ↔ j ∈ N.sourceChallenges.map
      RealizedProgram.Id.val
  /-- `h2c.sample.select.delta` is a source challenge. -/
  selectDelta_mem : N.sampleSelectDelta ∈ N.sourceChallenges
  /-- `h2c.sample.mem.delta` is a source challenge. -/
  memDelta_mem : N.sampleMemDelta ∈ N.sourceChallenges
  /-- The challenges are one coordinate of `GF(2^128)`, drawn whole, in both programs. -/
  chalFacts : (program.challenge N.sampleSelectDelta).size = 1 ∧
    (program.challenge N.sampleSelectDelta).sampler = .full ∧
    program.chalField N.sampleSelectDelta = 1 ∧ (program.challenge N.sampleMemDelta).size = 1 ∧
    (program.challenge N.sampleMemDelta).sampler = .full ∧ program.chalField N.sampleMemDelta = 1 ∧
    nat.chalField N.sampleSelectDelta = 1 ∧ nat.chalField N.sampleMemDelta = 1
  /-- The native program's SampleInBall challenges are the emulated program's. -/
  deltas : (natNames.sampleSelectDelta : ℕ) = N.sampleSelectDelta ∧
    (natNames.sampleMemDelta : ℕ) = N.sampleMemDelta
  /-- The values the extractor reads read nothing from the run, in both programs. -/
  zh_kinds : (program.value N.z).kind.isBound = true ∧ (program.value N.h).kind.isPriv = true
  /-- `tr` lies in domain `H`'s field in both programs. -/
  trFields : nat.valueField natNames.tr = 1 ∧ program.valueField N.tr = 1
  /-- The native `tr` is renamed to the emulated `tr`. -/
  trLink : (MldsaEmbed.σ program).val natNames.tr = N.tr
  /-- The native values the extractor reads (the message, its flags, `c̃'`) read nothing from the
  run. -/
  projReadsN : ∀ v ∈ [natNames.msg, natNames.msgInMessage, natNames.cTildeOut],
    nat.nodeReads nat.fuel v = []

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [N : MldsaENames program] [MldsaEMain program] {F0 FH :
    RealizedProgram.FieldInterp} [RealizedProgram.PrimeCastField F0 pGold]
  [HField FH]

set_option hygiene false in
local notation "nat" => MldsaEmbed.nat program

set_option hygiene false in
local notation "σ" => MldsaEmbed.σ program

set_option hygiene false in
local notation "hV" => MldsaEmbed.V program

set_option hygiene false in
local notation "NN" => MldsaEmbed.natNames (program := program)

variable [MldsaHHash nat] [MldsaHSample nat] [MldsaHConsts nat FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

/-! ## The statement -/

/-- **The statement's `tr` bits** (`tr`, `512` bits of domain `H`). -/
def trBits (x : program.Valuation interp) : BitWires (interp 1).K (8 * 64) :=
  fun k => program.evalE x 1 (.leaf N.tr) k

/-- **The statement holds a key's preprocessing**: `key.a` holds `A = ExpandA(ρ)` in coefficient
form (`Rows.aKeyOf`), its coordinate `(4 i + j) · 256 + k` the cast of `A_ij`'s
coefficient `k` below `q` (the operand layout of `polyMatVec`, the C++ `fill_public_key`'s
`of_scalar`); `key.t1` holds the coefficients of `t1`, coordinate `256 i + k` the cast of `t1_i`'s
coefficient `k`; and `tr` the bits of `tr = H(pk)`. -/
structure KeyOf (pk : MLDSA44.PublicKey44) (x : program.Valuation interp) : Prop where
  /-- `key.a` holds `A`. -/
  a : ∀ (i j : Fin 4) (k : Fin 256), program.evalE x 0 (.leaf N.keyA) (((i : ℕ) * 4 + j) * 256 + k)
      =
    ((Rows.aKeyOf pk i j k : ℕ) : (interp 0).K)
  /-- `key.t1` holds `t1`. -/
  t1 : ∀ (i : Fin 4) (k : Fin 256), program.evalE x 0 (.leaf N.keyT1) ((i : ℕ) * 256 + k) =
    ((((pk.t1.get i).get k).val : ℕ) : (interp 0).K)
  /-- `tr` holds the bits of `H(pk)`. -/
  tr : trBits x = Falcon512.HashCircuit.wiresOfByteVec fun i => (MLDSA44.PoP.Compose.trOf pk i).toNat

/-! ## The relation -/

/-- **The relation of the theorem at an emulated ML-DSA realized program**: at every encoded key whose
decoded key's `ExpandA` finishes within the byte budget (`MLDSA44.ExpandAWithin`) and whose
preprocessing the statement
holds (`KeyOf`), the ML-DSA-44 proof-of-possession relation for messages of at most `32` bytes holds
for the witness (`MLDSA44.PoP.relUpTo 32`). -/
def rel : Set (program.Valuation interp × MLDSA44.VarWitness) :=
  Function.uncurry fun x w => ∀ s : MLDSA44.PoP.Statement 0, s.ExpandAWithin →
    KeyOf (MLDSA44.pkDecode44 s.key) x → (s, w) ∈ MLDSA44.PoP.relUpTo MLDSA44.msgLenMax

/-! ## The readings -/

/-- **`z`** (`z` of domain `A`, `4 × 256`), in domain `A`'s field. -/
def zVals (rd : program.Valuation interp) (j : Fin _root_.MLDSA.mldsa44.l)
    (k : Fin _root_.MLDSA.ringDegree) : (interp 0).K :=
  program.evalE rd 0 (.leaf N.z) ((j : ℕ) * 256 + k)

/-- **The hint `h`** (`h` of domain `A`, `4 × 256`). -/
def hVals (rd : program.Valuation interp) (i : Fin Native.Rows.nRows)
    (k : Fin Native.Rows.deg) : (interp 0).K :=
  program.evalE rd 0 (.leaf N.h) ((i : ℕ) * 256 + k)

/-- **`w'`** (`signature.w` of domain `A`, `4 × 256`). -/
def wVals (rd : program.Valuation interp) (i : Fin _root_.MLDSA.mldsa44.k)
    (k : Fin _root_.MLDSA.ringDegree) : (interp 0).K :=
  program.evalE rd 0 (.leaf N.signatureW) ((i : ℕ) * 256 + k)

/-- **The extracted `z`**: each coefficient the integer its element is
(`FieldInterp.coefInt`, in `(−p/2, p/2)`), modulo `q`. -/
def zOf (rd : program.Valuation interp) : _root_.MLDSA.RqVec _root_.MLDSA.mldsa44.l :=
  Vector.ofFn fun j => MLDSA44.ofCoeff fun k => ((interp 0).coefInt (zVals rd j k) : _root_.MLDSA.Coeff)

/-- **The extracted `w'`**: each coefficient the integer its element is, modulo `q`. -/
def wOf (rd : program.Valuation interp) : _root_.MLDSA.RqVec _root_.MLDSA.mldsa44.k :=
  Vector.ofFn fun i => MLDSA44.ofCoeff fun k => ((interp 0).coefInt (wVals rd i k) : _root_.MLDSA.Coeff)

/-- **The extracted signature**: `sigEncode(c̃', z, h)` with `c̃'` read off domain `H`
(`MLDSA44.cTildeOf` at `(nat).reader (pull e)`), `z` and the hint read from domain `A`. -/
def sigOf (e : program.Env interp) : ByteArray :=
  _root_.MLDSA.Concrete.sigEncode _root_.MLDSA.mldsa44 (MLDSA44.cTildeOf ((nat).reader (pull e)))
    (zOf (program.reader e)) (MLDSA44.PoP.Native.decodeH (hVals (program.reader e)))

/-- **A's `w1` bits** (`hint.w1`, `4 × 256 × 6` bits of domain `A`). -/
def w1ABits (rd : program.Valuation interp) : BitWires (interp 0).K (8 * 768) :=
  fun t => program.evalE rd 0 (.leaf N.hintW1) t

/-- **A's challenge bits** (`challenge.c`, `256 × 2` bits of domain `A`). -/
def cABits (rd : program.Valuation interp) (k : Fin _root_.MLDSA.ringDegree)
    (s : Fin 2) : (interp 0).K :=
  program.evalE rd 0 (.leaf N.challengeC) (2 * k + s)

/-- **A's challenge polynomial**: `support − 2 · sign` of its challenge bits. -/
def cPolyA (rd : program.Valuation interp) : _root_.MLDSA.Rq :=
  MLDSA44.ofCoeff fun k =>
    Native.Rows.bitCoeff (cABits rd k 0) - 2 * Native.Rows.bitCoeff (cABits rd k 1)

/-! ## The extractor -/

/-- **The environment of a statement and a committed assignment** with every challenge and late
value `0`. -/
def commitEnv (x : program.Valuation interp) (a : program.Assignment interp) :
    program.Env interp where
  stmt := x
  asg := a
  chal _ _ := 0
  late _ _ := 0

/-- **The witness extracted from a statement and a committed assignment**: the length the flags
encode, the message bytes at it and `sigEncode(c̃', z, h)`, read in the environment of the
statement and the committed assignment.

Running time: `136` flag readings, `8 · 32` message bits and `256` bits of `c̃'` (domain `H`'s
values, each one value of the emulated program), `2 · 1024` readings of `z` and `h`, `1024`
centred readings of domain `A`'s field, and the vendored `sigEncode`, polynomial in the program's size.
This running time is argued here, not proved in Lean. -/
-- spec-side
def proj (x : program.Valuation interp) (a : program.Assignment interp) :
    MLDSA44.VarWitness :=
  ⟨⟨MLDSA44.lenOf ((nat).reader (pull (commitEnv x a))),
      Nat.lt_succ_of_le (MLDSA44.lenOf_le _)⟩,
    ⟨MLDSA44.messageBytes ((nat).reader (pull (commitEnv x a))), sigOf (commitEnv x a)⟩⟩

/-- **The extractor of `Π_P₀`** for an emulated ML-DSA program (`RealizedProgram.sourceExtractor` at `proj`).

Running time: one read of the transcript's first round and one call of `proj` (polynomial,
`proj`'s paragraph). This running time is argued here, not proved in Lean. -/
def extractor :
    Extractor (program.sourceSpec interp) (program.Valuation interp) MLDSA44.VarWitness :=
  program.sourceExtractor interp proj

/-! ## The obligations -/

/-- **The crossing at an environment** (`mac.equal`): A's `hint.w1` bits and challenge bits read as
naturals are H's `w1` bits and H's decoded support and sign (read through the renaming). -/
structure CrossAt (e : program.Env interp) : Prop where
  /-- The `w1` bits agree. -/
  w1 : ∀ t, (interp 0).toNat (w1ABits (program.reader e) t) =
    (interp 1).toNat (MLDSA44.w1HBits ((nat).reader (pull e)) t)
  /-- The supports agree. -/
  sup : ∀ k, (interp 0).toNat (cABits (program.reader e) k 0) = MLDSA44.supH ((nat).reader (pull e)) k
  /-- The signs agree. -/
  sgn : ∀ k, (interp 0).toNat (cABits (program.reader e) k 1) = MLDSA44.sgnH ((nat).reader (pull e)) k

/-- **The crossing wherever the source program holds and H's decoded support and sign are
bits.** -/
def CrossSound : Prop :=
  ∀ e : program.Env interp, program.SourceSatAt e → (∀ k, MLDSA44.supH ((nat).reader (pull e)) k < 2) →
    (∀ k, MLDSA44.sgnH ((nat).reader (pull e)) k < 2) → CrossAt e

/-- **The algebra holds at a key** (domain `A`'s obligation), on the readings of domain `A`. -/
structure AlgebraAt (pk : MLDSA44.PublicKey44) (rd : program.Valuation interp) : Prop where
  /-- The challenge bits are Boolean. -/
  cBool : ∀ k s, cABits rd k s = 0 ∨ cABits rd k s = 1
  /-- The `w1` bits are Boolean. -/
  w1Bool : AllBool (w1ABits rd)
  /-- `w' = computeWApprox(Â, c, z, t1)`. -/
  algebra : wOf rd = _root_.MLDSA.computeWApprox _root_.MLDSA.mldsa44 Native.Rows.prims
    (nttOps := _root_.MLDSA.Concrete.concreteNTTRingOps) (Native.Rows.aHat pk) (cPolyA rd)
    (zOf rd) pk.t1
  /-- `w1 = UseHint(h, w')`. -/
  useHint : ∀ i k, NativeAlgebraCircuit.w1Coeff (w1ABits rd) i k =
    _root_.MLDSA.Concrete.useHintCoeff (NativeAlgebraCircuit.decodeHint (hVals rd) i k)
      (MLDSA44.coeff ((wOf rd).get i) k) mldsa44.γ₂
  /-- `‖z‖∞ < γ₁ − β`. -/
  norm : ∀ j k,
    (LatticeCrypto.centeredRepr (MLDSA44.coeff ((zOf rd).get j) k)).natAbs < mldsa44.normBound
  /-- The hint weight is at most `ω`. -/
  hintWeight : (Finset.univ.filter fun ik : Fin Native.Rows.nRows × Fin Native.Rows.deg =>
    NativeAlgebraCircuit.decodeHint (hVals rd) ik.1 ik.2 = true).card ≤ mldsa44.ω

/-- **Domain `A`'s obligation**: at every environment where the source program holds and every key
whose preprocessing the statement holds, the algebra holds at the key. -/
def AlgebraSound : Prop :=
  ∀ e : program.Env interp, program.SourceSatAt e → ∀ pk, KeyOf pk e.stmt →
    AlgebraAt pk (program.reader e)

/-! ## SampleInBall's view through the renaming -/

/-- **SampleInBall's events**: the native frontend's (`MLDSA44.sampleEvent`) in the
environment read as the native program's. -/
def sampleEvent (j : ℕ) (e : program.Env interp) : Prop :=
  MLDSA44.sampleEvent j (pull e)

/-- **SampleInBall's challenges are native challenges.** -/
theorem sampleDelta_lt {j : ℕ} (hj : j = (NN).sampleSelectDelta ∨ j = (NN).sampleMemDelta) :
    j < (nat).challenges.length := by
  rcases hj with rfl | rfl
  · exact (MLDSA44.isSourceChal_select (program := nat)).1
  · exact (MLDSA44.isSourceChal_mem (program := nat)).1

/-- **The challenge-use rule** (`RealizedProgram.ChallengeUseAt`), through the native one: at
SampleInBall's challenges, which the renaming keeps; elsewhere the event is false. -/
theorem sampleEvent_use : RealizedProgram.ChallengeUseAt program interp sampleEvent := by
  intro j e e' h
  by_cases hj : j = (NN).sampleSelectDelta ∨ j = (NN).sampleMemDelta
  · refine MLDSA44.sampleEvent_use _
      (RealizedProgram.eqUpTo_pullEnv MldsaEmbed.embedding MldsaEmbed.chalPhase
        MldsaEmbed.chalMono ?_)
    rw [MldsaEmbed.chalId j (sampleDelta_lt hj)]
    exact h
  · push Not at hj
    exact iff_of_false (MLDSA44.not_sampleEvent hj.1 hj.2 _) (MLDSA44.not_sampleEvent hj.1 hj.2 _)

/-- **The source program's challenges are the members of `sourceChallenges`.** -/
theorem isSourceChal_iff :
    ∀ {j : ℕ}, program.IsSourceChal j ↔ j ∈ N.sourceChallenges.map RealizedProgram.Id.val :=
  MldsaEMain.isSourceChal_iff

/-- **`h2c.sample.select.delta` is a source challenge.** -/
theorem isSourceChal_select : program.IsSourceChal N.sampleSelectDelta :=
  isSourceChal_iff.2 (List.mem_map_of_mem MldsaEMain.selectDelta_mem)

/-- **`h2c.sample.mem.delta` is a source challenge.** -/
theorem isSourceChal_mem : program.IsSourceChal N.sampleMemDelta :=
  isSourceChal_iff.2 (List.mem_map_of_mem MldsaEMain.memDelta_mem)

/-- The challenges are one coordinate of `GF(2^128)`, drawn whole, in both programs. -/
theorem chalFacts : (program.challenge N.sampleSelectDelta).size = 1 ∧
    (program.challenge N.sampleSelectDelta).sampler = .full ∧
    program.chalField N.sampleSelectDelta = 1 ∧ (program.challenge N.sampleMemDelta).size = 1 ∧
    (program.challenge N.sampleMemDelta).sampler = .full ∧ program.chalField N.sampleMemDelta = 1 ∧
    (nat).chalField N.sampleSelectDelta = 1 ∧ (nat).chalField N.sampleMemDelta = 1 :=
  MldsaEMain.chalFacts

/-- **A challenge of the environment read as the native program's** is the emulated challenge. -/
theorem pull_chal (e : program.Env interp) {j : ℕ} (hj : j = N.sampleSelectDelta ∨ j =
    N.sampleMemDelta) :
    (RealizedProgram.castElt ((pull e).chal j 0) : (interp 1).K) = RealizedProgram.castElt (e.chal j 0) := by
  have hf : program.chalField j = (nat).chalField j := by
    rcases hj with rfl | rfl
    · rw [(chalFacts (program := program)).2.2.1, (chalFacts (program := program)).2.2.2.2.2.2.1]
    · rw [(chalFacts (program := program)).2.2.2.2.2.1, (chalFacts (program := program)).2.2.2.2.2.2.2]
  have hlt : j < (nat).challenges.length := by
    obtain ⟨hdS, hdM⟩ := MldsaEMain.deltas (program := program)
    refine sampleDelta_lt ?_
    rcases hj with rfl | rfl
    exacts [.inl hdS.symm, .inr hdM.symm]
  exact pull_chal_of e hlt hf

/-- **The events' probabilities**: at most `264/2^128` and `295/2^128`
(`RealizedProgram.probUniform_badAt_setChal_le`). -/
theorem sampleEvent_bound : ∀ j, program.IsSourceChal j → ∀ e : program.Env interp,
    Pr[c ← program.ChalVal interp j : sampleEvent j (e.setChal j c)] ≤
      MLDSA44.sampleEpsOf N.sampleSelectDelta N.sampleMemDelta (HField.bits FH) j := by
  intro j _ e
  have hst : ∀ c, (pull (e.setChal j c)).stmt = (pull e).stmt ∧
      (pull (e.setChal j c)).asg = (pull e).asg := fun c => ⟨rfl, rfl⟩
  obtain ⟨hdS, hdM⟩ := MldsaEMain.deltas (program := program)
  have hne : (N.sampleSelectDelta : ℕ) ≠ N.sampleMemDelta := by
    rw [← hdS, ← hdM]
    exact MldsaHSample.sampleDeltas_ne (program := nat)
  by_cases h0 : j = N.sampleSelectDelta
  · subst h0
    have hset : ∀ c, sampleEvent N.sampleSelectDelta (e.setChal N.sampleSelectDelta c) ↔
        (MLDSA44.selBadE (pull e)).BadAt
          (RealizedProgram.castElt ((e.setChal N.sampleSelectDelta c).chal N.sampleSelectDelta 0))
              :=
        fun c => by
      simp only [sampleEvent, MLDSA44.sampleEvent, hdS, hdM, true_and, hne, false_and, or_false]
      rw [MLDSA44.selBadE_congr (hst c).1 (hst c).2, pull_chal _ (.inl hdS), hdS]
    simp only [hset]
    refine (RealizedProgram.probUniform_badAt_setChal_le (j := N.sampleSelectDelta)
      (chalFacts (program := program)).1 (chalFacts (program := program)).2.1
      (chalFacts (program := program)).2.2.1 (MLDSA44.selBadE (pull e)) e).trans ?_
    have hdeg : (MLDSA44.selBadE (pull e)).deg = 264 := rfl
    have hcard : Fintype.card (interp 1).K = 2 ^ HField.bits FH := HField.card
    rw [hdeg, hcard]
    simp only [MLDSA44.sampleEpsOf_sel]
    norm_num
  by_cases h1 : j = N.sampleMemDelta
  · subst h1
    have hset : ∀ c, sampleEvent N.sampleMemDelta (e.setChal N.sampleMemDelta c) ↔
        (MLDSA44.memBadE (pull e)).BadAt
          (RealizedProgram.castElt ((e.setChal N.sampleMemDelta c).chal N.sampleMemDelta 0)) :=
        fun c => by
      simp only [sampleEvent, MLDSA44.sampleEvent, hdS, hdM, Ne.symm hne, false_and, false_or,
        true_and]
      rw [MLDSA44.memBadE_congr (hst c).1 (hst c).2, pull_chal _ (.inr hdM), hdM]
    simp only [hset]
    refine (RealizedProgram.probUniform_badAt_setChal_le (j := N.sampleMemDelta)
      (chalFacts (program := program)).2.2.2.1 (chalFacts (program := program)).2.2.2.2.1
      (chalFacts (program := program)).2.2.2.2.2.1 (MLDSA44.memBadE (pull e)) e).trans ?_
    have hdeg : (MLDSA44.memBadE (pull e)).deg = 295 :=
      (MLDSA44.samM nat F0 FH).bad_deg _
    have hcard : Fintype.card (interp 1).K = 2 ^ HField.bits FH := HField.card
    rw [hdeg, hcard]
    simp only [MLDSA44.sampleEpsOf, if_neg (Ne.symm hne)]
    norm_num
  have hno : ∀ c, ¬ sampleEvent j (e.setChal j c) := fun c => MLDSA44.not_sampleEvent
    (program := nat) (by rw [hdS]; exact h0) (by rw [hdM]; exact h1) (pull (e.setChal j c))
  simp [IOP.probUniform, hno]

/-! ## The composition's parts -/

/-- **`tr` read through the renaming** is the statement's `tr`. -/
theorem trBits_pull (e : program.Env interp) :
    MLDSA44.trBits (pull e).stmt = trBits e.stmt := by
  funext k
  simp only [MLDSA44.trBits, trBits, RealizedProgram.evalE_leaf, pull, RealizedProgram.pullEnv,
    if_pos (MldsaEmbed.readV (program := program))]
  have h1 : (nat).valueField (NN).tr = 1 := (MldsaEMain.trFields (program := program)).1
  have h2 : program.valueField N.tr = 1 := (MldsaEMain.trFields (program := program)).2
  rw [MldsaEMain.trLink]
  exact RealizedProgram.castElt_castElt_of_src (h2.trans h1.symm) _

/-- A Boolean element of domain `A`'s field is read as `0` or `1`. -/
theorem toNat_bool {v : (interp 0).K} (hv : v = 0 ∨ v = 1) : (interp 0).toNat v = if v = 1 then 1 else 0 := by
  rcases hv with rfl | rfl
  · rw [if_neg (zero_ne_one), show (0 : (interp 0).K) = ((0 : ℕ) : (interp 0).K) from
      Nat.cast_zero.symm]
    exact RealizedProgram.PrimeCastField.toNat_natCast (p := pGold) 0 (by norm_num [pGold])
  · rw [if_pos rfl, show (1 : (interp 0).K) = ((1 : ℕ) : (interp 0).K) from Nat.cast_one.symm]
    exact RealizedProgram.PrimeCastField.toNat_natCast (p := pGold) 1 (by norm_num [pGold])

/-- **A Boolean element of domain `A`'s field as a coefficient** is its integer reading. -/
theorem bitCoeff_eq_toNat {v : (interp 0).K} (hv : v = 0 ∨ v = 1) :
    Native.Rows.bitCoeff v = ((interp 0).toNat v : _root_.MLDSA.Coeff) := by
  rw [toNat_bool hv]
  unfold Native.Rows.bitCoeff
  split_ifs <;> simp

/-- **A's challenge polynomial is H's decoded challenge**, given the crossing and the Booleanity
of A's challenge bits. -/
theorem cPolyA_eq {e : program.Env interp} (hx : CrossAt e)
    (hb : ∀ k s, cABits (program.reader e) k s = 0 ∨ cABits (program.reader e) k s = 1) :
    cPolyA (program.reader e) =
      MLDSA44.ofCoeff fun k => (MLDSA44.chalH ((nat).reader (pull e)) k : _root_.MLDSA.Coeff) := by
  unfold cPolyA
  refine congrArg MLDSA44.ofCoeff (funext fun k => ?_)
  rw [bitCoeff_eq_toNat (hb k 0), bitCoeff_eq_toNat (hb k 1), hx.sup k, hx.sgn k]
  change _ = (((MLDSA44.supH ((nat).reader (pull e)) k : ℤ) -
    2 * (MLDSA44.sgnH ((nat).reader (pull e)) k : ℤ) : ℤ) : _root_.MLDSA.Coeff)
  push_cast
  ring

/-- **H's `w1` bits are the bits of A's UseHint outputs**, given the crossing and the Booleanity of
A's `w1` bits. -/
theorem w1HBits_eq {e : program.Env interp} (hx : CrossAt e) (hb : AllBool (w1ABits (program.reader e)))
    (i : Fin _root_.MLDSA.mldsa44.k) (c : Fin _root_.MLDSA.ringDegree) (b : Fin 6) :
    MLDSA44.w1HBits ((nat).reader (pull e))
        ⟨((i : ℕ) * _root_.MLDSA.ringDegree + c) * 6 + b, HashCircuit.w1Bit_lt i c b⟩ =
      Bits.constBit (((MLDSA44.PoP.Native.decodeW1 (w1ABits (program.reader e))).get i).get c).val
        b := by
  have hidx : (⟨((i : ℕ) * _root_.MLDSA.ringDegree + c) * 6 + b, HashCircuit.w1Bit_lt i c b⟩ :
      Fin (8 * 768)) = ⟨mldsa44.r1_bits * (finProdFinEquiv (i, c) : Fin (4 * 256)) + b, by
        have := HashCircuit.w1Bit_lt i c b
        simp only [finProdFinEquiv_apply_val]
        change 6 * ((c : ℕ) + 256 * i) + b < 8 * 768
        change ((i : ℕ) * 256 + c) * 6 + b < 8 * 768 at this
        omega⟩ := Fin.ext (by
    simp only [finProdFinEquiv_apply_val]
    change ((i : ℕ) * 256 + c) * 6 + b = 6 * ((c : ℕ) + 256 * i) + b
    ring)
  set rd := program.reader e
  have hbits : AllBool (NativeAlgebraCircuit.outputBits (w1ABits rd) (finProdFinEquiv (i, c))) :=
    fun _ => hb _
  rw [MLDSA44.PoP.Native.decodeW1_get, ZMod.val_natCast,
    Nat.mod_eq_of_lt ((MLDSA44.PoP.Native.w1Coeff_lt (w1ABits rd) i c).trans (by decide)),
    NativeAlgebraCircuit.w1Coeff, SelectFirstTau.constBit_eq_ite_testBit]
  have hiff := Native.bit_eq_testBit hbits b
  rw [hidx]
  set t : Fin (8 * 768) := ⟨mldsa44.r1_bits * (finProdFinEquiv (i, c) : Fin (4 * 256)) + b, _⟩
  have hA : w1ABits rd t = 1 ↔ (natOfBits (NativeAlgebraCircuit.outputBits (w1ABits rd)
      (finProdFinEquiv (i, c)))).testBit b := hiff
  have hlt : (interp 0).toNat (w1ABits rd t) < 2 := by
    rw [toNat_bool (hb t)]
    split_ifs <;> omega
  have hH := HField.eq_of_toNat_lt_two (hx.w1 t).symm hlt
  change MLDSA44.w1HBits ((nat).reader (pull e)) t = _ at hH
  rw [hH]
  have hone : w1ABits rd t = 1 ↔ (interp 0).toNat (w1ABits rd t) = 1 := by
    rw [toNat_bool (hb t)]
    split_ifs with h <;> simp [h]
  by_cases ht : (natOfBits (NativeAlgebraCircuit.outputBits (w1ABits rd) (finProdFinEquiv (i, c)))).testBit b
  · rw [if_pos (hone.1 (hA.2 ht)), if_pos ht]
  · rw [if_neg fun h => ht (hA.1 (hone.2 h)), if_neg ht]

/-- **`c̃'` is the commitment hash** `H(μ ‖ w1Encode(w1), 32)` with `μ = H(tr ‖ frame([], M), 64)`
and `w1` A's UseHint outputs, where the source program holds, at a key whose preprocessing the
statement holds (FIPS 204 Algorithm 8, line 12). -/
theorem cTilde_eq_hashCommitment {e : program.Env interp} (hs : program.SourceSatAt e)
    {pk : MLDSA44.PublicKey44} (hk : KeyOf pk e.stmt) (hx : CrossAt e)
    (hb : AllBool (w1ABits (program.reader e))) :
    _root_.MLDSA.Concrete.hashCommitment _root_.MLDSA.mldsa44
        (_root_.MLDSA.Concrete.hashMessage (Native.Rows.prims.hashPublicKey pk.rho pk.t1)
          (MLDSA44.frame [] (List.ofFn (MLDSA44.messageBytes ((nat).reader (pull e))))))
        (_root_.MLDSA.Concrete.w1Encode _root_.MLDSA.mldsa44
          (MLDSA44.PoP.Native.decodeW1 (w1ABits (program.reader e)))) =
      MLDSA44.cTildeOf ((nat).reader (pull e)) := by
  have hH := hSat hs
  have htr : MLDSA44.trBits (pull e).stmt =
      Falcon512.HashCircuit.wiresOfByteVec fun i => (MLDSA44.PoP.Compose.trOf pk i).toNat := by
    rw [trBits_pull, hk.tr]
  set rd := program.reader e
  have hv := MLDSA44.hashView (program := nat) (F0 := F0) (FH := FH)
  have hw1 : Shake256.inputBytes (Falcon512.HashCircuit.byteWires
      (MLDSA44.w1HBits ((nat).reader (pull e)))) =
      (_root_.MLDSA.Concrete.w1Encode _root_.MLDSA.mldsa44
        (MLDSA44.PoP.Native.decodeW1 (w1ABits rd))).map UInt8.toNat := by
    have hlen := MLDSA44.w1Encode_length_mldsa44 (MLDSA44.PoP.Native.decodeW1 (w1ABits rd))
    apply List.ext_getElem (by rw [Shake256.inputBytes, List.length_ofFn, List.length_map, hlen])
    intro j h₁ h₂
    simp only [Shake256.inputBytes, List.getElem_ofFn, List.getElem_map]
    rw [HashCircuit.natOfBits_byteWires_w1Encode (w1HBits_eq hx hb), List.getD_eq_getElem]
  apply Vector.ext
  intro i hi
  apply UInt8.toNat_inj.mp
  have hl := MLDSA44.hashCommitment_get
    (_root_.MLDSA.Concrete.hashMessage (Native.Rows.prims.hashPublicKey pk.rho pk.t1)
      (MLDSA44.frame [] (List.ofFn (MLDSA44.messageBytes ((nat).reader (pull e))))))
    (_root_.MLDSA.Concrete.w1Encode _root_.MLDSA.mldsa44
      (MLDSA44.PoP.Native.decodeW1 (w1ABits rd))) ⟨i, hi⟩
  change UInt8.toNat (Vector.get _ ⟨i, hi⟩) = UInt8.toNat (Vector.get _ ⟨i, hi⟩)
  refine hl.trans ?_
  rw [← MLDSA44.muBytes_eq hv hH htr, ← hw1, ← Shake256.SpongeSpec.xof_shake256,
    ← hv.cTilde_input _ hH.core, ← hv.cTilde.sound _ hH.core ⟨i, hi⟩, hv.cTilde_out _ hH.core ⟨i, hi⟩]
  simp only [MLDSA44.cTildeOf, Vector.get_ofFn]
  rw [Native.toNat_toUInt8_natOfBits]
  rfl

/-! ## The extractor's readings -/

/-- The values the extractor reads read nothing from the run, in both programs. -/
theorem zh_kinds : (program.value N.z).kind.isBound = true ∧ (program.value N.h).kind.isPriv = true
    :=
  MldsaEMain.zh_kinds

/-- **A bound or private value reads the committed assignment.** -/
theorem reader_of_asg (e : program.Env interp) {v : ℕ}
    (h : (program.value v).kind.isBound = true ∨ (program.value v).kind.isPriv = true) :
    program.reader e v = e.asg.val v := by
  funext i
  rw [RealizedProgram.reader, RealizedProgram.fuel, RealizedProgram.read.eq_2]
  cases hk : (program.value v).kind <;> simp_all [RealizedProgram.Kind.isBound, RealizedProgram.Kind.isPriv]

/-- The native values the extractor reads read nothing from the run. -/
theorem projReadsN_nil :
    ∀ v ∈ [(NN).msg, (NN).msgInMessage, (NN).cTildeOut], (nat).nodeReads (nat).fuel v = [] :=
  MldsaEMain.projReadsN (program := program)

/-- The environment of the statement and the committed assignment, read as the native program's,
has the environment's statement and committed assignment. -/
theorem pull_commitEnv {e : program.Env interp} :
    (pull (commitEnv e.stmt e.asg)).stmt = (pull e).stmt ∧
      (pull (commitEnv e.stmt e.asg)).asg = (pull e).asg := by
  constructor <;> simp only [pull, RealizedProgram.pullEnv, commitEnv]

/-- **The extracted message** is the environment's message bytes. -/
theorem ofFn_proj_message (e : program.Env interp) :
    List.ofFn (proj e.stmt e.asg).2.message =
      List.ofFn (MLDSA44.messageBytes ((nat).reader (pull e))) := by
  have h : ∀ v ∈ [(NN).msg, (NN).msgInMessage, (NN).cTildeOut],
      (nat).reader (pull (commitEnv e.stmt e.asg)) v = (nat).reader (pull e) v := fun v hv =>
    RealizedProgram.reader_eq_of_nodeReads_nil (projReadsN_nil v hv) pull_commitEnv.1 pull_commitEnv.2
  have hmsg := h (NN).msg (List.mem_cons_self ..)
  have hflags := h (NN).msgInMessage (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact MLDSA44.ofFn_messageBytes_congr hmsg hflags

/-- **The extracted signature** is the environment's `sigEncode(c̃', z, h)`. -/
theorem proj_signature (e : program.Env interp) :
    (proj e.stmt e.asg).2.signature = sigOf e := by
  have hN : (nat).reader (pull (commitEnv e.stmt e.asg)) (NN).cTildeOut =
      (nat).reader (pull e) (NN).cTildeOut :=
    RealizedProgram.reader_eq_of_nodeReads_nil (projReadsN_nil (NN).cTildeOut (by simp))
      pull_commitEnv.1 pull_commitEnv.2
  have hz : program.reader (commitEnv e.stmt e.asg) N.z = program.reader e N.z := by
    rw [reader_of_asg _ (.inl (zh_kinds (program := program)).1),
      reader_of_asg _ (.inl (zh_kinds (program := program)).1)]
    simp only [commitEnv]
  have hh : program.reader (commitEnv e.stmt e.asg) N.h = program.reader e N.h := by
    rw [reader_of_asg _ (.inr (zh_kinds (program := program)).2),
      reader_of_asg _ (.inr (zh_kinds (program := program)).2)]
    simp only [commitEnv]
  change sigOf (commitEnv e.stmt e.asg) = sigOf e
  unfold sigOf MLDSA44.cTildeOf MLDSA44.cTildeBits zOf zVals hVals
  simp only [RealizedProgram.evalE_leaf, hN, hz, hh]

/-! ## The composition -/

/-- **The frontend's composition at SampleInBall's conclusion, the obligations as hypotheses**:
where the source program holds and the fixed-stream `SampleInBall` of the stream read through the
renaming is H's decoded challenge (`MLDSA44.SampledAt`), the relation holds at the statement and the
extracted witness, given the crossing and the algebra (the hash view is the native one read through
the renaming). -/
theorem mem_rel_of_sampled (hx : CrossSound (program := program) (F0 := F0) (FH := FH))
    (hA : AlgebraSound (program := program) (F0 := F0) (FH := FH)) {e : program.Env interp}
    (hs : program.SourceSatAt e) (hsam : MLDSA44.SampledAt ((nat).reader (pull e))) :
    (e.stmt, proj e.stmt e.asg) ∈ rel := by
  intro s hexp hkey
  have hH := hSat hs
  have halg := hA e hs _ hkey
  have hcr := hx e hs hsam.sup_lt hsam.sgn_lt
  change MLDSA44.VerifiesBytes _ (List.ofFn s.ctx) (List.ofFn (proj e.stmt e.asg).2.message)
    (proj e.stmt e.asg).2.signature
  rw [ofFn_proj_message, proj_signature, List.ofFn_zero, sigOf]
  refine MLDSA44.verifiesBytes_of_parts (C := 264) (c := MLDSA44.chalH ((nat).reader (pull e)))
    (W := wOf (program.reader e)) (by decide) hexp ?_ ?_ ?_
    (cTilde_eq_hashCommitment hs hkey hcr halg.w1Bool) halg.norm ?_
  · rw [← MLDSA44.sibStream_eq (MLDSA44.hashView) hH]
    exact hsam.challenge
  · rw [← cPolyA_eq hcr halg.cBool, ← halg.algebra]
  · exact MLDSA44.PoP.Compose.useHintVec_eq_of_get (fun i k => (MLDSA44.coeff_apply _ k).symm)
      fun i k => by
        rw [MLDSA44.coeff_apply, MLDSA44.PoP.Native.decodeW1_get]
        erw [MLDSA44.PoP.Native.decodeH_get, halg.useHint i k]
        rfl
  · have hwt := MLDSA44.hintWeightVec_ofFn fun i k =>
      NativeAlgebraCircuit.decodeHint (hVals (program.reader e)) i k
    exact hwt.trans_le halg.hintWeight

/-- **The frontend's composition, the obligations as hypotheses**: where the source program holds
and no SampleInBall event occurred, the relation holds at the statement and the extracted witness,
given the crossing and the algebra (the hash view and SampleInBall's view are the native ones read
through the renaming). -/
theorem mem_rel_of_source (hx : CrossSound (program := program) (F0 := F0) (FH := FH))
    (hA : AlgebraSound (program := program) (F0 := F0) (FH := FH)) {e : program.Env interp}
    (hs : program.SourceSatAt e) (hno : ∀ j, program.IsSourceChal j → ¬ sampleEvent j e) :
    (e.stmt, proj e.stmt e.asg) ∈ rel := by
  have hnoN : ∀ j, (nat).IsSourceChal j → ¬ MLDSA44.sampleEvent j (pull e) := by
    intro j _
    obtain ⟨hdS, hdM⟩ := MldsaEMain.deltas (program := program)
    by_cases h0 : j = (NN).sampleSelectDelta
    · rw [h0, hdS]
      exact hno _ isSourceChal_select
    by_cases h1 : j = (NN).sampleMemDelta
    · rw [h1, hdM]
      exact hno _ isSourceChal_mem
    exact MLDSA44.not_sampleEvent h0 h1 _
  exact mem_rel_of_sampled hx hA hs (MLDSA44.sampledAt (hSat hs).core hnoN)

/-- **The relation from the source program without an event** (`RealizedProgram.rbr_of_events`'
`hsound`). -/
theorem sound_of_views (hx : CrossSound (program := program) (F0 := F0) (FH := FH)) (hA : AlgebraSound (program := program) (F0 := F0) (FH := FH)) :
    ∀ e : program.Env interp, program.StatementOk interp e.stmt → program.SourceSatAt e →
      (∀ j, program.IsSourceChal j → ¬ sampleEvent j e) → (e.stmt, proj e.stmt e.asg) ∈ rel :=
  fun _ _ hs hno => mem_rel_of_source hx hA hs hno

/-- **Round-by-round knowledge soundness of `Π_P₀` for an emulated ML-DSA program**, the proof system
headline's hypothesis (`RealizedProgram.rbr_of_events`), given the crossing and the algebra: SampleInBall's
events at `h2c.sample.select.delta` and `h2c.sample.mem.delta` with errors `264/2^bits` and
`295/2^bits`. -/
theorem rbr_of_views (hx : CrossSound (program := program) (F0 := F0) (FH := FH)) (hA : AlgebraSound (program := program) (F0 := F0) (FH := FH)) :
    RBRKnowledgeSound rel (program.sourceVerifier interp) extractor
      (program.eventState interp rel proj sampleEvent sampleEvent_use (sound_of_views hx hA))
      (program.roundError interp
        (MLDSA44.sampleEpsOf N.sampleSelectDelta N.sampleMemDelta (HField.bits FH))) :=
  program.rbr_of_events interp rel proj sampleEvent
    (MLDSA44.sampleEpsOf N.sampleSelectDelta N.sampleMemDelta (HField.bits FH)) sampleEvent_use
    sampleEvent_bound (sound_of_views hx hA)

end GordieHowe.MLDSA44.Emulated
