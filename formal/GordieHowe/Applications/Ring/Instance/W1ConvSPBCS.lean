-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.MLDSAW1H3Assembly
public import GordieHowe.Applications.Ring.Instance.SPBCSInsider
public import GordieHowe.Applications.Ring.Instance.W1SPBCS

@[expose] public section

/-!
# The unforgeability bound of the converted ML-DSA ring publishing `w₁` at an spBCS compilation

`w1ConvConcrete.insiderForgeProb_le_of` (`GordieHowe/Applications/Ring/MLDSAW1H3Assembly.lean`) at
the spBCS argument (`SPBCS.toArgument`) with `kqOf` verifier queries.

- `w1H3HopError`, `w1H3CaseError`, `w1H3CaseErrorWith`, `w1H3UForger`, `w1H3URequests`,
  `w1H3CaseError_eq_with`, `w1SimExtError`: the generic errors and forgers at the spBCS argument.
- `w1ConvConcrete.insiderForgeProb_le` (**the bound by case**), at the hedged program statements
  and a schedule bound of the adversary, from `w1ConvConcrete.insiderForgeProb_le_of`.
-/

open scoped ENNReal

namespace GordieHowe.Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open GordieHowe.Quantum GordieHowe.Signature RingSignature.KeyFree RingSignature.Insider
open GordieHowe.QROM GordieHowe.SPBCS IOP SPTerm GordieHowe.IOP GordieHowe.MLDSA.Regularity
open _root_.MLDSA.Concrete GordieHowe.MLDSA.Spec

attribute [local instance] concreteNTTRingOps

/-! ### At an spBCS argument

The converted ring at an spBCS compilation `Sc`: the argument `SPBCS.toArgument` with `kqOf`
verifier queries, acceptance decided by `SPBCS.decAcceptedQ`, the simulator with grinding
`niGrindSimulatorProg` of a ring simulator and the database extractor `dbExtractBits` (its list
form `dbExtractBitsList`) of a round-by-round extractor. -/

section SPBCS

variable {p : Params} {T : ℕ} {Msg : Type} {N reps : ℕ}
  {kh kN kS L e : ℕ} {I J Y₁ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [AddGroup Y₁] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  {sp : OracleSplit (BitStr I J) Y₁ (XOut kh e)}
  [NeZero (bucketCount p)] [Nonempty (MaskBox p)] [Fintype Msg] [DecidableEq Msg]
  {O : W1Oracles (Bits (queryBits kh kN kS L)) (BitStr I J) p (concretePrimitivesKeyGen p) Msg N
    reps}
  {MO : MaskOracle (Bits (queryBits kh kN kS L)) (BitStr I J) p T Msg} {βmin : ℚ≥0} {tol : ℕ}
  {kr D : ℕ} [NeZero D] [Nonempty Msg]
  [Nonempty (FIPSSignature p (concretePrimitivesKeyGen p))]
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles nr}
  {Sc : SPBCS Mg (withGrindingP P γ) (W1ExpStmt (concretePrimitivesKeyGen p) Msg N) kh kN kS L e}
  {Λ : SiteLayout Mg} {b : ℕ} [∀ j i, Fintype ((Sc.comp j).MessageWrite i)]
  {E : (j : ι) → (Sc.comp j).Encoder}
  {Vr : W1ExpStmt (concretePrimitivesKeyGen p) Msg N → FullTr P τ → Bool}
  {Qs : ∀ x, Sc.IOPQueries (withGrindingV Vr γ) x} {hb : Sc.FormatBounds Qs b b}
  {G : Internal.GrindSearch Sc} {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {honest : RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)) → R →
    CausalProver P τ (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)}
  {adm : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → Prop}
  [hadm : DecidablePred adm] {n Q : ℕ} [NeZero n]

local notation "XqS" => Bits (queryBits kh kN kS L)
local notation "Pc" => concretePrimitivesKeyGen p
local notation "bmc" => (fun (_ : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N) (m : Msg) => m)
local notation "Lh" => hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D
local notation "Lf" => freshLoop (concretePrimitivesKeyGen p) O MO βmin kr D
local notation "Bc" => w1ConcreteBase p O MO βmin tol kr D (RMsg := Msg) bmc
local notation "Bf" => freshBase (concretePrimitivesKeyGen p) O MO βmin tol (concreteEnc p) kr D bmc
local notation "X₀f" => W1ExpStmt (concretePrimitivesKeyGen p) Msg N
local notation "PScS" => w1PS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p) Lh bmc Sc Λ
  E hb G honest
local notation "chkN" => fun (x : RingSignature.RingStmt (freshBase (concretePrimitivesKeyGen p) O
  MO βmin tol (concreteEnc p) kr D bmc)) =>
  decide (Subtype.val (RingSignature.RingStmtOf.ring x) ≠ [])
attribute [local instance] admDecF

variable [Inhabited Sc.NIProof]

/-- **The hops to the key-free relay challenger** (`insiderForgeProb_le_w1C2`), for an adversary
with `t` queries and query width `w`, at the spBCS argument (`w1ArgH3HopError`). -/
noncomputable def w1H3HopError (t w : ℕ) : ℝ :=
  w1ArgH3HopError (O := O) (MO := MO) (βmin := βmin) (tol := tol) (kr := kr) (D := D) (sp := sp)
    (Ar := Sc.toArgument Λ E hb G honest (kqOf Mg nr b b)) (dec := fun h => Sc.decAcceptedQ hb h)
    (adm := adm) (n := n) (Q := Q) t w

/-- **The cases of the forger's win** at the spBCS argument (`w1ArgH3CaseError` at the simulator
with grinding of `Sim`, aborting on dummy statements, and the list extractor `dbExtractBitsList` of
`Ext`). -/
noncomputable def w1H3CaseError (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PScS adm) n
      (OracleView.queriesOnly XqS (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {MV₀ : CausalViews P τ}
    (VE : Sc.ViewEncoder E Qs (MV₀.withGrinding γ))
    {Pub : Type} (pub : X₀f → Pub)
    (Sim : CausalJointSimulator MV₀ Pub) (Tp : Sc.Preimages)
    (p₀ : Sc.Response b) (Ext : CausalExtractor (withGrindingP P γ) τ X₀f
      (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p)) :
    ℝ≥0∞ :=
  w1ArgH3CaseError (Ar := Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (dec := fun h => Sc.decAcceptedQ hb h) (Q := Q) h A hS
    (Sc.niGrindSimulatorProg Λ VE.toViewRead b G pub Sim Tp) p₀ (Sc.dbExtractBitsList Ext) f₀

/-- **`w1H3CaseError` with the case-U term `u`** (`w1ArgH3CaseErrorWith` at the spBCS argument). -/
noncomputable def w1H3CaseErrorWith (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PScS adm) n
      (OracleView.queriesOnly XqS (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {MV₀ : CausalViews P τ}
    (VE : Sc.ViewEncoder E Qs (MV₀.withGrinding γ))
    {Pub : Type} (pub : X₀f → Pub)
    (Sim : CausalJointSimulator MV₀ Pub) (Tp : Sc.Preimages)
    (p₀ : Sc.Response b) (Ext : CausalExtractor (withGrindingP P γ) τ X₀f
      (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p))
    (u : ℝ≥0∞) : ℝ≥0∞ :=
  w1ArgH3CaseErrorWith (Ar := Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (dec := fun h => Sc.decAcceptedQ hb h) (Q := Q) h A hS
    (Sc.niGrindSimulatorProg Λ VE.toViewRead b G pub Sim Tp) p₀ (Sc.dbExtractBitsList Ext) f₀ u

/-- **The case-U forger of `w1H3CaseError`** (`w1ArgH3UForger` at the spBCS argument).

Running time: that of `w1ArgH3UForger` (its paragraph). Its query bound is the result type's. The
local computation is argued here, not proved in Lean. -/
noncomputable def w1H3UForger (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PScS adm) n
      (OracleView.queriesOnly XqS (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {MV₀ : CausalViews P τ}
    (VE : Sc.ViewEncoder E Qs (MV₀.withGrinding γ))
    {Pub : Type} (pub : X₀f → Pub)
    (Sim : CausalJointSimulator MV₀ Pub) (Tp : Sc.Preimages)
    (p₀ : Sc.Response b) (Ext : CausalExtractor (withGrindingP P γ) τ X₀f
      (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p)) :=
  w1ArgH3UForger (Ar := Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (dec := fun h => Sc.decAcceptedQ hb h) (Q := Q) h A hS
    (Sc.niGrindSimulatorProg Λ VE.toViewRead b G pub Sim Tp) p₀ (Sc.dbExtractBitsList Ext) f₀

/-- **The requests of the case-U game of `w1H3CaseError`** (`w1ArgH3URequests` at the spBCS
argument). -/
def w1H3URequests (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PScS adm) n
      (OracleView.queriesOnly XqS (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {MV₀ : CausalViews P τ}
    (VE : Sc.ViewEncoder E Qs (MV₀.withGrinding γ))
    {Pub : Type} (pub : X₀f → Pub)
    (Sim : CausalJointSimulator MV₀ Pub) (Tp : Sc.Preimages)
    (p₀ : Sc.Response b) (Ext : CausalExtractor (withGrindingP P γ) τ X₀f
      (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p)) : ℕ :=
  w1ArgH3URequests (Ar := Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (dec := fun h => Sc.decAcceptedQ hb h) (Q := Q) h A hS
    (Sc.niGrindSimulatorProg Λ VE.toViewRead b G pub Sim Tp) p₀ (Sc.dbExtractBitsList Ext) f₀

/-- **`w1H3CaseError` at its case-U term** (`w1H3CaseErrorWith`). -/
theorem w1H3CaseError_eq_with (h : W1OracleFacts O MO sp) {t : ℕ}
    (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PScS adm) n
      (OracleView.queriesOnly XqS (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P') {MV₀ : CausalViews P τ}
    (VE : Sc.ViewEncoder E Qs (MV₀.withGrinding γ))
    {Pub : Type} (pub : X₀f → Pub)
    (Sim : CausalJointSimulator MV₀ Pub) (Tp : Sc.Preimages)
    (p₀ : Sc.Response b) (Ext : CausalExtractor (withGrindingP P γ) τ X₀f
      (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg × FIPSSignature p (concretePrimitivesKeyGen p)) :
    w1H3CaseError (Λ := Λ) (E := E) (hb := hb) (G := G)
      (honest := honest) (Q := Q) h A hS VE pub Sim
        Tp p₀ Ext f₀ =
      w1H3CaseErrorWith (Λ := Λ) (E := E) (hb := hb) (G := G)
        (honest := honest) (Q := Q) h A hS VE pub Sim
        Tp p₀ Ext f₀
        (muEufNmaProb (w1H3UForger (Λ := Λ) (E := E) (hb := hb) (G := G)
          (honest := honest) (Q := Q) h A hS VE pub Sim
          Tp p₀ Ext f₀)
          (w1H3URequests (Λ := Λ) (E := E) (hb := hb) (G := G)
            (honest := honest) (Q := Q) h A hS VE pub Sim
            Tp p₀ Ext f₀)) :=
  w1ArgH3CaseError_eq_with (Ar := Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (dec := fun h => Sc.decAcceptedQ hb h) (Q := Q) h A hS
    (Sc.niGrindSimulatorProg Λ VE.toViewRead b G pub Sim Tp) p₀ (Sc.dbExtractBitsList Ext) f₀

/-- **The simulation-extraction error of the w₁ route** (`SPBCS.simExtractionError` of `Sc`) at the
simulator `sim` and the extractor `X`: at the verifier's `kqOf Mg nr b b` queries, the extractor's
largest round error and the query count of the simulator with grinding of `sim`, for
`t + w · 2N + 2Q` adversary queries and `Q` signing requests. The count is that of the chain's
adversary (`w1WidthMul`, `w1SimExtF_eq`): `t` plus the statement program's `2N` reads per unit of the width
`w` plus `2Q`, not the adversary's `t` as in `RingSignature.Insider.ringSimExtError`, which reads
its components off a `RingArgument` that this split route does not build. -/
noncomputable abbrev w1SimExtError {Pub : Type} (pub : X₀f → Pub) {δ : NNReal}
    (sim : SPBCS.RingSimulator Sc E Qs honest (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc
      p) bmc adm) pub δ)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm)
      (withGrindingV Vr γ))
    (t w : ℕ) : ℝ≥0∞ :=
  Sc.simExtractionError (kqOf Mg nr b b) (maxError X.ε)
    (Sc.niGrindSimulatorProg Λ sim.VE.toViewRead b G pub sim.Sim sim.T).q
      (t + w * (2 * N) + 2 * Q) Q

/-- **The unforgeability bound of the converted ML-DSA ring signature publishing `w₁`, by case**
(BKM06 Definition 7, at the concrete primitives): for an approved parameter set (`hp`), `0 < kh`
(`hk`), the oracle facts `h` and the mask-query facts `hq`, an adversary `A` against the converted
scheme `w1ConvConcrete` with the proof system `w1PS` of an spBCS argument `Sc`, with the schedule
bound `S`, `w`, `P'` (`hS`), the zero-knowledge simulator `sim`, the extractor `X`, the fallback
claim `c₀` and forgery `f₀` and a response `p₀` of `Sc`, the forgery probability is at most spBCS's
knowledge error `ksError` of the empty ring at `t + Q · (qPub + q) + 2N` queries
(`w1Concrete.insiderForgeProb_le_nonempty`), plus the hops to the key-free relay challenger
(`w1H3HopError`), plus the cases of the forger's win at their explicit terms (`w1H3CaseError`:
the collision term, case U as MU-EUF-NMA^corr of `w1UForger`, the guess of case S, case S≠ as
Module-SIS), plus `trCollAt`, the simulation-extraction error `w1SimExtError` and the
zero-knowledge error `ringZkError` of `Sc`, both at the chain's `t + w · 2N + 2Q` queries. -/
theorem Internal.w1ConvConcrete.insiderForgeProb_le
    (hp : p.isApproved) (hk : 0 < kh) (h : W1OracleFacts O MO sp)
    (hq : W1MaskQueryFacts kh kN kS L MO)
    (c₀ : Claim X₀f Sc.NIProof)
    {t : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PScS adm) n
      (OracleView.queriesOnly XqS (BitStr I J)) t) {S w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A S w P')
    {Pub : Type} (pub : X₀f → Pub) {δ : NNReal}
    (sim : SPBCS.RingSimulator Sc E Qs honest (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc
      p) bmc adm) pub δ)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm)
      (withGrindingV Vr γ))
    (p₀ : Sc.Response b)
    (f₀ : (Bc).MUForgery) :
    insiderForgeProb A Q ≤
      Sc.ksError b b X.ε (t + Q * ((Bc).qPub + (PScS).q) + 2 * N) +
      (ENNReal.ofReal (w1H3HopError (O := O) (MO := MO) (βmin := βmin) (tol := tol) (kr := kr) (D := D)
          (sp := sp) (Sc := Sc) (Λ := Λ) (E := E) (hb := hb) (G := G)
          (honest := honest) (adm := adm) (Qs := Qs) (n := n) (Q := Q) t w) +
        (w1H3CaseError (Λ := Λ) (E := E) (hb := hb) (G := G)
          (honest := honest) (Q := Q) h A hS sim.VE pub
          sim.Sim sim.T p₀ X.Ext f₀ +
          trCollAt (concretePrimitivesKeyGen p) n +
          w1SimExtError (Λ := Λ) (b := b) (G := G) (Q := Q) pub sim X t w +
          ringZkError Sc δ (t + w * (2 * N) + 2 * Q) Q)) := by
  classical
  have hD := SPBCS.queriesWithin_toArgument (M := Sc) (Λ := Λ) (E := E) (hb := hb) (G := G)
    (honest := honest) (kqOf Mg nr b b)
  refine (w1ConvConcrete.insiderForgeProb_le_of
    (Ar := Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (dec := fun h => Sc.decAcceptedQ hb h) (Q := Q) hp hk h hD
    (by rintro z ⟨q, rfl⟩; exact hq.toBits_notMem q) c₀ A hS
    (SPBCS.checkCovers_toArgument hb.queriesAtMost)
    (SPBCS.zeroKnowledge_toArgument sim.hc sim.VE (kqOf Mg nr b b) sim.T sim.hvzk)
    (fun x D => Sc.coe_dbExtractBitsList X.Ext x D) p₀
    (SPBCS.simExtractable_toArgument X.sound hb.queriesAtMost _
      (Sc.simAssignsAtKeys_niGrindSimulatorProg hk Λ sim.VE b G pub sim.Sim sim.T) w1IsDummy
      p₀)
    (Sc.knowledgeBound_toArgument (Λ := Λ) (E := E) (hb := hb) (G := G) (honest := honest)
      X.sound
      hb.queriesAtMost) f₀).trans (le_of_eq ?_)
  exact congrArg₂ (· + ·) (Sc.knowledgeError_toQVerifier Qs _ _) rfl

end SPBCS

/-! ### At a grinding

The bound at the compiled model `S.model` of a grinding `S` of an spBCS compilation `M₀` of the
IOP without grinding (`SPBCS.Grinding`; ethSTARK v1.2 §6.3): the proof system, the hop and case
errors and the simulation-extraction error at the encoders `S.encoders E₀`, the format bounds
`S.bounds hb₀` and the honest search of `S`. -/

section AtGrinding

variable {p : Params} {T : ℕ} {Msg : Type} {N reps : ℕ}
  {kh kN kS L e : ℕ} {I J Y₁ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [AddGroup Y₁] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  {sp : OracleSplit (BitStr I J) Y₁ (XOut kh e)}
  [NeZero (bucketCount p)] [Nonempty (MaskBox p)] [Fintype Msg] [DecidableEq Msg]
  {O : W1Oracles (Bits (queryBits kh kN kS L)) (BitStr I J) p (concretePrimitivesKeyGen p) Msg N
    reps}
  {MO : MaskOracle (Bits (queryBits kh kN kS L)) (BitStr I J) p T Msg} {βmin : ℚ≥0} {tol : ℕ}
  {kr D : ℕ} [NeZero D] [Nonempty Msg]
  [Nonempty (FIPSSignature p (concretePrimitivesKeyGen p))]
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles nr}
  {M₀ : SPBCS Mg P (W1ExpStmt (concretePrimitivesKeyGen p) Msg N) kh kN kS L e}
  [∀ j i, Fintype ((M₀.comp j).MessageWrite i)] (S : M₀.Grinding γ)
  {Λ : SiteLayout Mg} {b : ℕ} {E₀ : (j : ι) → (M₀.comp j).Encoder}
  {Vr : W1ExpStmt (concretePrimitivesKeyGen p) Msg N → FullTr P τ → Bool}
  {Qs₀ : ∀ x, M₀.IOPQueries Vr x} {hb₀ : M₀.FormatBounds Qs₀ b b}
  {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {honest : RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)) → R →
    CausalProver P τ (W1ExpStmt (concretePrimitivesKeyGen p) Msg N)}
  {adm : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → Prop}
  [hadm : DecidablePred adm] {n Q : ℕ} [NeZero n]

local notation "XqS" => Bits (queryBits kh kN kS L)
local notation "bmc" => (fun (_ : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N) (m : Msg) => m)
local notation "Lh" => hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D
local notation "Bc" => w1ConcreteBase p O MO βmin tol kr D (RMsg := Msg) bmc
local notation "X₀f" => W1ExpStmt (concretePrimitivesKeyGen p) Msg N
attribute [local instance] admDecF

/-- **The proof system of the converted ring at a grinding** (`w1PS` at the compiled model of `S`,
its encoders `S.encoders E₀`, format bounds `S.bounds hb₀` and the honest search of `S`). -/
abbrev _root_.GordieHowe.SPBCS.Grinding.w1ConvPS :=
  w1PS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p) Lh bmc S.model Λ
    (S.encoders E₀) (S.bounds hb₀) (M₀.grindSearch γ S) honest

variable [Inhabited S.model.NIProof]

local notation "PSg" => S.w1ConvPS (sp := sp) (O := O) (βmin := βmin) (tol := tol)
  (MO := MO) (kr := kr) (D := D) (Λ := Λ) (E₀ := E₀) (hb₀ := hb₀) (honest := honest)

/-- **The hops to the key-free relay challenger at a grinding** (`w1H3HopError` at the compiled
model of `S`). -/
noncomputable abbrev _root_.GordieHowe.SPBCS.Grinding.w1H3HopError (t w : ℕ) : ℝ :=
  GordieHowe.Ring.MLDSAW1.w1H3HopError (O := O) (MO := MO) (βmin := βmin) (tol := tol) (kr := kr)
    (D := D) (sp := sp) (Sc := S.model) (Λ := Λ) (E := S.encoders E₀) (hb := S.bounds hb₀)
    (G := M₀.grindSearch γ S) (honest := honest) (adm := adm)
    (Qs := fun x => (Qs₀ x).withGrinding γ S) (n := n) (Q := Q) t w

/-- **The cases of the forger's win at a grinding** (`w1H3CaseError` at the compiled model of `S`
and the view encoder with grinding of `VE₀`). -/
noncomputable abbrev _root_.GordieHowe.SPBCS.Grinding.w1H3CaseError (h : W1OracleFacts O MO sp)
    {t : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSg adm) n
      (OracleView.queriesOnly XqS (BitStr I J)) t) {Sb w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A Sb w P') {MV₀ : CausalViews P τ}
    (VE₀ : M₀.ViewEncoder E₀ Qs₀ MV₀) {Pub : Type} (pub : X₀f → Pub)
    (Sim : CausalJointSimulator MV₀ Pub) (Tp : S.Preimages) (p₀ : S.model.Response b)
    (Ext : CausalExtractor (withGrindingP P γ) τ X₀f
      (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (f₀ : PubKey p (concretePrimitivesKeyGen p) × Msg ×
      FIPSSignature p (concretePrimitivesKeyGen p)) : ℝ≥0∞ :=
  GordieHowe.Ring.MLDSAW1.w1H3CaseError (Λ := Λ) (E := S.encoders E₀) (hb := S.bounds hb₀)
    (G := M₀.grindSearch γ S) (honest := honest) (Q := Q) h A hS (VE₀.withGrinding γ S) pub Sim Tp
    p₀ Ext f₀

/-- **The simulation-extraction error of the w₁ route at a grinding** (`w1SimExtError` at the
compiled model of `S` and the simulator `sim` at the compiled model). -/
noncomputable abbrev _root_.GordieHowe.SPBCS.Grinding.w1SimExtError {Pub : Type}
    (pub : X₀f → Pub) {δ : NNReal}
    (sim : S.RingSimulator E₀ Qs₀ honest
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) pub δ)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm)
      (withGrindingV Vr γ))
    (t w : ℕ) : ℝ≥0∞ :=
  GordieHowe.Ring.MLDSAW1.w1SimExtError (Λ := Λ) (b := b) (G := M₀.grindSearch γ S) (Q := Q)
    (adm := adm) pub sim.toRingSimulator X t w

/-- **The unforgeability bound of the converted ML-DSA ring signature publishing `w₁`, by case**
(BKM06 Definition 7, at the concrete primitives), at the compiled model `S.model` of a grinding
`S` (ethSTARK v1.2 §6.3; ArkLib PR #1807, `withGrinding`): for an approved parameter set (`hp`),
`0 < kh` (`hk`), the oracle facts `h` and the mask-query facts `hq`, an adversary `A` against the
converted scheme `w1ConvConcrete` with the proof system `S.w1ConvPS`, with the schedule bound `Sb`,
`w`, `P'` (`hS`), the zero-knowledge simulator `sim`, the extractor `X`, the fallback claim `c₀`
and forgery `f₀` and a response `p₀`, the forgery probability is at most spBCS's knowledge error
`ksError` of `S.model` at `t + Q · (qPub + q) + 2N` queries, plus the hops to the key-free relay
challenger (`S.w1H3HopError`), plus the cases of the forger's win (`S.w1H3CaseError`), plus
`trCollAt`, the simulation-extraction error `S.w1SimExtError` and the zero-knowledge error
`ringZkError` of `S.model`, both at the chain's `t + w · 2N + 2Q` queries. -/
@[headline]
theorem w1ConvConcrete.insiderForgeProb_le
    (hp : p.isApproved) (hk : 0 < kh) (h : W1OracleFacts O MO sp)
    (hq : W1MaskQueryFacts kh kN kS L MO)
    (c₀ : Claim X₀f S.model.NIProof)
    {t : ℕ} (A : InsiderAdversary (w1ConvConcrete p O MO βmin tol kr D PSg adm) n
      (OracleView.queriesOnly XqS (BitStr I J)) t) {Sb w P' : ℕ}
    (hS : GameAdversary.ScheduleLE A Sb w P')
    {Pub : Type} (pub : X₀f → Pub) {δ : NNReal}
    (sim : S.RingSimulator E₀ Qs₀ honest
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm) pub δ)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmc adm)
      (withGrindingV Vr γ))
    (p₀ : S.model.Response b)
    (f₀ : (Bc).MUForgery) :
    insiderForgeProb A Q ≤
      S.model.ksError b b X.ε (t + Q * ((Bc).qPub + (PSg).q) + 2 * N) +
      (ENNReal.ofReal (S.w1H3HopError (O := O) (MO := MO) (βmin := βmin) (tol := tol) (kr := kr)
          (D := D) (sp := sp) (Λ := Λ) (E₀ := E₀) (hb₀ := hb₀) (honest := honest) (adm := adm)
          (n := n) (Q := Q) t w) +
        (S.w1H3CaseError (Λ := Λ) (E₀ := E₀) (hb₀ := hb₀) (honest := honest) (Q := Q) h A hS
          sim.VE₀ pub sim.Sim sim.T p₀ X.Ext f₀ +
          trCollAt (concretePrimitivesKeyGen p) n +
          S.w1SimExtError (Λ := Λ) (b := b) (Q := Q) pub sim X t w +
          ringZkError S.model δ (t + w * (2 * N) + 2 * Q) Q)) :=
  Internal.w1ConvConcrete.insiderForgeProb_le hp hk h hq c₀ A hS pub sim.toRingSimulator X p₀ f₀

end AtGrinding

end GordieHowe.Ring.MLDSAW1
