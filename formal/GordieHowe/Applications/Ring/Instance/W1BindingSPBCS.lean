-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.MLDSAW1RingBindingHeadline
public import GordieHowe.Applications.Ring.Instance.W1SPBCS
public import GordieHowe.SPBCS.KnowledgeTheorems

@[expose] public section

/-!
# Unforgeability of the ML-DSA ring signature publishing `w₁` at an spBCS compilation

The bounds `w1BindConcrete.insiderForgeProb_le_of` and `w1BindConcrete.jointForgeProb_le_of`
(`GordieHowe/Applications/Ring/MLDSAW1RingBindingHeadline.lean`: the split reduction at the ML-DSA
ring publishing `w₁` over a non-interactive argument, bounded by the standard FIPS 204 call game) at
the spBCS argument `SPBCS.toArgument` with `kqOf` verifier queries: the proof system `w1PS`
(`GordieHowe/Applications/Ring/Instance/W1SPBCS.lean`) and the knowledge bound of the spBCS argument
for the fixed relation `w1ExpRel` (`SPBCS.knowledgeBound`).

- `w1RingPS`, `w1RingQ'`, `w1RingForger`, `w1RingStdForger`: the proof system, the number of
  requests and queries, and the multi-user forgers.
- `w1BindConcrete.insiderForgeProb_le`, `w1BindConcrete.jointForgeProb_le`: the bounds at an approved
  parameter set, with the relayed forgers `w1BindStdForger` and `w1BindJointForger`.
- `w1BindScheme44.insiderForgeProb_le`, `w1BindScheme65.insiderForgeProb_le`,
  `w1BindScheme87.insiderForgeProb_le`, `w1BindScheme44.jointForgeProb_le`,
  `w1BindScheme65.jointForgeProb_le`, `w1BindScheme87.jointForgeProb_le`: the same at ML-DSA-44,
  ML-DSA-65 and ML-DSA-87.

The multi-user forger plays the adversary embedded into `max n 2` users (`splitMUForger`, see
`insiderForgeProb_le_muEufProbWithin_split`), and the multi-user game runs at the whole oracle
`Y`, not at the base component `Y₁`.

The standard call game is the multi-user game (MU-EUF-CMA^corr) of FIPS 204 with public keys that
include `t₀` (FIPS 204 §6.1: `t₀` "need not be regarded as secret") and the signing oracle hedged
Algorithm 7 with its loop capped at `T` attempts (FIPS 204 §6.2 and Appendix C).

The round-by-round extractor `X : RBRKnowledgeExtractor (w1ExpRel …) (withGrindingV Vr γ)` (its
field `X.sound`: causal round-by-round knowledge soundness for `w1ExpRel`) and `hb` (the format
bounds of the spBCS compilation) are obligations of the proof system: the tree has no compiled IOP for `w1ExpRel`, and
the theorems hold for every IOP meeting them. `X.sound` is met by an IOP that accepts honest
witnesses: the one-message IOP in which the prover sends the witness and
the verifier decides `w1ExpRel` (`causalRBRKnowledgeSound_oneMsg` with error `0`,
`oneMsgVerifier_oneMsgTr`, at the decidability instance `instDecidablePredMemW1ExpRel`); it is
also met by the verifier rejecting every transcript (`causalRBRKnowledgeSound_reject`). The other
hypotheses are satisfiable: decodings reading only the base component
(`W1Oracles.readsFst_viaBase`, `MaskOracle.readsFst_viaBase`) and the schedule bound
(`RingSignature.GameAdversary.exists_scheduleLE`).
-/

namespace GordieHowe.Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open GordieHowe.Signature Quantum GordieHowe.QROM
open _root_.MLDSA.Concrete GordieHowe.MLDSA.Spec
open scoped ENNReal

attribute [local instance] concreteNTTRingOps

/-! ### At an spBCS argument -/

open GordieHowe.SPBCS IOP SPTerm GordieHowe.IOP

section Concrete

variable {k kN kS L e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  {p : Params} [NeZero (bucketCount p)] [Nonempty (MaskBox p)] {T N reps : ℕ} {RMsg : Type}
  [Fintype RMsg] [DecidableEq RMsg]
  {O : W1Oracles (Bits (queryBits k kN kS L)) Y p (concretePrimitivesKeyGen p)
    (KeyRing (PubKey p (concretePrimitivesKeyGen p)) N × RMsg) N reps}
  {MO : MaskOracle (Bits (queryBits k kN kS L)) Y p T
    (KeyRing (PubKey p (concretePrimitivesKeyGen p)) N × RMsg)}
  {βmin : ℚ≥0} {tol kr D : ℕ} [NeZero D]
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles nr}
  {Sc : SPBCS Mg (withGrindingP P γ) (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) k kN kS L e}
  {Λ : SiteLayout Mg} {b : ℕ} [∀ j i, Fintype ((Sc.comp j).MessageWrite i)]
  {E : (j : ι) → (Sc.comp j).Encoder}
  {Vr : W1ExpStmt (concretePrimitivesKeyGen p) RMsg N → FullTr P τ → Bool}
  {Qs : ∀ x, Sc.IOPQueries (withGrindingV Vr γ) x} {hb : Sc.FormatBounds Qs b b}
  {G : Internal.GrindSearch Sc} {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {honest : RingSignature.RingWit (w1ConcreteBase p O MO βmin tol kr D Prod.mk) → R →
    CausalProver P τ (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N)}
  {adm : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → Prop} [DecidablePred adm]
  {n t : ℕ} [NeZero n]

variable (O MO βmin tol kr D Sc Λ E hb G honest) in
/-- **The proof system of the ring at the concrete primitives** (`w1RingArgPS` at the spBCS
argument `SPBCS.toArgument` with `kqOf` verifier queries, acceptance decided by
`SPBCS.decAcceptedQ`; `w1PS` at the hedged loop of the concrete base signer and the base message
`(R, m)`). -/
abbrev w1RingPS (sp : OracleSplit Y Y₁ (XOut k e)) :
    ProofSystem (Bits (queryBits k kN kS L)) Y (RingSignature.RingStmt (w1ConcreteBase p O MO βmin tol kr D Prod.mk)) (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))
      (spbcsPST Sc b R) :=
  w1RingArgPS O MO βmin tol kr D (Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (fun h => Sc.decAcceptedQ hb h) sp

variable (O MO βmin tol kr D Sc Λ E hb G honest) in
/-- **The requests and queries of the ring's multi-user forger** (`w1RingArgQ'` at the spBCS
argument: `splitQ'` at the compiled verifier `Sc.qVerifier Qs b b`, the program statement's `2N`
queries and relays of length `1 + qPub + PS.q`), for an adversary with `Q` requests and the
schedule bound `S`, `w`, `P'`. -/
abbrev w1RingQ' (sp : OracleSplit Y Y₁ (XOut k e)) (Q S w P' : ℕ) : ℕ :=
  w1RingArgQ' O MO βmin tol kr D (Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (fun h => Sc.decAcceptedQ hb h) sp Q S w P'

variable (O MO βmin tol kr D Sc Λ E hb G honest adm) in
/-- **The multi-user forger of the ring** (`w1RingArgForger` at the spBCS argument and the database
extractor `Sc.dbExtractBits Ext`), with `w1RingQ'` requests and queries.

Running time: that of `w1RingArgForger` (its paragraph) at the spBCS argument and the extractor
`Sc.dbExtractBits Ext`. The bound `w1RingQ'` is the result type's (`MUAdversary`). The local
computation is argued here, not proved in Lean. -/
noncomputable abbrev w1RingForger (sp : OracleSplit Y Y₁ (XOut k e))
    (Ext : CausalExtractor (withGrindingP P γ) τ (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N)
      (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).PK ×
      (w1ConcreteBase p O MO βmin tol kr D Prod.mk).BMsg ×
      (w1ConcreteBase p O MO βmin tol kr D Prod.mk).BSig)
    (A : InsiderAdversary (ofBase (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm)
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    MUAdversary (SignOracle.ring (w1ConcreteBase p O MO βmin tol kr D Prod.mk)) (max n 2)
      (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y)
      (w1RingQ' O MO βmin tol kr D Sc Λ E hb G honest sp Q S w P') :=
  w1RingArgForger O MO βmin tol kr D (Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (fun h => Sc.decAcceptedQ hb h) adm sp (Sc.dbExtractBits Ext) c₀ f₀ A hS Q

variable (O MO βmin tol kr D Sc Λ E hb G honest adm) in
/-- **The relayed multi-user forger of the binding route** (`w1BindArgStdForger` at the spBCS
argument and the database extractor `Sc.dbExtractBits X.Ext` of the extractor `X`), with `w1RingQ'`
requests.

Running time: that of `w1BindArgStdForger` (its paragraph) at the spBCS argument and the extractor
`Sc.dbExtractBits X.Ext`. Its query bound is the result type of `Signature.relayMUAdversary`'s. The
local computation is argued here, not proved in Lean. -/
noncomputable abbrev w1BindStdForger (sp : OracleSplit Y Y₁ (XOut k e)) (hk : 0 < kr)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : InsiderAdversary (ofBase (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm)
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :=
  w1BindArgStdForger O MO βmin tol kr D (Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (fun h => Sc.decAcceptedQ hb h) adm sp hk (Sc.dbExtractBits X.Ext) c₀ f₀ A hS Q

/-- **Unforgeability of the ML-DSA ring signature publishing `w₁` (BKM06 Definition 7) from the
standard call game** at an approved parameter set (`w1BindConcrete.insiderForgeProb_le_of` at the
spBCS argument `SPBCS.toArgument` with `kqOf` verifier queries and its knowledge bound
`SPBCS.knowledgeBound`): for decodings of the base signer's oracles reading only the base component
of the split `sp` (`hO`, `hM`), `kr` calls of the FIPS 204 signer per signature with `kr` positive
(`hk : 0 < kr`), a causal round-by-round knowledge-sound IOP for the fixed relation `w1ExpRel`
(`X : RBRKnowledgeExtractor`, its field `X.sound`), and an adversary with `n` users, `t` queries,
`Q` requests and the schedule bound `S`, `w`, `P'` (`hS`), the forgery probability is at most the
probability that the relayed multi-user forger `w1BindStdForger` wins the game of the standard call
oracle with `kr · Q'` calls, at most `kr · Q` of them signing or corruption requests
(`Q' = w1RingQ'`), plus the spBCS knowledge error at `t + Q · (qPub + PS.q) + 2N + kq` queries. -/
theorem Internal.w1BindConcrete.insiderForgeProb_le (sp : OracleSplit Y Y₁ (XOut k e))
    (hp : p.isApproved)
    (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : InsiderAdversary (w1BindConcrete p O MO βmin tol kr D
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm)
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    insiderForgeProb A Q ≤
      muEufProbWithin ((w1BindStdForger O MO βmin tol kr D Sc Λ E hb G honest adm sp hk X c₀ f₀ A hS
        Q))
        (kr * w1RingQ' O MO βmin tol kr D Sc Λ E hb G honest sp Q S w P') (kr * Q) +
        Sc.ksError b b X.ε
          (t + Q * ((w1ConcreteBase p O MO βmin tol kr D Prod.mk).qPub +
            (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp).q) + 2 * N) :=
  (w1BindConcrete.insiderForgeProb_le_of sp hp hk hO hM
    (Sc.knowledgeBound_toArgument (Λ := Λ) (E := E) (hb := hb) (G := G) (honest := honest) X.sound
      hb.queriesAtMost) c₀ f₀ A hS Q).trans
    (add_le_add le_rfl (le_of_eq (Sc.knowledgeError_toQVerifier Qs _ _)))

variable (O MO βmin tol kr D Sc Λ E hb G honest adm) in
/-- **The multi-user forger of the joint-security game of the ring** (`w1RingArgStdForger` at the
spBCS argument and the database extractor `Sc.dbExtractBits Ext`), with `w1RingQ'` requests and
queries.

Running time: that of `w1RingArgStdForger` (its paragraph) at the spBCS argument and the extractor
`Sc.dbExtractBits Ext`. The bound `w1RingQ'` is the result type's (`MUAdversary`). The local
computation is argued here, not proved in Lean. -/
noncomputable abbrev w1RingStdForger (sp : OracleSplit Y Y₁ (XOut k e))
    (Ext : CausalExtractor (withGrindingP P γ) τ (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N)
      (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).PK ×
      (w1ConcreteBase p O MO βmin tol kr D Prod.mk).BMsg ×
      (w1ConcreteBase p O MO βmin tol kr D Prod.mk).BSig)
    (A : JointAdversary (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    MUAdversary (SignOracle.ringStd (w1ConcreteBase p O MO βmin tol kr D Prod.mk)) (max n 2)
      (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y)
      (w1RingQ' O MO βmin tol kr D Sc Λ E hb G honest sp Q S w P') :=
  w1RingArgStdForger O MO βmin tol kr D (Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (fun h => Sc.decAcceptedQ hb h) adm sp (Sc.dbExtractBits Ext) c₀ f₀ A hS Q

variable (O MO βmin tol kr D Sc Λ E hb G honest adm) in
/-- **The relayed multi-user forger of the binding route for the joint-security game**
(`w1BindArgJointForger` at the spBCS argument and the database extractor
`Sc.dbExtractBits X.Ext`), with `w1RingQ'` requests.

Running time: that of `w1BindArgJointForger` (its paragraph) at the spBCS argument and the
extractor `Sc.dbExtractBits X.Ext`. Its query bound is the result type of
`Signature.relayMUAdversaryStd`'s. The local computation is argued here, not proved in Lean. -/
noncomputable abbrev w1BindJointForger (sp : OracleSplit Y Y₁ (XOut k e)) (hk : 0 < kr)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : JointAdversary (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :=
  w1BindArgJointForger O MO βmin tol kr D (Sc.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (fun h => Sc.decAcceptedQ hb h) adm sp hk (Sc.dbExtractBits X.Ext) c₀ f₀ A hS Q

/-- **Unforgeability of the joint-security game of the ML-DSA ring signature publishing `w₁` from the
standard call game** (the form of `w1BindConcrete.insiderForgeProb_le` for the joint-security game,
from `w1BindConcrete.jointForgeProb_le_of` at the spBCS argument). -/
theorem Internal.w1BindConcrete.jointForgeProb_le (sp : OracleSplit Y Y₁ (XOut k e))
    (hp : p.isApproved)
    (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : JointAdversary (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    jointForgeProb A Q ≤
      muEufProbWithin
          (w1BindJointForger O MO βmin tol kr D Sc Λ E hb G honest adm sp hk X c₀ f₀ A hS Q)
        (kr * w1RingQ' O MO βmin tol kr D Sc Λ E hb G honest sp Q S w P') (kr * Q) +
        Sc.ksError b b X.ε
          (t + Q * ((w1ConcreteBase p O MO βmin tol kr D Prod.mk).qPub +
            (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp).q) + 2 * N) :=
  (w1BindConcrete.jointForgeProb_le_of sp hp hk hO hM
    (Sc.knowledgeBound_toArgument (Λ := Λ) (E := E) (hb := hb) (G := G) (honest := honest) X.sound
      hb.queriesAtMost) c₀ f₀ A hS Q).trans
    (add_le_add le_rfl (le_of_eq (Sc.knowledgeError_toQVerifier Qs _ _)))

end Concrete

/-! ### At a grinding

The bounds at the compiled model `S.model` of a grinding `S` of an spBCS compilation `M₀` of the
IOP without grinding (`SPBCS.Grinding`; ethSTARK v1.2 §6.3): the proof system, the forgers and the
requests at the encoders `S.encoders E₀`, the format bounds `S.bounds hb₀` and the honest search of
`S`. -/

section AtGrinding

variable {k kN kS L e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  {p : Params} [NeZero (bucketCount p)] [Nonempty (MaskBox p)] {T N reps : ℕ} {RMsg : Type}
  [Fintype RMsg] [DecidableEq RMsg]
  {O : W1Oracles (Bits (queryBits k kN kS L)) Y p (concretePrimitivesKeyGen p)
    (KeyRing (PubKey p (concretePrimitivesKeyGen p)) N × RMsg) N reps}
  {MO : MaskOracle (Bits (queryBits k kN kS L)) Y p T
    (KeyRing (PubKey p (concretePrimitivesKeyGen p)) N × RMsg)}
  {βmin : ℚ≥0} {tol kr D : ℕ} [NeZero D]
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles nr}
  {M₀ : SPBCS Mg P (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) k kN kS L e}
  [∀ j i, Fintype ((M₀.comp j).MessageWrite i)] (S : M₀.Grinding γ)
  {Λ : SiteLayout Mg} {b : ℕ} {E₀ : (j : ι) → (M₀.comp j).Encoder}
  {Vr : W1ExpStmt (concretePrimitivesKeyGen p) RMsg N → FullTr P τ → Bool}
  {Qs₀ : ∀ x, M₀.IOPQueries Vr x} {hb₀ : M₀.FormatBounds Qs₀ b b}
  {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {honest : RingSignature.RingWit (w1ConcreteBase p O MO βmin tol kr D Prod.mk) → R →
    CausalProver P τ (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N)}
  {adm : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → Prop} [DecidablePred adm]
  {n t : ℕ} [NeZero n]

variable (O MO βmin tol kr D Λ E₀ hb₀ honest) in
/-- **The proof system of the ring at a grinding** (`w1RingPS` at the compiled model `S.model`, its
encoders `S.encoders E₀`, format bounds `S.bounds hb₀` and the honest search of `S`). -/
abbrev _root_.GordieHowe.SPBCS.Grinding.w1RingPS (sp : OracleSplit Y Y₁ (XOut k e)) :=
  GordieHowe.Ring.MLDSAW1.w1RingPS O MO βmin tol kr D S.model Λ (S.encoders E₀) (S.bounds hb₀)
    (M₀.grindSearch γ S)
    honest sp

variable (O MO βmin tol kr D Λ E₀ hb₀ honest) in
/-- **The requests and queries of the ring's multi-user forger at a grinding** (`w1RingQ'` at the
compiled model of `S`). -/
abbrev _root_.GordieHowe.SPBCS.Grinding.w1RingQ' (sp : OracleSplit Y Y₁ (XOut k e))
    (Q Sb w P' : ℕ) : ℕ :=
  GordieHowe.Ring.MLDSAW1.w1RingQ' O MO βmin tol kr D S.model Λ (S.encoders E₀) (S.bounds hb₀)
    (M₀.grindSearch γ S)
    honest sp Q Sb w P'

variable (O MO βmin tol kr D Λ E₀ hb₀ honest adm) in
/-- **The relayed multi-user forger of the binding route at a grinding** (`w1BindStdForger` at the
compiled model of `S`).

Running time: that of `w1BindStdForger` (its paragraph). This running time is argued here, not
proved in Lean. -/
noncomputable abbrev _root_.GordieHowe.SPBCS.Grinding.w1BindStdForger
    (sp : OracleSplit Y Y₁ (XOut k e)) (hk : 0 < kr)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) S.model.NIProof)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : InsiderAdversary (ofBase (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (S.w1RingPS O MO βmin tol kr D Λ E₀ hb₀ honest sp) adm)
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {Sb w P' : ℕ} (hS : GameAdversary.ScheduleLE A Sb w P') (Q : ℕ) :=
  GordieHowe.Ring.MLDSAW1.w1BindStdForger O MO βmin tol kr D S.model Λ (S.encoders E₀)
    (S.bounds hb₀)
    (M₀.grindSearch γ S) honest adm sp hk X c₀ f₀ A hS Q

variable (O MO βmin tol kr D Λ E₀ hb₀ honest adm) in
/-- **The relayed multi-user forger of the binding route for the joint-security game at a
grinding** (`w1BindJointForger` at the compiled model of `S`).

Running time: that of `w1BindJointForger` (its paragraph). This running time is argued here, not
proved in Lean. -/
noncomputable abbrev _root_.GordieHowe.SPBCS.Grinding.w1BindJointForger
    (sp : OracleSplit Y Y₁ (XOut k e)) (hk : 0 < kr)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) S.model.NIProof)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : JointAdversary (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (S.w1RingPS O MO βmin tol kr D Λ E₀ hb₀ honest sp) adm
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {Sb w P' : ℕ} (hS : GameAdversary.ScheduleLE A Sb w P') (Q : ℕ) :=
  GordieHowe.Ring.MLDSAW1.w1BindJointForger O MO βmin tol kr D S.model Λ (S.encoders E₀)
    (S.bounds hb₀)
    (M₀.grindSearch γ S) honest adm sp hk X c₀ f₀ A hS Q

/-- **Unforgeability of the ML-DSA ring signature publishing `w₁` (BKM06 Definition 7) from the
standard call game** at an approved parameter set, at the compiled model `S.model` of a grinding
`S` (ethSTARK v1.2 §6.3; ArkLib PR #1807, `withGrinding`): for decodings of the base signer's
oracles reading only the base component of the split `sp` (`hO`, `hM`), `kr` calls of the FIPS 204
signer per signature with `kr` positive (`hk`), a causal round-by-round knowledge-sound IOP for the
fixed relation `w1ExpRel` (`X`), and an adversary with `n` users, `t` queries, `Q` requests and
the schedule bound `Sb`, `w`, `P'` (`hS`), the forgery probability is at most the probability that
the relayed multi-user forger `S.w1BindStdForger` wins the game of the standard call oracle with
`kr · Q'` calls, at most `kr · Q` of them signing or corruption requests (`Q' = S.w1RingQ'`), plus
the spBCS knowledge error of `S.model` at `t + Q · (qPub + PS.q) + 2N` queries. -/
@[headline]
theorem w1BindConcrete.insiderForgeProb_le (sp : OracleSplit Y Y₁ (XOut k e)) (hp : p.isApproved)
    (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) S.model.NIProof)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : InsiderAdversary (w1BindConcrete p O MO βmin tol kr D
      (S.w1RingPS O MO βmin tol kr D Λ E₀ hb₀ honest sp) adm)
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {Sb w P' : ℕ} (hS : GameAdversary.ScheduleLE A Sb w P') (Q : ℕ) :
    insiderForgeProb A Q ≤
      muEufProbWithin
        (S.w1BindStdForger O MO βmin tol kr D Λ E₀ hb₀ honest adm sp hk X c₀ f₀ A hS Q)
        (kr * S.w1RingQ' O MO βmin tol kr D Λ E₀ hb₀ honest sp Q Sb w P') (kr * Q) +
        S.model.ksError b b X.ε
          (t + Q * ((w1ConcreteBase p O MO βmin tol kr D Prod.mk).qPub +
            (S.w1RingPS O MO βmin tol kr D Λ E₀ hb₀ honest sp).q) + 2 * N) :=
  Internal.w1BindConcrete.insiderForgeProb_le sp hp hk hO hM X c₀ f₀ A hS Q

/-- **Unforgeability of the joint-security game of the ML-DSA ring signature publishing `w₁` from
the standard call game**, at the compiled model `S.model` of a grinding `S` (the form of
`w1BindConcrete.insiderForgeProb_le` for the joint-security game, with the relayed forger
`S.w1BindJointForger`). -/
@[headline]
theorem w1BindConcrete.jointForgeProb_le (sp : OracleSplit Y Y₁ (XOut k e)) (hp : p.isApproved)
    (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    (X : RBRKnowledgeExtractor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) S.model.NIProof)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : JointAdversary (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (S.w1RingPS O MO βmin tol kr D Λ E₀ hb₀ honest sp) adm
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {Sb w P' : ℕ} (hS : GameAdversary.ScheduleLE A Sb w P') (Q : ℕ) :
    jointForgeProb A Q ≤
      muEufProbWithin
          (S.w1BindJointForger O MO βmin tol kr D Λ E₀ hb₀ honest adm sp hk X c₀ f₀ A hS Q)
        (kr * S.w1RingQ' O MO βmin tol kr D Λ E₀ hb₀ honest sp Q Sb w P') (kr * Q) +
        S.model.ksError b b X.ε
          (t + Q * ((w1ConcreteBase p O MO βmin tol kr D Prod.mk).qPub +
            (S.w1RingPS O MO βmin tol kr D Λ E₀ hb₀ honest sp).q) + 2 * N) :=
  Internal.w1BindConcrete.jointForgeProb_le sp hp hk hO hM X c₀ f₀ A hS Q

end AtGrinding

/-! ### ML-DSA-44, ML-DSA-65 and ML-DSA-87 -/

section P44

local notation "Pm" => _root_.MLDSA.mldsa44
local notation "Kg" => concretePrimitivesKeyGen _root_.MLDSA.mldsa44

variable {k kN kS L e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  [NeZero (bucketCount Pm)] [Nonempty (MaskBox Pm)] {T N reps : ℕ} {RMsg : Type}
  [Fintype RMsg] [DecidableEq RMsg]
  {O : W1Oracles (Bits (queryBits k kN kS L)) Y Pm Kg
    (KeyRing (PubKey Pm Kg) N × RMsg) N reps}
  {MO : MaskOracle (Bits (queryBits k kN kS L)) Y Pm T
    (KeyRing (PubKey Pm Kg) N × RMsg)}
  {βmin : ℚ≥0} {tol kr D : ℕ} [NeZero D]
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles nr} {Sc : SPBCS Mg (withGrindingP P γ) (W1ExpStmt Kg RMsg N) k kN kS L e}
  {Λ : SiteLayout Mg} {b : ℕ} [∀ j i, Fintype ((Sc.comp j).MessageWrite i)]
  {E : (j : ι) → (Sc.comp j).Encoder}
  {Vr : W1ExpStmt Kg RMsg N → FullTr P τ → Bool}
  {Qs : ∀ x, Sc.IOPQueries (withGrindingV Vr γ) x} {hb : Sc.FormatBounds Qs b b}
  {G : Internal.GrindSearch Sc} {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {honest : RingSignature.RingWit (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk) → R →
    CausalProver P τ (W1ExpStmt Kg RMsg N)}
  {adm : KeyRing (PubKey Pm (concretePrimitivesKeyGen Pm)) N → Prop} [DecidablePred adm]
  {n t : ℕ} [NeZero n]

/-- **Unforgeability of the ML-DSA-44 ring signature publishing `w₁` from the standard call game**
(`w1BindConcrete.insiderForgeProb_le` at ML-DSA-44). -/
theorem w1BindScheme44.insiderForgeProb_le (sp : OracleSplit Y Y₁ (XOut k e))
    (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    (X : RBRKnowledgeExtractor (w1ExpRel Kg (concreteEnc Pm) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt Kg RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).MUForgery)
    (A : InsiderAdversary (w1BindScheme44 O MO βmin tol kr D
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm)
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    insiderForgeProb A Q ≤
      muEufProbWithin ((w1BindStdForger O MO βmin tol kr D Sc Λ E hb G honest adm sp hk X c₀ f₀ A hS
        Q))
        (kr * w1RingQ' O MO βmin tol kr D Sc Λ E hb G honest sp Q S w P') (kr * Q) +
        knowledgeError k e (kqOf Mg nr b b)
          (t + Q * ((w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).qPub +
            (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp).q) + 2 * N + kqOf Mg nr b b)
          Sc.senc.digestsPerInput Mg.nJ (maxError X.ε) :=
  Internal.w1BindConcrete.insiderForgeProb_le sp (Or.inl rfl) hk hO hM X c₀ f₀ A hS Q

/-- **Unforgeability of the joint-security game of the ML-DSA-44 ring signature publishing `w₁` from
the standard call game** (`w1BindConcrete.jointForgeProb_le` at ML-DSA-44). -/
theorem w1BindScheme44.jointForgeProb_le (sp : OracleSplit Y Y₁ (XOut k e))
    (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    (X : RBRKnowledgeExtractor (w1ExpRel Kg (concreteEnc Pm) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt Kg RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).MUForgery)
    (A : JointAdversary (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk)
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    jointForgeProb A Q ≤
      muEufProbWithin ((w1BindJointForger O MO βmin tol kr D Sc Λ E hb G honest adm sp hk X c₀ f₀
        A hS
          Q))
        (kr * w1RingQ' O MO βmin tol kr D Sc Λ E hb G honest sp Q S w P') (kr * Q) +
        knowledgeError k e (kqOf Mg nr b b)
          (t + Q * ((w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).qPub +
            (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp).q) + 2 * N + kqOf Mg nr b b)
          Sc.senc.digestsPerInput Mg.nJ (maxError X.ε) :=
  Internal.w1BindConcrete.jointForgeProb_le sp (Or.inl rfl) hk hO hM X c₀ f₀ A hS Q

end P44

section P65

local notation "Pm" => _root_.MLDSA.mldsa65
local notation "Kg" => concretePrimitivesKeyGen _root_.MLDSA.mldsa65

variable {k kN kS L e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  [NeZero (bucketCount Pm)] [Nonempty (MaskBox Pm)] {T N reps : ℕ} {RMsg : Type}
  [Fintype RMsg] [DecidableEq RMsg]
  {O : W1Oracles (Bits (queryBits k kN kS L)) Y Pm Kg
    (KeyRing (PubKey Pm Kg) N × RMsg) N reps}
  {MO : MaskOracle (Bits (queryBits k kN kS L)) Y Pm T
    (KeyRing (PubKey Pm Kg) N × RMsg)}
  {βmin : ℚ≥0} {tol kr D : ℕ} [NeZero D]
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles nr} {Sc : SPBCS Mg (withGrindingP P γ) (W1ExpStmt Kg RMsg N) k kN kS L e}
  {Λ : SiteLayout Mg} {b : ℕ} [∀ j i, Fintype ((Sc.comp j).MessageWrite i)]
  {E : (j : ι) → (Sc.comp j).Encoder}
  {Vr : W1ExpStmt Kg RMsg N → FullTr P τ → Bool}
  {Qs : ∀ x, Sc.IOPQueries (withGrindingV Vr γ) x} {hb : Sc.FormatBounds Qs b b}
  {G : Internal.GrindSearch Sc} {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {honest : RingSignature.RingWit (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk) → R →
    CausalProver P τ (W1ExpStmt Kg RMsg N)}
  {adm : KeyRing (PubKey Pm (concretePrimitivesKeyGen Pm)) N → Prop} [DecidablePred adm]
  {n t : ℕ} [NeZero n]

/-- **Unforgeability of the ML-DSA-65 ring signature publishing `w₁` from the standard call game**
(`w1BindConcrete.insiderForgeProb_le` at ML-DSA-65). -/
theorem w1BindScheme65.insiderForgeProb_le (sp : OracleSplit Y Y₁ (XOut k e))
    (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    (X : RBRKnowledgeExtractor (w1ExpRel Kg (concreteEnc Pm) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt Kg RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).MUForgery)
    (A : InsiderAdversary (w1BindScheme65 O MO βmin tol kr D
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm)
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    insiderForgeProb A Q ≤
      muEufProbWithin ((w1BindStdForger O MO βmin tol kr D Sc Λ E hb G honest adm sp hk X c₀ f₀ A hS
        Q))
        (kr * w1RingQ' O MO βmin tol kr D Sc Λ E hb G honest sp Q S w P') (kr * Q) +
        knowledgeError k e (kqOf Mg nr b b)
          (t + Q * ((w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).qPub +
            (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp).q) + 2 * N + kqOf Mg nr b b)
          Sc.senc.digestsPerInput Mg.nJ (maxError X.ε) :=
  Internal.w1BindConcrete.insiderForgeProb_le sp (Or.inr (Or.inl rfl)) hk hO hM X c₀ f₀ A hS Q

/-- **Unforgeability of the joint-security game of the ML-DSA-65 ring signature publishing `w₁` from
the standard call game** (`w1BindConcrete.jointForgeProb_le` at ML-DSA-65). -/
theorem w1BindScheme65.jointForgeProb_le (sp : OracleSplit Y Y₁ (XOut k e))
    (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    (X : RBRKnowledgeExtractor (w1ExpRel Kg (concreteEnc Pm) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt Kg RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).MUForgery)
    (A : JointAdversary (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk)
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    jointForgeProb A Q ≤
      muEufProbWithin ((w1BindJointForger O MO βmin tol kr D Sc Λ E hb G honest adm sp hk X c₀ f₀
        A hS
          Q))
        (kr * w1RingQ' O MO βmin tol kr D Sc Λ E hb G honest sp Q S w P') (kr * Q) +
        knowledgeError k e (kqOf Mg nr b b)
          (t + Q * ((w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).qPub +
            (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp).q) + 2 * N + kqOf Mg nr b b)
          Sc.senc.digestsPerInput Mg.nJ (maxError X.ε) :=
  Internal.w1BindConcrete.jointForgeProb_le sp (Or.inr (Or.inl rfl)) hk hO hM X c₀ f₀ A hS Q

end P65

section P87

local notation "Pm" => _root_.MLDSA.mldsa87
local notation "Kg" => concretePrimitivesKeyGen _root_.MLDSA.mldsa87

variable {k kN kS L e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  [NeZero (bucketCount Pm)] [Nonempty (MaskBox Pm)] {T N reps : ℕ} {RMsg : Type}
  [Fintype RMsg] [DecidableEq RMsg]
  {O : W1Oracles (Bits (queryBits k kN kS L)) Y Pm Kg
    (KeyRing (PubKey Pm Kg) N × RMsg) N reps}
  {MO : MaskOracle (Bits (queryBits k kN kS L)) Y Pm T
    (KeyRing (PubKey Pm Kg) N × RMsg)}
  {βmin : ℚ≥0} {tol kr D : ℕ} [NeZero D]
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles nr} {Sc : SPBCS Mg (withGrindingP P γ) (W1ExpStmt Kg RMsg N) k kN kS L e}
  {Λ : SiteLayout Mg} {b : ℕ} [∀ j i, Fintype ((Sc.comp j).MessageWrite i)]
  {E : (j : ι) → (Sc.comp j).Encoder}
  {Vr : W1ExpStmt Kg RMsg N → FullTr P τ → Bool}
  {Qs : ∀ x, Sc.IOPQueries (withGrindingV Vr γ) x} {hb : Sc.FormatBounds Qs b b}
  {G : Internal.GrindSearch Sc} {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {honest : RingSignature.RingWit (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk) → R →
    CausalProver P τ (W1ExpStmt Kg RMsg N)}
  {adm : KeyRing (PubKey Pm (concretePrimitivesKeyGen Pm)) N → Prop} [DecidablePred adm]
  {n t : ℕ} [NeZero n]

/-- **Unforgeability of the ML-DSA-87 ring signature publishing `w₁` from the standard call game**
(`w1BindConcrete.insiderForgeProb_le` at ML-DSA-87). -/
theorem w1BindScheme87.insiderForgeProb_le (sp : OracleSplit Y Y₁ (XOut k e))
    (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    (X : RBRKnowledgeExtractor (w1ExpRel Kg (concreteEnc Pm) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt Kg RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).MUForgery)
    (A : InsiderAdversary (w1BindScheme87 O MO βmin tol kr D
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm)
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    insiderForgeProb A Q ≤
      muEufProbWithin ((w1BindStdForger O MO βmin tol kr D Sc Λ E hb G honest adm sp hk X c₀ f₀ A hS
        Q))
        (kr * w1RingQ' O MO βmin tol kr D Sc Λ E hb G honest sp Q S w P') (kr * Q) +
        knowledgeError k e (kqOf Mg nr b b)
          (t + Q * ((w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).qPub +
            (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp).q) + 2 * N + kqOf Mg nr b b)
          Sc.senc.digestsPerInput Mg.nJ (maxError X.ε) :=
  Internal.w1BindConcrete.insiderForgeProb_le sp (Or.inr (Or.inr rfl)) hk hO hM X c₀ f₀ A hS Q

/-- **Unforgeability of the joint-security game of the ML-DSA-87 ring signature publishing `w₁` from
the standard call game** (`w1BindConcrete.jointForgeProb_le` at ML-DSA-87). -/
theorem w1BindScheme87.jointForgeProb_le (sp : OracleSplit Y Y₁ (XOut k e))
    (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    (X : RBRKnowledgeExtractor (w1ExpRel Kg (concreteEnc Pm) Prod.mk adm)
      (withGrindingV Vr γ))
    (c₀ : Claim (W1ExpStmt Kg RMsg N) Sc.NIProof)
    (f₀ : (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).MUForgery)
    (A : JointAdversary (w1ConcreteBase Pm O MO βmin tol kr D Prod.mk)
      (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp) adm
      n (OracleView.queriesOnly (Bits (queryBits k kN kS L)) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    jointForgeProb A Q ≤
      muEufProbWithin ((w1BindJointForger O MO βmin tol kr D Sc Λ E hb G honest adm sp hk X c₀ f₀
        A hS
          Q))
        (kr * w1RingQ' O MO βmin tol kr D Sc Λ E hb G honest sp Q S w P') (kr * Q) +
        knowledgeError k e (kqOf Mg nr b b)
          (t + Q * ((w1ConcreteBase Pm O MO βmin tol kr D Prod.mk).qPub +
            (w1RingPS O MO βmin tol kr D Sc Λ E hb G honest sp).q) + 2 * N + kqOf Mg nr b b)
          Sc.senc.digestsPerInput Mg.nJ (maxError X.ε) :=
  Internal.w1BindConcrete.jointForgeProb_le sp (Or.inr (Or.inr rfl)) hk hO hM X c₀ f₀ A hS Q

end P87

end GordieHowe.Ring.MLDSAW1
