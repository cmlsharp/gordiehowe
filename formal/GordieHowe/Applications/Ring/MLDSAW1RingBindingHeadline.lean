-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.RingForgerSplitHeadline
public import GordieHowe.Applications.Ring.RingForgerSplitJointHeadline
public import GordieHowe.Applications.Ring.MLDSAW1Forge
public import GordieHowe.Applications.Ring.MLDSAW1Lift
public import GordieHowe.Applications.Ring.MLDSAW1ReadsBase

@[expose] public section

/-!
# Unforgeability of the ML-DSA ring signature publishing `w₁` over a non-interactive argument

The split reduction (`insiderForgeProb_le_muEufProbWithin_split`,
`GordieHowe/Applications/Ring/RingForgerSplitHeadline.lean`, and its joint-security form
`jointForgeProb_le_muEufProbWithin_split`) at the ML-DSA ring publishing `w₁` over a
non-interactive argument `Ar` for the fixed relation `w1ExpRel`: the concrete base signer with the
base message `(R, m)` (`bindsRing_w1BaseSigner_pair`), which reads only the base component of the
split oracle (`readsOnly_w1Base`, `readsStdOnly_w1Base`), the proof system `w1ArgPS` compiled at
each base component (`Argument.compiledBySplit_splitRingProofSystem`, `claim_w1ArgPS`), a knowledge
bound of `Ar`'s verifier for `w1ExpRel`, whose witnesses are witnesses of the ring relation
(`ringRel_of_w1ArgPS`), and the program statement of a forgery (`w1ForgeStmtProg`). Then the
multi-user game of the ring-aware (or joint-security) signing oracle is bounded by that of the
standard FIPS 204 call oracle (`muEufProbWithin_w1ConcreteBase_le_relay`,
`GordieHowe/Applications/Ring/MLDSAW1Lift.lean`).

- `w1RingArgPS`, `w1RingArgQ'`, `w1RingArgForger`, `w1RingArgStdForger`: the proof system, the
  number of requests and queries, and the multi-user forgers.
- `w1BindConcrete.insiderForgeProb_le_of`, `w1BindConcrete.jointForgeProb_le_of`: the bounds at an
  approved parameter set, with the relayed forgers `w1BindArgStdForger` and `w1BindArgJointForger`.

The headlines at an spBCS compilation (`w1BindConcrete.insiderForgeProb_le`,
`w1BindConcrete.jointForgeProb_le`) are their instances at `SPBCS.toArgument`
(`GordieHowe/Applications/Ring/Instance/W1BindingSPBCS.lean`).
-/

namespace GordieHowe.Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open GordieHowe.Signature Quantum GordieHowe.QROM
open _root_.MLDSA.Concrete GordieHowe.MLDSA.Spec
open scoped ENNReal

attribute [local instance] concreteNTTRingOps

/-! ### Over a non-interactive argument -/

section Argument

variable {m k e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  {p : Params} [NeZero (bucketCount p)] [Nonempty (MaskBox p)] {T N reps : ℕ} {RMsg : Type}
  [Fintype RMsg] [DecidableEq RMsg]
  {O : W1Oracles (Bits m) Y p (concretePrimitivesKeyGen p)
    (KeyRing (PubKey p (concretePrimitivesKeyGen p)) N × RMsg) N reps}
  {MO : MaskOracle (Bits m) Y p T (KeyRing (PubKey p (concretePrimitivesKeyGen p)) N × RMsg)}
  {βmin : ℚ≥0} {tol kr D : ℕ} [NeZero D]
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m k e Qy (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))) Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {adm : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → Prop} [DecidablePred adm]
  {n t : ℕ} [NeZero n]

variable (O MO βmin tol kr D Ar dec) in
/-- **The proof system of the ring at the concrete primitives over the argument `Ar`**
(`w1ArgPS` at the hedged loop of the concrete base signer and the base message `(R, m)`). -/
abbrev w1RingArgPS (sp : OracleSplit Y Y₁ (XOut k e)) :
    ProofSystem (Bits m) Y (RingSignature.RingStmt (w1ConcreteBase p O MO βmin tol kr D Prod.mk))
      (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))
      (NARG.QROM.Argument.ringPST Proof Coins) :=
  w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
    (hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D) Prod.mk Ar dec

variable (O MO βmin tol kr D Ar dec) in
/-- **The requests and queries of the ring's multi-user forger over the argument `Ar`** (`splitQ'`
at the argument's verifier, the program statement's `2N` queries and relays of length
`1 + qPub + PS.q`), for an adversary with `Q` requests and the schedule bound `S`, `w`, `P'`. -/
abbrev w1RingArgQ' (sp : OracleSplit Y Y₁ (XOut k e)) (Q S w P' : ℕ) : ℕ :=
  splitQ' Ar.verifier Q (2 * N) S w P'
    (1 + ((w1ConcreteBase p O MO βmin tol kr D Prod.mk).qPub +
      (w1RingArgPS O MO βmin tol kr D Ar dec sp).q))

variable (O MO βmin tol kr D Ar dec adm) in
/-- **The multi-user forger of the ring over the argument `Ar`** (`splitMUForger` at the base
signer, the proof system `w1RingArgPS`, the program statement of a forgery `w1ForgeStmtProg`, the
claims `w1Claim`, the relation `w1ExpRel` and the database extractor `ext`), with `w1RingArgQ'`
requests and queries.

Running time: that of `splitMUForger` (its paragraph) at the base signer, the proof system
`w1RingArgPS`, the program `w1ForgeStmtProg` with `2 · N` queries, the claims `w1Claim` and the
extractor `ext`. The bound `w1RingArgQ'` is the result type's (`MUAdversary`). The local computation
is argued here, not proved in Lean. -/
noncomputable abbrev w1RingArgForger (sp : OracleSplit Y Y₁ (XOut k e))
    (ext : W1ExpStmt (concretePrimitivesKeyGen p) RMsg N → DB (Bits m) (Out k e) →
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (c₀ : NARG.Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Pf)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).PK ×
      (w1ConcreteBase p O MO βmin tol kr D Prod.mk).BMsg ×
      (w1ConcreteBase p O MO βmin tol kr D Prod.mk).BSig)
    (A : InsiderAdversary (ofBase (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (w1RingArgPS O MO βmin tol kr D Ar dec sp) adm)
      n (OracleView.queriesOnly (Bits m) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    MUAdversary (SignOracle.ring (w1ConcreteBase p O MO βmin tol kr D Prod.mk)) (max n 2)
      (OracleView.queriesOnly (Bits m) Y)
      (w1RingArgQ' O MO βmin tol kr D Ar dec sp Q S w P') :=
  splitMUForger sp (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
    (w1RingArgPS O MO βmin tol kr D Ar dec sp) adm (V := Ar.verifier)
    (rel := w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
    (ext := ext)
    (w1ForgeStmtProg sp (concretePrimitivesKeyGen p) O Prod.mk) (2 * N)
    (w1ForgeStmtProg_queries sp (concretePrimitivesKeyGen p) O Prod.mk) A hS Q
    (w1Claim (concretePrimitivesKeyGen p) Ar) c₀ f₀

variable (O MO βmin tol kr D Ar dec adm) in
/-- **The relayed multi-user forger of the binding route over the argument `Ar`**
(`relayMUAdversary` at the rejection loop `w1ConcreteRejection`, `kr` calls per signature and the
idle user `0`, of `w1RingArgForger` at the database extractor `ext`), with `w1RingArgQ'` requests.

Running time: that of `Signature.relayMUAdversary` (its paragraph) at the rejection loop
`w1ConcreteRejection` with `kr` calls per signature, of `w1RingArgForger` (its paragraph) at the
extractor `ext`. Its query bound is the result type of `Signature.relayMUAdversary`'s. The local
computation is argued here, not proved in Lean. -/
noncomputable abbrev w1BindArgStdForger (sp : OracleSplit Y Y₁ (XOut k e)) (hk : 0 < kr)
    (ext : W1ExpStmt (concretePrimitivesKeyGen p) RMsg N → DB (Bits m) (Out k e) →
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (c₀ : NARG.Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Pf)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : InsiderAdversary (ofBase (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (w1RingArgPS O MO βmin tol kr D Ar dec sp) adm)
      n (OracleView.queriesOnly (Bits m) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :=
  relayMUAdversary (w1ConcreteRejection p O MO βmin tol kr D Prod.mk) kr (max n 2) hk 0
    (w1RingArgForger O MO βmin tol kr D Ar dec adm sp ext c₀ f₀ A hS Q)
    (w1RingArgQ' O MO βmin tol kr D Ar dec sp Q S w P')

/-- **Unforgeability of the ML-DSA ring signature publishing `w₁` (BKM06 Definition 7) from the
standard call game, over a non-interactive argument** at an approved parameter set
(`insiderForgeProb_le_muEufProbWithin_split` at the base signer `w1ConcreteBase` with the base
message `(R, m)` and the proof system `w1RingArgPS`, then
`muEufProbWithin_w1ConcreteBase_le_relay`): for decodings of the base signer's oracles reading only
the base component of the split `sp` (`hO`, `hM`), `kr` calls of the FIPS 204 signer per signature
with `kr` positive (`hk : 0 < kr`), a knowledge bound `K` of the argument's verifier for the fixed
relation `w1ExpRel` with the database extractor `ext` at the database bound `β`, and an adversary
with `n` users, `t` queries, `Q` requests and the schedule bound `S`, `w`, `P'` (`hS`), the forgery
probability is at most the probability that the relayed multi-user forger `w1BindArgStdForger` wins
the game of the standard call oracle with `kr · Q'` calls, at most `kr · Q` of them signing or
corruption requests (`Q' = w1RingArgQ'`), plus the verifier's knowledge error at
`t + Q · (qPub + PS.q) + 2N + kq` queries. -/
theorem w1BindConcrete.insiderForgeProb_le_of (sp : OracleSplit Y Y₁ (XOut k e))
    (hp : p.isApproved) (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    {ext : W1ExpStmt (concretePrimitivesKeyGen p) RMsg N → DB (Bits m) (Out k e) →
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {β : ℕ → ℝ≥0∞}
    (K : Ar.verifier.KnowledgeBound
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm) ext β)
    (c₀ : NARG.Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Pf)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : InsiderAdversary (w1BindConcrete p O MO βmin tol kr D
      (w1RingArgPS O MO βmin tol kr D Ar dec sp) adm)
      n (OracleView.queriesOnly (Bits m) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    insiderForgeProb A Q ≤
      muEufProbWithin (w1BindArgStdForger O MO βmin tol kr D Ar dec adm sp hk ext c₀ f₀ A hS Q)
        (kr * w1RingArgQ' O MO βmin tol kr D Ar dec sp Q S w P') (kr * Q) +
        Ar.verifier.knowledgeError β
          (t + Q * ((w1ConcreteBase p O MO βmin tol kr D Prod.mk).qPub +
            (w1RingArgPS O MO βmin tol kr D Ar dec sp).q) + 2 * N + Ar.verifier.kq) := by
  have h := insiderForgeProb_le_muEufProbWithin_split (V := Ar.verifier)
    (rel := w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
    (ext := ext)
    (bindsRing_w1BaseSigner_pair _ O βmin tol (concreteEnc p) _)
    (readsOnly_w1Base (prims := concretePrimitivesKeyGen p) (concreteEnc p) βmin tol kr D Prod.mk hO
      hM)
    (Ar.compiledBySplit_splitRingProofSystem sp dec _ (2 * N) _ (fun _ => true) fun _ w => some w)
    (claim_w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p) _ Prod.mk Ar (dec := dec))
    K (fun ω h x w hw => ringRel_of_w1ArgPS (Ar := Ar) (dec := dec) hO ω x w hw (join sp ω h)
      (base_join sp ω h))
    c₀ f₀ (w1ForgeStmtProg sp (concretePrimitivesKeyGen p) O Prod.mk)
    (2 * N) (w1ForgeStmtProg_queries sp (concretePrimitivesKeyGen p) O Prod.mk)
    (run_w1ForgeStmtProg_join sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p) _ Prod.mk
      Ar dec) A hS Q
  refine h.trans (add_le_add ?_ le_rfl)
  refine le_trans (le_of_eq ?_) (muEufProbWithin_w1ConcreteBase_le_relay O MO βmin tol kr D Prod.mk
    hp hk 0 (w1RingArgForger O MO βmin tol kr D Ar dec adm sp ext c₀ f₀ A hS Q) _ Q)
  with_reducible rfl

variable (O MO βmin tol kr D Ar dec adm) in
/-- **The multi-user forger of the joint-security game of the ring over the argument `Ar`**
(`splitStdMUForger` at the base signer, the proof system `w1RingArgPS`, the program statement of a
forgery `w1ForgeStmtProg`, the claims `w1Claim`, the relation `w1ExpRel` and the database extractor
`ext`), with `w1RingArgQ'` requests and queries.

Running time: that of `splitStdMUForger` (its paragraph) at the base signer, the proof system
`w1RingArgPS`, the program `w1ForgeStmtProg` with `2 · N` queries, the claims `w1Claim` and the
extractor `ext`. The bound `w1RingArgQ'` is the result type's (`MUAdversary`). The local
computation is argued here, not proved in Lean. -/
noncomputable abbrev w1RingArgStdForger (sp : OracleSplit Y Y₁ (XOut k e))
    (ext : W1ExpStmt (concretePrimitivesKeyGen p) RMsg N → DB (Bits m) (Out k e) →
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (c₀ : NARG.Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Pf)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).PK ×
      (w1ConcreteBase p O MO βmin tol kr D Prod.mk).BMsg ×
      (w1ConcreteBase p O MO βmin tol kr D Prod.mk).BSig)
    (A : JointAdversary (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (w1RingArgPS O MO βmin tol kr D Ar dec sp) adm
      n (OracleView.queriesOnly (Bits m) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    MUAdversary (SignOracle.ringStd (w1ConcreteBase p O MO βmin tol kr D Prod.mk)) (max n 2)
      (OracleView.queriesOnly (Bits m) Y)
      (w1RingArgQ' O MO βmin tol kr D Ar dec sp Q S w P') :=
  splitStdMUForger sp (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
    (w1RingArgPS O MO βmin tol kr D Ar dec sp) adm (V := Ar.verifier)
    (rel := w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
    (ext := ext)
    (w1ForgeStmtProg sp (concretePrimitivesKeyGen p) O Prod.mk) (2 * N)
    (w1ForgeStmtProg_queries sp (concretePrimitivesKeyGen p) O Prod.mk) A hS Q
    (w1Claim (concretePrimitivesKeyGen p) Ar) c₀ f₀

variable (O MO βmin tol kr D Ar dec adm) in
/-- **The relayed multi-user forger of the binding route for the joint-security game over the
argument `Ar`** (`relayMUAdversaryStd` of `w1RingArgStdForger` at the database extractor `ext`),
with `w1RingArgQ'` requests.

Running time: that of `Signature.relayMUAdversaryStd` (its paragraph) at the rejection loop
`w1ConcreteRejection` with `kr` calls per signature, of `w1RingArgStdForger` (its paragraph) at the
extractor `ext`. Its query bound is the result type of `Signature.relayMUAdversaryStd`'s. The local
computation is argued here, not proved in Lean. -/
noncomputable abbrev w1BindArgJointForger (sp : OracleSplit Y Y₁ (XOut k e)) (hk : 0 < kr)
    (ext : W1ExpStmt (concretePrimitivesKeyGen p) RMsg N → DB (Bits m) (Out k e) →
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))))
    (c₀ : NARG.Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Pf)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : JointAdversary (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (w1RingArgPS O MO βmin tol kr D Ar dec sp) adm
      n (OracleView.queriesOnly (Bits m) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :=
  relayMUAdversaryStd (w1ConcreteRejection p O MO βmin tol kr D Prod.mk) kr (max n 2) hk 0
    (w1RingArgStdForger O MO βmin tol kr D Ar dec adm sp ext c₀ f₀ A hS Q)
    (w1RingArgQ' O MO βmin tol kr D Ar dec sp Q S w P')

/-- **Unforgeability of the joint-security game of the ML-DSA ring signature publishing `w₁` from the
standard call game, over a non-interactive argument** (the form of
`w1BindConcrete.insiderForgeProb_le_of` for the joint-security game, through
`jointForgeProb_le_muEufProbWithin_split` and `muEufProbWithin_w1ConcreteBase_le_relay_ringStd`,
the ordinary signer reading only the base component by `readsStdOnly_w1Base`). -/
theorem w1BindConcrete.jointForgeProb_le_of (sp : OracleSplit Y Y₁ (XOut k e))
    (hp : p.isApproved) (hk : 0 < kr) (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    {ext : W1ExpStmt (concretePrimitivesKeyGen p) RMsg N → DB (Bits m) (Out k e) →
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {β : ℕ → ℝ≥0∞}
    (K : Ar.verifier.KnowledgeBound
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm) ext β)
    (c₀ : NARG.Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Pf)
    (f₀ : (w1ConcreteBase p O MO βmin tol kr D Prod.mk).MUForgery)
    (A : JointAdversary (w1ConcreteBase p O MO βmin tol kr D Prod.mk)
      (w1RingArgPS O MO βmin tol kr D Ar dec sp) adm
      n (OracleView.queriesOnly (Bits m) Y) t)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') (Q : ℕ) :
    jointForgeProb A Q ≤
      muEufProbWithin (w1BindArgJointForger O MO βmin tol kr D Ar dec adm sp hk ext c₀ f₀ A hS Q)
        (kr * w1RingArgQ' O MO βmin tol kr D Ar dec sp Q S w P') (kr * Q) +
        Ar.verifier.knowledgeError β
          (t + Q * ((w1ConcreteBase p O MO βmin tol kr D Prod.mk).qPub +
            (w1RingArgPS O MO βmin tol kr D Ar dec sp).q) + 2 * N + Ar.verifier.kq) := by
  have h := jointForgeProb_le_muEufProbWithin_split (V := Ar.verifier)
    (rel := w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) Prod.mk adm)
    (ext := ext)
    (bindsRing_w1BaseSigner_pair _ O βmin tol (concreteEnc p) _)
    (readsOnly_w1Base (prims := concretePrimitivesKeyGen p) (concreteEnc p) βmin tol kr D Prod.mk hO
      hM)
    (readsStdOnly_w1Base (prims := concretePrimitivesKeyGen p) (concreteEnc p) βmin tol kr D Prod.mk
      hO hM)
    (Ar.compiledBySplit_splitRingProofSystem sp dec _ (2 * N) _ (fun _ => true) fun _ w => some w)
    (claim_w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p) _ Prod.mk Ar (dec := dec))
    K (fun ω h x w hw => ringRel_of_w1ArgPS (Ar := Ar) (dec := dec) hO ω x w hw (join sp ω h)
      (base_join sp ω h))
    c₀ f₀ (w1ForgeStmtProg sp (concretePrimitivesKeyGen p) O Prod.mk)
    (2 * N) (w1ForgeStmtProg_queries sp (concretePrimitivesKeyGen p) O Prod.mk)
    (run_w1ForgeStmtProg_join sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p) _ Prod.mk
      Ar dec) A hS Q
  refine h.trans (add_le_add ?_ le_rfl)
  refine le_trans (le_of_eq ?_) (muEufProbWithin_w1ConcreteBase_le_relay_ringStd O MO βmin tol kr
    D Prod.mk hp hk 0 (w1RingArgStdForger O MO βmin tol kr D Ar dec adm sp ext c₀ f₀ A hS Q) _ Q)
  with_reducible rfl

end Argument

end GordieHowe.Ring.MLDSAW1
