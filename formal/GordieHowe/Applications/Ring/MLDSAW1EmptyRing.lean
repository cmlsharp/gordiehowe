-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.MLDSAW1RingBindingHeadline
public import GordieHowe.Applications.Ring.RingForgerSplitOn
public import GordieHowe.Applications.Ring.ArgumentSplit

@[expose] public section

/-!
# Forgeries of the ML-DSA ring publishing `w₁` on the empty ring

The proof system `w1ArgPS` checks every ring statement, so a forgery on the empty ring verifies only
through a failure of knowledge soundness: the fixed relation `w1ExpRel` has no witness on the
empty ring (`ringRel_of_w1ArgPS`, `RingRel.idx_lt`). The proof system `w1PSNonempty` is `w1ArgPS` with
the empty ring rejected; its ring scheme has the signer, the keys and the signatures of the scheme
of `w1ArgPS`.

- `w1PSNonempty`: `w1ArgPS` checking that the ring is nonempty.
- `w1Concrete.forgeProbOn_nil_le`: at the concrete primitives and any base message `bmsg`, the
  probability of a forgery on the empty ring (BKM06 Definition 7) is at most the knowledge error of
  the argument's verifier at a knowledge bound `K` (at the spBCS argument and
  `SPBCS.knowledgeBound`, that of the headline `w1BindConcrete.insiderForgeProb_le`).
- `w1Concrete.insiderForgeProb_le_nonempty`: the forgery probability against the scheme of `w1ArgPS`
  is at most that of the relabelled adversary (`UnforgeAdversary.withVerify`) against the scheme of
  `w1PSNonempty`, plus that knowledge error.

The hypotheses are those of `w1BindConcrete.insiderForgeProb_le` without the ring-binding base
message, with the verifier's knowledge bound `K` in place of causal round-by-round knowledge
soundness (at the spBCS argument, `SPBCS.knowledgeBound` gives `K` from it).
-/

namespace GordieHowe.Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open GordieHowe.Signature Quantum GordieHowe.QROM
open NARG (Claim)
open scoped ENNReal

section PS

variable {m k e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁]
  (sp : OracleSplit Y Y₁ (XOut k e)) {p : Params} (prims : Primitives p) {Msg : Type} {N reps : ℕ}
  [NeZero (bucketCount p)] [nttOps : NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint] [Fintype Msg]
  [DecidableEq Msg] (O : W1Oracles (Bits m) Y p prims Msg N reps)
  (βmin : ℚ≥0) (tol : ℕ) (enc : Vector prims.High p.k → BucketVec p)
  {CLp : Type} [Fintype CLp] [DecidableEq CLp] [Nonempty CLp] (Lp : W1Loop (Bits m) Y p prims Msg N CLp) {RMsg : Type} [Fintype RMsg]
  [DecidableEq RMsg] (bmsg : KeyRing (PubKey p prims) N → RMsg → Msg)
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  (Ar : NARG.QROM.Argument m k e Qy (W1ExpStmt prims RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p prims)) Proof Pf Coins)
  (dec : ∀ h, DecidablePred (Ar.verifier.Accepted h))

/-- **The proof system of the ML-DSA ring publishing `w₁` with the empty ring rejected**: `w1ArgPS`
with the check that the ring is nonempty. -/
abbrev w1PSNonempty :
    ProofSystem (Bits m) Y (RingSignature.RingStmt (w1BaseSigner prims O βmin tol enc Lp bmsg)) (RingSignature.RingWitOf (FIPSSignature p prims))
      (NARG.QROM.Argument.ringPST Proof Coins) :=
  Ar.splitRingProofSystem sp dec (w1StmtProg sp prims O bmsg) (2 * N)
    (w1StmtProg_queries sp prims O bmsg) (fun x => decide (x.ring.1 ≠ []))
    fun _ w => some w

end PS

open _root_.MLDSA.Concrete GordieHowe.MLDSA.Spec

attribute [local instance] concreteNTTRingOps

section Concrete

variable {m k e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  {p : Params} [NeZero (bucketCount p)] [Nonempty (MaskBox p)] {T N reps : ℕ} {RMsg : Type}
  [Fintype RMsg] [DecidableEq RMsg] {Msg : Type} [Fintype Msg] [DecidableEq Msg]
  {bmsg : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → RMsg → Msg}
  {O : W1Oracles (Bits m) Y p (concretePrimitivesKeyGen p) Msg N reps}
  {MO : MaskOracle (Bits m) Y p T Msg}
  {βmin : ℚ≥0} {tol kr D : ℕ} [NeZero D]
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m k e Qy (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))) Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {adm : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → Prop} [DecidablePred adm]
  {n t : ℕ} [NeZero n]

/-- **A forgery on the empty ring is a knowledge-soundness failure** (BKM06 Definition 7,
`forgeProbOn_nil_le_knowledgeError_split` at the base signer `w1ConcreteBase` with any base message
`bmsg`, the converted one `bmsg R m = m` included, and the proof system `w1ArgPS`): for decodings of
the base signer's oracles reading only the base component of the split `sp` (`hO`, `hM`), a
knowledge bound `K` of the argument's verifier for the fixed relation `w1ExpRel` at any database extractor
`ext` and bound `β`, and an adversary with `n` users, `t` queries and `Q` requests, the probability
of a forgery on the empty ring is at most the verifier's knowledge error at
`t + Q · (qPub + PS.q) + 2N + kq` queries. -/
theorem w1Concrete.forgeProbOn_nil_le (sp : OracleSplit Y Y₁ (XOut k e)) (hO : O.ReadsFst sp)
    (hM : MO.ReadsFst sp)
    {ext : W1ExpStmt (concretePrimitivesKeyGen p) RMsg N → DB (Bits m) (Out k e) →
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {β : ℕ → ℝ≥0∞}
    (K : Ar.verifier.KnowledgeBound
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmsg adm) ext β)
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Pf)
    (A : InsiderAdversary (ofBase (w1ConcreteBase p O MO βmin tol kr D bmsg)
      (w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
        (hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D) bmsg Ar dec) adm)
      n (OracleView.queriesOnly (Bits m) Y) t) (Q : ℕ) :
    forgeProbOn A Q (fun o => o.1.1 = []) ≤
      Ar.verifier.knowledgeError β
        (t + Q * ((w1ConcreteBase p O MO βmin tol kr D bmsg).qPub +
          (w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
        (hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D) bmsg Ar dec).q) +
          2 * N + Ar.verifier.kq) :=
  forgeProbOn_nil_le_knowledgeError_split
    (readsOnly_w1Base (prims := concretePrimitivesKeyGen p) (concreteEnc p) βmin tol kr D bmsg hO
      hM)
    (Ar.compiledBySplit_splitRingProofSystem sp dec _ (2 * N) _ (fun _ => true)
      fun _ w => some w)
    (claim_w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p) _ bmsg Ar
      (dec := dec))
    K (fun ω h x w hw => ringRel_of_w1ArgPS (Ar := Ar) (dec := dec) hO ω x w hw (join sp ω h)
      (base_join sp ω h))
    c₀ (w1ForgeStmtProg sp (concretePrimitivesKeyGen p) O bmsg)
    (2 * N) (w1ForgeStmtProg_queries sp (concretePrimitivesKeyGen p) O bmsg)
    (run_w1ForgeStmtProg_join sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p) _ bmsg
      Ar dec) A Q

/-- **BKM06 Definition 7 for the ML-DSA ring publishing `w₁` with the empty ring rejected**
(`Argument.insiderForgeProb_le_splitRingProofSystem_check`, then `w1Concrete.forgeProbOn_nil_le`): under the
hypotheses of `w1Concrete.forgeProbOn_nil_le`, the forgery probability of an adversary against the
scheme of `w1ArgPS` is at most that of the relabelled adversary against the scheme of
`w1PSNonempty`, plus the verifier's knowledge error at `t + Q · (qPub + PS.q) + 2N + kq` queries. -/
theorem w1Concrete.insiderForgeProb_le_nonempty (sp : OracleSplit Y Y₁ (XOut k e))
    (hO : O.ReadsFst sp) (hM : MO.ReadsFst sp)
    {ext : W1ExpStmt (concretePrimitivesKeyGen p) RMsg N → DB (Bits m) (Out k e) →
      Multiset (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p)))}
    {β : ℕ → ℝ≥0∞}
    (K : Ar.verifier.KnowledgeBound
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmsg adm) ext β)
    (c₀ : Claim (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N) Pf)
    (A : InsiderAdversary (ofBase (w1ConcreteBase p O MO βmin tol kr D bmsg)
      (w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
        (hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D) bmsg Ar dec) adm)
      n (OracleView.queriesOnly (Bits m) Y) t) (Q : ℕ) :
    insiderForgeProb A Q ≤
      insiderForgeProb (S := ofBase (w1ConcreteBase p O MO βmin tol kr D bmsg)
          (w1PSNonempty sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
            (hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D) bmsg Ar dec) adm)
        (UnforgeAdversary.withVerify (S := ofBase (w1ConcreteBase p O MO βmin tol kr D bmsg)
            (w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
        (hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D) bmsg Ar dec) adm)
          (ofBase (w1ConcreteBase p O MO βmin tol kr D bmsg)
            (w1PSNonempty sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
              (hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D) bmsg Ar dec)
            adm).verify (SideOracle.none _) A) Q +
        Ar.verifier.knowledgeError β
          (t + Q * ((w1ConcreteBase p O MO βmin tol kr D bmsg).qPub +
            (w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
        (hedgedLoop (concretePrimitivesKeyGen p) O MO βmin kr D) bmsg Ar dec).q) +
          2 * N + Ar.verifier.kq) :=
  (Ar.insiderForgeProb_le_splitRingProofSystem_check sp dec _ (2 * N) _ _ _
      (fun _ _ h => decide_eq_true h) A Q).trans
    (add_le_add le_rfl (w1Concrete.forgeProbOn_nil_le sp hO hM K c₀ A Q))

end Concrete

end GordieHowe.Ring.MLDSAW1
