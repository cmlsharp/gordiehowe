-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.MLDSAW1Completeness
public import GordieHowe.Applications.Ring.RingStrongAtBase
public import GordieHowe.Applications.Ring.MLDSAW1Unforgeability

@[expose] public section

/-!
# Completeness of the ML-DSA ring publishing `w₁` over a non-interactive argument

`w1Concrete.completeWithin` (`GordieHowe/Applications/Ring/MLDSAW1Completeness.lean`) holds for
every proof system adaptively complete for the ring relation. Its instance at the proof system
`w1ArgPS` of a non-interactive argument `Ar`: adaptive completeness of `Ar` for the fixed relation
`w1ExpRel` gives that of `w1ArgPS` (`Argument.CompleteFor.splitRing`, with the ring witnesses of
the ring relation in `w1ExpRel` at the program statements, `mem_w1ExpRel_of_ringRel`).

- `completeWithin_w1ArgPS`: `w1ArgPS` is adaptively complete for the ring relation at `Ar`'s error.
- `w1Concrete.completeWithin_of`: `w1Concrete.completeWithin` at `w1ArgPS`.
-/

namespace GordieHowe.Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open GordieHowe.QROM
open _root_.MLDSA.Concrete GordieHowe.MLDSA.Spec
open scoped ENNReal

section PS

variable {m k e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [Nonempty Y]
  [Fintype Y₁] [Nonempty Y₁]
  {sp : OracleSplit Y Y₁ (XOut k e)} {p : Params} {prims : Primitives p} {Msg : Type} {N reps : ℕ}
  [NeZero (bucketCount p)] [nttOps : NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint] [Fintype Msg]
  [DecidableEq Msg] {O : W1Oracles (Bits m) Y p prims Msg N reps}
  {βmin : ℚ≥0} {tol : ℕ} {enc : Vector prims.High p.k → BucketVec p}
  {CLp : Type} [Fintype CLp] [DecidableEq CLp] [Nonempty CLp]
  {Lp : W1Loop (Bits m) Y p prims Msg N CLp} {RMsg : Type} [Fintype RMsg]
  [DecidableEq RMsg] {bmsg : KeyRing (PubKey p prims) N → RMsg → Msg}
  {Qy Proof Pf Coins : Type} [Fintype Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m k e Qy (W1ExpStmt prims RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p prims)) Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}

/-- **The proof system of the ring is adaptively complete at the argument's error**
(`Argument.CompleteFor.splitRing`): for decodings reading only the first component (`hO`) and an
argument adaptively complete for `w1ExpRel` at `ε`, `w1ArgPS` is adaptively complete for the ring
relation at `ε`; a ring witness is a witness of `w1ExpRel` at the program statement
(`mem_w1ExpRel_of_ringRel`). -/
theorem completeWithin_w1ArgPS (hO : O.ReadsFst sp) {adm : KeyRing (PubKey p prims) N → Prop}
    {ε : ℕ → ℝ≥0∞} (hc : Ar.CompleteFor (w1ExpRel prims enc bmsg adm) ε) :
    (w1ArgPS sp prims O βmin tol enc Lp bmsg Ar dec).CompleteWithin
      (RingSignature.ringRel (w1BaseSigner prims O βmin tol enc Lp bmsg) adm) ε :=
  NARG.QROM.Argument.CompleteFor.splitRing sp Ar dec _ _ _ _ _ hc fun H x w hxw =>
    ⟨rfl, w, rfl, mem_w1ExpRel_of_ringRel prims hO H x w hxw⟩

end PS

attribute [local instance] concreteNTTRingOps

section Concrete

variable {m k e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [Nonempty Y]
  [Fintype Y₁] [Nonempty Y₁] {sp : OracleSplit Y Y₁ (XOut k e)} {p : Params} {T : ℕ}
  {Msg : Type} [Fintype Msg] [DecidableEq Msg] {N reps : ℕ} [NeZero (bucketCount p)]
  [Nonempty (MaskBox p)] {βmin : ℚ≥0} {tol kr D : ℕ} [NeZero D] {RMsg : Type} [Fintype RMsg]
  [DecidableEq RMsg]
  {O : W1Oracles (Bits m) Y p (concretePrimitivesKeyGen p) Msg N reps}
  {M : MaskOracle (Bits m) Y p T Msg}
  {bmsg : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → RMsg → Msg}
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m k e Qy (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))) Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {adm : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → Prop} [DecidablePred adm]

/-- **Completeness of the ML-DSA ring signature publishing `w₁` over a non-interactive argument**
(`w1Concrete.completeWithin` at `w1ArgPS`, `completeWithin_w1ArgPS`): for an approved parameter set
(`hp`), a refusal rate `ρ` of the base signer on honest supported rings (`hρ`), decodings reading
only the first component (`hO`) and an argument adaptively complete for `w1ExpRel` at `εc` (`hc`),
the ring signature refuses with probability at most `ρ` and is rejected with probability at most
`εc (q + qPub)`. -/
theorem w1Concrete.completeWithin_of (hp : p.isApproved) {ρ : ℝ≥0∞}
    (hρ : (w1ConcreteBase p O M βmin tol kr D bmsg).RefuseWithin adm ρ) (hO : O.ReadsFst sp)
    {εc : ℕ → ℝ≥0∞}
    (hc : Ar.CompleteFor (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmsg adm) εc) :
    (w1Concrete p O M βmin tol kr D bmsg
        (w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
          (hedgedLoop (concretePrimitivesKeyGen p) O M βmin kr D) bmsg Ar dec) adm).CompleteWithin ρ
      (εc ((w1ConcreteBase p O M βmin tol kr D bmsg).q +
        (w1ConcreteBase p O M βmin tol kr D bmsg).qPub)) :=
  w1Concrete.completeWithin hp hρ (completeWithin_w1ArgPS hO hc)

end Concrete

end GordieHowe.Ring.MLDSAW1
