-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.MLDSAW1KeyFreeRoute2
public import GordieHowe.Applications.Ring.MLDSAW1EmptyRing

@[expose] public section

/-!
# The hedged proof system of the key-free chain is the proof system of the ring

The statements and witnesses of the ring relation depend only on the base signer's key, message,
public-value and signature types (`RingStmtOf`, `RingWitOf`), and these do not depend on the loop.
So an argument `Ar` for the program statements of the hedged base signer also serves the fresh
base signer, and the proof system `w1HPS` of the key-free chain at `Ar` is the proof system of the
ring scheme.

- `w1HPS_eq_w1ArgPS`: at the check `fun _ => true`, `w1HPS` is `w1ArgPS`.
- `w1HPS_eq_w1PSNonempty`: at the check of a nonempty ring, `w1HPS` is `w1PSNonempty`.
-/

namespace GordieHowe.Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open GordieHowe.Signature Quantum GordieHowe.QROM

variable {p : Params} {T : ℕ} {Msg : Type} {N reps : ℕ}
  {m kh e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] (sp : OracleSplit Y Y₁ (XOut kh e))
  (prims : Primitives p)
  [NeZero (bucketCount p)] [nttOps : NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint]
  [Nonempty (MaskBox p)] [Fintype Msg] [DecidableEq Msg]
  (O : W1Oracles (Bits m) Y p prims Msg N reps)
  (Mo : MaskOracle (Bits m) Y p T Msg) (βmin : ℚ≥0) (tol : ℕ)
  (enc : Vector prims.High p.k → BucketVec p) (k D : ℕ) [NeZero D] {RMsg : Type} [Fintype RMsg]
  [DecidableEq RMsg] (bmsg : KeyRing (PubKey p prims) N → RMsg → Msg)
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  (Ar : NARG.QROM.Argument m kh e Qy (W1ExpStmt prims RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p prims)) Proof Pf Coins)
  (dec : ∀ h, DecidablePred (Ar.verifier.Accepted h))

omit [Fintype Y] [DecidableEq Y] [Nonempty Y] in
/-- **At every ring statement checked, the hedged proof system of the key-free chain is the
proof system of the ring**: `w1HPS` at `Ar` and the check `fun _ => true` is `w1ArgPS`. -/
theorem w1HPS_eq_w1ArgPS :
    w1HPS sp prims O Mo βmin tol enc k D bmsg Ar dec (fun _ => true) =
      w1ArgPS sp prims O βmin tol enc (hedgedLoop prims O Mo βmin k D) bmsg Ar dec :=
  rfl

omit [Fintype Y] [DecidableEq Y] [Nonempty Y] in
/-- **At the nonempty rings checked, the hedged proof system of the key-free chain is the proof
system of the ring rejecting the empty ring**: `w1HPS` at `Ar` and the check of a
nonempty ring is `w1PSNonempty`. -/
theorem w1HPS_eq_w1PSNonempty :
    w1HPS sp prims O Mo βmin tol enc k D bmsg Ar dec
        (fun x => decide (x.ring.1 ≠ [])) =
      w1PSNonempty sp prims O βmin tol enc (hedgedLoop prims O Mo βmin k D) bmsg Ar dec :=
  rfl

end GordieHowe.Ring.MLDSAW1
