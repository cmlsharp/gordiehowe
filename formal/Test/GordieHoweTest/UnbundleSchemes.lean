-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.Applications.Ring.MLDSAW1KeyFreeRoute2

/-! # Scheme types are computed from types data (unbundle M2)

Each test compares two scheme, statement, proof or instance types by `rfl` under a 20000-heartbeat
cap (a cap, not a bump), with `diagnostics` on so the unfolding counts are recorded:
- the public keys of the fresh scheme are `PubKey p prims`, without unfolding `freshScheme`,
  `w1BaseSigner` or the loops;
- the ring statements of the hedged and the fresh base signer are one type;
- the proofs of the fresh scheme's proof system are the spBCS responses;
- the decidable equality of the scheme's keys, as `ofBase` reads it in `List.idxOf`, is the
  instance at `PubKey p prims`.
-/

namespace GordieHoweTest.UnbundleSchemes

open _root_.MLDSA GordieHowe GordieHowe.MLDSA GordieHowe.Ring GordieHowe.Ring.MLDSAW1
open GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open GordieHowe.Quantum GordieHowe.QROM IOP SPTerm GordieHowe.IOP

variable {p : Params} {T : ℕ} {Msg : Type} {N reps : ℕ}
  {m kh e : ℕ} {I J Y₁ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [AddGroup Y₁] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁] {sp : OracleSplit (BitStr I J) Y₁
    (XOut kh e)}
  {prims : Primitives p}
  [NeZero (bucketCount p)] [nttOps : NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint]
  [Nonempty (MaskBox p)] [Fintype Msg] [DecidableEq Msg]
  {O : W1Oracles (Bits m) (BitStr I J) p prims Msg N reps}
  {Mo : MaskOracle (Bits m) (BitStr I J) p T Msg} {βmin : ℚ≥0} {tol : ℕ}
  {enc : Vector prims.High p.k → BucketVec p} {k D : ℕ} [NeZero D] {RMsg : Type} [Fintype RMsg]
  [DecidableEq RMsg] [Nonempty RMsg] [Fintype (BucketVec p)] [Nonempty (BucketVec p)] [Nonempty
    (FIPSSignature p prims)]
  {bmsg : KeyRing (PubKey p prims) N → RMsg → Msg}
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m kh e Qy (W1ExpStmt prims RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p prims)) Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {adm : KeyRing (PubKey p prims) N → Prop}
  [hadm : DecidablePred adm] {n Q : ℕ} [NeZero n]
  {chk : RingSignature.RingStmt (freshBase prims O Mo βmin tol enc k D bmsg) → Bool}

local notation "Bh" => hedgedBase prims O Mo βmin tol enc k D bmsg
local notation "Bf" => freshBase prims O Mo βmin tol enc k D bmsg
local notation "PSh" => w1HPS sp prims O Mo βmin tol enc k D bmsg Ar dec chk
local notation "PSf" => PSh
local notation "Sf" => freshScheme prims O Mo βmin tol enc k D bmsg PSh adm

set_option diagnostics true

set_option maxHeartbeats 20000 in
/-- The fresh scheme's public keys are the published ML-DSA keys. -/
example : (Sf).PK = PubKey p prims := rfl

set_option maxHeartbeats 20000 in
/-- The same, at reducible transparency. -/
example : (Sf).PK = PubKey p prims := by with_reducible rfl

set_option maxHeartbeats 20000 in
/-- The hedged and the fresh base signer have one ring-statement type. -/
example : RingSignature.RingStmt (Bh) = RingSignature.RingStmt (Bf) := rfl

set_option maxHeartbeats 20000 in
/-- The same, at reducible transparency. -/
example : RingSignature.RingStmt (Bh) = RingSignature.RingStmt (Bf) := by with_reducible rfl

set_option maxHeartbeats 20000 in
/-- The hedged and the fresh base signer have one ring-witness type. -/
example : RingSignature.RingWitOf (FIPSSignature p prims) = RingSignature.RingWitOf (FIPSSignature p prims) := by with_reducible rfl

set_option maxHeartbeats 20000 in
/-- The proofs of the fresh scheme's proof system are the argument's optional proofs. -/
example : (PSf).Proof = Option Proof := rfl

set_option maxHeartbeats 20000 in
/-- The same, at reducible transparency. -/
example : (PSf).Proof = Option Proof := by with_reducible rfl

set_option maxHeartbeats 20000 in
/-- The key equality instance search finds at the scheme's keys is the one at `PubKey p prims`, so
`List.idxOf` at the scheme's keys is `List.idxOf` at `PubKey p prims`. -/
example : @List.idxOf (Sf).PK instBEqOfDecidableEq =
    @List.idxOf (PubKey p prims) instBEqOfDecidableEq := rfl

set_option maxHeartbeats 20000 in
/-- The same, at reducible transparency. -/
example : @List.idxOf (Sf).PK instBEqOfDecidableEq =
    @List.idxOf (PubKey p prims) instBEqOfDecidableEq := by with_reducible rfl

end GordieHoweTest.UnbundleSchemes
