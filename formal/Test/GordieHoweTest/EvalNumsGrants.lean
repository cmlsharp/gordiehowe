-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.EvalNums
public import GordieHoweNative.ProofSystem.PolyTest.EvalCharges

/-! # The evaluation test's stream grants at ML-DSA-44's two evaluation domains

The numbers, witness cells and linear constraints of `MLDSA44/Emulated/V2Params`, domains A
(Goldilocks², 16-byte elements) and H (GF(2^128), 16-byte elements), from the export
`2026-11-17-v2-export-p`; the grants (`EvalNums.openingNums`) are the plan's stream points
`ligero.batch` and `ligero.eval.gamma` less the base budget `206880`.
-/

namespace GordieHowe.Test.EvalNumsGrants

/-- Domain A's numbers. -/
def domA : EvalNums := { N := 3072, k := 512, s := 17, t := 45 }

/-- Domain H's numbers. -/
def domH : EvalNums := { N := 3710, k := 247, s := 11, t := 30 }

example : domA.witnessRows 13091 = 29 ∧ domA.nldt 13091 = 31 := by decide +kernel
example : (domA.openingNums (domA.witnessRows 13091) 3 16).commitGrant = 35712 := by decide +kernel
example : (domA.openingNums (domA.witnessRows 13091) 3 16).proofGrant = 2048 := by decide +kernel

example : domH.witnessRows 3893 = 18 ∧ domH.nldt 3893 = 20 := by decide +kernel
example : (domH.openingNums (domH.witnessRows 3893) 5 16).commitGrant = 15360 := by decide +kernel
example : (domH.openingNums (domH.witnessRows 3893) 5 16).proofGrant = 1472 := by decide +kernel

end GordieHowe.Test.EvalNumsGrants
