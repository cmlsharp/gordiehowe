-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.EvalLayout

/-! # The evaluation numbers' shape at an exported domain whose block no rate gives -/

namespace GordieHowe.Test.EvalNumsShape

/-- `v2-stage-a-small`, `Small/HashArith`, domain H (`2026-11-17-v2-export-m`). -/
def hashArithH : EvalNums := { N := 913, k := 56, s := 3, t := 27 }

example : hashArithH.shape.block = 56 := by decide +kernel
example : hashArithH.shape.dblock = 56 := by decide +kernel
example : hashArithH.shape.N = 913 := by decide +kernel
example : hashArithH.shape.w = 29 := by decide +kernel
example : hashArithH.blockEnc = 969 ∧ hashArithH.a = 63 ∧ hashArithH.nu = 5 ∧
    hashArithH.first = .outside [1] := by decide +kernel
example : hashArithH.validB = true := by decide +kernel
example : hashArithH.Valid := by decide +kernel
-- The block from the exported rate is not the code's block here.
example : hashArithH.blockEnc / (hashArithH.N / hashArithH.k + 1) = 57 := by decide +kernel

end GordieHowe.Test.EvalNumsShape
