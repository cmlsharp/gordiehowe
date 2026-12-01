-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Program.ProgramFigures
import GordieHowe.ProofSystem.Program.Transcript.FieldReaders

/-! The Chernoff test `ChernoffOk` at the point `65/64` on a point's plain stream (digest plus
206,848 bytes: 206,880 with a 32-byte digest, 206,896 with a 48-byte one), for the loads of
`CReader.avoidTight` off one element of the field readers of GF(2^128), GF(2^256),
Goldilocks^2, Goldilocks^4 and the ML-DSA native field `MLDSANativeField6`, each field reader's
`load` decided first. Each tight load passes at the exponent 4260 (the largest of the published
configurations) at both stream lengths; for GF(2^256), Goldilocks^2 and `MLDSANativeField6` the
largest passing exponent is given at both stream lengths, passing there and failing one above.
`CReader.avoid`'s load on GF(2^256) fails at both stream lengths. Decided by the kernel.
Run with: scripts/lake.sh env lean scripts/tests/AvoidTightChernoff.lean -/

open GordieHowe.RealizedProgram GordieHowe.SPBCS

-- The field readers' loads.
example : CReader.gf2_128.load.draws = 1 ∧ CReader.gf2_128.load.bytes = 16 := by decide +kernel
example : CReader.gf2_256.load.draws = 1 ∧ CReader.gf2_256.load.bytes = 32 := by decide +kernel
example : CReader.goldilocksExt2.load.draws = 2 ∧ CReader.goldilocksExt2.load.bytes = 8 := by
  decide +kernel
example : CReader.goldilocksExt4.load.draws = 4 ∧ CReader.goldilocksExt4.load.bytes = 8 := by
  decide +kernel
example : CReader.mldsaNative.load.draws = 6 ∧ CReader.mldsaNative.load.bytes = 3 := by
  decide +kernel

-- GF(2^128): field reader ⟨1, 16⟩, tight load ⟨2, 17⟩.
example : ChernoffOk 65 64 4260 206880 ⟨2, 17⟩ := by decide +kernel
example : ChernoffOk 65 64 4260 206896 ⟨2, 17⟩ := by decide +kernel
-- GF(2^256): field reader ⟨1, 32⟩, tight load ⟨2, 33⟩; `avoid`'s load ⟨3, 64⟩ fails.
example : ChernoffOk 65 64 4260 206880 ⟨2, 33⟩ := by decide +kernel
example : ChernoffOk 65 64 4260 206896 ⟨2, 33⟩ := by decide +kernel
example : ¬ ChernoffOk 65 64 4260 206880 ⟨3, 64⟩ := by decide +kernel
example : ¬ ChernoffOk 65 64 4260 206896 ⟨3, 64⟩ := by decide +kernel
-- Goldilocks^2: field reader ⟨2, 8⟩, tight load ⟨3, 9⟩.
example : ChernoffOk 65 64 4260 206880 ⟨3, 9⟩ := by decide +kernel
example : ChernoffOk 65 64 4260 206896 ⟨3, 9⟩ := by decide +kernel
-- Goldilocks^4: field reader ⟨4, 8⟩, tight load ⟨5, 9⟩.
example : ChernoffOk 65 64 4260 206880 ⟨5, 9⟩ := by decide +kernel
example : ChernoffOk 65 64 4260 206896 ⟨5, 9⟩ := by decide +kernel
-- MLDSANativeField6: field reader ⟨6, 3⟩, tight load ⟨7, 4⟩.
example : ChernoffOk 65 64 4260 206880 ⟨7, 4⟩ := by decide +kernel
example : ChernoffOk 65 64 4260 206896 ⟨7, 4⟩ := by decide +kernel

-- The largest exponents (computed outside Lean).
-- GF(2^256) tight: 4621 at 206,880 and 4622 at 206,896.
example : ChernoffOk 65 64 4621 206880 ⟨2, 33⟩ := by decide +kernel
example : ¬ ChernoffOk 65 64 4622 206880 ⟨2, 33⟩ := by decide +kernel
example : ChernoffOk 65 64 4622 206896 ⟨2, 33⟩ := by decide +kernel
example : ¬ ChernoffOk 65 64 4623 206896 ⟨2, 33⟩ := by decide +kernel
-- Goldilocks^2 tight: 4625 at both stream lengths.
example : ChernoffOk 65 64 4625 206880 ⟨3, 9⟩ := by decide +kernel
example : ¬ ChernoffOk 65 64 4626 206880 ⟨3, 9⟩ := by decide +kernel
example : ChernoffOk 65 64 4625 206896 ⟨3, 9⟩ := by decide +kernel
example : ¬ ChernoffOk 65 64 4626 206896 ⟨3, 9⟩ := by decide +kernel
-- MLDSANativeField6 tight: 4625 at both stream lengths.
example : ChernoffOk 65 64 4625 206880 ⟨7, 4⟩ := by decide +kernel
example : ¬ ChernoffOk 65 64 4626 206880 ⟨7, 4⟩ := by decide +kernel
example : ChernoffOk 65 64 4625 206896 ⟨7, 4⟩ := by decide +kernel
example : ¬ ChernoffOk 65 64 4626 206896 ⟨7, 4⟩ := by decide +kernel
