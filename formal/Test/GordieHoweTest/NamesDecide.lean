-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweCerts.Generated.MLDSA44.Native.ROMParams.Names

/-!
# Tests: `decide` on identifiers in a module importing the naming schema

`RealizedProgram.Id`'s decidable equality (`Id.decEq`) reduces outside its defining module, so
`decide` and `decide +kernel` settle membership of a named identifier in a named list, at the
native ML-DSA-44 ROM names, and on literal identifiers.
-/

namespace GordieHoweTest.NamesDecide

open GordieHowe.RealizedProgram GordieHowe.Generated.MLDSA44.Native.ROMParams.Names

example : (⟨3⟩ : ValueId) ∈ ([⟨1⟩, ⟨3⟩] : List ValueId) := by decide

example : (⟨2⟩ : ValueId) ∉ ([⟨1⟩, ⟨3⟩] : List ValueId) := by decide

example : names.selectJ ∈ names.hTypedCoreValues := by decide

example : names.selectJ ∈ names.hTypedCoreValues := by decide +kernel

example : names.tr ∉ names.hTypedCoreValues := by decide

example : names.tr ≠ names.msg := by decide

end GordieHoweTest.NamesDecide
