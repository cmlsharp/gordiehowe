-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Names.CommonFacts
public import GordieHowe.Applications.Falcon512.Names.Emulated

public section

/-!
# GordieHowe: facts about the names of an emulated Falcon-512 program

The common facts (`FalconHNamesFacts`) and the lists of domain `A`'s named objects, stated over the
emulated schema (`GordieHowe.Falcon512.FalconENames`) and decided per program.
-/

namespace GordieHowe.Falcon512

open RealizedProgram

/-- **The facts about an emulated Falcon-512 program's names**: the common facts, domain `A`'s
committed values and source predicates by name. -/
class FalconENamesFacts (program : RealizedProgram) [N : FalconENames program] : Prop
    extends FalconHNamesFacts program where
  /-- Domain `A`'s committed values: the crossing, the signature, `mag2`, `low2` and the digits. -/
  aValues_eq : N.aValues = [N.crossingCA, N.s2, N.signatureS1, N.magnitudesMag2, N.encodingLow2] ++
    N.mag1Digits ++ N.normBoundDigits
  /-- Domain `A`'s source predicates: the magnitudes, the norm's sum, the crossing's Booleanity, the
  ranges, the bound, the signature equation and the encoding's high part. -/
  aSourcePreds_eq : N.aSourcePreds = [N.magnitudesS1, N.magnitudesS2, N.normSum,
    N.crossingCABoolean, N.magnitudesMag1Range, N.magnitudesMag2Range, N.encodingLow2Range,
    N.encodingBudget, N.normBound, N.signatureEquationSource, N.encodingHigh2]

end GordieHowe.Falcon512
