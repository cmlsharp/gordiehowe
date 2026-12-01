-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Names.CommonFacts
public import GordieHowe.Applications.Falcon512.Names.Native

public section

/-!
# GordieHowe: facts about the names of a native Falcon-512 program

The common facts (`FalconHNamesFacts`) and the lists of domain `A`'s named objects, stated over the
native schema (`GordieHowe.Falcon512.FalconNNames`) and decided per program.
-/

namespace GordieHowe.Falcon512

open RealizedProgram

/-- **The facts about a native Falcon-512 program's names**: the common facts, domain `A`'s values
and source predicates by name. -/
class FalconNNamesFacts (program : RealizedProgram) [N : FalconNNames program] : Prop
    extends FalconHNamesFacts program where
  /-- Domain `A`'s values: the crossing, the signature and the norm's values. -/
  normValues_eq : N.normValues = [N.crossingCA, N.s2, N.signatureS1, N.normA, N.normSq, N.normCc,
    N.normNd, N.normNc, N.normD, N.normDc]
  /-- Domain `A`'s source predicates: the norm's, the Booleanities, the ranges, the encoding's, the
  crossing's Booleanity and the signature equation. -/
  aSourcePreds_eq : N.aSourcePreds = [N.normCenter, N.normTop, N.normColumn0, N.normColumn1,
    N.normColumn2, N.normColumn3, N.normColumn4, N.normColumn5, N.normNormalize,
    N.normComplement, N.crossingCABoolean, N.normDcBoolean, N.encodingBBoolean, N.normARange,
    N.normSqRange, N.normCcRange, N.normNdRange, N.normNcRange, N.normDRange, N.encodingHigh,
    N.encodingSlack, N.signatureEquationSource]

end GordieHowe.Falcon512
