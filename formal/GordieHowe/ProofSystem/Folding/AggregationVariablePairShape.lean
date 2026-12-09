-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariablePairProtocol
public import GordieHowe.ProofSystem.Folding.AggregationShape

@[expose] public section

/-! The two root trees and the local child trees of the public-q pair.
Changing the query counts changes verifier challenge types but leaves the
committed message shapes and leaf fields in their original positions. -/

namespace GordieHowe.Folding.AggregationVariablePairShape

open IOP SPBCS ProtocolSpec SwitchChain WalletPairGame
  ProjectedQuadratics GKRClaims
open AggregationVariablePairProtocol AggregationVariableFieldProtocol
open AggregationShape (Shapes plain append headShapes)
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b m : ℕ}
  {O : Oracle K} (C : ProjectedQuadratics.Batch K (Coordinate O.code.k) b)
  (V : Schedule O C)

noncomputable def fieldShapes (a : ℕ) :
    Shapes (branchSpec O V.presentation.source V.nodes V.shapes V.q
      (a := a)) :=
  append (P := (_ ++ IOP.one .P_to_V _)) (plain _)
    (fun i => SwitchVariableFlatSchedule.messageShape
      (geometry O V.presentation.source a) V.depth V.shapes V.q
      (ProtocolSpec.dropMsgIdx i))

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (P : Pair A H b m) (L : Schedule A (Odd P)) (R : Schedule H (Binary P))

noncomputable def shapes : Shapes (spec P L R) :=
  append (headShapes A H b m)
    (append (fieldShapes (Odd P) L _) (fieldShapes (Binary P) R _))

noncomputable def component : CompIOP (spec P L R) :=
  CompIOP.ofShape (shapes P L R)

end GordieHowe.Folding.AggregationVariablePairShape
