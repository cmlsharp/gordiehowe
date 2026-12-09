-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariablePairFrames
public import GordieHowe.ProofSystem.Folding.AggregationFormat
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatReaders

@[expose] public section

/-! Native field readers and public subset samplers for both variable-q branches. -/
namespace GordieHowe.Folding.AggregationVariablePairReaders

open IOP SPBCS ProtocolSpec SwitchChain WalletPairGame
  AggregationVariablePairProtocol AggregationVariableFieldProtocol
  ProjectedQuadratics GKRClaims
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b m : ℕ} {O : Oracle K}
  (C : Batch K (Coordinate O.code.k) b) (V : Schedule O C)

noncomputable def branch (r : CReader K) (a : ℕ) :
    SpecReaders (branchSpec O V.presentation.source V.nodes V.shapes V.q (a := a)) :=
  (SpecReaders.sourceInteraction r V.presentation.source V.nodes ++
    SpecReaders.oneP (UnmaskedGKR.Factors V.presentation.source)) ++
    (SwitchVariableFlatReaders.readers
      (geometry O V.presentation.source a) V.depth V.shapes V.q r V.qBound).dropMsg 0

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (P : Pair A H b m) (L : Schedule A (Odd P)) (R : Schedule H (Binary P))

noncomputable def readers : SpecReaders (spec P L R) :=
  (SpecReaders.oneP (AggregationProtocol.Roots A H) ++
    (SpecReaders.one _ (AggregationDraws.reader b) ++
      SpecReaders.oneP (WalletBitEquality.Counts m))) ++
  (branch (Odd P) L CReader.goldilocksExt4 _ ++
    branch (Binary P) R CReader.gf2_256 _)

end GordieHowe.Folding.AggregationVariablePairReaders
