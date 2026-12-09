-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariablePairShape
public import GordieHowe.ProofSystem.Folding.AggregationFrames
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatFormat

@[expose] public section

/-! The fixed 512-byte field-column codec and ordinary GKR writes, indexed by public q. -/
namespace GordieHowe.Folding.AggregationVariablePairFrames

open IOP SPBCS ProtocolSpec WalletPairGame SwitchChain
  AggregationVariablePairProtocol AggregationVariablePairShape
  ProjectedQuadratics GKRClaims
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b m : ℕ} {O : Oracle K}
  (C : Batch K (Coordinate O.code.k) b) (V : Schedule O C)
  (bytes : Codec.FieldBytes K 32)

noncomputable def field (a : ℕ) : AggregationFrames.Frames (fieldShapes C V a) :=
  AggregationFrames.append (AggregationFrames.front C V.toFieldSchedule bytes)
    (fun i => AggregationFrames.ofSwitch
      (SwitchVariableFlatFormat.frame
        (AggregationVariableFieldProtocol.geometry O V.presentation.source a)
        V.depth V.shapes V.q bytes 32
        (ProtocolSpec.dropMsgIdx i)))

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (P : Pair A H b m) (L : Schedule A (Odd P)) (R : Schedule H (Binary P))

noncomputable def all (fits : m*256 < 2^32) :
    AggregationFrames.Frames (shapes P L R) :=
  AggregationFrames.append (AggregationFrames.head A H b m fits)
    (AggregationFrames.append
      (field (Odd P) L Codec.FieldBytes.goldilocksExt4 _)
      (field (Binary P) R Codec.FieldBytes.gf2_256 _))

end GordieHowe.Folding.AggregationVariablePairFrames
