-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationModel
public import GordieHowe.ProofSystem.Folding.AggregationFrames
public import GordieHowe.ProofSystem.Program.Transcript.Readers
public import GordieHowe.ProofSystem.Folding.WalletBlockLengthHeader

@[expose] public section

/-!
# Instantiation of the byte-level spBCS compiler for joint aggregation

The fixed public label identifies the wallet version, program, capacity
and ordered statements. The early write commits both roots. The verifier
uses the native field and unordered-subset readers at the public rounds.
-/

namespace GordieHowe.Folding.AggregationFormat

open QROM IOP SPBCS ProtocolSpec SwitchChain WalletPairGame AggregationProtocol AggregationShape
  AggregationOpeningSchedule AggregationFieldEvents AggregationFieldProtocol GKRClaims ProjectedQuadratics
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b m : ℕ} {O : Oracle K}
  (C : Batch K (Coordinate O.code.k) b) (V : FieldSchedule O C)

noncomputable def branch (r : CReader K) (a : ℕ) :
    SpecReaders (branchSpec O V.presentation.source V.nodes V.shapes (a := a)) :=
  (SpecReaders.sourceInteraction r V.presentation.source V.nodes ++
    SpecReaders.oneP (UnmaskedGKR.Factors V.presentation.source)) ++
    (SwitchFlatReaders.readers (state C V a) V.depth V.shapes r).dropMsg 0

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))

noncomputable def readers : SpecReaders (AggregationProtocol.spec P L R) :=
  (SpecReaders.oneP (Roots A H) ++ (SpecReaders.one _ (AggregationDraws.reader b) ++
    SpecReaders.oneP (WalletBitEquality.Counts m))) ++
  (branch (Odd P) L CReader.goldilocksExt4 _ ++ branch (Binary P) R CReader.gf2_256 _)

variable (fits : m*256 < 2^32) {B : ℕ} (x : AggregationContext.Block B)
  (lengths : Option (Fin B → Fin (2^64)))

def label : List Byte := match lengths with
  | none => AggregationContext.prefixBytes x
  | some n => WalletBlockLengthHeader.domain ++ (WalletBlockLengthHeader.lengths n ++ AggregationContext.prefixBytes x)

noncomputable def bound : ℕ := Finset.univ.sup fun i => (AggregationFrames.all P L R fits i).write.B

def roundsOf {n : ℕ} (_ : ProtocolSpec n) := n

noncomputable def maxInput : ℕ := max 512 ((label x lengths).length + 1 +
  (∑ q : AggregationModel.T.Leaf, roundsOf (AggregationModel.Stream P L R q.label)) * max (bound P L R fits) 41)

private theorem observer (o : (Merges.none AggregationModel.T).Obs) :
    (MergeBytes.label SwitchFlatFormat.layout o).length = 1 := by
  cases o with
  | leaf p => cases p; rfl
  | sink s => exact s.elim

noncomputable def setting (grant : ℕ) :
    Setting (AggregationModel.model P L R) (Merges.none AggregationModel.T) 32 where
  k := 32
  kN := 0
  kS := 0
  L := maxInput P L R fits x lengths
  e := grant
  kMin_le_k := le_rfl
  label := label x lengths
  stmt := SwitchFlatFormat.emptyStatement
  layout := SwitchFlatFormat.layout
  write _ i := (AggregationFrames.all P L R fits i).write
  leaf _ i := (AggregationFrames.all P L R fits i).leaf
  leaf_fit _ i j v := (le_of_eq ((AggregationFrames.all P L R fits i).length j v)).trans (le_max_left _ _)
  nd := 2
  one_le_nd := by decide
  nTrees_le _ i := (AggregationFrames.all P L R fits i).trees
  B := bound P L R fits
  write_B_le _ i := Finset.le_sup (f := fun j => (AggregationFrames.all P L R fits j).write.B) (Finset.mem_univ i)
  fits st o := by
    rw [observer,Merges.nJ_none,Nat.zero_mul,Nat.add_zero]
    simp only [TranscriptEncoding.saltedCodec,TranscriptEncoding.saltBytes,↓reduceIte,
      SwitchFlatFormat.emptyStatement,List.append_nil]
    exact Nat.le_max_right 512 _
  sampler _ i := (readers P L R).sampler 32 grant (fun _ => 32+grant) i

noncomputable def preimages (grant : ℕ) :
    (setting P L R fits x lengths grant).model.Preimages :=
  fun c => (readers P L R).preimage 32 grant (fun _ => 32+grant) c.idx

end GordieHowe.Folding.AggregationFormat
