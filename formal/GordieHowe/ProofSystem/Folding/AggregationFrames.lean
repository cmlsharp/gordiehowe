-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationPositions
public import GordieHowe.ProofSystem.Folding.SwitchFlatFormat
public import GordieHowe.SPBCS.Format.FieldCodecs

@[expose] public section

/-!
# Message and leaf codecs for the aggregate

The joint root write names two 32-byte digests. All authenticated columns
contain sixteen 32-byte field elements. The reconciliation response has
1,024 payload bytes and a byte-string header. GKR uses its standard
two-hand wire format and the final child is disclosed in row order.
-/

namespace GordieHowe.Folding.AggregationFrames

open IOP SPBCS ProtocolSpec WalletPairGame SwitchChain AggregationProtocol AggregationShape
  AggregationPositions AggregationFieldProtocol AggregationFieldEvents ProjectedQuadratics GKRClaims
  WalletBitEquality
open scoped Classical

structure Frame {M : Type} (s : MessageShape M) where
  write : WriteCodec (Write s.NonOracle s.nTrees 32)
  leaf : ∀ j, Codec (s.Leaf j)
  length : ∀ j v, ((leaf j).ser v).length = 512
  trees : s.nTrees ≤ 2

abbrev Frames {n : ℕ} {P : ProtocolSpec n} (s : Shapes P) := ∀ i, Frame (s i)

def ofSwitch {M : Type} {s : MessageShape M} (f : SwitchFlatFormat.ShapeFrame s 32 32) :
    Frame s := ⟨f.write,f.leaf,f.leafLength,f.trees.trans (by decide)⟩

def along {M N : Type} {s : MessageShape N} (f : Frame s) (e : M ≃ N) :
    Frame (AggregationShape.along s e) := ⟨f.write,f.leaf,f.length,f.trees⟩

def append {n m : ℕ} {P : ProtocolSpec n} {Q : ProtocolSpec m} {s : Shapes P} {t : Shapes Q}
    (a : Frames s) (b : Frames t) : Frames (AggregationShape.append s t) := by
  intro i
  refine Fin.addCases (motive := fun j => ∀ h : (P ++ Q).dir j = .P_to_V,
    Frame (AggregationShape.append s t ⟨j,h⟩)) ?_ ?_ i.1 i.2
  · intro j h
    let u : P.MessageIdx := ⟨j,(append_dir_castAdd (P₂ := Q) j).symm.trans h⟩
    change Frame (AggregationShape.append s t (MessageIdx.inl u))
    rw [shape_left]
    exact along (a u) _
  · intro j h
    let u : Q.MessageIdx := ⟨j,(append_dir_natAdd (P₁ := P) j).symm.trans h⟩
    change Frame (AggregationShape.append s t (MessageIdx.inr u))
    rw [shape_right]
    exact along (b u) _

def plain {n B : ℕ} {P : ProtocolSpec n} (w : SpecWrites P B) : Frames (AggregationShape.plain P) :=
  fun i => ofSwitch (SwitchFlatFormat.plain (w.write i) 32 32)

def countWrite {m : ℕ} (fits : m*256 < 2^32) : WriteCodec (Counts m) :=
  let w := (WriteCodec.bstr (256*4)).mapEquiv (Codec.chunks 256 4).symm
  { toCodec := w.toCodec.mapPartial AggregationDraws.words (AggregationDraws.readCounts m)
      (AggregationDraws.read_words fits) AggregationDraws.words_read
    B := w.B
    head_ser s := w.head_ser (AggregationDraws.words s)
    length_ser_le s := w.length_ser_le (AggregationDraws.words s) }

def rootBytes : (j : Fin 2) → Codec.FieldBytes (leafField j) 32 :=
  Fin.cases Codec.FieldBytes.goldilocksExt4 (fun _ => Codec.FieldBytes.gf2_256)

def root (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) : Frame (rootsShape A H) where
  write := (WriteCodec.roots 2 32).mapEquiv (Write.rootsEquiv 2 32)
  leaf j := V2ResponseReplay.rawFieldArray (rootBytes j) 16
  length j := SwitchFlatFormat.rawFields_length (rootBytes j) 16
  trees := le_rfl

def head (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) (b m : ℕ) (fits : m*256 < 2^32) :
    Frames (headShapes A H b m) :=
  append (P := one .P_to_V (Roots A H)) (Q := one .V_to_P (Coins b) ++ one .P_to_V (Counts m))
    (s := fun _ => rootsShape A H) (fun _ => root A H)
    (plain (SpecWrites.oneV (M := Coins b) (B := (countWrite fits).B) ++
      SpecWrites.one (B := (countWrite fits).B) (countWrite fits) le_rfl))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b m : ℕ} {O : Oracle K}
  (C : Batch K (Coordinate O.code.k) b) (V : FieldSchedule O C) (bytes : Codec.FieldBytes K 32)

def onePair : (Fin 1 → K × K) ≃ K × K where
  toFun f := f 0
  invFun p _ := p
  left_inv f := funext fun j => congrArg f (Subsingleton.elim 0 j)
  right_inv _ := rfl

noncomputable def front (bytes : Codec.FieldBytes K 32) : Frames (AggregationShape.plain
    ((V.presentation.source.interaction V.nodes).spec ++ one .P_to_V (UnmaskedGKR.Factors V.presentation.source))) :=
  plain (SpecWrites.sourceInteraction bytes (B := 73) (by decide) _ V.nodes ++
    SpecWrites.one (B := 73) ((WriteCodec.pairArray bytes).mapEquiv onePair) (by exact le_rfl))

noncomputable def field (a : ℕ) : Frames (fieldShapes C V a) :=
  append (front C V bytes) (fun i => ofSwitch (SwitchFlatFormat.frame
    (geometry O V.presentation.source a) V.depth V.shapes bytes 32 (dropMsgIdx i)))

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))

noncomputable def all (fits : m*256 < 2^32) : Frames (shapes P L R) :=
  append (head A H b m fits) (append (field (Odd P) L Codec.FieldBytes.goldilocksExt4 _)
    (field (Binary P) R Codec.FieldBytes.gf2_256 _))

end GordieHowe.Folding.AggregationFrames
