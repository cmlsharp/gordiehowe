-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationDraws
public import GordieHowe.ProofSystem.Folding.AggregationFrames
public import GordieHowe.ProofSystem.Folding.SwitchFlatFormat

@[expose] public section

/-! Received bytes through the first GKR factor disclosure in
`run_quadratic_aggregate`. Both 32-byte roots precede the projection draw,
then 256 bounded LE32 counters and the arithmetic GKR messages. Challenge
draws, field tags and array lengths add no bytes to the native proof file. -/

namespace GordieHowe.Folding.AggregationWireHead

open QROM SPBCS WalletBitEquality

abbrev Header (m : ℕ) := (Digest 32 × Digest 32) × Counts m

def header {m : ℕ} (fits : m * 256 < 2^32) : Codec (Header m) :=
  ((Codec.framed [] 32).prod (Codec.framed [] 32)).prod (AggregationDraws.countCodec fits)

theorem header_bytes {m : ℕ} (fits : m * 256 < 2^32) (h : Header m) :
    (header fits).ser h =
      List.ofFn h.1.1 ++ List.ofFn h.1.2 ++ (AggregationDraws.countCodec fits).ser h.2 := by
  rfl

/-- At each depth the native interleaving sends two scalars for the left
hand followed by two for the right hand. Two terminal values and their
two factors follow all the rounds. -/
def front {K : Type} (fb : Codec.FieldBytes K 32) (depth : ℕ) :
    Codec (Fin (4*depth + 4) → K) :=
  V2ResponseReplay.rawFieldArray fb (4*depth + 4)

def reader {m : ℕ} (fits : m * 256 < 2^32) (depth : ℕ) :=
  (header fits).prod (front Codec.FieldBytes.goldilocksExt4 depth)

theorem header_length {m : ℕ} (fits : m * 256 < 2^32) (h : Header m) :
    ((header fits).ser h).length = 1088 := by
  rw [header_bytes]
  simp [AggregationDraws.count_length]

/-- The transcript frames the 1,024 received count bytes as one byte string. -/
theorem counts_frame {m : ℕ} (fits : m * 256 < 2^32) (s : Counts m) :
    (AggregationFrames.countWrite fits).ser s =
      (Enc.tagBstr :: Enc.le64 1024) ++ (AggregationDraws.countCodec fits).ser s := by
  simp only [AggregationFrames.countWrite, AggregationDraws.countCodec,
    WriteCodec.mapEquiv, WriteCodec.bstr, Codec.mapEquiv, Codec.mapPartial,
    Codec.bstr, Codec.framed, List.nil_append]

theorem roots_frame (a h : Digest 32) :
    ((WriteCodec.bstr 32).prod (WriteCodec.bstr 32)).ser (a, h) =
      ((Enc.tagBstr :: Enc.le64 32) ++ List.ofFn a) ++
      ((Enc.tagBstr :: Enc.le64 32) ++ List.ofFn h) := rfl

theorem read_source {m depth : ℕ} (fits : m * 256 < 2^32)
    {raw tail : List Byte} {v : Header m × (Fin (4*depth+4) → GoldilocksExt4)}
    (ok : (reader fits depth).parse raw = some (v, tail)) :
    raw = List.ofFn v.1.1.1 ++ List.ofFn v.1.1.2 ++
      (AggregationDraws.countCodec fits).ser v.1.2 ++
      (front Codec.FieldBytes.goldilocksExt4 depth).ser v.2 ++ tail := by
  have h := (reader fits depth).ser_parse ok
  simpa only [reader, Codec.prod, header_bytes, List.append_assoc] using h

theorem remaining_length {m depth : ℕ} (fits : m * 256 < 2^32)
    {raw tail : List Byte} {v : Header m × (Fin (4*depth+4) → GoldilocksExt4)}
    (ok : (reader fits depth).parse raw = some (v, tail)) :
    raw.length = 1088 + (4*depth+4)*32 + tail.length := by
  have h := congrArg List.length ((reader fits depth).ser_parse ok)
  simpa only [reader, Codec.prod, List.length_append, header_length, front,
    SwitchFlatFormat.rawFields_length] using h

end GordieHowe.Folding.AggregationWireHead
