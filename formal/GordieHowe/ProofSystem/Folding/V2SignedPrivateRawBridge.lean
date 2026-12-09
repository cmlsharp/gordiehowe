-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivateSourceEmbed
public import GordieHowe.ProofSystem.Folding.V2SignedBatchCodec

@[expose] public section

/-!
# Raw native corners and typed source rows

The standalone streaming checker compares the complete little-endian pin
preimage as ordered numeric corners. These lemmas give the exact conversion
from those bytes to the typed GF(2^256) source representation. The exporter's
pin preimage still has to be identified with a particular `Program.base`;
the streaming check alone is not a kernel proof of that identification.
-/

namespace GordieHowe.Folding.V2SignedPrivateRawBridge

open GordieHowe GordieHowe.Folding.V2SignedPrivateCorners
open GordieHowe.Folding.V2SignedPrivateSourceEmbed
open GordieHowe.Folding.V2SignedBatchCodec
open GordieHowe.Folding.AggregateNativeRows
open GordieHowe.SPBCS
open GordieHowe.QROM

/-- One literal native source corner: three LE64 indices and 32 coefficient
bytes. The indices are Nats after lossless LE64 decoding. -/
structure RawCorner where
  equation : ℕ
  left : ℕ
  right : ℕ
  coefficient : Fin 32 → GordieHowe.QROM.Byte
  deriving DecidableEq

def RawCorner.typed (c : RawCorner) : Corner :=
  ⟨c.left, c.right, nativeCodec c.coefficient⟩

def RawCorner.ofTyped (equation : ℕ) (c : Corner) : RawCorner :=
  ⟨equation, c.left, c.right, nativeCodec.symm c.coefficient⟩

theorem RawCorner.typed_ofTyped (equation : ℕ) (c : Corner) :
    (RawCorner.ofTyped equation c).typed = c := by
  cases c
  simp [RawCorner.ofTyped, RawCorner.typed]

theorem RawCorner.ofTyped_typed (c : RawCorner) :
    RawCorner.ofTyped c.equation c.typed = c := by
  cases c
  simp [RawCorner.ofTyped, RawCorner.typed]

def typedRow (row : List RawCorner) : List Corner := row.map RawCorner.typed

/-- Row comparisons over raw slot numbers and exact 32-byte coefficients
transport without field arithmetic or a second interpretation of byte order. -/
theorem typedRow_eq_of_raw_eq {a b : List RawCorner} (h : a = b) :
    typedRow a = typedRow b := congrArg typedRow h

theorem typedRow_ofTyped (equation : ℕ) (row : List Corner) :
    typedRow (row.map (RawCorner.ofTyped equation)) = row := by
  simp [typedRow, List.map_map, Function.comp_def, RawCorner.typed_ofTyped]

/-- Exact raw ordered source row represented by the formal program. -/
def rawSourceRow {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (n : Fin e) : List RawCorner :=
  (nonzeroRow (sourceRow P (P.sourceEquation n))).map (RawCorner.ofTyped n.val)

theorem rawSourceRow_typed {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (n : Fin e) :
    typedRow (rawSourceRow P n) = nonzeroRow (sourceRow P (P.sourceEquation n)) :=
  typedRow_ofTyped _ _

/-- The specific bridge needed by the 112-row and SHA fragment certificates:
when the pin-preimage decoder produces the ordered raw source row, exact raw
equality with expected corners gives the typed row identity. -/
theorem sourceRow_eq_of_raw_match {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (n : Fin e)
    (expected : List RawCorner) (h : rawSourceRow P n = expected) :
    nonzeroRow (sourceRow P (P.sourceEquation n)) = typedRow expected := by
  rw [← rawSourceRow_typed P n, h]

theorem sourceRow_eval_of_raw_match {k e terms bits : ℕ}
    (P : Program GF2_256 k e terms bits) (n : Fin e)
    (expected : List RawCorner) (h : rawSourceRow P n = expected)
    (v : ℕ → GF2_256) :
    rowEval v (sourceRow P (P.sourceEquation n)) = rowEval v (typedRow expected) := by
  rw [← nonzeroRow_eval, sourceRow_eq_of_raw_match P n expected h]

end GordieHowe.Folding.V2SignedPrivateRawBridge
