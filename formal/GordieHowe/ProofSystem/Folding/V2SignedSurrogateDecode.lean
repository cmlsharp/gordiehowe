-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedSurrogate

@[expose] public section

/-! Local readRuns decoder value equality from actual copied packet bytes. -/

namespace GordieHowe.Folding.V2SignedSurrogateDecode

open GordieHowe.SPBCS
open GordieHowe.Folding.V2SignedSurrogate
open GordieHowe.Folding.V2WalletWirePublicLayout
open GordieHowe.Folding.V2WalletWirePublicControls
open GordieHowe.Folding.V2WalletWireSigned

abbrev Byte := GordieHowe.QROM.Byte

def width (short : Bool) : ℕ := if short then 2 else 16

/-- A local certificate extracted from one successful native full/short
`readElements` call. It pins the decoded value to the exact physical bytes
at a public packet offset. -/
structure PhysicalRow (packet : List Byte) (start : ℕ) (short : Bool) where
  row : V2WalletWireColumnRS.ColumnRow Codec.FieldBytes.gf2_128
    nativeBinaryReader short
  bound : start + width short ≤ packet.length
  source : row.bytes = List.ofFn (fun b : Fin (width short) =>
    packet[start + b.val]?.getD 0)

theorem PhysicalRow.value_eq_of_equal_source
    {packet packet' : List Byte} {start : ℕ} {short : Bool}
    (r : PhysicalRow packet start short)
    (r' : PhysicalRow packet' start short)
    (hsource : ∀ b : Fin (width short),
      packet[start + b.val]? = packet'[start + b.val]?) :
    r.row.value = r'.row.value := by
  apply V2SignedSurrogate.column_value_eq_of_bytes_eq
    Codec.FieldBytes.gf2_128 nativeBinaryReader r.row r'.row
  calc
    r.row.bytes = List.ofFn (fun b : Fin (width short) =>
        packet[start + b.val]?.getD 0) := r.source
    _ = List.ofFn (fun b : Fin (width short) =>
        packet'[start + b.val]?.getD 0) := by
          apply congrArg List.ofFn
          funext b
          exact congrArg (fun x : Option Byte => x.getD 0) (hsource b)
    _ = r'.row.bytes := r'.source.symm

/-- The public omission plan plus the native row decoder certificate gives
the same GF(2^128) value at every unselected physical row. -/
theorem value_eq_of_unselected
    (c : Controls) (hidden : ℕ) (hhidden : hidden ≤ 34)
    (original : List Byte) (start : ℕ) (short : Bool)
    (hrow : ∀ b : Fin (width short),
      UnselectedRowByte hidden (hRunStart c) false 0 c.hRuns (start + b.val))
    (r : PhysicalRow original start short)
    (r' : PhysicalRow (bytes c hidden original) start short) :
    r.row.value = r'.row.value := by
  apply PhysicalRow.value_eq_of_equal_source r r'
  intro b
  have hpos : start + b.val < original.length := by
    have := r.bound
    have := b.isLt
    omega
  have hpos' : start + b.val < (bytes c hidden original).length := by
    rw [bytes_length]
    exact hpos
  rw [List.getElem?_eq_getElem hpos, List.getElem?_eq_getElem hpos']
  exact congrArg some ((unselected_row_byte c hidden original (start + b.val)
    hhidden (hrow b) hpos).symm)

end GordieHowe.Folding.V2SignedSurrogateDecode
