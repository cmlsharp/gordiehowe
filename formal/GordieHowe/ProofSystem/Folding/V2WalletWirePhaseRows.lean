-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireOuterRows

@[expose] public section

/-! Constructive fixed 1296-byte signed phase-message parsing, including
all 128 bounded MAC quotients and 128 canonical Goldilocks carry residues. -/

namespace GordieHowe.Folding.V2WalletWirePhaseRows

open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireColumnRS
open GordieHowe.Folding.V2WalletWireOuterRows
open GordieHowe.Folding.V2WalletWirePublicRunReader
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.SPBCS

abbrev Byte := GordieHowe.QROM.Byte

structure QuotientRow where
  bytes : Fin 2 → Byte
  bounded : (bytes 0).val + 256 * (bytes 1).val < 13105

def quotientBytes (qs : List QuotientRow) : List Byte :=
  (qs.map (fun q => List.ofFn q.bytes)).flatten

theorem quotientBytes_length (qs : List QuotientRow) :
    (quotientBytes qs).length = 2 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      change (List.ofFn q.bytes ++ quotientBytes qs).length =
        2 * (qs.length + 1)
      simp [ih]
      omega

/-- The native bounded range decoder consumes all certified two-byte MAC
quotients. Each bound is the actual `Qbar=13105` strict test. -/
theorem readQuotients_of_rows (qs : List QuotientRow)
    (tail : List Byte) :
    readQuotients qs.length (quotientBytes qs ++ tail) = some tail := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      change readQuotients (qs.length + 1)
        ((List.ofFn q.bytes ++ quotientBytes qs) ++ tail) = some tail
      rw [List.append_assoc]
      have htake := Enc.takeFin_append q.bytes (quotientBytes qs ++ tail)
      rw [readQuotients, htake]
      simp [q.bounded, ih]

theorem shortRowsBytes_length {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : V2WalletWire.SubfieldReader K sb}
    (rows : List (ColumnRow FB SB true)) :
    (rowsBytes rows).length = sb * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      cases row with
      | short b x hb =>
          change (List.ofFn b ++ rowsBytes rows).length =
            sb * (rows.length + 1)
          simp [ih, Nat.mul_add]
          omega

def phaseBytes (h : GF2_128)
    (qs : List QuotientRow)
    (carry : List (ColumnRow Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2 true)) : List Byte :=
  (rawFieldArray Codec.FieldBytes.gf2_128 1).ser (fun _ => h) ++
    quotientBytes qs ++ rowsBytes carry

theorem phaseBytes_length (h : GF2_128)
    (qs : List QuotientRow)
    (carry : List (ColumnRow Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2 true))
    (hqs : qs.length = 128) (hc : carry.length = 128) :
    (phaseBytes h qs carry).length = 1296 := by
  simp [phaseBytes, V2WalletWirePublicRunReader.rawFieldArray_bytes,
    quotientBytes_length, shortRowsBytes_length, hqs, hc]

def phaseVector (h : GF2_128)
    (qs : List QuotientRow)
    (carry : List (ColumnRow Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2 true))
    (hqs : qs.length = 128) (hc : carry.length = 128) : Fin 1296 → Byte :=
  fun i => (phaseBytes h qs carry).get
    ⟨i.val, by rw [phaseBytes_length h qs carry hqs hc]; exact i.isLt⟩

theorem phaseVector_bytes (h : GF2_128)
    (qs : List QuotientRow)
    (carry : List (ColumnRow Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2 true))
    (hqs : qs.length = 128) (hc : carry.length = 128) :
    List.ofFn (phaseVector h qs carry hqs hc) = phaseBytes h qs carry := by
  exact WalletBlockRouting.reindex_get _ (phaseBytes_length h qs carry hqs hc)

/-- All three native phase-message transitions succeed on exactly the
certified 1296-byte tape. The H scalar uses its 16-byte codec; each MAC
quotient passes the strict 13105 bound; each carry uses the canonical
prime-subfield decoder. -/
theorem readPhaseMessages_of_rows (h : GF2_128)
    (qs : List QuotientRow)
    (carry : List (ColumnRow Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2 true))
    (hqs : qs.length = 128) (hc : carry.length = 128)
    (tail : List Byte) :
    readPhaseMessages (phaseBytes h qs carry ++ tail) = some tail := by
  have htake : Enc.takeFin 1296 (phaseBytes h qs carry ++ tail) =
      some (phaseVector h qs carry hqs hc, tail) := by
    rw [← phaseVector_bytes h qs carry hqs hc]
    exact Enc.takeFin_append _ _
  have hquot : readQuotients 128
      (quotientBytes qs ++ (rowsBytes carry ++ tail)) =
      some (rowsBytes carry ++ tail) := by
    simpa only [hqs] using
      readQuotients_of_rows qs (rowsBytes carry ++ tail)
  have hcarry : V2WalletWire.readElements
      Codec.FieldBytes.goldilocksExt2 V2WalletWireFields.goldilocks2 true
      128 (rowsBytes carry ++ tail) = some (rowsValues carry, tail) := by
    simpa only [hc] using readElements_of_rows
      Codec.FieldBytes.goldilocksExt2 V2WalletWireFields.goldilocks2
      true carry tail
  simp only [phaseBytes, List.append_assoc] at htake
  simp [readPhaseMessages, phaseBytes,
    (rawFieldArray Codec.FieldBytes.gf2_128 1).parse_ser,
    hquot, hcarry, List.append_assoc, htake]

structure PhaseCert where
  hScalar : GF2_128
  quotients : List QuotientRow
  carry : List (ColumnRow Codec.FieldBytes.goldilocksExt2
    V2WalletWireFields.goldilocks2 true)
  quotients_length : quotients.length = 128
  carry_length : carry.length = 128

def PhaseCert.bytes (c : PhaseCert) : List Byte :=
  phaseBytes c.hScalar c.quotients c.carry

theorem PhaseCert.length (c : PhaseCert) : c.bytes.length = 1296 :=
  phaseBytes_length c.hScalar c.quotients c.carry
    c.quotients_length c.carry_length

theorem PhaseCert.reader (c : PhaseCert) (tail : List Byte) :
    readPhaseMessages (c.bytes ++ tail) = some tail :=
  readPhaseMessages_of_rows c.hScalar c.quotients c.carry
    c.quotients_length c.carry_length tail

end GordieHowe.Folding.V2WalletWirePhaseRows
