-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256FlatDigest
public import Mathlib.Data.List.GetD
public import GordieHowe.ProofSystem.Folding.V2AuthenticatedOpening
public import GordieHowe.ProofSystem.Folding.SwitchFields
public import GordieHowe.SPBCS.Format.FieldCodecs

@[expose] public section

/-!
# Arbitrary signed H leaf SHA-256

The signed H leaf has one role byte, a 64-byte nonce, and 56 row values of
16 bytes each. The row input is a byte-level view of native little-endian
`GF2_128` field encodings. The generic flat SHA circuit supplies one finite
quadratic gate system for all 16 padded blocks, with source cells linked to
the leaf's committed bytes.
-/

namespace GordieHowe.Folding.AggregateNativeSHALeaf

open GordieHowe.QROM V2WalletHash V2SHA256FlatDigest V2SHA256GateCore
open scoped Classical

abbrev Nonce := Fin 64 → Byte
abbrev Rows := Fin 56 → Fin 16 → Byte

def columnBytes (rows : Rows) : List Byte :=
  List.ofFn (fun i : Fin (56*16) =>
    rows ⟨i.val/16, by have hi := i.isLt; omega⟩
      ⟨i.val%16, Nat.mod_lt _ (by decide)⟩)

theorem columnBytes_length (rows : Rows) : (columnBytes rows).length = 896 := by
  simp only [columnBytes, List.length_ofFn]

def rowsOfList (column : List Byte) : Rows :=
  fun row bit => column.getD (16*row.val+bit.val) 0

theorem columnBytes_rowsOfList (column : List Byte)
    (hlen : column.length = 896) :
    columnBytes (rowsOfList column) = column := by
  apply List.ext_getElem
  · simpa [columnBytes_length] using hlen.symm
  · intro i hleft hright
    simp only [columnBytes, List.getElem_ofFn]
    have hdiv : 16*(i/16)+i%16 = i := by omega
    change column.getD (16*(i/16)+i%16) 0 = column[i]
    rw [hdiv]
    exact List.getD_eq_getElem column 0 hright

def message (nonce : Nonce) (rows : Rows) : List Byte :=
  1 :: List.ofFn nonce ++ columnBytes rows

theorem message_length (nonce : Nonce) (rows : Rows) :
    (message nonce rows).length = 961 := by
  simp [message, columnBytes_length]

theorem oracle_leaf_digest {kS cap extra : ℕ} (hcap : 896 ≤ cap)
    (nonce : Nonce) (rows : Rows) :
    (V2WalletHash.oracle (kS := kS) (cap := cap) (extra := extra)
      (.leaf nonce (Bytes.ofList (L := cap) (columnBytes rows)))).digest =
        SHA256.digest (message nonce rows) := by
  change SHA256.digest (1 :: List.ofFn nonce ++
    (Bytes.ofList (L := cap) (columnBytes rows)).toList) = _
  rw [Bytes.toList_ofList]
  · rfl
  · simpa [columnBytes_length] using hcap

def padded (nonce : Nonce) (rows : Rows) : Array Byte :=
  (SHA256.pad (message nonce rows)).toArray

theorem padded_bytes (nonce : Nonce) (rows : Rows) :
    SHA256.pad (message nonce rows) =
      message nonce rows ++ [128] ++ List.replicate 54 0 ++
        [0, 0, 0, 0, 0, 0, 30, 8] := by
  simp [SHA256.pad, message_length]
  decide

theorem padded_length (nonce : Nonce) (rows : Rows) :
    (padded nonce rows).size = 1024 := by
  simp [padded, padded_bytes, message_length]

theorem block_count (nonce : Nonce) (rows : Rows) :
    (padded nonce rows).size / 64 = 16 := by
  simp [padded_length]

noncomputable def circuit (K : Type) [Field K]
    (nonce : Nonce) (rows : Rows) :
    QuadraticSystem K (LinkedCell (padded nonce rows)) :=
  linkedCircuit K (padded nonce rows)

noncomputable def honest {K : Type} [Field K]
    (nonce : Nonce) (rows : Rows) : LinkedCell (padded nonce rows) → K :=
  linkedHonest (padded nonce rows) (nativeBits (padded nonce rows))

theorem honest_holds {K : Type} [Field K]
    (nonce : Nonce) (rows : Rows) :
    (circuit K nonce rows).Holds (honest nonce rows) := by
  exact linkedCircuit_honest (padded nonce rows) _

theorem digest_bit {K : Type} [Field K]
    (nonce : Nonce) (rows : Rows)
    (a : LinkedCell (padded nonce rows) → K)
    (hc : (circuit K nonce rows).Holds a)
    (hsource : ∀ z : ByteCell (padded nonce rows),
      a (.inl z) = V2SHA256GateCore.boolVal
        (nativeBits (padded nonce rows) z))
    (i : Fin 32) (j : Fin 8) :
    a (.inr (gateCell (padded nonce rows)
      (V2SHA256OutputPacking.digestGate
        (symbolicState (padded nonce rows)) i j))) =
      V2SHA256GateCore.boolVal
        ((BitVec.ofNat 8 (SHA256.digest (message nonce rows) i).val).getLsbD j.val) := by
  exact linkedCircuit_sound_native_digest_bit (message nonce rows)
    a hc hsource i j

theorem raw_column_length {K : Type} [Field K] [DecidableEq K]
    (FB : GordieHowe.SPBCS.Codec.FieldBytes K 16)
    (values : Fin 56 → K) :
    ((V2ResponseReplay.rawFieldArray FB 56).ser values).length = 896 := by
  change ((GordieHowe.SPBCS.Codec.framed [] (56*16)).ser
    ((GordieHowe.SPBCS.Codec.chunks 56 16).symm
      (fun i => FB.toBytes (values i)))).length = 896
  rw [GordieHowe.SPBCS.Codec.length_ser_framed]
  decide

def signedRows {K : Type} [Field K] [DecidableEq K] {q : ℕ}
    (FB : GordieHowe.SPBCS.Codec.FieldBytes K 16)
    (rf : K × K) (sent : V2OpeningEquations.Entries K 53 q)
    (j : Fin q) : Rows :=
  rowsOfList ((V2ResponseReplay.rawFieldArray FB 56).ser
    (V2OpeningEquations.column rf sent j))

theorem signed_column_bytes {K : Type} [Field K] [DecidableEq K] {q : ℕ}
    (FB : GordieHowe.SPBCS.Codec.FieldBytes K 16)
    (rf : K × K) (sent : V2OpeningEquations.Entries K 53 q)
    (j : Fin q) :
    columnBytes (signedRows FB rf sent j) =
      (V2ResponseReplay.rawFieldArray FB 56).ser
        (V2OpeningEquations.column rf sent j) := by
  exact columnBytes_rowsOfList _ (raw_column_length FB _)

theorem signed_leaf_oracle_digest {K : Type} [Field K] [DecidableEq K]
    {q kS cap extra : ℕ} (hcap : 896 ≤ cap)
    (FB : GordieHowe.SPBCS.Codec.FieldBytes K 16)
    (nonce : Nonce) (rf : K × K)
    (sent : V2OpeningEquations.Entries K 53 q) (j : Fin q) :
    let leaf := V2AuthenticatedOpening.leaf (cap := cap)
      FB nonce rf sent j
    (V2WalletHash.oracle (kS := kS) (extra := extra)
      (.leaf leaf.salt leaf.column)).digest =
        SHA256.digest (message nonce (signedRows FB rf sent j)) := by
  dsimp only
  change SHA256.digest
    (1 :: List.ofFn nonce ++
      (V2AuthenticatedOpening.leaf (cap := cap)
        FB nonce rf sent j).column.toList) = _
  rw [V2AuthenticatedOpening.leaf_bytes FB nonce rf sent j (by
    simpa using hcap)]
  rw [← signed_column_bytes FB rf sent j]
  rfl

theorem signed_leaf_binary_digest_bit {q kS cap extra : ℕ}
    (hcap : 896 ≤ cap) (nonce : Nonce)
    (rf : GF2_128 × GF2_128)
    (sent : V2OpeningEquations.Entries GF2_128 53 q) (request : Fin q)
    (a : LinkedCell (padded nonce
      (signedRows GordieHowe.SPBCS.Codec.FieldBytes.gf2_128 rf sent request)) → GF2_256)
    (hc : (circuit GF2_256 nonce
      (signedRows GordieHowe.SPBCS.Codec.FieldBytes.gf2_128 rf sent request)).Holds a)
    (hsource : ∀ z : ByteCell (padded nonce
      (signedRows GordieHowe.SPBCS.Codec.FieldBytes.gf2_128 rf sent request)),
      a (.inl z) = V2SHA256GateCore.boolVal
        (nativeBits (padded nonce
          (signedRows GordieHowe.SPBCS.Codec.FieldBytes.gf2_128 rf sent request)) z))
    (i : Fin 32) (j : Fin 8) :
    let leaf := V2AuthenticatedOpening.leaf (cap := cap)
      GordieHowe.SPBCS.Codec.FieldBytes.gf2_128 nonce rf sent request
    a (.inr (gateCell (padded nonce
      (signedRows GordieHowe.SPBCS.Codec.FieldBytes.gf2_128 rf sent request))
      (V2SHA256OutputPacking.digestGate
        (symbolicState (padded nonce
          (signedRows GordieHowe.SPBCS.Codec.FieldBytes.gf2_128 rf sent request))) i j))) =
      V2SHA256GateCore.boolVal
        ((BitVec.ofNat 8
          ((V2WalletHash.oracle (kS := kS) (extra := extra)
            (.leaf leaf.salt leaf.column)).digest i).val).getLsbD j.val) := by
  dsimp only
  rw [signed_leaf_oracle_digest (kS := kS) (extra := extra)
    hcap GordieHowe.SPBCS.Codec.FieldBytes.gf2_128 nonce rf sent request]
  exact digest_bit nonce
    (signedRows GordieHowe.SPBCS.Codec.FieldBytes.gf2_128 rf sent request)
    a hc hsource i j

end GordieHowe.Folding.AggregateNativeSHALeaf
