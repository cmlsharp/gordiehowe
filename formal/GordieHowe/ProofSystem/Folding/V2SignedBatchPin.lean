-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedBatchPrefix
public import GordieHowe.ProofSystem.Folding.SwitchFields

@[expose] public section

/-!
# Polynomial-basis disclosure pin

`SignedWalletBatchDisclosure::pin_bytes` emits one GF(2^256) row per at most
32 disclosed bytes. Its constant is the little-endian polynomial-basis
literal. Its other terms use original packet bit cells at `1 + start + j`.
The cell bits are already Boolean in the wallet packet circuit. One row
therefore fixes every disclosed bit. The short final chunk is zero padded in
the field literal; packet bits outside that chunk do not appear in its row.
-/

namespace GordieHowe.Folding.V2SignedBatchPin

open GordieHowe.QROM

/-- Little-endian bit of a chunk, with zeros after its last physical byte. -/
def expectedBit (n : ℕ) (hn : n ≤ 32) (bytes : Fin n → Byte)
    (j : Fin 256) : Bool :=
  if h : j.val < 8 * n then
    (BitVec.ofFin (w := 8) (bytes ⟨j.val / 8, by omega⟩)).getLsbD (j.val % 8)
  else false

theorem expectedBit_at (n : ℕ) (hn : n ≤ 32) (bytes : Fin n → Byte)
    (i : Fin n) (j : Fin 8) :
    expectedBit n hn bytes ⟨8 * i.val + j.val, by omega⟩ =
      (BitVec.ofFin (w := 8) (bytes i)).getLsbD j.val := by
  have hlt : 8 * i.val + j.val < 8 * n := by
    have := i.isLt
    have := j.isLt
    omega
  have hdiv : (8 * i.val + j.val) / 8 = i.val := by
    have := j.isLt
    omega
  have hmod : (8 * i.val + j.val) % 8 = j.val := by
    have := j.isLt
    omega
  simp only [expectedBit, dif_pos hlt, hdiv, hmod]

theorem expectedBit_injective (n : ℕ) (hn : n ≤ 32)
    (bytes bytes' : Fin n → Byte)
    (h : expectedBit n hn bytes = expectedBit n hn bytes') :
    bytes = bytes' := by
  funext i
  have hb : BitVec.ofFin (w := 8) (bytes i) =
      BitVec.ofFin (w := 8) (bytes' i) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let k : Fin 8 := ⟨j, hj⟩
    have he := congrFun h (⟨8 * i.val + k.val, by omega⟩ : Fin 256)
    simpa only [expectedBit_at] using he
  exact congrArg BitVec.toFin hb

/-- The GF(2^256) polynomial-basis literal for the documented native byte
order. Every byte contributes eight coefficients, least significant bit first.
The separate four-limb codec checks the field byte round trip. -/
def literal (n : ℕ) (hn : n ≤ 32) (bytes : Fin n → Byte) : GF2_256 :=
  ∑ j : Fin 256, if expectedBit n hn bytes j then gf2_256E j else 0

theorem literal_unpack (n : ℕ) (hn : n ≤ 32) (bytes : Fin n → Byte) :
    gf2_256Unpack (literal n hn bytes) = expectedBit n hn bytes := by
  apply gf2_256_pack_injective
  exact gf2_256_pack_unpack (literal n hn bytes)

/-- The exact packet cell address used by `pin_bytes`: the first source bit
has index `1 + start`, then each bit is read consecutively. -/
def sourceBit (packetBit : ℕ → Bool) (start : ℕ) (j : Fin 256) : Bool :=
  packetBit (1 + start + j.val)

def paddedSourceBit (n : ℕ) (packetBit : ℕ → Bool)
    (start : ℕ) (j : Fin 256) : Bool :=
  if j.val < 8 * n then sourceBit packetBit start j else false

/-- One native binary affine row, after its Boolean packet cells have been
interpreted as field elements. Characteristic two makes its constant plus
source terms vanish exactly when the two packed values agree. -/
def row (n : ℕ) (hn : n ≤ 32) (bytes : Fin n → Byte)
    (packetBit : ℕ → Bool) (start : ℕ) : GF2_256 :=
  literal n hn bytes +
    ∑ j : Fin 256, if paddedSourceBit n packetBit start j then gf2_256E j else 0

theorem row_zero_iff (n : ℕ) (hn : n ≤ 32) (bytes : Fin n → Byte)
    (packetBit : ℕ → Bool) (start : ℕ) :
    row n hn bytes packetBit start = 0 ↔
      ∀ j : Fin 256,
        j.val < 8 * n →
          packetBit (1 + start + j.val) = expectedBit n hn bytes j := by
  unfold row literal
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
  constructor
  · intro h j hj
    have heq := congrFun (gf2_256_pack_injective _ _ h.symm) j
    simpa [paddedSourceBit, sourceBit, hj] using heq
  · intro h
    have heq : paddedSourceBit n packetBit start =
        expectedBit n hn bytes := by
      funext j
      by_cases hj : j.val < 8 * n
      · simpa [paddedSourceBit, sourceBit, hj] using h j hj
      · simp [paddedSourceBit, expectedBit, hj]
    rw [heq]

/-- Physical packet bit source for a disclosed chunk. This is exactly the
`1 + start + 8*i + j` address emitted by C++ `pin_bytes`. -/
def PacketAt (n : ℕ) (packetBit : ℕ → Bool) (start : ℕ)
    (physical : Fin n → Byte) : Prop :=
  ∀ (i : Fin n) (j : Fin 8),
    packetBit (1 + start + 8 * i.val + j.val) =
      (BitVec.ofFin (w := 8) (physical i)).getLsbD j.val

theorem row_zero_iff_physical_bytes (n : ℕ) (hn : n ≤ 32)
    (disclosed physical : Fin n → Byte)
    (packetBit : ℕ → Bool) (start : ℕ)
    (hpacket : PacketAt n packetBit start physical) :
    row n hn disclosed packetBit start = 0 ↔ disclosed = physical := by
  constructor
  · intro hrow
    apply expectedBit_injective n hn
    funext j
    by_cases hj : j.val < 8 * n
    · have hdiv : j.val / 8 < n := by omega
      have hmod : j.val % 8 < 8 := Nat.mod_lt _ (by omega)
      let i : Fin n := ⟨j.val / 8, hdiv⟩
      let k : Fin 8 := ⟨j.val % 8, hmod⟩
      have hindex : 8 * i.val + k.val = j.val := by
        dsimp [i, k]
        omega
      have hfin : (⟨8 * i.val + k.val, by omega⟩ : Fin 256) = j :=
        Fin.ext hindex
      have hpin := (row_zero_iff n hn disclosed packetBit start).mp hrow j hj
      rw [← hfin] at hpin ⊢
      rw [expectedBit_at n hn disclosed i k,
        expectedBit_at n hn physical i k]
      have hs : packetBit (1 + start + 8 * i.val + k.val) =
          (BitVec.ofFin (w := 8) (disclosed i)).getLsbD k.val := by
        simpa only [Nat.add_assoc, expectedBit_at] using hpin
      exact hs.symm.trans (hpacket i k)
    · simp [expectedBit, hj]
  · intro heq
    subst disclosed
    apply (row_zero_iff n hn physical packetBit start).mpr
    intro j hj
    have hdiv : j.val / 8 < n := by omega
    have hmod : j.val % 8 < 8 := Nat.mod_lt _ (by omega)
    let i : Fin n := ⟨j.val / 8, hdiv⟩
    let k : Fin 8 := ⟨j.val % 8, hmod⟩
    have hindex : 8 * i.val + k.val = j.val := by
      dsimp [i, k]
      omega
    have hfin : (⟨8 * i.val + k.val, by omega⟩ : Fin 256) = j :=
      Fin.ext hindex
    rw [← hfin, expectedBit_at n hn physical i k]
    simpa only [Nat.add_assoc] using hpacket i k

/-- Chunk geometry of the native loop `i += 32`, including its short last
chunk. The packet start and byte index both advance by 32 per iteration. -/
def chunkCount (n : ℕ) : ℕ := (n + 31) / 32
def chunkSize (n c : ℕ) : ℕ := min 32 (n - 32 * c)

def chunkBytes (n : ℕ) (v : Fin n → Byte)
    (c : Fin (chunkCount n)) : Fin (chunkSize n c.val) → Byte :=
  fun i => v ⟨32 * c.val + i.val, by
    have hc := c.isLt
    have hi := i.isLt
    simp only [chunkCount, chunkSize] at hc hi
    omega⟩

def ChunksPinned (n : ℕ) (disclosed physical : Fin n → Byte)
    (packetBit : ℕ → Bool) (start : ℕ) : Prop :=
  ∀ c : Fin (chunkCount n),
    row (chunkSize n c.val) (Nat.min_le_left _ _)
      (chunkBytes n disclosed c) packetBit (start + 8 * 32 * c.val) = 0 ∧
    PacketAt (chunkSize n c.val) packetBit (start + 8 * 32 * c.val)
      (chunkBytes n physical c)

theorem chunks_pinned_bytes (n : ℕ) (disclosed physical : Fin n → Byte)
    (packetBit : ℕ → Bool) (start : ℕ)
    (h : ChunksPinned n disclosed physical packetBit start) :
    disclosed = physical := by
  funext i
  have hc : i.val / 32 < chunkCount n := by
    have hi := i.isLt
    simp only [chunkCount]
    omega
  let c : Fin (chunkCount n) := ⟨i.val / 32, hc⟩
  have hj : i.val % 32 < chunkSize n c.val := by
    have hi := i.isLt
    simp only [chunkSize]
    dsimp [c]
    omega
  let j : Fin (chunkSize n c.val) := ⟨i.val % 32, hj⟩
  have hchunk := (row_zero_iff_physical_bytes
    (chunkSize n c.val) (Nat.min_le_left _ _)
    (chunkBytes n disclosed c) (chunkBytes n physical c)
    packetBit (start + 8 * 32 * c.val) (h c).2).mp (h c).1
  have he := congrFun hchunk j
  have hindex : 32 * c.val + j.val = i.val := by
    dsimp [c, j]
    omega
  simpa only [chunkBytes, hindex] using he

theorem short_chunk_padding (n : ℕ) (packetBit : ℕ → Bool) (start : ℕ)
    (j : Fin 256) (hj : 8 * n ≤ j.val) :
    paddedSourceBit n packetBit start j = false := by
  simp [paddedSourceBit, Nat.not_lt.mpr hj]

end GordieHowe.Folding.V2SignedBatchPin
