-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivateLeaf
public import GordieHowe.ProofSystem.Folding.V2WalletWireColumnRS
public import GordieHowe.ProofSystem.Folding.SwitchFields

@[expose] public section

/-!
# GF(2^256) gates around the compact binary wallet leaf

The native block writes 128 Boolean bits for each field word, binds their
polynomial-basis sum in GF(2^256), checks the short/full Frobenius tag, and
computes the two affine correction rows in the same larger field.
-/

namespace GordieHowe.Folding.V2SignedPrivateOuter

open GordieHowe GordieHowe.SPBCS
open V2SignedPrivateLeaf V2OpeningPrivateLeaf
open V2OpeningEquations
open SwitchFields V2WalletWireColumnRS

abbrev Bits := Fin 128 → Bool
abbrev Inner := GF2_128
abbrev Outer := GF2_256

def booleanValue (b : Bool) : Outer := if b then 1 else 0

def readBoolean (x : Outer) : Bool := decide (x = 1)

/-- The native `slot*slot + slot` row makes a GF(2^256) bit cell an
ordinary Boolean, for both the 512 nonce cells and 56×128 word cells. -/
theorem boolean_gate_sound (x : Outer) (h : x * (x - 1) = 0) :
    x = booleanValue (readBoolean x) := by
  rcases mul_eq_zero.mp h with hz | ho
  · simp [booleanValue, readBoolean, hz]
  · have hx : x = 1 := sub_eq_zero.mp ho
    simp [booleanValue, readBoolean, hx]

theorem boolean_gate_complete (b : Bool) :
    booleanValue b * (booleanValue b - 1) = 0 := by
  cases b <;> simp [booleanValue]

/-- Native little-endian polynomial basis, with bit 0 first. -/
def decodeBits (bits : Bits) : Inner :=
  ∑ i : Fin 128, if bits i then gf2_128E i else 0

def nativeBits (x : Inner) : Bits := gf2_128Unpack x

theorem decode_nativeBits (x : Inner) : decodeBits (nativeBits x) = x :=
  gf2_128_pack_unpack x

theorem decodeBits_injective : Function.Injective decodeBits := by
  intro a b h
  exact gf2_128_pack_injective a b h

noncomputable def liftBits (bits : Bits) : Outer :=
  ∑ i : Fin 128, if bits i then binaryEmbedding (gf2_128E i) else 0

theorem liftBits_eq (bits : Bits) :
    liftBits bits = binaryEmbedding (decodeBits bits) := by
  simp only [liftBits, decodeBits, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- `wallet_word_basis` evaluates each one-bit inner word at the pinned
four-limb C++ root, so its full-width entry `i` is exactly this power. -/
theorem lifted_basis_native (i : Fin 128) :
    binaryEmbedding (gf2_128E i) = binaryRoot ^ i.val := by
  simp [gf2_128E, map_pow, binaryEmbedding_generator]

theorem liftBits_native_powers (bits : Bits) :
    liftBits bits =
      ∑ i : Fin 128, if bits i then binaryRoot ^ i.val else 0 := by
  simp only [liftBits, lifted_basis_native]

/-- The `bind_wallet_word` row determines both the inner field value and
all 128 canonical SHA input bits from the same outer cell. -/
theorem word_gate_iff (bits : Bits) (cell : Outer) (x : Inner) :
    cell = liftBits bits ∧ cell = binaryEmbedding x ↔
      cell = binaryEmbedding x ∧ bits = nativeBits x := by
  constructor
  · rintro ⟨hcell, hx⟩
    have hvalue : x = decodeBits bits :=
      binaryEmbedding_injective (hx.symm.trans (hcell.trans (liftBits_eq bits)))
    refine ⟨hx, ?_⟩
    apply decodeBits_injective
    rw [← hvalue, decode_nativeBits]
  · rintro ⟨hcell, hbits⟩
    refine ⟨?_, hcell⟩
    rw [hbits, liftBits_eq, decode_nativeBits]
    exact hcell

/-- The exact C++ difference `x^(2^16)-x` after the pinned embedding. -/
def outerDelta (x : Outer) : Outer := x ^ (2^16) - x

/-- The native Frobenius row uses one precomputed coefficient for each of
the same 128 SHA word bits, with no separate field-word witness. -/
theorem outerDelta_liftBits (bits : Bits) :
    outerDelta (liftBits bits) =
      ∑ i : Fin 128,
        if bits i then outerDelta (binaryRoot ^ i.val) else 0 := by
  unfold outerDelta
  rw [liftBits_native_powers, sum_pow_char_pow]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : bits i <;> simp [hi, outerDelta]

theorem outerDelta_embed (x : Inner) :
    outerDelta (binaryEmbedding x) =
      binaryEmbedding (hRawDelta x) := by
  simp only [outerDelta, hRawDelta_eq, map_sub, map_pow]

/-- The short gate is zero exactly for the native canonical short decoder. -/
theorem short_gate_iff (x : Inner) :
    outerDelta (binaryEmbedding x) = 0 ↔
      V2WalletWireSigned.nativeBinaryReader.contains x = true := by
  rw [outerDelta_embed]
  constructor
  · intro h
    have hh : hRawDelta x = 0 :=
      binaryEmbedding_injective (h.trans (map_zero binaryEmbedding).symm)
    rw [hRawDelta_eq, sub_eq_zero] at hh
    exact (h_short_fixed x).mpr hh
  · intro h
    have hh := (h_short_fixed x).mp h
    rw [hRawDelta_eq, hh, sub_self, map_zero]

/-- The inverse gate on a full word excludes the short subfield. Conversely
every canonically full value has a suitable inverse witness. -/
theorem full_gate_iff (x : Inner) :
    (∃ inverse : Outer,
      1 + outerDelta (binaryEmbedding x) * inverse = 0) ↔
      V2WalletWireSigned.nativeBinaryReader.contains x = false := by
  constructor
  · rintro ⟨inverse, hgate⟩
    have hnonzero : outerDelta (binaryEmbedding x) ≠ 0 := by
      intro hz
      simp [hz] at hgate
    have hinner : hRawDelta x ≠ 0 := by
      intro hz
      apply hnonzero
      rw [outerDelta_embed, hz, map_zero]
    apply (h_full_raw_inverse x).mpr
    exact ⟨(hRawDelta x)⁻¹, mul_inv_cancel₀ hinner⟩
  · intro h
    obtain ⟨t, ht⟩ := (h_full_raw_inverse x).mp h
    refine ⟨binaryEmbedding t, ?_⟩
    rw [outerDelta_embed, ← map_mul, ht, map_one]
    exact CharTwo.add_self_eq_zero 1

/-- The C++ 54-word affine combination is the embedding of the native
inner-field combination, because the pinned lift preserves sums/products. -/
noncomputable def liftedWeighted (a words : Fin 54 → Inner) : Outer :=
  ∑ i, binaryEmbedding (a i) * binaryEmbedding (words i)

theorem liftedWeighted_eq (a words : Fin 54 → Inner) :
    liftedWeighted a words = binaryEmbedding (weighted a words) := by
  simp only [liftedWeighted, weighted, map_sum, map_mul]

/-- The two actual outer-field affine gate outputs, in C++ term order. -/
noncomputable def LiftedRows (base : Inner × Inner)
    (a beta : Fin 54 → Inner) (betaR : Inner)
    (placeholderWords words : Fin 54 → Inner) (R fstar : Inner) : Prop :=
  binaryEmbedding R + liftedWeighted a words +
    binaryEmbedding base.1 + liftedWeighted a placeholderWords = 0 ∧
  binaryEmbedding fstar + binaryEmbedding betaR * binaryEmbedding R +
    liftedWeighted beta words + binaryEmbedding base.2 +
    binaryEmbedding betaR * binaryEmbedding base.1 +
    liftedWeighted beta placeholderWords = 0

private theorem add_eq_zero_iff_eq (x y : Inner) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have hh := eq_sub_of_add_eq h
    simpa only [zero_sub, CharTwo.neg_eq] using hh
  · intro h
    rw [h]
    exact CharTwo.add_self_eq_zero y

theorem liftedRows_iff (base : Inner × Inner)
    (a beta : Fin 54 → Inner) (betaR : Inner)
    (placeholderWords words : Fin 54 → Inner) (R fstar : Inner) :
    LiftedRows base a beta betaR placeholderWords words R fstar ↔
      Rows base a beta betaR placeholderWords words R fstar := by
  have hzero (x : Inner) : binaryEmbedding x = 0 ↔ x = 0 :=
    map_eq_zero_iff binaryEmbedding binaryEmbedding_injective
  simp only [LiftedRows, Rows, liftedWeighted_eq, ← map_mul, ← map_add]
  rw [hzero, hzero]
  have hr := add_eq_zero_iff_eq
    (R + weighted a words) (base.1 + weighted a placeholderWords)
  have hf := add_eq_zero_iff_eq
    (fstar + betaR * R + weighted beta words)
    (base.2 + betaR * base.1 + weighted beta placeholderWords)
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply hr.mp
      convert h₁ using 1 <;> ring
    · apply hf.mp
      convert h₂ using 1 <;> ring
  · rintro ⟨h₁, h₂⟩
    constructor
    · convert hr.mpr h₁ using 1 <;> ring
    · convert hf.mpr h₂ using 1 <;> ring

/-- The 56 word slots entering `SignedWalletHLeaves::bind_leaf`: fstar,
R, R', and 53 sent rows. Every slot is tied to exactly 128 Boolean bits. -/
abbrev PayloadBits := Fin 56 → Bits
abbrev PayloadCells := Fin 56 → Outer

def payloadValue (bits : PayloadBits) (i : Fin 56) : Inner :=
  decodeBits (bits i)

def privateWords (bits : PayloadBits) : Words :=
  fun i => payloadValue bits i.succ.succ

def WordBinds (bits : PayloadBits) (cells : PayloadCells) : Prop :=
  ∀ i, cells i = liftBits (bits i)

theorem wordBinds_embed (bits : PayloadBits) (cells : PayloadCells)
    (h : WordBinds bits cells) (i : Fin 56) :
    cells i = binaryEmbedding (payloadValue bits i) := by
  rw [h i, liftBits_eq]
  rfl

theorem payload_bits_canonical (bits : PayloadBits) (i : Fin 56) :
    bits i = nativeBits (payloadValue bits i) := by
  apply decodeBits_injective
  rw [decode_nativeBits]
  rfl

/-- The exact 16-byte little-endian bit order consumed by the source SHA
leaf gadget, for every one of the 56 bound field words. -/
theorem payload_native_byte_bit (bits : PayloadBits) (i : Fin 56)
    (byte : Fin 16) (bit : Fin 8) :
    bits i (V2ResponseCells.gf128ByteBitEquiv (byte, bit)) =
      (Codec.FieldBytes.gf2_128.toBytes (payloadValue bits i) byte).val.testBit
        bit.val := by
  have hb := congrFun (payload_bits_canonical bits i)
    (V2ResponseCells.gf128ByteBitEquiv (byte, bit))
  exact hb.trans (V2ResponseCells.gf128_native_bit_order
    (payloadValue bits i) byte bit).symm

noncomputable def weightedCells (a : Fin 54 → Inner)
    (cells : PayloadCells) : Outer :=
  ∑ i, binaryEmbedding (a i) * cells i.succ.succ

theorem weightedCells_eq (a : Fin 54 → Inner)
    (bits : PayloadBits) (cells : PayloadCells)
    (h : WordBinds bits cells) :
    weightedCells a cells = liftedWeighted a (privateWords bits) := by
  unfold weightedCells liftedWeighted
  apply Finset.sum_congr rfl
  intro i _
  rw [wordBinds_embed bits cells h i.succ.succ]
  rfl

/-- Exactly the two field equations assembled by `bind_one`, plus the 56
field-to-Boolean word bindings used by the SHA leaf circuit. -/
noncomputable def PayloadGates (base : Inner × Inner)
    (a beta : Fin 54 → Inner) (betaR : Inner)
    (placeholder : Fin 54 → Inner)
    (bits : PayloadBits) (cells : PayloadCells) : Prop :=
  WordBinds bits cells ∧
  cells 1 + weightedCells a cells +
    binaryEmbedding base.1 + liftedWeighted a placeholder = 0 ∧
  cells 0 + binaryEmbedding betaR * cells 1 +
    weightedCells beta cells + binaryEmbedding base.2 +
    binaryEmbedding betaR * binaryEmbedding base.1 +
    liftedWeighted beta placeholder = 0

theorem payloadGates_iff_rows (base : Inner × Inner)
    (a beta : Fin 54 → Inner) (betaR : Inner)
    (placeholder : Fin 54 → Inner)
    (bits : PayloadBits) (cells : PayloadCells) :
    PayloadGates base a beta betaR placeholder bits cells ↔
      WordBinds bits cells ∧
      Rows base a beta betaR placeholder (privateWords bits)
        (payloadValue bits 1) (payloadValue bits 0) := by
  constructor
  · rintro ⟨hbind, hr, hf⟩
    refine ⟨hbind, (liftedRows_iff base a beta betaR placeholder
      (privateWords bits) (payloadValue bits 1) (payloadValue bits 0)).mp ?_⟩
    constructor
    · simpa only [LiftedRows, ← wordBinds_embed bits cells hbind 1,
        weightedCells_eq a bits cells hbind] using hr
    · simpa only [LiftedRows, ← wordBinds_embed bits cells hbind 0,
        ← wordBinds_embed bits cells hbind 1,
        weightedCells_eq beta bits cells hbind] using hf
  · rintro ⟨hbind, hrows⟩
    have hlift := (liftedRows_iff base a beta betaR placeholder
      (privateWords bits) (payloadValue bits 1) (payloadValue bits 0)).mpr hrows
    refine ⟨hbind, ?_, ?_⟩
    · simpa only [LiftedRows, ← wordBinds_embed bits cells hbind 1,
        weightedCells_eq a bits cells hbind] using hlift.1
    · simpa only [LiftedRows, ← wordBinds_embed bits cells hbind 0,
        ← wordBinds_embed bits cells hbind 1,
        weightedCells_eq beta bits cells hbind] using hlift.2

/-- Fixed source tags tell the local circuit which sent words are short.
The first two reconstructed words are always full 16-byte encodings. -/
def CanonicalGates (short : Fin 54 → Bool)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → Outer) : Prop :=
  ∀ i, if short i then outerDelta (cells i.succ.succ) = 0
    else 1 + outerDelta (cells i.succ.succ) * inverse i = 0

theorem canonicalGates_sound (short : Fin 54 → Bool)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → Outer)
    (hbind : WordBinds bits cells)
    (hcanon : CanonicalGates short bits cells inverse) (i : Fin 54) :
    V2WalletWireSigned.nativeBinaryReader.contains (privateWords bits i) =
      short i := by
  have hcell := wordBinds_embed bits cells hbind i.succ.succ
  by_cases hi : short i = true
  · have hg := hcanon i
    simp only [CanonicalGates, hi, ↓reduceIte] at hg
    rw [hi]
    exact (short_gate_iff (privateWords bits i)).mp (hcell ▸ hg)
  · have hf : short i = false := Bool.eq_false_iff.mpr hi
    have hg := hcanon i
    simp only [CanonicalGates, hf, ↓reduceIte] at hg
    rw [hf]
    apply (full_gate_iff (privateWords bits i)).mp
    exact ⟨inverse i, hcell ▸ hg⟩

theorem canonicalGates_complete (short : Fin 54 → Bool)
    (bits : PayloadBits) (cells : PayloadCells)
    (hbind : WordBinds bits cells)
    (hshape : ∀ i : Fin 54,
      V2WalletWireSigned.nativeBinaryReader.contains (privateWords bits i) =
        short i) :
    ∃ inverse : Fin 54 → Outer, CanonicalGates short bits cells inverse := by
  classical
  have hfull (i : Fin 54) (hi : short i = false) :
      ∃ t : Outer, 1 + outerDelta (cells i.succ.succ) * t = 0 := by
    rw [wordBinds_embed bits cells hbind i.succ.succ]
    exact (full_gate_iff (privateWords bits i)).mpr ((hshape i).trans hi)
  let inverse : Fin 54 → Outer := fun i =>
    if hi : short i = false then Classical.choose (hfull i hi) else 0
  refine ⟨inverse, ?_⟩
  intro i
  by_cases hi : short i = true
  · simp only [CanonicalGates, hi, ↓reduceIte]
    rw [wordBinds_embed bits cells hbind i.succ.succ]
    exact (short_gate_iff (privateWords bits i)).mpr ((hshape i).trans hi)
  · have hf : short i = false := Bool.eq_false_iff.mpr hi
    simp only [CanonicalGates, hf, ↓reduceIte, inverse]
    exact Classical.choose_spec (hfull i hf)

/-- The physical packet-to-private-word adapter. The sibling's strict run
decoder can discharge this from the selected canonical full/short row bytes. -/
def PacketWordBits (I : V2SignedSolvePart.HInput) (j : Fin 34)
    (bits : PayloadBits) : Prop :=
  ∃ sent : Sent, V2AuthenticatedOpening.sentRows (q := 34) 53
      I.packet.columns = some sent ∧
    ∀ i : Fin 54, bits i.succ.succ = nativeBits (sourceWords sent j i)

/-- The 512 private nonce bits, in source byte order and little bit order. -/
def packetNonceBits (I : V2SignedSolvePart.HInput) (j : Fin 34)
    (z : Fin 512) : Bool :=
  (BitVec.ofFin (w := 8)
    (((GordieHowe.SPBCS.Codec.chunks 34 64 I.packet.nonces) j)
      ⟨z.val / 8, by omega⟩)).getLsbD (z.val % 8)

set_option maxRecDepth 4096 in
/-- Accepted outer-field rows and canonical word gates extract the same
complete native H leaf input as the strict packet parser. `hwordBits` and
`hnonce` are the physical omitted-byte copy equations; all field arithmetic,
Frobenius guards, 128-bit word packing and row correction are proved here. -/
theorem packet_gates_extract_input
    (I : V2SignedSolvePart.HInput) (placeholder : Sent)
    (eExt hExt : Fin 9795 → Inner) (j : Fin 34)
    (base : Inner × Inner)
    (hbase : base = V2OpeningEquations.reconstruct V2WalletGrids.hGrid
      I.packet.responses I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      placeholder I.ix eExt hExt j)
    (short : Fin 54 → Bool)
    (bits : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → Outer) (nonceBits : Fin 512 → Bool)
    (hgate : PayloadGates base
      (rowCoefficients I.challenges
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
      (batchCoefficients I.prior.batch
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (batchRow I.prior.batch.r
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (sourceWords placeholder j) bits cells)
    (hcanon : CanonicalGates short bits cells inverse)
    (hwordBits : PacketWordBits I j bits)
    (hnonce : nonceBits = packetNonceBits I j) :
    ∃ sent : Sent,
      V2AuthenticatedOpening.sentRows (q := 34) 53 I.packet.columns = some sent ∧
      inputBytes ((GordieHowe.SPBCS.Codec.chunks 34 64 I.packet.nonces) j)
        (payloadValue bits 1, payloadValue bits 0)
        (V2OpeningPrivateLeaf.privateEntries placeholder j (privateWords bits)) j =
      inputBytes ((GordieHowe.SPBCS.Codec.chunks 34 64 I.packet.nonces) j)
        (V2OpeningEquations.reconstruct V2WalletGrids.hGrid
          I.packet.responses I.challenges I.prior.batch
          (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
          sent I.ix eExt hExt j) sent j ∧
      (∀ i : Fin 54,
        V2WalletWireSigned.nativeBinaryReader.contains (privateWords bits i) = short i) ∧
      nonceBits = packetNonceBits I j := by
  obtain ⟨sent, hsent, hbits⟩ := hwordBits
  have hwords : privateWords bits = sourceWords sent j := by
    funext i
    have hb := hbits i
    change decodeBits (bits i.succ.succ) = sourceWords sent j i
    rw [hb, decode_nativeBits]
  have hrows := (payloadGates_iff_rows base _ _ _ _ bits cells).mp hgate
  refine ⟨sent, hsent, ?_, ?_, hnonce⟩
  · exact V2SignedPrivateLeaf.packet_accepted_input I sent placeholder hsent
      eExt hExt j base hbase (privateWords bits) hwords
      (payloadValue bits 1) (payloadValue bits 0) hrows.2
  · intro i
    exact canonicalGates_sound short bits cells inverse hrows.1 hcanon i

/-- Honest native field values choose the exact 56 canonical byte-bit words
used by the quadratic SHA input, in C++ slot order. -/
def honestPayloadBits (R fstar : Inner) (words : Words) : PayloadBits :=
  Fin.cons (nativeBits fstar)
    (Fin.cons (nativeBits R) (fun i => nativeBits (words i)))

theorem honestPayloadValue (R fstar : Inner) (words : Words) :
    payloadValue (honestPayloadBits R fstar words) 0 = fstar ∧
    payloadValue (honestPayloadBits R fstar words) 1 = R ∧
    privateWords (honestPayloadBits R fstar words) = words := by
  refine ⟨by simp [payloadValue, honestPayloadBits, decode_nativeBits],
    by simp [payloadValue, honestPayloadBits, decode_nativeBits], ?_⟩
  funext i
  simp [privateWords, payloadValue, honestPayloadBits, decode_nativeBits]

/-- Conversely, any true native pair and canonically tagged private column
has a complete local GF(2^256) witness: word cells, two affine rows and all
full-word inverse witnesses. -/
theorem payload_gates_complete
    (base : Inner × Inner) (a beta : Fin 54 → Inner) (betaR : Inner)
    (placeholder words : Words) (R fstar : Inner)
    (hrows : Rows base a beta betaR placeholder words R fstar)
    (short : Fin 54 → Bool)
    (hshape : ∀ i : Fin 54,
      V2WalletWireSigned.nativeBinaryReader.contains (words i) = short i) :
    ∃ cells : PayloadCells, ∃ inverse : Fin 54 → Outer,
      PayloadGates base a beta betaR placeholder
        (honestPayloadBits R fstar words) cells ∧
      CanonicalGates short (honestPayloadBits R fstar words) cells inverse := by
  let bits := honestPayloadBits R fstar words
  let cells : PayloadCells := fun i => liftBits (bits i)
  have hbind : WordBinds bits cells := by intro i; rfl
  obtain ⟨hf, hR, hw⟩ := honestPayloadValue R fstar words
  have hrows' : Rows base a beta betaR placeholder (privateWords bits)
      (payloadValue bits 1) (payloadValue bits 0) := by
    simpa only [bits, hw, hR, hf] using hrows
  have hgate := (payloadGates_iff_rows base a beta betaR placeholder
    bits cells).mpr ⟨hbind, hrows'⟩
  have hshape' : ∀ i : Fin 54,
      V2WalletWireSigned.nativeBinaryReader.contains (privateWords bits i) =
        short i := by
    intro i
    rw [hw]
    exact hshape i
  obtain ⟨inverse, hcanon⟩ := canonicalGates_complete short bits cells hbind hshape'
  exact ⟨cells, inverse, hgate, hcanon⟩

/-- Completeness for an honest parsed signed H column. The public baseline
and coefficients are fixed; only the selected 54 words and nonce bits are
private. Every full-word inverse is constructed from its canonical tag. -/
theorem packet_gates_complete
    (I : V2SignedSolvePart.HInput) (placeholder actual : Sent)
    (hsent : V2AuthenticatedOpening.sentRows (q := 34) 53
      I.packet.columns = some actual)
    (eExt hExt : Fin 9795 → Inner) (j : Fin 34)
    (base : Inner × Inner)
    (hbase : base = V2OpeningEquations.reconstruct V2WalletGrids.hGrid
      I.packet.responses I.challenges I.prior.batch
      (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
      placeholder I.ix eExt hExt j)
    (short : Fin 54 → Bool)
    (hshape : ∀ i : Fin 54,
      V2WalletWireSigned.nativeBinaryReader.contains
        (sourceWords actual j i) = short i) :
    ∃ bits : PayloadBits, ∃ cells : PayloadCells,
      ∃ inverse : Fin 54 → Outer,
      PayloadGates base
        (rowCoefficients I.challenges
          (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
        (batchCoefficients I.prior.batch
          (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
        (batchRow I.prior.batch.r
          (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
        (sourceWords placeholder j) bits cells ∧
      CanonicalGates short bits cells inverse ∧
      PacketWordBits I j bits := by
  let rf := V2OpeningEquations.reconstruct V2WalletGrids.hGrid
    I.packet.responses I.challenges I.prior.batch
    (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z)))
    actual I.ix eExt hExt j
  let words := sourceWords actual j
  let bits := honestPayloadBits rf.1 rf.2 words
  have hrows : Rows base
      (rowCoefficients I.challenges
        (I.prior.accumulate (fun z => I.challenges.gammaAlpha (Fin.natAdd 53 z))))
      (batchCoefficients I.prior.batch
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (batchRow I.prior.batch.r
        (V2WalletGrids.hGrid.y (V2WalletGrids.hGrid.leaf (I.ix j))))
      (sourceWords placeholder j) words rf.1 rf.2 := by
    apply (V2SignedPrivateLeaf.packet_rows_iff_native I actual placeholder
      hsent eExt hExt j base hbase words rfl rf.1 rf.2).mpr
    rfl
  obtain ⟨cells, inverse, hgate, hcanon⟩ := payload_gates_complete
    base _ _ _ (sourceWords placeholder j) words rf.1 rf.2 hrows short hshape
  refine ⟨bits, cells, inverse, hgate, hcanon, actual, hsent, ?_⟩
  intro i
  rfl

end GordieHowe.Folding.V2SignedPrivateOuter
