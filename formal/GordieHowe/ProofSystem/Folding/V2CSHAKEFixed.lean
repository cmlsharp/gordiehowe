-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2KeccakGate
public import GordieHowe.ProofSystem.Folding.V2CSHAKEAdapter
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

/-! The fixed 32-byte-key, 32-byte-salt cSHAKE layout: 136 public
customization bytes, 64 source bytes, then exact 0x04/0x80 Keccak padding
over two 136-byte absorb blocks. Output is any finite XOF prefix. -/

namespace GordieHowe.Folding.V2CSHAKEFixed

open V2SHA256GateCore V2FiniteGateDAG V2KeccakGate
open V2WalletHash GordieHowe.QROM
open scoped Classical

abbrev Source := Fin 64 × Fin 8

def walletSourceBits (key : Digest 32) (salt : FiatShamirSalt 32)
    (z : Source) : Bool :=
  ((V2WalletHash.payload key salt)[136 + z.1.val]'(by
    rw [V2CSHAKEAdapter.payload_length_32]; have := z.1.isLt; omega)).toBitVec.getLsbD z.2.val

def bitGate (b : Bool) : Gate Source := if b then .one else .zero

/-- The byte bit at absolute position `n` in the 272-byte padded payload. -/
def paddedBit (n : ℕ) (j : Fin 8) : Gate Source :=
  if h : n < 136 then
    bitGate ((V2WalletHash.customization[n]'(by
      rw [V2WalletHash.customization_length]; exact h)).toBitVec.getLsbD j.val)
  else if h : n < 200 then
    .input (⟨n - 136, by omega⟩, j)
  else if n = 200 then
    bitGate ((0x04 : UInt8).toBitVec.getLsbD j.val)
  else if n = 271 then
    bitGate ((0x80 : UInt8).toBitVec.getLsbD j.val)
  else .zero

theorem customization_bit (i : Fin 136) (j : Fin 8) :
    paddedBit i.val j = bitGate
      ((V2WalletHash.customization[i.val]'(by
        rw [V2WalletHash.customization_length]; exact i.isLt)).toBitVec.getLsbD j.val) := by
  simp [paddedBit, i.isLt]

theorem source_bit (i : Fin 64) (j : Fin 8) :
    paddedBit (136 + i.val) j = Gate.input (i, j) := by
  have h136 : ¬136 + i.val < 136 := by omega
  have h200 : 136 + i.val < 200 := by have := i.isLt; omega
  simp only [paddedBit, h136, ↓reduceDIte, h200]
  have hidx : (⟨136 + i.val - 136, by omega⟩ : Fin 64) = i := by
    apply Fin.ext
    simp
  exact congrArg (fun x : Fin 64 => Gate.input (x, j)) hidx

theorem payload_customization (key : Digest 32) (salt : FiatShamirSalt 32)
    (i : Fin 136) :
    (V2WalletHash.payload key salt)[i.val]'(by
      rw [V2CSHAKEAdapter.payload_length_32]; omega) =
      V2WalletHash.customization[i.val]'(by
        rw [V2WalletHash.customization_length]; exact i.isLt) := by
  simp only [V2WalletHash.payload]
  exact List.getElem_append_left (by rw [V2WalletHash.customization_length]; exact i.isLt)

theorem paddedBit_payload (key : Digest 32) (salt : FiatShamirSalt 32)
    (i : Fin 200) (j : Fin 8) :
    (paddedBit i.val j).eval (walletSourceBits key salt) =
      ((V2WalletHash.payload key salt)[i.val]'(by
        rw [V2CSHAKEAdapter.payload_length_32]; exact i.isLt)).toBitVec.getLsbD j.val := by
  by_cases h : i.val < 136
  · simp only [paddedBit, h, ↓reduceDIte, bitGate]
    rw [payload_customization key salt ⟨i.val, h⟩]
    cases ((V2WalletHash.customization[i.val]'(by
      rw [V2WalletHash.customization_length]; exact h)).toBitVec.getLsbD j.val) <;>
      rfl
  · have h200 : i.val < 200 := i.isLt
    simp only [paddedBit, h, ↓reduceDIte, h200, Gate.eval, walletSourceBits]
    have hidx : 136 + (i.val - 136) = i.val := by omega
    simp only [hidx]

theorem middle_zero_bit (n : ℕ) (hn1 : 201 ≤ n) (hn2 : n < 271)
    (j : Fin 8) : paddedBit n j = .zero := by
  have h136 : ¬n < 136 := by omega
  have h200 : ¬n < 200 := by omega
  have hneq200 : n ≠ 200 := by omega
  have hneq271 : n ≠ 271 := by omega
  simp [paddedBit, h136, h200, hneq200, hneq271]

theorem suffix_bit (j : Fin 8) :
    paddedBit 200 j = bitGate ((0x04 : UInt8).toBitVec.getLsbD j.val) := by
  simp [paddedBit]

theorem final_bit (j : Fin 8) :
    paddedBit 271 j = bitGate ((0x80 : UInt8).toBitVec.getLsbD j.val) := by
  simp [paddedBit]

def zeroState : GateState Source := fun _ _ _ => .zero

/-- Absorb block `b` by xoring its 136 bytes into the rate portion. -/
def absorbBlock (s : GateState Source) (b : Fin 2) : GateState Source :=
  fun x y z =>
    let offset := 8 * (x.val + 5 * y.val) + z.val / 8
    if h : offset < 136 then
      .bxor (s x y z) (paddedBit (136 * b.val + offset)
        ⟨z.val % 8, Nat.mod_lt _ (by decide)⟩)
    else s x y z

def firstState : GateState Source := permute (absorbBlock zeroState 0)
def finalState : GateState Source := permute (absorbBlock firstState 1)

/-- The first squeeze block is the final absorbed state. Each subsequent
136-byte block needs one more Keccak-f permutation. -/
def squeezeState : ℕ → GateState Source
  | 0 => finalState
  | q + 1 => permute (squeezeState q)

irreducible_def nativeInitial (bits : Source → Bool) : Array UInt64 :=
  GordieHowe.Keccak.toLanes
    (GordieHowe.Keccak.ofBits (K := ZMod 2) (V2KeccakGate.evalState bits finalState))

def nativeSqueeze (bits : Source → Bool) : ℕ → Array UInt64
  | 0 => nativeInitial bits
  | q + 1 => SLHDSA.Concrete.Keccak.f1600 (nativeSqueeze bits q)

theorem nativeSqueeze_eq_squeezeFullBlocks (bits : Source → Bool) (q : ℕ) :
    nativeSqueeze bits q =
      (SLHDSA.Concrete.Keccak.squeezeFullBlocks (nativeInitial bits) 136 q).1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [nativeSqueeze, SLHDSA.Concrete.Keccak.squeezeFullBlocks]
    rw [ih]

theorem evalState_squeezeState (bits : Source → Bool) (q : ℕ) :
    V2KeccakGate.evalState bits (squeezeState q) =
      GordieHowe.Keccak.laneBit (nativeSqueeze bits q) := by
  induction q with
  | zero =>
    rw [nativeSqueeze, nativeInitial]
    exact (GordieHowe.Keccak.laneBit_toLanes
      (K := ZMod 2) (V2KeccakGate.evalState bits finalState)).symm
  | succ q ih =>
    rw [squeezeState, V2KeccakGate.evalState_permute]
    rw [ih, ← V2KeccakGate.laneBit_f1600]
    rfl

def outputGate {m : ℕ} (i : Fin m) (j : Fin 8) : Gate Source :=
  let offset := i.val % 136
  (squeezeState (i.val / 136))
    ⟨(offset / 8) % 5, Nat.mod_lt _ (by decide)⟩
    ⟨(offset / 8) / 5, by have h := Nat.mod_lt i.val (by decide : 0 < 136); omega⟩
    ⟨8 * (offset % 8) + j.val,
      by have h := Nat.mod_lt i.val (by decide : 0 < 136); have := j.isLt; omega⟩

irreducible_def outputBitNative {m : ℕ} (bits : Source → Bool) (i : Fin m) (j : Fin 8) : Bool :=
  let offset := i.val % 136
  GordieHowe.Keccak.laneBit (nativeSqueeze bits (i.val / 136))
    ⟨(offset / 8) % 5, Nat.mod_lt _ (by decide)⟩
    ⟨(offset / 8) / 5,
      by have h := Nat.mod_lt i.val (by decide : 0 < 136); omega⟩
    ⟨8 * (offset % 8) + j.val,
      by have h := Nat.mod_lt i.val (by decide : 0 < 136); have := j.isLt; omega⟩

theorem extractByte64 (w : UInt64) (off : Fin 8) (j : Fin 8) :
    ((w >>> (8 * off.val).toUInt64).toUInt8.toBitVec).getLsbD j.val =
      w.toBitVec.getLsbD (8 * off.val + j.val) := by
  fin_cases off <;>
    simp [UInt64.toBitVec_toUInt8, BitVec.getLsbD_ushiftRight]

theorem extractSqueezedByte64 (w : UInt64) (off : Fin 8) (j : Fin 8) :
    (((w >>> (8 * off.val).toUInt64) &&& 0xFF).toUInt8.toBitVec).getLsbD j.val =
      w.toBitVec.getLsbD (8 * off.val + j.val) := by
  fin_cases off <;> fin_cases j <;>
    simp [UInt64.toBitVec_toUInt8]

theorem laneBit_squeezeByte (s : Array UInt64) (off : Fin 136) (j : Fin 8) :
    GordieHowe.Keccak.laneBit s
      ⟨(off.val / 8) % 5, Nat.mod_lt _ (by decide)⟩
      ⟨(off.val / 8) / 5, by have := off.isLt; omega⟩
      ⟨8 * (off.val % 8) + j.val, by have := off.isLt; have := j.isLt; omega⟩ =
      ((SLHDSA.Concrete.Keccak.squeeze s 136)[off.val]!).toBitVec.getLsbD j.val := by
  rw [GordieHowe.Keccak.squeeze_getElem! s 136 off.val off.isLt]
  change (s[off.val / 8 % 5 + 5 * (off.val / 8 / 5)]!).toBitVec.getLsbD
    (8 * (off.val % 8) + j.val) = _
  have hlane : off.val / 8 % 5 + 5 * (off.val / 8 / 5) = off.val / 8 := by omega
  rw [hlane]
  rw [Nat.mul_comm (off.val % 8) 8]
  exact (extractSqueezedByte64 (s[off.val / 8]!)
    ⟨off.val % 8, Nat.mod_lt _ (by decide)⟩ j).symm

theorem outputBitNative_squeezeByte {m : ℕ} (bits : Source → Bool)
    (i : Fin m) (j : Fin 8) :
    outputBitNative bits i j =
      ((SLHDSA.Concrete.Keccak.squeeze
        (nativeSqueeze bits (i.val / 136)) 136)[i.val % 136]!).toBitVec.getLsbD j.val := by
  rw [outputBitNative]
  exact laneBit_squeezeByte (nativeSqueeze bits (i.val / 136))
    ⟨i.val % 136, Nat.mod_lt _ (by decide)⟩ j

private theorem byteFin (u : UInt8) : BitVec.ofNat 8 u.toFin.val = u.toBitVec := by
  change BitVec.ofNat 8 u.toBitVec.toNat = u.toBitVec
  rw [BitVec.ofNat_toNat]
  simp

/-- The variable-length squeeze/output bridge to the exact wallet XOF. Its
only input premise identifies the two-absorb initial state; every later
squeeze permutation and byte read is proved here for arbitrary `m`. -/
theorem outputBitNative_fsXof_of_initial (bits : Source → Bool)
    (key : Digest 32) (salt : FiatShamirSalt 32)
    (hinitial : nativeInitial bits =
      SLHDSA.Concrete.Keccak.absorb
        (ByteArray.mk (V2WalletHash.payload key salt).toArray) 136 0x04)
    {m : ℕ} (i : Fin m) (j : Fin 8) :
    outputBitNative bits i j =
      (BitVec.ofNat 8 (V2WalletHash.fsXof (m := m) key salt i).val).getLsbD j.val := by
  rw [outputBitNative_squeezeByte]
  rw [nativeSqueeze_eq_squeezeFullBlocks, hinitial]
  have hs := GordieHowe.Keccak.squeezeXof_getElem!
    (SLHDSA.Concrete.Keccak.absorb
      (ByteArray.mk (V2WalletHash.payload key salt).toArray) 136 0x04)
    (by decide : 0 < 136) m i.val i.isLt
  rw [← hs]
  simp only [V2WalletHash.fsXof]
  let out := SLHDSA.Concrete.Keccak.squeezeXof
    (SLHDSA.Concrete.Keccak.absorb
      (ByteArray.mk (V2WalletHash.payload key salt).toArray) 136 0x04) 136 m
  have hsize : i.val < out.size := by
    rw [SLHDSA.Concrete.Keccak.squeezeXof_size _ _ _ (by decide)]
    exact i.isLt
  have hbyte : (GordieHowe.keccakSponge 136 0x04
      (V2WalletHash.payload key salt) m)[i.val]'(by
      rw [GordieHowe.keccakSponge_length (by decide)]; exact i.isLt) = out[i.val]! := by
    change out.data[i.val] = out[i.val]!
    rw [getElem!_pos out i.val hsize, ByteArray.getElem_eq_getElem_data]
  rw [hbyte, byteFin]

noncomputable irreducible_def roots (m : ℕ) : Finset (Gate Source) :=
  Finset.univ.image (fun q : Fin m × Fin 8 => outputGate q.1 q.2)

noncomputable def circuit (K : Type) [Field K] (m : ℕ) :
    QuadraticSystem K (Option (V2FiniteGateDAG.Cell (roots m))) :=
  V2FiniteGateDAG.circuit (K := K) (roots m)

def outputBlocks (m : ℕ) : ℕ := if m = 0 then 0 else (m - 1) / 136 + 1
def permutationCount (m : ℕ) : ℕ := 2 + (if m = 0 then 0 else (m - 1) / 136)

theorem outputBlocks_eq_ceilDiv (m : ℕ) : outputBlocks m = m ⌈/⌉ 136 := by
  cases m with
  | zero => rfl
  | succ n =>
    simp only [outputBlocks, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel_right,
      Nat.ceilDiv_eq_add_pred_div]
    omega

theorem permutationCount_eq_ceilDiv (m : ℕ) :
    permutationCount m = if m = 0 then 2 else 1 + m ⌈/⌉ 136 := by
  by_cases hm : m = 0
  · subst m
    rfl
  · rw [← outputBlocks_eq_ceilDiv]
    simp [permutationCount, outputBlocks, hm]
    omega

theorem permutationCount_examples :
    permutationCount 32 = 2 ∧ permutationCount 136 = 2 ∧
    permutationCount 137 = 3 ∧ permutationCount 272 = 3 ∧
    permutationCount 273 = 4 := by decide

theorem source_bit_count : Fintype.card Source = 512 := by
  simp [Source]

theorem honest_holds {K : Type} [Field K] (m : ℕ) (bits : Source → Bool) :
    (circuit K m).Holds (V2FiniteGateDAG.honest (roots m) bits) :=
  V2FiniteGateDAG.honest_holds (roots m) bits

theorem wallet_honest_holds {K : Type} [Field K] (m : ℕ)
    (key : Digest 32) (salt : FiatShamirSalt 32) :
    (circuit K m).Holds
      (V2FiniteGateDAG.honest (roots m) (walletSourceBits key salt)) :=
  honest_holds m (walletSourceBits key salt)

theorem sound_bit {K : Type} [Field K] {m : ℕ}
    (a : Option (V2FiniteGateDAG.Cell (roots m)) → K)
    (h : (circuit K m).Holds a) (i : Fin m) (j : Fin 8) :
    a (V2FiniteGateDAG.embed (roots m) (outputGate i j)) =
      boolVal ((outputGate i j).eval
        (inputBits (a ∘ V2FiniteGateDAG.embed (roots m)))) := by
  have hr : outputGate i j ∈ roots m := by
    rw [roots]
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  exact V2FiniteGateDAG.sound (roots m) a h _ hr

theorem sound_native_squeeze_bit {K : Type} [Field K] {m : ℕ}
    (a : Option (V2FiniteGateDAG.Cell (roots m)) → K)
    (h : (circuit K m).Holds a) (i : Fin m) (j : Fin 8) :
    a (V2FiniteGateDAG.embed (roots m) (outputGate i j)) =
      boolVal (outputBitNative
        (inputBits (a ∘ V2FiniteGateDAG.embed (roots m))) i j) := by
  rw [sound_bit a h i j]
  change boolVal ((V2KeccakGate.evalState
    (inputBits (a ∘ V2FiniteGateDAG.embed (roots m)))
    (squeezeState (i.val / 136))) _ _ _) = _
  rw [evalState_squeezeState]
  rw [outputBitNative]

theorem sound_fsXof_of_initial {K : Type} [Field K] {m : ℕ}
    (key : Digest 32) (salt : FiatShamirSalt 32)
    (a : Option (V2FiniteGateDAG.Cell (roots m)) → K)
    (h : (circuit K m).Holds a)
    (hsource : inputBits (a ∘ V2FiniteGateDAG.embed (roots m)) =
      walletSourceBits key salt)
    (hinitial : nativeInitial (walletSourceBits key salt) =
      SLHDSA.Concrete.Keccak.absorb
        (ByteArray.mk (V2WalletHash.payload key salt).toArray) 136 0x04)
    (i : Fin m) (j : Fin 8) :
    a (V2FiniteGateDAG.embed (roots m) (outputGate i j)) =
      boolVal ((BitVec.ofNat 8 (V2WalletHash.fsXof (m := m) key salt i).val).getLsbD j.val) := by
  rw [sound_native_squeeze_bit a h i j, hsource,
    outputBitNative_fsXof_of_initial (walletSourceBits key salt) key salt hinitial i j]

end GordieHowe.Folding.V2CSHAKEFixed
