-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2CSHAKEFixed

@[expose] public section

/-! The symbolic cSHAKE absorb block as the checked GH Keccak absorb gadget. -/

namespace GordieHowe.Folding.V2CSHAKEAbsorb

open V2CSHAKEFixed V2KeccakGate V2SHA256GateCore

def blockWires (bits : Source → Bool) (b : Fin 2) :
    Fin 136 → GordieHowe.BitWires (ZMod 2) 8 :=
  fun i j => boolVal ((paddedBit (136 * b.val + i.val) j).eval bits)

theorem blockWires_bool (bits : Source → Bool) (b : Fin 2) (i : Fin 136) :
    GordieHowe.Bits.AllBool (blockWires bits b i) := by
  intro j
  cases h : (paddedBit (136 * b.val + i.val) j).eval bits <;>
    simp [blockWires, boolVal, h]

theorem eval_absorbBlock (bits : Source → Bool) (s : GateState Source) (b : Fin 2) :
    GordieHowe.Keccak.ofBits (K := ZMod 2) (evalState bits (absorbBlock s b)) =
      GordieHowe.Shake256.xorinBlock V2CSHAKEAdapter.spec
        (GordieHowe.Keccak.ofBits (K := ZMod 2) (evalState bits s))
        (blockWires bits b) := by
  funext x y z
  have hz := z.isLt
  let L := x.val + 5 * y.val
  let offset := 8 * L + z.val / 8
  have hiff : (offset < 136) ↔ (L < 136 / 8) := by
    dsimp [offset]
    omega
  by_cases h : offset < 136
  · have hL : L < 136 / 8 := hiff.mp h
    simp only [GordieHowe.Keccak.ofBits, evalState, absorbBlock,
      GordieHowe.Shake256.xorinBlock, V2CSHAKEAdapter.spec,
      show 8 * (x.val + 5 * y.val) + z.val / 8 < 136 from h,
      show x.val + 5 * y.val < 136 / 8 from hL,
      ↓reduceDIte, Gate.eval, blockWires]
    change GordieHowe.Keccak.ofBool (_ ^^ _) =
      GordieHowe.Bits.bxor (GordieHowe.Keccak.ofBool _)
        (GordieHowe.Keccak.ofBool _)
    rw [GordieHowe.Keccak.bxor_ofBool]
  · have hL : ¬L < 136 / 8 := fun hL => h (hiff.mpr hL)
    simp only [GordieHowe.Keccak.ofBits, evalState, absorbBlock,
      GordieHowe.Shake256.xorinBlock, V2CSHAKEAdapter.spec,
      show ¬8 * (x.val + 5 * y.val) + z.val / 8 < 136 from h,
      show ¬x.val + 5 * y.val < 136 / 8 from hL,
      ↓reduceDIte]

theorem toLanes_permute (bits : Source → Bool) (s : GateState Source) :
    GordieHowe.Keccak.toLanes
      (GordieHowe.Keccak.ofBits (K := ZMod 2) (evalState bits (permute s))) =
    SLHDSA.Concrete.Keccak.f1600
      (GordieHowe.Keccak.toLanes
        (GordieHowe.Keccak.ofBits (K := ZMod 2) (evalState bits s))) := by
  let A := GordieHowe.Keccak.ofBits (K := ZMod 2) (evalState bits s)
  have hA : GordieHowe.Shake256.Encodes A (GordieHowe.Keccak.toLanes A) :=
    ⟨GordieHowe.Keccak.ofBits_allBool _, rfl⟩
  have hsize :
      (SLHDSA.Concrete.Keccak.f1600 (GordieHowe.Keccak.toLanes A)).size = 25 := by
    rw [← (GordieHowe.KeccakBatch.Encodes.keccakF hA).lanes]
    exact GordieHowe.Keccak.size_toLanes _
  apply GordieHowe.Keccak.eq_of_laneBit_eq
    (GordieHowe.Keccak.size_toLanes _) hsize
  rw [GordieHowe.Keccak.laneBit_toLanes]
  rw [V2KeccakGate.laneBit_f1600,
    GordieHowe.Keccak.laneBit_toLanes]
  rw [V2KeccakGate.evalState_permute]

theorem encoded_absorbBlock (bits : Source → Bool) (s : GateState Source)
    (b : Fin 2) (lanes : Array UInt64)
    (h : GordieHowe.Shake256.Encodes
      (GordieHowe.Keccak.ofBits (K := ZMod 2) (evalState bits s)) lanes) :
    GordieHowe.Shake256.Encodes
      (GordieHowe.Keccak.ofBits (K := ZMod 2) (evalState bits (absorbBlock s b)))
      (GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec lanes
        (fun i => GordieHowe.Bits.natOfBits (blockWires bits b i))) := by
  rw [eval_absorbBlock bits s b]
  exact h.xorinBlock (blockWires_bool bits b)

/-- The fixed symbolic initial state is exactly two native Keccak absorb
permutations, with the two block byte values extracted from its own gates. -/
theorem nativeInitial_eq_twoBlocks (bits : Source → Bool) :
    nativeInitial bits =
      SLHDSA.Concrete.Keccak.f1600
        (GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec
          (SLHDSA.Concrete.Keccak.f1600
            (GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec
              (Array.replicate 25 0)
              (fun i => GordieHowe.Bits.natOfBits (blockWires bits 0 i))))
          (fun i => GordieHowe.Bits.natOfBits (blockWires bits 1 i))) := by
  have hz : GordieHowe.Shake256.Encodes
      (GordieHowe.Keccak.ofBits (K := ZMod 2) (evalState bits zeroState))
      (Array.replicate 25 0) := by
    convert GordieHowe.Shake256.encodes_zero (K := ZMod 2) using 1
    funext x y z
    simp [zeroState, evalState, Gate.eval, GordieHowe.Keccak.ofBits,
      GordieHowe.Keccak.ofBool]
  have h0 := encoded_absorbBlock bits zeroState 0 (Array.replicate 25 0) hz
  have h1 : GordieHowe.Shake256.Encodes
      (GordieHowe.Keccak.ofBits (K := ZMod 2) (evalState bits firstState))
      (SLHDSA.Concrete.Keccak.f1600
        (GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec
          (Array.replicate 25 0)
          (fun i => GordieHowe.Bits.natOfBits (blockWires bits 0 i)))) := by
    refine ⟨GordieHowe.Keccak.ofBits_allBool _, ?_⟩
    rw [firstState, toLanes_permute, h0.lanes]
  have h2 := encoded_absorbBlock bits firstState 1 _ h1
  rw [nativeInitial, finalState, toLanes_permute, h2.lanes]

theorem natOfBits_byte (u : UInt8) :
    GordieHowe.Bits.natOfBits
      (fun j : Fin 8 => (boolVal (u.toBitVec.getLsbD j.val) : ZMod 2)) = u.toNat := by
  have hb : (fun j : Fin 8 => (boolVal (u.toBitVec.getLsbD j.val) : ZMod 2)) =
      GordieHowe.Shake256.constByte (K := ZMod 2) u.toNat := by
    funext j
    change (boolVal (u.toBitVec.getLsbD j.val) : ZMod 2) =
      GordieHowe.Bits.constBit u.toNat j.val
    rw [GordieHowe.Keccak.constBit_eq_ofBool]
    change GordieHowe.Keccak.ofBool (u.toBitVec.getLsbD j.val) =
      GordieHowe.Keccak.ofBool (u.toNat.testBit j.val)
    congr 1
  rw [hb, GordieHowe.Shake256.natOfBits_constByte]
  exact Nat.mod_eq_of_lt (UInt8.toNat_lt u)

def walletBytes (key : GordieHowe.QROM.Digest 32)
    (salt : GordieHowe.QROM.FiatShamirSalt 32) (i : Fin 200) : ℕ :=
  ((V2WalletHash.payload key salt)[i.val]'(by
    rw [V2CSHAKEAdapter.payload_length_32]; exact i.isLt)).toNat

theorem blockWires_payload (key : GordieHowe.QROM.Digest 32)
    (salt : GordieHowe.QROM.FiatShamirSalt 32)
    (b : Fin 2) (i : Fin 136) (h : 136 * b.val + i.val < 200) :
    GordieHowe.Bits.natOfBits (blockWires (walletSourceBits key salt) b i) =
      walletBytes key salt ⟨136 * b.val + i.val, h⟩ := by
  let u := (V2WalletHash.payload key salt)[136 * b.val + i.val]'(by
    rw [V2CSHAKEAdapter.payload_length_32]; exact h)
  have hb : blockWires (walletSourceBits key salt) b i =
      (fun j : Fin 8 => (boolVal (u.toBitVec.getLsbD j.val) : ZMod 2)) := by
    funext j
    exact congrArg boolVal
      (paddedBit_payload key salt ⟨136 * b.val + i.val, h⟩ j)
  rw [hb, natOfBits_byte]
  rfl

def paddedByteValue (key : GordieHowe.QROM.Digest 32)
    (salt : GordieHowe.QROM.FiatShamirSalt 32) (n : ℕ) : UInt8 :=
  if h : n < 200 then
    (V2WalletHash.payload key salt)[n]'(by
      rw [V2CSHAKEAdapter.payload_length_32]; exact h)
  else if n = 200 then 0x04
  else if n = 271 then 0x80
  else 0

theorem paddedBit_wallet_value (key : GordieHowe.QROM.Digest 32)
    (salt : GordieHowe.QROM.FiatShamirSalt 32) (n : ℕ) (j : Fin 8) :
    (paddedBit n j).eval (walletSourceBits key salt) =
      (paddedByteValue key salt n).toBitVec.getLsbD j.val := by
  by_cases h : n < 200
  · simpa only [paddedByteValue, h, ↓reduceDIte] using
      paddedBit_payload key salt ⟨n, h⟩ j
  · by_cases hs : n = 200
    · subst n
      simp only [paddedByteValue, show ¬200 < 200 by omega, ↓reduceDIte,
        suffix_bit, bitGate]
      have hbyte : (0x04 : UInt8).toBitVec = (4#8) := by decide
      cases hbit : ((0x04 : UInt8).toBitVec.getLsbD j.val) <;>
        simp [Gate.eval] <;>
        simpa only [hbyte, BitVec.getLsbD_eq_getElem j.isLt] using hbit
    · by_cases hf : n = 271
      · subst n
        simp only [paddedByteValue, show ¬271 < 200 by omega, ↓reduceDIte,
          show (271 : ℕ) ≠ 200 by omega, final_bit, bitGate]
        have hbyte : (0x80 : UInt8).toBitVec = (128#8) := by decide
        cases hbit : ((0x80 : UInt8).toBitVec.getLsbD j.val) <;>
          simp [Gate.eval] <;>
          simpa only [hbyte, BitVec.getLsbD_eq_getElem j.isLt] using hbit
      · have h136 : ¬ n < 136 := by omega
        have hpad : paddedBit n j = .zero := by
          simp [paddedBit, h136, h, hs, hf]
        simp [paddedByteValue, h, hs, hf, hpad, Gate.eval]

theorem blockWires_wallet_nat (key : GordieHowe.QROM.Digest 32)
    (salt : GordieHowe.QROM.FiatShamirSalt 32) (b : Fin 2) (i : Fin 136) :
    GordieHowe.Bits.natOfBits (blockWires (walletSourceBits key salt) b i) =
      (paddedByteValue key salt (136 * b.val + i.val)).toNat := by
  have hb : blockWires (walletSourceBits key salt) b i =
      (fun j : Fin 8 => (boolVal
        ((paddedByteValue key salt (136 * b.val + i.val)).toBitVec.getLsbD j.val) :
        ZMod 2)) := by
    funext j
    exact congrArg boolVal (paddedBit_wallet_value key salt _ j)
  rw [hb, natOfBits_byte]

theorem paddedByteValue_native (key : GordieHowe.QROM.Digest 32)
    (salt : GordieHowe.QROM.FiatShamirSalt 32) (b : Fin 2) (i : Fin 136) :
    (paddedByteValue key salt (136 * b.val + i.val)).toNat =
      GordieHowe.Shake256.paddedByteNat V2CSHAKEAdapter.spec
        (walletBytes key salt) b.val i := by
  let n := 136 * b.val + i.val
  have hi := i.isLt
  have hb := b.isLt
  have hlast : (i.val = 135 ∧ b.val = 1) ↔ n = 271 := by
    dsimp [n]
    omega
  change (paddedByteValue key salt n).toNat =
    if i.val = 135 ∧ b.val = 1 then
      (if h : n < 200 then walletBytes key salt ⟨n, h⟩
        else if n = 200 then 4 else 0) ^^^ 128
    else if h : n < 200 then walletBytes key salt ⟨n, h⟩
      else if n = 200 then 4 else 0
  by_cases h : n < 200
  · have hn : n ≠ 271 := by omega
    have hl : ¬(i.val = 135 ∧ b.val = 1) := fun x => hn (hlast.mp x)
    simp [paddedByteValue, h, hl, n, walletBytes]
  · by_cases hs : n = 200
    · have hl : ¬(i.val = 135 ∧ b.val = 1) := by
        intro x
        have := hlast.mp x
        omega
      simp [paddedByteValue, hs, hl]
    · by_cases hf : n = 271
      · have hl : i.val = 135 ∧ b.val = 1 := hlast.mpr hf
        simp [paddedByteValue, hf, hl]
      · have hl : ¬(i.val = 135 ∧ b.val = 1) := fun x => hf (hlast.mp x)
        simp [paddedByteValue, h, hs, hf, hl]

theorem nativeInitial_eq_absorbMapped (key : GordieHowe.QROM.Digest 32)
    (salt : GordieHowe.QROM.FiatShamirSalt 32) :
    nativeInitial (walletSourceBits key salt) =
      SLHDSA.Concrete.Keccak.absorb
        (ByteArray.mk ((List.ofFn (walletBytes key salt)).map Nat.toUInt8).toArray)
        136 0x04 := by
  have hbytes : ∀ i, walletBytes key salt i < 256 := by
    intro i
    exact UInt8.toNat_lt _
  have hspec := GordieHowe.Shake256.absorb_eq_honestInput
    (sp := V2CSHAKEAdapter.spec) 32 hbytes
  have hblocks : GordieHowe.Shake256.absorbBlocks V2CSHAKEAdapter.spec 200 = 2 := by
    decide
  have hhonest : GordieHowe.Shake256.honestInput V2CSHAKEAdapter.spec
      32 (walletBytes key salt) 1 =
      GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec
        (SLHDSA.Concrete.Keccak.f1600
          (GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec
            (Array.replicate 25 0)
            (GordieHowe.Shake256.paddedByteNat V2CSHAKEAdapter.spec
              (walletBytes key salt) 0)))
        (GordieHowe.Shake256.paddedByteNat V2CSHAKEAdapter.spec
          (walletBytes key salt) 1) := by
    rw [GordieHowe.Shake256.honestInput_succ_of_lt
      (sp := V2CSHAKEAdapter.spec) 32 (walletBytes key salt)
      (show 1 < GordieHowe.Shake256.absorbBlocks V2CSHAKEAdapter.spec 200 by
        rw [hblocks]; decide)]
    rfl
  rw [hblocks] at hspec
  simp only [Nat.reduceSub] at hspec
  rw [hhonest] at hspec
  have hblock (b : Fin 2) :
      (fun i => GordieHowe.Bits.natOfBits
        (blockWires (walletSourceBits key salt) b i)) =
      GordieHowe.Shake256.paddedByteNat V2CSHAKEAdapter.spec
        (walletBytes key salt) b.val := by
    funext i
    rw [blockWires_wallet_nat, paddedByteValue_native]
  have h0 := congrArg
    (GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec (Array.replicate 25 0))
    (hblock 0)
  have h1 := congrArg
    (fun s => GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec
      (SLHDSA.Concrete.Keccak.f1600 s)
      (fun i => GordieHowe.Bits.natOfBits
        (blockWires (walletSourceBits key salt) 1 i))) h0
  have h2 := congrArg
    (GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec
      (SLHDSA.Concrete.Keccak.f1600
        (GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec
          (Array.replicate 25 0)
          (GordieHowe.Shake256.paddedByteNat V2CSHAKEAdapter.spec
            (walletBytes key salt) 0)))) (hblock 1)
  calc
    nativeInitial (walletSourceBits key salt) =
        SLHDSA.Concrete.Keccak.f1600
          (GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec
            (SLHDSA.Concrete.Keccak.f1600
              (GordieHowe.Shake256.xorinLanes V2CSHAKEAdapter.spec
                (Array.replicate 25 0)
                (GordieHowe.Shake256.paddedByteNat V2CSHAKEAdapter.spec
                  (walletBytes key salt) 0)))
            (GordieHowe.Shake256.paddedByteNat V2CSHAKEAdapter.spec
              (walletBytes key salt) 1)) := by
          rw [nativeInitial_eq_twoBlocks]
          exact congrArg SLHDSA.Concrete.Keccak.f1600 (h1.trans h2)
    _ = _ := hspec.symm

theorem walletBytes_list (key : GordieHowe.QROM.Digest 32)
    (salt : GordieHowe.QROM.FiatShamirSalt 32) :
    (List.ofFn (walletBytes key salt)).map Nat.toUInt8 =
      V2WalletHash.payload key salt := by
  refine List.ext_getElem (by
    simp only [List.length_map, List.length_ofFn]
    exact (V2CSHAKEAdapter.payload_length_32 key salt).symm)
    fun n h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_ofFn, walletBytes]
  simp only [Nat.toUInt8, UInt8.toNat]
  rw [UInt8.ofNat_bitVecToNat]

theorem nativeInitial_wallet (key : GordieHowe.QROM.Digest 32)
    (salt : GordieHowe.QROM.FiatShamirSalt 32) :
    nativeInitial (walletSourceBits key salt) =
      SLHDSA.Concrete.Keccak.absorb
        (ByteArray.mk (V2WalletHash.payload key salt).toArray) 136 0x04 := by
  rw [nativeInitial_eq_absorbMapped, walletBytes_list]

/-- All finite output positions of the gate circuit agree with the wallet's
native cSHAKE XOF. This includes later squeeze blocks and arbitrary prefixes. -/
theorem sound_fsXof {K : Type} [Field K] {m : ℕ}
    (key : GordieHowe.QROM.Digest 32)
    (salt : GordieHowe.QROM.FiatShamirSalt 32)
    (a : Option (V2FiniteGateDAG.Cell (roots m)) → K)
    (h : (circuit K m).Holds a)
    (hsource : V2SHA256GateCore.inputBits
      (a ∘ V2FiniteGateDAG.embed (roots m)) = walletSourceBits key salt)
    (i : Fin m) (j : Fin 8) :
    a (V2FiniteGateDAG.embed (roots m) (outputGate i j)) =
      V2SHA256GateCore.boolVal
        ((BitVec.ofNat 8 (V2WalletHash.fsXof (m := m) key salt i).val).getLsbD j.val) := by
  exact V2CSHAKEFixed.sound_fsXof_of_initial key salt a h hsource
    (nativeInitial_wallet key salt) i j

end GordieHowe.Folding.V2CSHAKEAbsorb
