-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256DigestTrace
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Canonical SHA-256 byte-to-word packing

`wordAt` reads four bytes big-endian. Its 32 input bits are exactly the
concatenation of the four canonical eight-bit byte strings. The proof uses
the kernel-checked BitVec shift/append laws, with no SAT oracle axiom.
-/

namespace GordieHowe.Folding.V2SHA256BytePacking

open V2WalletHash GordieHowe.QROM
open V2SHA256GateCore V2SHA256WordGates

theorem pack4 (a b c d : BitVec 8) :
    (a.setWidth 32 <<< 24 ||| b.setWidth 32 <<< 16 |||
      c.setWidth 32 <<< 8 ||| d.setWidth 32) =
      a ++ b ++ c ++ d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem byteLift (b : Fin 256) :
    (BitVec.ofNat 8 b.val).setWidth 32 = b.val.toUInt32.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

theorem nativePack4 (a b c d : Fin 256) :
    ((a.val.toUInt32 <<< 24) ||| (b.val.toUInt32 <<< 16) |||
      (c.val.toUInt32 <<< 8) ||| d.val.toUInt32).toBitVec =
      (BitVec.ofNat 8 a.val) ++ (BitVec.ofNat 8 b.val) ++
        (BitVec.ofNat 8 c.val) ++ (BitVec.ofNat 8 d.val) := by
  change ((a.val.toUInt32.toBitVec <<< 24) |||
    (b.val.toUInt32.toBitVec <<< 16) |||
    (c.val.toUInt32.toBitVec <<< 8) ||| d.val.toUInt32.toBitVec) = _
  rw [← byteLift a, ← byteLift b, ← byteLift c, ← byteLift d]
  exact pack4 _ _ _ _

def byteAt (p : Array Byte) (block : Fin (p.size / 64))
    (i : Fin 16) (j : Fin 4) : Byte :=
  p[64*block.val + 4*i.val + j.val]'(by
    have hb := block.isLt; have hi := i.isLt; have hj := j.isLt; omega)

theorem wordAt_append (p : Array Byte) (block : Fin (p.size / 64))
    (i : Fin 16) :
    (SHA256.wordAt p block i).toBitVec =
      (BitVec.ofNat 8 (byteAt p block i 0).val) ++
      (BitVec.ofNat 8 (byteAt p block i 1).val) ++
      (BitVec.ofNat 8 (byteAt p block i 2).val) ++
      (BitVec.ofNat 8 (byteAt p block i 3).val) := by
  change (((byteAt p block i 0).val.toUInt32 <<< 24) |||
      ((byteAt p block i 1).val.toUInt32 <<< 16) |||
      ((byteAt p block i 2).val.toUInt32 <<< 8) |||
      (byteAt p block i 3).val.toUInt32).toBitVec = _
  exact nativePack4 _ _ _ _

abbrev ByteWires (ι : Type) := Fin 4 → Fin 8 → Gate ι

/-- A SHA input word is a pure permutation of four canonical byte tapes:
the low eight word bits come from the fourth byte. -/
def packedWord {ι : Type} (w : ByteWires ι) : Word ι := fun j =>
  if h : j.val < 8 then w 3 ⟨j.val, h⟩
  else if h : j.val < 16 then w 2 ⟨j.val - 8, by omega⟩
  else if h : j.val < 24 then w 1 ⟨j.val - 16, by omega⟩
  else w 0 ⟨j.val - 24, by have := j.isLt; omega⟩

def nativeByteBits (p : Array Byte) (block : Fin (p.size / 64))
    (i : Fin 16) (q : Fin 4 × Fin 8) : Bool :=
  (BitVec.ofNat 8 (byteAt p block i q.1).val).getLsbD q.2.val

theorem packedWord_native (p : Array Byte) (block : Fin (p.size / 64))
    (i : Fin 16) :
    evalBV (nativeByteBits p block i)
      (packedWord (fun b j => .input (b, j))) =
      (SHA256.wordAt p block i).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let q : Fin 32 := ⟨j, hj⟩
  change (evalBV (nativeByteBits p block i)
    (packedWord (fun b k => .input (b, k)))).getLsbD q.val =
      (SHA256.wordAt p block i).toBitVec.getLsbD q.val
  rw [evalBV_bit, wordAt_append]
  simp only [BitVec.getLsbD_append]
  dsimp only [q, Fin.val_mk]
  interval_cases j <;> simp [packedWord, nativeByteBits, Gate.eval]

/-- Reinterpret an existing 32-bit circuit input word as four canonical
byte tapes. This is a gate identity, so the connection costs no equations. -/
def bytesOfWord {ρ : Type} (role : ρ) : ByteWires (ρ × Fin 32) :=
  fun b j => .input (role, ⟨8 * (3 - b.val) + j.val,
    by have := b.isLt; have := j.isLt; omega⟩)

theorem packedWord_bytesOfWord {ρ : Type} (role : ρ) :
    packedWord (bytesOfWord role) = (fun j : Fin 32 => Gate.input (role, j)) := by
  funext j
  fin_cases j <;> rfl

theorem step_message_bytes :
    packedWord (bytesOfWord (8 : Fin 10)) = V2SHA256StepCircuit.messageWord := by
  rw [packedWord_bytesOfWord]
  rfl

theorem window_word_bytes (i : Fin 16) :
    packedWord (bytesOfWord i) = V2SHA256WindowCircuit.source i := by
  rw [packedWord_bytesOfWord]
  rfl

end GordieHowe.Folding.V2SHA256BytePacking
