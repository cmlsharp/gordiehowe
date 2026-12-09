-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256GateCore
public import GordieHowe.ProofSystem.Folding.V2WalletHash
public import Mathlib.Data.BitVec

@[expose] public section

/-!
# SHA-256 bitwise word gates

The output of each operation is a 32-cell Boolean circuit over the gate core.
The evaluation lemmas identify its bits with the same BitVec operations used
by `V2WalletHash.SHA256.round` and `advance`. Modular additions are a separate
word constraint layer.
-/

namespace GordieHowe.Folding.V2SHA256WordGates

open V2SHA256GateCore

abbrev Word (ι : Type) := Fin 32 → Gate ι

def evalBV {ι : Type} (bits : ι → Bool) (w : Word ι) : BitVec 32 :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 32 => (w i).eval bits))).cast (by simp)

theorem evalBV_bit {ι : Type} (bits : ι → Bool) (w : Word ι) (i : Fin 32) :
    (evalBV bits w).getLsbD i.val = (w i).eval bits := by
  simp only [evalBV, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp [i.isLt])]
  simp only [List.getElem_ofFn, Option.getD_some]

def wxor {ι : Type} (x y : Word ι) : Word ι := fun i => .bxor (x i) (y i)
def wand {ι : Type} (x y : Word ι) : Word ι := fun i => .band (x i) (y i)
def wnot {ι : Type} (x : Word ι) : Word ι := fun i => .inv (x i)

def ror {ι : Type} (x : Word ι) (n : Fin 32) : Word ι :=
  fun i => x ⟨(i.val + n.val) % 32, Nat.mod_lt _ (by decide)⟩

def shr {ι : Type} (x : Word ι) (n : Fin 32) : Word ι :=
  fun i => if h : i.val + n.val < 32 then x ⟨i.val + n.val, h⟩ else .zero

def choose {ι : Type} (e f g : Word ι) : Word ι :=
  wxor (wand e f) (wand (wnot e) g)

def majority {ι : Type} (a b c : Word ι) : Word ι :=
  wxor (wxor (wand a b) (wand a c)) (wand b c)

theorem evalBV_wxor {ι : Type} (bits : ι → Bool) (x y : Word ι) :
    evalBV bits (wxor x y) = evalBV bits x ^^^ evalBV bits y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 32 := ⟨i, hi⟩
  change (evalBV bits (wxor x y)).getLsbD j.val =
    (evalBV bits x ^^^ evalBV bits y).getLsbD j.val
  rw [BitVec.getLsbD_xor, evalBV_bit, evalBV_bit, evalBV_bit]
  rfl

theorem evalBV_wand {ι : Type} (bits : ι → Bool) (x y : Word ι) :
    evalBV bits (wand x y) = evalBV bits x &&& evalBV bits y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 32 := ⟨i, hi⟩
  change (evalBV bits (wand x y)).getLsbD j.val =
    (evalBV bits x &&& evalBV bits y).getLsbD j.val
  rw [BitVec.getLsbD_and, evalBV_bit, evalBV_bit, evalBV_bit]
  rfl

theorem evalBV_wnot {ι : Type} (bits : ι → Bool) (x : Word ι) :
    evalBV bits (wnot x) = ~~~(evalBV bits x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 32 := ⟨i, hi⟩
  change (evalBV bits (wnot x)).getLsbD j.val =
    (~~~(evalBV bits x)).getLsbD j.val
  rw [BitVec.getLsbD_not, evalBV_bit, evalBV_bit]
  simp [wnot, Gate.eval]

theorem evalBV_ror {ι : Type} (bits : ι → Bool) (x : Word ι) (n : Fin 32) :
    evalBV bits (ror x n) = (evalBV bits x).rotateRight n.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 32 := ⟨i, hi⟩
  change (evalBV bits (ror x n)).getLsbD j.val =
    ((evalBV bits x).rotateRight n.val).getLsbD j.val
  rw [evalBV_bit, BitVec.getLsbD_rotateRight]
  simp only [ror, Nat.mod_eq_of_lt n.isLt]
  change Gate.eval bits (x ⟨(i + n.val) % 32, by omega⟩) =
    if i < 32 - n.val then (evalBV bits x).getLsbD (n.val + i)
    else decide (i < 32) && (evalBV bits x).getLsbD (i - (32 - n.val))
  by_cases h : i < 32 - n.val
  · simp only [h, ↓reduceIte]
    have he : (i + n.val) % 32 = n.val + i := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hfin : (⟨(i + n.val) % 32, by omega⟩ : Fin 32) =
        ⟨n.val + i, by omega⟩ := Fin.ext he
    rw [hfin]
    exact (evalBV_bit bits x ⟨n.val + i, by omega⟩).symm
  · simp only [h, ↓reduceIte, hi, decide_true, Bool.true_and]
    have he : (i + n.val) % 32 = i - (32 - n.val) := by omega
    have hfin : (⟨(i + n.val) % 32, by omega⟩ : Fin 32) =
        ⟨i - (32 - n.val), by omega⟩ := Fin.ext he
    rw [hfin]
    exact (evalBV_bit bits x ⟨i - (32 - n.val), by omega⟩).symm

theorem evalBV_shr {ι : Type} (bits : ι → Bool) (x : Word ι) (n : Fin 32) :
    evalBV bits (shr x n) = evalBV bits x >>> n.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 32 := ⟨i, hi⟩
  change (evalBV bits (shr x n)).getLsbD j.val =
    (evalBV bits x >>> n.val).getLsbD j.val
  rw [evalBV_bit, BitVec.getLsbD_ushiftRight]
  change Gate.eval bits (shr x n j) = (evalBV bits x).getLsbD (n.val + i)
  change Gate.eval bits
    (if h : i + n.val < 32 then x ⟨i + n.val, h⟩ else Gate.zero) =
      (evalBV bits x).getLsbD (n.val + i)
  split_ifs with h
  · simpa [Nat.add_comm] using (evalBV_bit bits x ⟨i + n.val, by omega⟩).symm
  · simp only [Gate.eval]
    exact (BitVec.getLsbD_of_ge (evalBV bits x) (n.val + i) (by omega)).symm

theorem evalBV_choose {ι : Type} (bits : ι → Bool) (e f g : Word ι) :
    evalBV bits (choose e f g) =
      (evalBV bits e &&& evalBV bits f) ^^^
        (~~~(evalBV bits e) &&& evalBV bits g) := by
  simp [choose, evalBV_wxor, evalBV_wand, evalBV_wnot]

theorem evalBV_majority {ι : Type} (bits : ι → Bool) (a b c : Word ι) :
    evalBV bits (majority a b c) =
      (evalBV bits a &&& evalBV bits b) ^^^
        (evalBV bits a &&& evalBV bits c) ^^^
        (evalBV bits b &&& evalBV bits c) := by
  simp [majority, evalBV_wxor, evalBV_wand]

def carryGate {ι : Type} (x y : Word ι) : ℕ → Gate ι
  | 0 => .zero
  | i + 1 =>
      let a := x (Fin.ofNat 32 i)
      let b := y (Fin.ofNat 32 i)
      .bxor (.band a b) (.band (.bxor a b) (carryGate x y i))

def wadd {ι : Type} (x y : Word ι) : Word ι :=
  fun i => .bxor (x i) (.bxor (y i) (carryGate x y i.val))

theorem carryGate_eval {ι : Type} (bits : ι → Bool) (x y : Word ι)
    (i : ℕ) (hi : i ≤ 32) :
    (carryGate x y i).eval bits =
      BitVec.carry i (evalBV bits x) (evalBV bits y) false := by
  induction i with
  | zero => simp [carryGate, Gate.eval]
  | succ i ih =>
    have hi' : i < 32 := by omega
    have hf : Fin.ofNat 32 i = (⟨i, hi'⟩ : Fin 32) :=
      Fin.ext (by simp [Nat.mod_eq_of_lt hi'])
    rw [BitVec.carry_succ]
    simp only [carryGate, Gate.eval, hf]
    rw [ih (by omega), evalBV_bit bits x ⟨i, hi'⟩,
      evalBV_bit bits y ⟨i, hi'⟩]
    cases ha : (x ⟨i, hi'⟩).eval bits <;>
      cases hb : (y ⟨i, hi'⟩).eval bits <;>
      cases hc : (carryGate x y i).eval bits <;>
      simp [Bool.atLeastTwo]

theorem evalBV_wadd {ι : Type} (bits : ι → Bool) (x y : Word ι) :
    evalBV bits (wadd x y) = evalBV bits x + evalBV bits y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 32 := ⟨i, hi⟩
  change (evalBV bits (wadd x y)).getLsbD j.val =
    (evalBV bits x + evalBV bits y).getLsbD j.val
  rw [BitVec.getLsbD_add hi]
  change (evalBV bits (wadd x y)).getLsbD j.val =
    ((evalBV bits x).getLsbD j.val ^^
      ((evalBV bits y).getLsbD j.val ^^
        BitVec.carry i (evalBV bits x) (evalBV bits y) false))
  rw [evalBV_bit bits (wadd x y) j, evalBV_bit bits x j, evalBV_bit bits y j]
  simp only [wadd, Gate.eval]
  rw [carryGate_eval bits x y i (by omega)]

end GordieHowe.Folding.V2SHA256WordGates
