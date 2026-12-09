-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256RoundGates

@[expose] public section


/-! Boolean gates for the 16-word SHA-256 message-schedule window. -/

namespace GordieHowe.Folding.V2SHA256AdvanceGates

open V2SHA256GateCore V2SHA256WordGates V2WalletHash
open scoped Classical

abbrev Window (ι : Type) := Fin 16 → Word ι

def evalWindow {ι : Type} (bits : ι → Bool) (w : Window ι) : Fin 16 → UInt32 :=
  fun i => ⟨evalBV bits (w i)⟩

def advanceWords {ι : Type} (w : Window ι) (r : Fin 64) : Window ι :=
  let s0 := wxor (wxor (ror (w 1) 7) (ror (w 1) 18)) (shr (w 1) 3)
  let s1 := wxor (wxor (ror (w 14) 17) (ror (w 14) 19)) (shr (w 14) 10)
  Fin.snoc (fun i => w i.succ)
    (if r.val < 48 then wadd (wadd (wadd (w 0) s0) (w 9)) s1 else fun _ => .zero)

private theorem rotate7 (x : UInt32) :
    SHA256.rotate x 7 = ⟨x.toBitVec.rotateRight 7⟩ := by
  cases x
  rw [BitVec.rotateRight_def]
  rfl

private theorem rotate18 (x : UInt32) :
    SHA256.rotate x 18 = ⟨x.toBitVec.rotateRight 18⟩ := by
  cases x
  rw [BitVec.rotateRight_def]
  rfl

private theorem rotate17 (x : UInt32) :
    SHA256.rotate x 17 = ⟨x.toBitVec.rotateRight 17⟩ := by
  cases x
  rw [BitVec.rotateRight_def]
  rfl

private theorem rotate19 (x : UInt32) :
    SHA256.rotate x 19 = ⟨x.toBitVec.rotateRight 19⟩ := by
  cases x
  rw [BitVec.rotateRight_def]
  rfl

private theorem evalWindow_snoc {ι : Type} (bits : ι → Bool)
    (f : Fin 15 → Word ι) (x : Word ι) :
    evalWindow bits (Fin.snoc f x) =
      Fin.snoc (fun i => ⟨evalBV bits (f i)⟩) ⟨evalBV bits x⟩ := by
  funext i
  by_cases hi : i.val < 15
  · let j : Fin 15 := ⟨i.val, hi⟩
    have he : i = j.castSucc := Fin.ext rfl
    rw [he]
    simp only [evalWindow, Fin.snoc_castSucc]
  · have he : i = Fin.last 15 := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
    rw [he]
    simp only [evalWindow, Fin.snoc_last]

private theorem evalBV_zero {ι : Type} (bits : ι → Bool) :
    evalBV bits (fun _ : Fin 32 => V2SHA256GateCore.Gate.zero) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 32 := ⟨i, hi⟩
  change (evalBV bits (fun _ : Fin 32 => V2SHA256GateCore.Gate.zero)).getLsbD j.val =
    (0 : BitVec 32).getLsbD j.val
  rw [evalBV_bit]
  simp [V2SHA256GateCore.Gate.eval]

theorem evalWindow_advanceWords {ι : Type} (bits : ι → Bool)
    (w : Window ι) (r : Fin 64) :
    evalWindow bits (advanceWords w r) = SHA256.advance (evalWindow bits w) r := by
  simp only [advanceWords, SHA256.advance, evalWindow_snoc]
  congr 1
  by_cases hr : r.val < 48
  · simp [hr, evalWindow, evalBV_wadd, evalBV_wxor, evalBV_ror,
      evalBV_shr, rotate7, rotate18, rotate17, rotate19]
  · simp only [ite_eq_right hr]
    exact congrArg UInt32.ofBitVec (evalBV_zero bits)

variable {ι K : Type} [DecidableEq ι] [Field K]

noncomputable def advanceRoots (w : Window ι) (r : Fin 64) : Finset (Gate ι) :=
  Finset.univ.image (fun p : Fin 16 × Fin 32 => advanceWords w r p.1 p.2)

noncomputable def advanceSystem (w : Window ι) (r : Fin 64) :
    QuadraticSystem K (Gate ι) := systemMany (advanceRoots w r)

theorem advanceSystem_honest (w : Window ι) (r : Fin 64) (bits : ι → Bool) :
    (advanceSystem (K := K) w r).Holds (honest bits) :=
  honest_holds_many (advanceRoots w r) bits

/-- Every constrained schedule output bit matches the native 16-word
window advance, including the late-round zero fill. -/
theorem advanceSystem_sound (w : Window ι) (r : Fin 64)
    (a : Gate ι → K) (h : (advanceSystem (K := K) w r).Holds a)
    (i : Fin 16) (j : Fin 32) :
    a (advanceWords w r i j) =
      boolVal (((SHA256.advance (evalWindow (inputBits a) w) r i).toBitVec).getLsbD j.val) := by
  have hr : advanceWords w r i j ∈ advanceRoots w r :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hs := sound_many (roots := advanceRoots w r) a h (advanceWords w r i j) hr
  rw [← evalBV_bit (inputBits a) (advanceWords w r i) j] at hs
  change a (advanceWords w r i j) =
    boolVal (((evalWindow (inputBits a) (advanceWords w r) i).toBitVec).getLsbD j.val) at hs
  rw [evalWindow_advanceWords] at hs
  exact hs

noncomputable def readWord (w : Window ι) (r : Fin 64)
    (a : Gate ι → K) (i : Fin 16) : BitVec 32 :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 32 =>
    decide (a (advanceWords w r i j) = 1)))).cast (by simp)

omit [DecidableEq ι] in
theorem readWord_bit (w : Window ι) (r : Fin 64)
    (a : Gate ι → K) (i : Fin 16) (j : Fin 32) :
    (readWord w r a i).getLsbD j.val =
      decide (a (advanceWords w r i j) = 1) := by
  simp only [readWord, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp [j.isLt])]
  simp only [List.getElem_ofFn, Option.getD_some]

theorem readWord_eq_native (w : Window ι) (r : Fin 64)
    (a : Gate ι → K) (h : (advanceSystem (K := K) w r).Holds a)
    (i : Fin 16) :
    readWord w r a i =
      (SHA256.advance (evalWindow (inputBits a) w) r i).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let q : Fin 32 := ⟨j, hj⟩
  change (readWord w r a i).getLsbD q.val =
    (SHA256.advance (evalWindow (inputBits a) w) r i).toBitVec.getLsbD q.val
  rw [readWord_bit, advanceSystem_sound w r a h i q]
  cases hb : (SHA256.advance (evalWindow (inputBits a) w) r i).toBitVec.getLsbD q.val <;>
    simp [boolVal]

end GordieHowe.Folding.V2SHA256AdvanceGates
