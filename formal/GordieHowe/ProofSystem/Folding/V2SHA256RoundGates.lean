-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256WordGates

@[expose] public section

namespace GordieHowe.Folding.V2SHA256RoundGates

open V2SHA256GateCore V2SHA256WordGates V2WalletHash
open scoped Classical

private theorem rotate2 (x : UInt32) :
    SHA256.rotate x 2 = ⟨x.toBitVec.rotateRight 2⟩ := by
  cases x
  rw [BitVec.rotateRight_def]
  rfl

private theorem rotate6 (x : UInt32) :
    SHA256.rotate x 6 = ⟨x.toBitVec.rotateRight 6⟩ := by
  cases x
  rw [BitVec.rotateRight_def]
  rfl

private theorem rotate11 (x : UInt32) :
    SHA256.rotate x 11 = ⟨x.toBitVec.rotateRight 11⟩ := by
  cases x
  rw [BitVec.rotateRight_def]
  rfl

private theorem rotate13 (x : UInt32) :
    SHA256.rotate x 13 = ⟨x.toBitVec.rotateRight 13⟩ := by
  cases x
  rw [BitVec.rotateRight_def]
  rfl

private theorem rotate22 (x : UInt32) :
    SHA256.rotate x 22 = ⟨x.toBitVec.rotateRight 22⟩ := by
  cases x
  rw [BitVec.rotateRight_def]
  rfl

private theorem rotate25 (x : UInt32) :
    SHA256.rotate x 25 = ⟨x.toBitVec.rotateRight 25⟩ := by
  cases x
  rw [BitVec.rotateRight_def]
  rfl

structure Words (ι : Type) where
  a : Word ι
  b : Word ι
  c : Word ι
  d : Word ι
  e : Word ι
  f : Word ι
  g : Word ι
  h : Word ι

def evalState {ι : Type} (bits : ι → Bool) (s : Words ι) : SHA256.State :=
  ⟨⟨evalBV bits s.a⟩, ⟨evalBV bits s.b⟩, ⟨evalBV bits s.c⟩, ⟨evalBV bits s.d⟩,
   ⟨evalBV bits s.e⟩, ⟨evalBV bits s.f⟩, ⟨evalBV bits s.g⟩, ⟨evalBV bits s.h⟩⟩

def roundWords {ι : Type} (s : Words ι) (word k : Word ι) : Words ι := Id.run do
  let s1 := wxor (wxor (ror s.e 6) (ror s.e 11)) (ror s.e 25)
  let ch := choose s.e s.f s.g
  let t1 := wadd (wadd (wadd (wadd s.h s1) ch) k) word
  let s0 := wxor (wxor (ror s.a 2) (ror s.a 13)) (ror s.a 22)
  let maj := majority s.a s.b s.c
  return ⟨wadd (wadd t1 s0) maj, s.a, s.b, s.c,
    wadd s.d t1, s.e, s.f, s.g⟩

theorem evalState_roundWords {ι : Type} (bits : ι → Bool)
    (s : Words ι) (word k : Word ι) :
    evalState bits (roundWords s word k) =
      SHA256.round (evalState bits s) ⟨evalBV bits word⟩ ⟨evalBV bits k⟩ := by
  cases s with
  | mk a b c d e f g h =>
    simp only [roundWords, evalState, SHA256.round]
    congr 1 <;>
      simp [evalBV_wadd, evalBV_wxor, evalBV_ror, evalBV_choose,
        evalBV_majority, rotate2, rotate6,
        rotate11, rotate13, rotate22, rotate25]

/-- The eight 32-bit output words of a round are all constrained by one
finite degree-two system. -/
def outWord {ι : Type} (s : Words ι) (i : Fin 8) : Word ι :=
  (⟨#[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h], rfl⟩ : Vector (Word ι) 8).get i

def stateWord (s : SHA256.State) (i : Fin 8) : UInt32 :=
  (⟨#[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h], rfl⟩ : Vector UInt32 8).get i

theorem evalState_outWord {ι : Type} (bits : ι → Bool) (s : Words ι) (i : Fin 8) :
    (stateWord (evalState bits s) i).toBitVec = evalBV bits (outWord s i) := by
  fin_cases i <;> rfl

variable {ι K : Type} [DecidableEq ι] [Field K]

noncomputable def roundRoots (s : Words ι) (word k : Word ι) : Finset (Gate ι) :=
  Finset.univ.image (fun p : Fin 8 × Fin 32 =>
    outWord (roundWords s word k) p.1 p.2)

noncomputable def roundSystem (s : Words ι) (word k : Word ι) :
    QuadraticSystem K (Gate ι) := systemMany (roundRoots s word k)

theorem roundSystem_honest (s : Words ι) (word k : Word ι)
    (bits : ι → Bool) :
    (roundSystem (K := K) s word k).Holds (honest bits) :=
  honest_holds_many (roundRoots s word k) bits

/-- Every accepted round output bit equals the corresponding bit of the
native SHA-256 round on the committed input bits. -/
theorem roundSystem_sound (s : Words ι) (word k : Word ι)
    (a : Gate ι → K) (h : (roundSystem (K := K) s word k).Holds a)
    (i : Fin 8) (j : Fin 32) :
    a (outWord (roundWords s word k) i j) =
      boolVal ((stateWord
        (SHA256.round (evalState (inputBits a) s)
          ⟨evalBV (inputBits a) word⟩ ⟨evalBV (inputBits a) k⟩) i).toBitVec.getLsbD j.val) := by
  have hr : outWord (roundWords s word k) i j ∈ roundRoots s word k :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hs := sound_many (roots := roundRoots s word k) a h
    (outWord (roundWords s word k) i j) hr
  rw [← evalBV_bit (inputBits a) (outWord (roundWords s word k) i) j] at hs
  rw [← evalState_outWord (inputBits a) (roundWords s word k) i] at hs
  rw [evalState_roundWords] at hs
  exact hs

noncomputable def readWord (s : Words ι) (word k : Word ι)
    (a : Gate ι → K) (i : Fin 8) : BitVec 32 :=
  (BitVec.ofBoolListLE (List.ofFn (fun j : Fin 32 =>
    decide (a (outWord (roundWords s word k) i j) = 1)))).cast (by simp)

omit [DecidableEq ι] in
theorem readWord_bit (s : Words ι) (word k : Word ι)
    (a : Gate ι → K) (i : Fin 8) (j : Fin 32) :
    (readWord s word k a i).getLsbD j.val =
      decide (a (outWord (roundWords s word k) i j) = 1) := by
  simp only [readWord, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp [j.isLt])]
  simp only [List.getElem_ofFn, Option.getD_some]

/-- The concrete word decoded from a satisfying gate witness is exactly the
native SHA-256 round output, not merely an unconstrained claimed word. -/
theorem readWord_eq_native (s : Words ι) (word k : Word ι)
    (a : Gate ι → K) (h : (roundSystem (K := K) s word k).Holds a)
    (i : Fin 8) :
    readWord s word k a i =
      (stateWord (SHA256.round (evalState (inputBits a) s)
        ⟨evalBV (inputBits a) word⟩ ⟨evalBV (inputBits a) k⟩) i).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let q : Fin 32 := ⟨j, hj⟩
  change (readWord s word k a i).getLsbD q.val =
    (stateWord (SHA256.round (evalState (inputBits a) s)
      ⟨evalBV (inputBits a) word⟩ ⟨evalBV (inputBits a) k⟩) i).toBitVec.getLsbD q.val
  rw [readWord_bit]
  rw [roundSystem_sound s word k a h i q]
  cases hb : (stateWord (SHA256.round (evalState (inputBits a) s)
    ⟨evalBV (inputBits a) word⟩ ⟨evalBV (inputBits a) k⟩) i).toBitVec.getLsbD q.val <;>
    simp [boolVal]

end GordieHowe.Folding.V2SHA256RoundGates
