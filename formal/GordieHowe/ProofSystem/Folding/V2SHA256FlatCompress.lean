-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256FeedforwardGates
public import GordieHowe.ProofSystem.Folding.V2SHA256AdvanceGates

@[expose] public section

/-! A single finite quadratic DAG for all 64 rounds of one SHA block. -/

namespace GordieHowe.Folding.V2SHA256FlatCompress

open V2WalletHash V2SHA256GateCore V2SHA256WordGates
open V2SHA256RoundGates V2SHA256AdvanceGates
open V2SHA256FeedforwardGates V2SHA256CompressTrace
open scoped Classical

def constantWord {ι : Type} (r : Fin 64) : Word ι := fun j =>
  if (SHA256.constants.get r).toBitVec.getLsbD j.val then .one else .zero

theorem evalBV_constantWord {ι : Type} (bits : ι → Bool) (r : Fin 64) :
    evalBV bits (constantWord r) = (SHA256.constants.get r).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 32 := ⟨i, hi⟩
  change (evalBV bits (constantWord r)).getLsbD j.val =
    (SHA256.constants.get r).toBitVec.getLsbD j.val
  rw [evalBV_bit]
  change Gate.eval bits
    (if (SHA256.constants.get r).toBitVec.getLsbD j.val then .one else .zero) =
      (SHA256.constants.get r).toBitVec.getLsbD j.val
  cases h : (SHA256.constants.get r).toBitVec.getLsbD j.val <;>
    simp [Gate.eval]

def symbolicStep {ι : Type} (p : Words ι × Window ι) (r : Fin 64) :
    Words ι × Window ι :=
  (roundWords p.1 (p.2 0) (constantWord r), advanceWords p.2 r)

def compressWords {ι : Type} (s : Words ι) (w : Window ι) : Words ι :=
  feedforwardWords s ((List.finRange 64).foldl symbolicStep (s, w)).1

def evalFrame {ι : Type} (bits : ι → Bool) (p : Words ι × Window ι) :
    V2SHA256CompressTrace.Frame :=
  (evalState bits p.1, Vector.ofFn (evalWindow bits p.2))

theorem evalFrame_step {ι : Type} (bits : ι → Bool)
    (p : Words ι × Window ι) (r : Fin 64) :
    evalFrame bits (symbolicStep p r) = nativeStep (evalFrame bits p) r := by
  apply Prod.ext
  · simp only [evalFrame, symbolicStep, nativeStep, get_ofFn_fun]
    simpa only [evalBV_constantWord, evalWindow, UInt32.ofBitVec_toBitVec] using
      evalState_roundWords bits p.1 (p.2 0) (constantWord r)
  · apply Vector.ext
    intro i hi
    simp [evalFrame, symbolicStep, nativeStep,
      evalWindow_advanceWords, get_ofFn_fun]

theorem evalFrame_fold {ι : Type} (bits : ι → Bool)
    (l : List (Fin 64)) (p : Words ι × Window ι) :
    evalFrame bits (l.foldl symbolicStep p) = l.foldl nativeStep (evalFrame bits p) := by
  induction l generalizing p with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [ih, evalFrame_step]

/-- Evaluation of the complete Boolean DAG agrees with the wallet's exact
64-round compression and feedforward. -/
theorem evalState_compressWords {ι : Type} (bits : ι → Bool)
    (s : Words ι) (w : Window ι) :
    evalState bits (compressWords s w) =
      SHA256.compress (evalState bits s) (evalWindow bits w) := by
  rw [compressWords, evalState_feedforwardWords]
  have hf := evalFrame_fold bits (List.finRange 64) (s, w)
  have hs := congrArg Prod.fst hf
  change evalState bits ((List.finRange 64).foldl symbolicStep (s, w)).1 =
    ((List.finRange 64).foldl nativeStep
      (evalState bits s, Vector.ofFn (evalWindow bits w))).1 at hs
  rw [hs]
  rfl

variable {ι K : Type} [DecidableEq ι] [Field K]

noncomputable def roots (s : Words ι) (w : Window ι) : Finset (Gate ι) :=
  Finset.univ.image (fun p : Fin 8 × Fin 32 => outWord (compressWords s w) p.1 p.2)

noncomputable def circuit (s : Words ι) (w : Window ι) :
    QuadraticSystem K (Gate ι) := systemMany (roots s w)

theorem honest_holds (s : Words ι) (w : Window ι) (bits : ι → Bool) :
    (circuit (K := K) s w).Holds (honest bits) :=
  honest_holds_many (roots s w) bits

theorem sound (s : Words ι) (w : Window ι) (a : Gate ι → K)
    (h : (circuit (K := K) s w).Holds a) (i : Fin 8) (j : Fin 32) :
    a (outWord (compressWords s w) i j) =
      boolVal ((stateWord
        (SHA256.compress (evalState (inputBits a) s)
          (evalWindow (inputBits a) w)) i).toBitVec.getLsbD j.val) := by
  have hr : outWord (compressWords s w) i j ∈ roots s w :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hs := sound_many (roots := roots s w) a h
    (outWord (compressWords s w) i j) hr
  rw [← evalBV_bit (inputBits a) (outWord (compressWords s w) i) j] at hs
  rw [← evalState_outWord (inputBits a) (compressWords s w) i] at hs
  rw [evalState_compressWords] at hs
  exact hs

end GordieHowe.Folding.V2SHA256FlatCompress
