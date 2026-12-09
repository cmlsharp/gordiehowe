-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256CompressTrace

@[expose] public section

/-! Quadratic Boolean gates for the eight SHA-256 feedforward additions. -/

namespace GordieHowe.Folding.V2SHA256FeedforwardGates

open V2SHA256GateCore V2SHA256WordGates V2SHA256RoundGates
open V2SHA256CompressTrace V2WalletHash

def feedforwardWords {ι : Type} (s out : Words ι) : Words ι :=
  ⟨wadd s.a out.a, wadd s.b out.b, wadd s.c out.c, wadd s.d out.d,
   wadd s.e out.e, wadd s.f out.f, wadd s.g out.g, wadd s.h out.h⟩

theorem evalState_feedforwardWords {ι : Type} (bits : ι → Bool)
    (s out : Words ι) :
    evalState bits (feedforwardWords s out) =
      feedforward (evalState bits s) (evalState bits out) := by
  cases s
  cases out
  simp [feedforwardWords, evalState, feedforward, evalBV_wadd]

variable {ι K : Type} [DecidableEq ι] [Field K]

noncomputable def roots (s out : Words ι) : Finset (Gate ι) :=
  Finset.univ.image (fun p : Fin 8 × Fin 32 =>
    outWord (feedforwardWords s out) p.1 p.2)

noncomputable def circuit (s out : Words ι) :
    QuadraticSystem K (Gate ι) := systemMany (roots s out)

theorem honest_holds (s out : Words ι) (bits : ι → Bool) :
    (circuit (K := K) s out).Holds (honest bits) :=
  honest_holds_many (roots s out) bits

theorem sound (s out : Words ι) (a : Gate ι → K)
    (h : (circuit (K := K) s out).Holds a)
    (i : Fin 8) (j : Fin 32) :
    a (outWord (feedforwardWords s out) i j) =
      boolVal ((stateWord
        (feedforward (evalState (inputBits a) s)
          (evalState (inputBits a) out)) i).toBitVec.getLsbD j.val) := by
  have hr : outWord (feedforwardWords s out) i j ∈ roots s out :=
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hs := sound_many (roots := roots s out) a h
    (outWord (feedforwardWords s out) i j) hr
  rw [← evalBV_bit (inputBits a) (outWord (feedforwardWords s out) i) j] at hs
  rw [← evalState_outWord (inputBits a) (feedforwardWords s out) i] at hs
  rw [evalState_feedforwardWords] at hs
  exact hs

end GordieHowe.Folding.V2SHA256FeedforwardGates
