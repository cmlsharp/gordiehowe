-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256RoundGates

@[expose] public section

/-!
# One checkpointed SHA-256 round

The circuit has 320 Boolean input cells: eight state words, the current
schedule word, and the FIPS round constant. Its finite quadratic system
constrains every output bit. The result can be composed with explicit
equalities between a round's output cells and the next round's input cells.
-/

namespace GordieHowe.Folding.V2SHA256StepCircuit

open V2SHA256GateCore V2SHA256WordGates V2SHA256RoundGates V2WalletHash

abbrev Input := Fin 10 × Fin 32

def inputWord (role : Fin 10) : Word Input := fun j => .input (role, j)

def source : Words Input :=
  ⟨inputWord 0, inputWord 1, inputWord 2, inputWord 3,
   inputWord 4, inputWord 5, inputWord 6, inputWord 7⟩

def messageWord : Word Input := inputWord 8
def constantWord : Word Input := inputWord 9

noncomputable def circuit (K : Type) [Field K] :
    QuadraticSystem K (Gate Input) :=
  roundSystem source messageWord constantWord

variable {K : Type} [Field K]

/-- A concrete assignment connects committed round inputs and output cells
to two SHA states and the two other words. -/
structure ValidRound (pre next : SHA256.State) (message constant : UInt32) where
  assignment : Gate Input → K
  gates : (circuit K).Holds assignment
  pre_eq : evalState (inputBits assignment) source = pre
  message_eq : ⟨evalBV (inputBits assignment) messageWord⟩ = message
  constant_eq : ⟨evalBV (inputBits assignment) constantWord⟩ = constant
  output_eq : ∀ i : Fin 8,
    (⟨readWord source messageWord constantWord assignment i⟩ : UInt32) =
      stateWord next i

private theorem state_ext (s t : SHA256.State)
    (h : ∀ i : Fin 8, stateWord s i = stateWord t i) : s = t := by
  cases s with
  | mk a b c d e f g hh =>
    cases t with
    | mk a' b' c' d' e' f' g' hh' =>
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      have h4 := h 4
      have h5 := h 5
      have h6 := h 6
      have h7 := h 7
      simp only [stateWord, Vector.get] at h0 h1 h2 h3 h4 h5 h6 h7
      cases h0; cases h1; cases h2; cases h3
      cases h4; cases h5; cases h6; cases h7
      rfl

/-- Every valid quadratic round witness forces the native SHA transition. -/
theorem ValidRound.sound {pre next : SHA256.State} {message constant : UInt32}
    (h : ValidRound (K := K) pre next message constant) :
    next = SHA256.round pre message constant := by
  apply state_ext
  intro i
  have hr := readWord_eq_native source messageWord constantWord h.assignment h.gates i
  have ho := h.output_eq i
  calc
    stateWord next i = ⟨readWord source messageWord constantWord h.assignment i⟩ := ho.symm
    _ = stateWord (SHA256.round (evalState (inputBits h.assignment) source)
          ⟨evalBV (inputBits h.assignment) messageWord⟩
          ⟨evalBV (inputBits h.assignment) constantWord⟩) i := by
      exact UInt32.toBitVec_inj.mp hr
    _ = stateWord (SHA256.round pre message constant) i := by
      simp only [h.pre_eq, h.message_eq, h.constant_eq]

/-- Honest Boolean input cells always have a satisfying witness whose
decoded output is the native SHA-256 transition. -/
noncomputable def honest_round (bits : Input → Bool) :
    ValidRound (K := K) (evalState bits source)
      (SHA256.round (evalState bits source)
        ⟨evalBV bits messageWord⟩ ⟨evalBV bits constantWord⟩)
      ⟨evalBV bits messageWord⟩ ⟨evalBV bits constantWord⟩ := by
  refine ⟨honest bits, roundSystem_honest source messageWord constantWord bits,
    ?_, ?_, ?_, ?_⟩
  · simp [inputBits_honest]
  · simp [inputBits_honest]
  · simp [inputBits_honest]
  · intro i
    rw [readWord_eq_native source messageWord constantWord
      (honest bits) (roundSystem_honest source messageWord constantWord bits) i]
    simp [inputBits_honest]

def encodeBits (words : Fin 10 → UInt32) (p : Input) : Bool :=
  (words p.1).toBitVec.getLsbD p.2.val

theorem evalBV_inputWord_encode (words : Fin 10 → UInt32) (role : Fin 10) :
    evalBV (encodeBits words) (inputWord role) = (words role).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 32 := ⟨i, hi⟩
  change (evalBV (encodeBits words) (inputWord role)).getLsbD j.val =
    (words role).toBitVec.getLsbD j.val
  rw [evalBV_bit]
  rfl

def nativeInputs (pre : SHA256.State) (message constant : UInt32) :
    Fin 10 → UInt32 := fun i =>
  match i.val with
  | 0 => pre.a
  | 1 => pre.b
  | 2 => pre.c
  | 3 => pre.d
  | 4 => pre.e
  | 5 => pre.f
  | 6 => pre.g
  | 7 => pre.h
  | 8 => message
  | _ => constant

theorem nativeInputs_state (pre : SHA256.State)
    (message constant : UInt32) :
    evalState (encodeBits (nativeInputs pre message constant)) source = pre := by
  cases pre
  simp [evalState, source, evalBV_inputWord_encode, nativeInputs]

theorem nativeInputs_message (pre : SHA256.State)
    (message constant : UInt32) :
    (⟨evalBV (encodeBits (nativeInputs pre message constant)) messageWord⟩ : UInt32) =
      message := by
  simp [messageWord, evalBV_inputWord_encode, nativeInputs]

theorem nativeInputs_constant (pre : SHA256.State)
    (message constant : UInt32) :
    (⟨evalBV (encodeBits (nativeInputs pre message constant)) constantWord⟩ : UInt32) =
      constant := by
  simp [constantWord, evalBV_inputWord_encode, nativeInputs]

/-- Every native state, message word, and constant has a satisfying quadratic
round witness. -/
noncomputable def honest_native (pre : SHA256.State)
    (message constant : UInt32) :
    ValidRound (K := K) pre (SHA256.round pre message constant)
      message constant := by
  simpa only [nativeInputs_state pre message constant,
    nativeInputs_message pre message constant,
    nativeInputs_constant pre message constant] using
    (honest_round (K := K) (encodeBits (nativeInputs pre message constant)))

end GordieHowe.Folding.V2SHA256StepCircuit
