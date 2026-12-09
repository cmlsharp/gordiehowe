-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256AdvanceGates

@[expose] public section

/-! A fixed 512-bit input layout for the SHA-256 schedule window circuit. -/

namespace GordieHowe.Folding.V2SHA256WindowCircuit

open V2SHA256GateCore V2SHA256WordGates V2SHA256AdvanceGates V2WalletHash

abbrev Input := Fin 16 × Fin 32

def source : Window Input := fun i j => .input (i, j)

noncomputable def circuit (K : Type) [Field K] (r : Fin 64) :
    QuadraticSystem K (Gate Input) := advanceSystem source r

variable {K : Type} [Field K]

structure ValidAdvance (pre next : Fin 16 → UInt32) (r : Fin 64) where
  assignment : Gate Input → K
  gates : (circuit K r).Holds assignment
  pre_eq : evalWindow (inputBits assignment) source = pre
  output_eq : ∀ i : Fin 16,
    (⟨readWord source r assignment i⟩ : UInt32) = next i

theorem ValidAdvance.sound {pre next : Fin 16 → UInt32} {r : Fin 64}
    (h : ValidAdvance (K := K) pre next r) :
    next = SHA256.advance pre r := by
  funext i
  have hr := readWord_eq_native source r h.assignment h.gates i
  calc
    next i = ⟨readWord source r h.assignment i⟩ := (h.output_eq i).symm
    _ = SHA256.advance (evalWindow (inputBits h.assignment) source) r i :=
      UInt32.toBitVec_inj.mp hr
    _ = SHA256.advance pre r i := by simp only [h.pre_eq]

noncomputable def honest_advance (bits : Input → Bool) (r : Fin 64) :
    ValidAdvance (K := K) (evalWindow bits source)
      (SHA256.advance (evalWindow bits source) r) r := by
  refine ⟨honest bits, advanceSystem_honest source r bits, ?_, ?_⟩
  · simp [inputBits_honest]
  · intro i
    rw [readWord_eq_native source r (honest bits) (advanceSystem_honest source r bits) i]
    simp [inputBits_honest]

def encodeBits (pre : Fin 16 → UInt32) (p : Input) : Bool :=
  (pre p.1).toBitVec.getLsbD p.2.val

theorem evalBV_source_encode (pre : Fin 16 → UInt32) (i : Fin 16) :
    evalBV (encodeBits pre) (source i) = (pre i).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let q : Fin 32 := ⟨j, hj⟩
  change (evalBV (encodeBits pre) (source i)).getLsbD q.val =
    (pre i).toBitVec.getLsbD q.val
  rw [evalBV_bit]
  rfl

theorem evalWindow_source_encode (pre : Fin 16 → UInt32) :
    evalWindow (encodeBits pre) source = pre := by
  funext i
  exact UInt32.toBitVec_inj.mp (evalBV_source_encode pre i)

/-- Every native 16-word schedule window has a satisfying quadratic witness
for its next window. -/
noncomputable def honest_native (pre : Fin 16 → UInt32) (r : Fin 64) :
    ValidAdvance (K := K) pre (SHA256.advance pre r) r := by
  simpa only [evalWindow_source_encode pre] using
    (honest_advance (K := K) (encodeBits pre) r)

end GordieHowe.Folding.V2SHA256WindowCircuit
