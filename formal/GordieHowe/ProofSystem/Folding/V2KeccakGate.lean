-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2FiniteGateDAG
public import GordieHowe.Applications.Keccak.Gadgets.Bits

@[expose] public section

/-! A finite quadratic gate DAG for all 24 Keccak-f[1600] rounds. -/

namespace GordieHowe.Folding.V2KeccakGate

open V2SHA256GateCore V2FiniteGateDAG
open GordieHowe.Keccak
open SLHDSA.Concrete.Keccak
open scoped Classical

abbrev Index := Fin 5 × Fin 5 × Fin 64
abbrev GateState (ι : Type) := Fin 5 → Fin 5 → Fin 64 → Gate ι

def evalState {ι : Type} (bits : ι → Bool) (s : GateState ι) : BitState :=
  fun x y z => (s x y z).eval bits

def inputState : GateState Index := fun x y z => .input (x, y, z)

def column {ι : Type} (s : GateState ι) (x : Fin 5) (z : Fin 64) : Gate ι :=
  .bxor (.bxor (.bxor (.bxor (s x 0 z) (s x 1 z)) (s x 2 z)) (s x 3 z)) (s x 4 z)

def theta {ι : Type} (s : GateState ι) : GateState ι :=
  fun x y z => .bxor (s x y z)
    (.bxor (column s (x + 4) z) (column s (x + 1) (z - 1)))

def rho {ι : Type} (s : GateState ι) : GateState ι :=
  fun x y z => s x y (z - Fin.ofNat 64 (rhoOffset x y))

def pi {ι : Type} (s : GateState ι) : GateState ι :=
  fun x y z => s (x + 3 * y) x z

def chi {ι : Type} (s : GateState ι) : GateState ι :=
  fun x y z => .bxor (s x y z)
    (.band (.inv (s (x + 1) y z)) (s (x + 2) y z))

def iota {ι : Type} (c : ℕ) (s : GateState ι) : GateState ι :=
  fun x y z => .bxor (s x y z)
    (if decide (x = 0 ∧ y = 0) && c.testBit z then .one else .zero)

def round {ι : Type} (c : ℕ) (s : GateState ι) : GateState ι :=
  iota c (chi (pi (rho (theta s))))

theorem evalState_round {ι : Type} (bits : ι → Bool)
    (c : ℕ) (s : GateState ι) :
    evalState bits (round c s) = roundBits c (evalState bits s) := by
  funext x y z
  simp only [evalState, round, iota, chi, pi, rho, theta, column,
    roundBits, iotaBits, chiBits, piBits, rhoBits, thetaBits,
    GordieHowe.Keccak.column, Gate.eval]
  cases h : decide (x = 0 ∧ y = 0) && c.testBit z <;> rfl

def permute {ι : Type} (s : GateState ι) : GateState ι :=
  (List.range 24).foldl
    (fun st r => round (roundConstants[r]!).toNat st) s

def bitPermute (s : BitState) : BitState :=
  (List.range 24).foldl
    (fun st r => roundBits (roundConstants[r]!).toNat st) s

theorem evalState_permute {ι : Type} (bits : ι → Bool)
    (s : GateState ι) :
    evalState bits (permute s) = bitPermute (evalState bits s) := by
  have hfold (l : List ℕ) (s : GateState ι) :
      evalState bits
        (l.foldl (fun st r => round (roundConstants[r]!).toNat st) s) =
      l.foldl (fun st r => roundBits (roundConstants[r]!).toNat st)
        (evalState bits s) := by
    induction l generalizing s with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldl_cons]
      rw [ih, evalState_round]
  exact hfold (List.range 24) s

theorem laneBit_f1600 (s : Array UInt64) :
    laneBit (f1600 s) = bitPermute (laneBit s) := by
  have hfold (l : List ℕ) (s : Array UInt64) :
      laneBit (l.foldl (fun st r => SLHDSA.Concrete.Keccak.round st roundConstants[r]!) s) =
      l.foldl (fun st r => roundBits (roundConstants[r]!).toNat st) (laneBit s) := by
    induction l generalizing s with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldl_cons]
      rw [ih, laneBit_round]
  exact hfold (List.range 24) s

noncomputable irreducible_def roots : Finset (Gate Index) :=
  Finset.univ.image (fun q : Index => (permute inputState) q.1 q.2.1 q.2.2)

noncomputable def circuit (K : Type) [Field K] :
    QuadraticSystem K (Option (V2FiniteGateDAG.Cell roots)) :=
  V2FiniteGateDAG.circuit (K := K) roots

theorem honest_holds {K : Type} [Field K] (bits : Index → Bool) :
    (circuit K).Holds (V2FiniteGateDAG.honest roots bits) :=
  V2FiniteGateDAG.honest_holds roots bits

theorem input_bit_count : Fintype.card Index = 1600 := by
  simp [Index]

theorem variable_count {K : Type} [Field K] :
    Fintype.card (Option (V2FiniteGateDAG.Cell roots)) =
      (V2FiniteGateDAG.allocated roots).card + 1 :=
  V2FiniteGateDAG.finite_cell_count roots

theorem equation_count {K : Type} [Field K] :
    Fintype.card (circuit K).Eq =
      (V2FiniteGateDAG.equationCells roots).card :=
  V2FiniteGateDAG.finite_equation_count roots

theorem sound_bit {K : Type} [Field K]
    (a : Option (V2FiniteGateDAG.Cell roots) → K)
    (h : (circuit K).Holds a) (x y : Fin 5) (z : Fin 64) :
    a (V2FiniteGateDAG.embed roots ((permute inputState) x y z)) =
      boolVal ((bitPermute (fun x y z =>
        inputBits (a ∘ V2FiniteGateDAG.embed roots) (x, y, z))) x y z) := by
  have hr : (permute inputState) x y z ∈ roots := by
    rw [roots]
    exact Finset.mem_image.mpr ⟨(x, y, z), Finset.mem_univ _, rfl⟩
  have hs := V2FiniteGateDAG.sound roots a h _ hr
  change a (V2FiniteGateDAG.embed roots ((permute inputState) x y z)) =
    boolVal ((evalState (inputBits (a ∘ V2FiniteGateDAG.embed roots))
      (permute inputState)) x y z) at hs
  rw [evalState_permute] at hs
  have hin : evalState (inputBits (a ∘ V2FiniteGateDAG.embed roots)) inputState =
      (fun x y z => inputBits (a ∘ V2FiniteGateDAG.embed roots) (x, y, z)) := rfl
  rw [hin] at hs
  exact hs

/-- The 1600 constrained output bits are exactly those of the vendored
24-round Keccak-f permutation when the source cells encode its input state. -/
theorem sound_native_bit {K : Type} [Field K]
    (a : Option (V2FiniteGateDAG.Cell roots) → K)
    (h : (circuit K).Holds a) (s : Array UInt64)
    (hinput : (fun x y z => inputBits (a ∘ V2FiniteGateDAG.embed roots)
        (x, y, z)) = laneBit s)
    (x y : Fin 5) (z : Fin 64) :
    a (V2FiniteGateDAG.embed roots ((permute inputState) x y z)) =
      boolVal (laneBit (f1600 s) x y z) := by
  have hs := sound_bit a h x y z
  rw [hinput, ← laneBit_f1600] at hs
  exact hs

end GordieHowe.Folding.V2KeccakGate
