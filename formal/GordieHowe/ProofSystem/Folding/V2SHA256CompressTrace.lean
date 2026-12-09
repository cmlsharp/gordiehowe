-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256StepCircuit
public import GordieHowe.ProofSystem.Folding.V2SHA256WindowCircuit

@[expose] public section

/-!
# Checkpointed SHA-256 compression trace

Each of the 64 rounds carries an independent 320-input quadratic round
witness and a 512-input quadratic schedule witness. The next frame's state
and schedule are linked to the outputs. The trace is checked against the
exact `SHA256.compress` state transition, including feedforward.
-/

namespace GordieHowe.Folding.V2SHA256CompressTrace

open V2WalletHash

abbrev Frame := SHA256.State × Vector UInt32 16

def nativeStep (p : Frame) (r : Fin 64) : Frame :=
  (SHA256.round p.1 (p.2.get 0) (SHA256.constants.get r),
    Vector.ofFn (SHA256.advance p.2.get r))

structure Trace (K : Type) [Field K] (s : SHA256.State)
    (words : Fin 16 → UInt32) where
  frame : Fin 65 → Frame
  initial : frame 0 = (s, Vector.ofFn words)
  round : ∀ r : Fin 64,
    V2SHA256StepCircuit.ValidRound (K := K)
      (frame r.castSucc).1 (frame r.succ).1
      ((frame r.castSucc).2.get 0) (SHA256.constants.get r)
  schedule : ∀ r : Fin 64,
    V2SHA256WindowCircuit.ValidAdvance (K := K)
      (frame r.castSucc).2.get (frame r.succ).2.get r

variable {K : Type} [Field K] {s : SHA256.State}
  {words : Fin 16 → UInt32}

theorem Trace.step (t : Trace K s words) (r : Fin 64) :
    nativeStep (t.frame r.castSucc) r = t.frame r.succ := by
  apply Prod.ext
  · exact (t.round r).sound.symm
  · apply Vector.ext
    intro i hi
    calc
      (nativeStep (t.frame r.castSucc) r).2[i] =
          SHA256.advance (t.frame r.castSucc).2.get r ⟨i, hi⟩ := by
        simp [nativeStep]
      _ = (t.frame r.succ).2.get ⟨i, hi⟩ :=
        congrFun (t.schedule r).sound.symm ⟨i, hi⟩
      _ = (t.frame r.succ).2[i] := by rfl

/-- The finite trace cannot diverge from the native SHA round fold. -/
theorem Trace.foldPrefix (t : Trace K s words) (n : Nat) (hn : n ≤ 64) :
    (List.finRange n).foldl
      (fun p (r : Fin n) => nativeStep p ⟨r.val, by omega⟩)
      (t.frame 0) = t.frame ⟨n, by omega⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n ≤ 64 := by omega
    rw [List.finRange_succ_last, List.foldl_append]
    simp only [List.foldl_map, List.foldl_cons, List.foldl_nil]
    change nativeStep
      ((List.finRange n).foldl
        (fun p (r : Fin n) => nativeStep p ⟨r.val, by omega⟩)
        (t.frame 0)) ⟨n, by omega⟩ = t.frame ⟨n + 1, by omega⟩
    rw [ih hn']
    have hs := t.step (⟨n, by omega⟩ : Fin 64)
    simpa using hs

theorem Trace.final (t : Trace K s words) :
    (List.finRange 64).foldl nativeStep (s, Vector.ofFn words) = t.frame 64 := by
  have h := t.foldPrefix 64 (by omega)
  simpa [t.initial] using h

def feedforward (s out : SHA256.State) : SHA256.State :=
  ⟨s.a + out.a, s.b + out.b, s.c + out.c, s.d + out.d,
   s.e + out.e, s.f + out.f, s.g + out.g, s.h + out.h⟩

/-- A complete sequence of linked quadratic witnesses authenticates the
native SHA-256 compression, including the eight feedforward additions. -/
theorem Trace.compress_eq (t : Trace K s words) :
    SHA256.compress s words = feedforward s (t.frame 64).1 := by
  unfold SHA256.compress
  change feedforward s ((List.finRange 64).foldl nativeStep
    (s, Vector.ofFn words)).1 = feedforward s (t.frame 64).1
  rw [t.final]

def nativeFrames (s : SHA256.State) (words : Fin 16 → UInt32) :
    Fin 65 → Frame := fun i =>
  (List.finRange i.val).foldl
    (fun p (r : Fin i.val) => nativeStep p ⟨r.val, by have := i.isLt; omega⟩)
    (s, Vector.ofFn words)

theorem nativeFrames_initial (s : SHA256.State) (words : Fin 16 → UInt32) :
    nativeFrames s words 0 = (s, Vector.ofFn words) := by
  rfl

theorem nativeFrames_step (s : SHA256.State) (words : Fin 16 → UInt32)
    (r : Fin 64) :
    nativeFrames s words r.succ = nativeStep (nativeFrames s words r.castSucc) r := by
  simp only [nativeFrames, Fin.val_succ, Fin.val_castSucc]
  rw [List.finRange_succ_last, List.foldl_append]
  simp only [List.foldl_map, List.foldl_cons, List.foldl_nil]
  rfl

theorem get_ofFn (f : Fin 16 → UInt32) (i : Fin 16) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  congr 1

theorem get_ofFn_fun (f : Fin 16 → UInt32) :
    (Vector.ofFn f).get = f := funext (get_ofFn f)

/-- The checkpointed compression witness exists for every native initial
state and 16-word block. -/
noncomputable def honestTrace (s : SHA256.State) (words : Fin 16 → UInt32) :
    Trace K s words where
  frame := nativeFrames s words
  initial := nativeFrames_initial s words
  round := by
    intro r
    rw [nativeFrames_step]
    exact V2SHA256StepCircuit.honest_native
      (nativeFrames s words r.castSucc).1
      ((nativeFrames s words r.castSucc).2.get 0) (SHA256.constants.get r)
  schedule := by
    intro r
    rw [nativeFrames_step]
    simpa only [nativeStep, get_ofFn_fun] using
      (V2SHA256WindowCircuit.honest_native (K := K)
        (nativeFrames s words r.castSucc).2.get r)

end GordieHowe.Folding.V2SHA256CompressTrace
