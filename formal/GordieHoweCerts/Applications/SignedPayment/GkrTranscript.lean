-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.Rows
public import GordieHowe.ProofSystem.GKR.HandAt
public import GordieHowe.ProofSystem.FieldProof.NonzeroChallenge

@[expose] public section

/-!
# Assemble the native single-hand GKR transcript

Sent field messages and sampled challenge points are consumed in the order
of `SingleHand::replay`. The parser rejects absent or surplus values; its
result is the dependent transcript accepted by `SingleHand.Rows.readout`.
-/

namespace GordieHowe.Folding.SignedPaymentGkrTranscript

open GordieHowe.IOP GordieHowe.GKR.SingleHand GordieHowe.FieldProof
open GordieHowe.IOP.ProtocolSpec

variable {K : Type} [Field K] [DecidableEq K]

def takeVec (n : ℕ) (xs : List K) : Option ((Fin n → K) × List K) :=
  if h : n ≤ xs.length then
    some ((fun i => xs[i.val]'(lt_of_lt_of_le i.isLt h)), xs.drop n)
  else none

def takeDraw (n : ℕ) : List (List K) → Option ((Fin n → K) × List (List K))
  | [] => none
  | xs :: rest => do
      if h : xs.length = n then
        some ((fun i => xs[i.val]'(by rw [h]; exact i.isLt)), rest)
      else none

def takeScalars : (n : ℕ) → List (List K) →
    Option ((Fin n → K) × List (List K))
  | 0, xs => some (Fin.elim0, xs)
  | n + 1, xs => do
      let (head, xs) ← takeDraw 1 xs
      let (tail, xs) ← takeScalars n xs
      some (Fin.cons (head 0) tail, xs)

def oneTr {dir : Direction} {T : Type} (x : T) :
    (one dir T).Transcript (Fin.last 1) := fun _ => x

def roundsTr : (n : ℕ) → (Fin n → K × K) → (Fin n → K) →
    (rounds K n).Transcript (Fin.last (roundLength n))
  | 0, _, _ => fun i => i.elim0
  | n + 1, m, z =>
      Transcript.join (oneTr (m 0))
        (Transcript.join (oneTr (z 0))
          (roundsTr n (fun i => m i.succ) (fun i => z i.succ)))

def layerTr {Wt : Type} (b : ℕ) (w : Wt)
    (m : Fin b → K × K) (z : Fin b → K) (d : K)
    (r : NonzeroCh K) (ab : K × K) :
    (layerPhase K (NonzeroCh K) Wt b).Transcript (Fin.last (layerLength b)) :=
  Transcript.join (oneTr w)
    (Transcript.join (roundsTr b m z)
      (Transcript.join (oneTr d)
        (Transcript.join (oneTr r) (oneTr ab))))

/-- Decode one layer's two-field round messages, scalar `d`, terminal
pair, and sampled `z`/nonzero `r` challenges. -/
def readLayer {Wt : Type} (b : ℕ) (w : Wt)
    (sent : List K) (draws : List (List K)) : Option
      ((layerPhase K (NonzeroCh K) Wt b).Transcript (Fin.last (layerLength b)) ×
        List K × List (List K)) := do
  let (msg, sent) ← takeVec (2 * b + 3) sent
  let (z, draws) ← takeScalars b draws
  let (r, draws) ← takeDraw 1 draws
  if hr : r 0 = 0 then none else
  let rounds : Fin b → K × K := fun j =>
    (msg ⟨2 * j.val, by omega⟩, msg ⟨2 * j.val + 1, by omega⟩)
  let d := msg ⟨2 * b, by omega⟩
  let ab := (msg ⟨2 * b + 1, by omega⟩, msg ⟨2 * b + 2, by omega⟩)
  some (layerTr b w rounds z d ⟨r 0, by simpa [Finset.mem_singleton] using hr⟩ ab,
    sent, draws)

/-- Later layers consume their point's previous `alpha` and assertion
weights, then their own native messages and draws. The last point contains
the final `alpha`. -/
def readTail : {d : ℕ} → (C : GordieHowe.GKR.Circuit K d) →
    List K → List (List K) → Option
      ((tailSpec K (NonzeroCh K) C).Transcript (Fin.last (tailLength K C)) ×
        List K × List (List K))
  | _, .input _, sent, draws => do
      let (a, draws) ← takeDraw 1 draws
      some (oneTr (a 0), sent, draws)
  | _, .layer (inDim := b) Q tail, sent, draws => do
      let (v, draws) ← takeDraw (1 + assertCount Q) draws
      let w : PointWeights K (assertCount Q) :=
        ⟨v 0, fun j => v ⟨j.val + 1, by omega⟩⟩
      let (layer, sent, draws) ← readLayer b w sent draws
      let (rest, sent, draws) ← readTail tail sent draws
      some (Transcript.join layer rest, sent, draws)

/-- The full dependent single-hand transcript. Every native sent scalar and
every sampled challenge point must be consumed exactly. -/
def readFull {d : ℕ} (S : GordieHowe.GKR.LayeredCircuit K d)
    (sent : List K) (draws : List (List K)) : Option
      ((spec K (NonzeroCh K) (Fin S.outCount) S).Transcript
        (Fin.last (length K S))) := do
  let (v, draws) ← takeDraw (S.outCount + assertCount S.layer) draws
  let w : FirstWeights K (Fin S.outCount) (assertCount S.layer) :=
    ⟨(fun o => v ⟨o.val, by omega⟩),
      (fun j => v ⟨S.outCount + j.val, by omega⟩)⟩
  let (layer, sent, draws) ← readLayer S.inDim w sent draws
  let (rest, sent, draws) ← readTail S.tail sent draws
  if sent.isEmpty && draws.isEmpty then some (Transcript.join layer rest) else none

/-- The actual affine layer rows and terminal input claim, produced by the
formal single-hand verifier on the strictly parsed native transcript. -/
def readout {d : ℕ} (S : GordieHowe.GKR.LayeredCircuit K d)
    (sent : List K) (draws : List (List K)) : Option
      ((Fin S.circuit.depth → GordieHowe.AffineForm K (Fin S.shPads)) ×
        Final K (Fin S.shPads) (2 ^ S.tail.inputDim)) := do
  let tr ← readFull S sent draws
  some (GordieHowe.GKR.SingleHand.readout (nonzeroEmb K) S S.outEmb id tr)

end GordieHowe.Folding.SignedPaymentGkrTranscript
