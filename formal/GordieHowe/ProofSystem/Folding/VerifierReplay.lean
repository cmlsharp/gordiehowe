-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.IssuedWalletProof

@[expose] public section

/-!
# Extracting issued proof bytes from projected verifier executions

A deterministic verifier pauses at a fixed sequence of shared linear maps. Its
state can hold a parser, a transcript, sampled column indices and a failure bit.
The local replay reads the original bytes once and resumes with the prover's
supply of map outputs. Inputs are recomputed from that very execution. The
induction below proves that correct calls force every intermediate state,
including any later data-dependent gather, to equal the literal execution.
-/

namespace GordieHowe.Folding.VerifierReplay

open IssuedWalletProof (PublicBlock ProofBytes accepts publicAt EncodingContract)

variable {K W X S : Type} [Field K] {B b n : ℕ}

structure Program (K W X S : Type) [Field K] (n : ℕ) where
  start : W × X × ByteArray → S
  inputWidth : Fin n → ℕ
  outputWidth : Fin n → ℕ
  map : (s : Fin n) → (Fin (inputWidth s) → K) →ₗ[K] (Fin (outputWidth s) → K)
  args : (s : Fin n) → S → Fin (inputWidth s) → K
  resume : (s : Fin n) → S → (Fin (outputWidth s) → K) → S
  finish : S → Bool

namespace Program

variable (P : Program K W X S n)

abbrev Tape := (s : Fin n) → Fin (P.outputWidth s) → K

/-- Canonical state after a prefix of calls, using the verifier's own maps. -/
def run (pub : W × X × ByteArray) : Fin (n+1) → S :=
  Fin.induction (motive := fun _ => S) (P.start pub)
    (fun s st => P.resume s st (P.map s (P.args s st)))

/-- State after the same prefix with the claimed outputs substituted. -/
def replay (pub : W × X × ByteArray) (t : P.Tape) : Fin (n+1) → S :=
  Fin.induction (motive := fun _ => S) (P.start pub) (fun s st => P.resume s st (t s))

def honestTape (pub : W × X × ByteArray) : P.Tape :=
  fun s => P.map s (P.args s (P.run pub s.castSucc))

theorem replay_honest (pub : W × X × ByteArray) (i : Fin (n+1)) :
    P.replay pub (P.honestTape pub) i = P.run pub i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ s ih =>
    exact congrArg (fun st => P.resume s st (P.honestTape pub s)) ih

/-- Local correctness at the *replayed* inputs suffices, even when later
arguments or transcript branches depend on an earlier output. -/
theorem replay_eq_run (pub : W × X × ByteArray) (t : P.Tape)
    (h : ∀ s, t s = P.map s (P.args s (P.replay pub t s.castSucc)))
    (i : Fin (n+1)) : P.replay pub t i = P.run pub i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ s ih =>
    change P.resume s (P.replay pub t s.castSucc) (t s) =
      P.resume s (P.run pub s.castSucc) (P.map s (P.args s (P.run pub s.castSucc)))
    rw [h s, ih]

def block (hB : 0 < B) (wallet : Fin B → W) (statement : Fin B → X) : PublicBlock W X B where
  nonempty := hB
  wallet := wallet
  statement := statement
  verify w x bytes := P.finish (P.run (w, x, bytes) (Fin.last n))

end Program

/-- Each active index occurs once. All other lanes are zero-padded. -/
structure Layout (B b : ℕ) where
  lane : Fin B → VerifierTrace.Lane b
  slot : VerifierTrace.Lane b → Option (Fin B)
  slot_spec : ∀ l j, slot l = some j ↔ l = lane j

theorem Layout.lookup (L : Layout B b) (j : Fin B) : L.slot (L.lane j) = some j :=
  (L.slot_spec _ _).mpr rfl

theorem Layout.injective (L : Layout B b) : Function.Injective L.lane := by
  intro i j h
  apply Option.some.inj
  rw [← L.lookup i, ← L.lookup j, h]

namespace Program

variable (P : Program K W X S n) (L : Layout B b)
  (hB : 0 < B) (wallet : Fin B → W) (statement : Fin B → X)

/-- The witness contains only per-slot output tapes and the separately bound
issued bytes. Inputs, padding, states, and the acceptance bit are derived. -/
def decode (π : ProofBytes B) (t : Fin B → P.Tape) :
    IssuedWalletProof.TraceEncoding K W X B b n (P.block hB wallet statement) π where
  trace := {
    activeLane := L.lane
    activeLane_injective := L.injective
    statement := publicAt (P.block hB wallet statement) π
    localCheck := fun j _ pub => P.finish (P.replay pub (t j) (Fin.last n)) = true
    inputWidth := P.inputWidth
    outputWidth := P.outputWidth
    map := P.map
    input := fun s l => match L.slot l with
      | none => 0
      | some j => P.args s (P.replay (wallet j, statement j, π j) (t j) s.castSucc)
    output := fun s l => match L.slot l with
      | none => 0
      | some j => t j s }
  public_eq := fun _ => rfl

theorem honest_valid (π : ProofBytes B) (h : accepts (P.block hB wallet statement) π) :
    VerifierTrace.literalValid
      (P.decode L hB wallet statement π (fun j => P.honestTape (wallet j, statement j, π j))).trace := by
  constructor
  · intro j
    change P.finish (P.replay (wallet j, statement j, π j)
      (P.honestTape (wallet j, statement j, π j)) (Fin.last n)) = true
    rw [P.replay_honest]
    exact h j
  · intro s l
    cases hslot : L.slot l with
    | none =>
      simp only [decode, hslot]
      exact (P.map s).map_zero.symm
    | some j =>
      simp only [decode, hslot]
      exact (congrArg (fun st => P.map s (P.args s st))
        (P.replay_honest (wallet j, statement j, π j) s.castSucc)).symm

theorem extract (π : ProofBytes B) (t : Fin B → P.Tape)
    (h : VerifierTrace.literalValid (P.decode L hB wallet statement π t).trace) :
    accepts (P.block hB wallet statement) π := by
  intro j
  have hargs (s : Fin n) :
      t j s = P.map s (P.args s (P.replay (wallet j, statement j, π j) (t j) s.castSucc)) := by
    have hs := h.2 s (L.lane j)
    simp only [decode, L.lookup] at hs
    exact hs
  have hj := h.1 j
  change P.finish (P.replay (wallet j, statement j, π j) (t j) (Fin.last n)) = true at hj
  rw [P.replay_eq_run _ _ hargs] at hj
  exact hj

/-- Instantiates both byte-encoding obligations from deterministic verifier
code. A concrete wallet still has to provide its parser and schedule. -/
def contract : EncodingContract K W X B b n (P.block hB wallet statement) where
  Witness := fun _ => Fin B → P.Tape
  decode := P.decode L hB wallet statement
  honestWitness := fun π _ j => P.honestTape (wallet j, statement j, π j)
  honest_valid := P.honest_valid L hB wallet statement
  extract := P.extract L hB wallet statement

open scoped Classical in
/-- For this compiler, one common lane challenge suffices for every site.
A rejected ordered byte witness with a fixed tape passes for at most a
`b / |K|` fraction, with no factor for the number of map calls. -/
theorem rejected_shared_count [Fintype K] (π : ProofBytes B) (t : Fin B → P.Tape)
    (hrej : ¬ accepts (P.block hB wallet statement) π) :
    (Finset.univ.filter fun r : Fin b → K =>
      VerifierTrace.projectedValid (P.decode L hB wallet statement π t).trace (fun _ => r)).card *
        Fintype.card K ≤ b * Fintype.card K ^ b := by
  let C := (P.decode L hB wallet statement π t).trace
  have hbad : ¬ VerifierTrace.literalValid C := fun h =>
    hrej (P.extract L hB wallet statement π t h)
  rcases VerifierTrace.invalid_dichotomy C hbad with ⟨j, hj⟩ | ⟨s, l, hs⟩
  · change (Finset.univ.filter fun r : Fin b → K =>
      VerifierTrace.projectedValid C (fun _ => r)).card * _ ≤ _
    have hempty : (Finset.univ.filter fun r : Fin b → K =>
        VerifierTrace.projectedValid C (fun _ => r)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact hj ((Finset.mem_filter.mp hr).2.1 j)
    simp [hempty]
  · exact VerifierTrace.false_accept_shared C s ⟨l, hs⟩

end Program
end GordieHowe.Folding.VerifierReplay
