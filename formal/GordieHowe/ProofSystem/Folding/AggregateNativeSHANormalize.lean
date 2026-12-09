-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAEmitter

@[expose] public section

/-!
# Decidable semantic certificate for native gate normalization

One C++ gate has at most four products, so it mentions at most eight wire
indices. `normalCheck` enumerates every Boolean assignment to exactly those
indices. Its soundness theorem applies to any global Boolean assignment with
the designated one and zero wires. This avoids an unproved assumption about
the emitter's `kept` cancellation algorithm.
-/

namespace GordieHowe.Folding.AggregateNativeSHANormalize

open AggregateNativeSHAEmitter

abbrev Term := ℕ × ℕ

def endpoints (ts : List Term) : List ℕ :=
  ts.flatMap fun p => [p.1,p.2]

def support (raw post : List Term) : Finset ℕ :=
  (endpoints raw ++ endpoints post).toFinset

def localBits (S : Finset ℕ) (f : S → Bool) (j : ℕ) : Bool :=
  if j == 0 then true
  else if j == 1 then false
  else if hj : j ∈ S then f ⟨j,hj⟩ else false

def normalCheck (raw post : List Term) : Bool :=
  let S := support raw post
  decide (∀ f : S → Bool,
    gateBool (localBits S f) raw = gateBool (localBits S f) post)

private theorem gateBool_congr (a b : ℕ → Bool) (ts : List Term)
    (h : ∀ p ∈ ts, a p.1 = b p.1 ∧ a p.2 = b p.2) :
    gateBool a ts = gateBool b ts := by
  induction ts with
  | nil => rfl
  | cons p ps ih =>
      have hp := h p (by simp)
      have hps : ∀ q ∈ ps, a q.1 = b q.1 ∧ a q.2 = b q.2 := by
        intro q hq
        exact h q (by simp [hq])
      simp [gateBool, hp.1, hp.2, ih hps]

private theorem raw_endpoint (raw post : List Term) (p : Term)
    (hp : p ∈ raw) :
    p.1 ∈ support raw post ∧ p.2 ∈ support raw post := by
  rcases p with ⟨x,y⟩
  constructor
  · simp [support, endpoints, List.mem_flatMap]
    exact Or.inl ⟨x,y,hp,Or.inl rfl⟩
  · simp [support, endpoints, List.mem_flatMap]
    exact Or.inl ⟨x,y,hp,Or.inr rfl⟩

private theorem post_endpoint (raw post : List Term) (p : Term)
    (hp : p ∈ post) :
    p.1 ∈ support raw post ∧ p.2 ∈ support raw post := by
  rcases p with ⟨x,y⟩
  constructor
  · simp [support, endpoints, List.mem_flatMap]
    exact Or.inr ⟨x,y,hp,Or.inl rfl⟩
  · simp [support, endpoints, List.mem_flatMap]
    exact Or.inr ⟨x,y,hp,Or.inr rfl⟩

theorem normalCheck_sound (raw post : List Term)
    (hcheck : normalCheck raw post = true)
    (bits : ℕ → Bool) (h0 : bits 0 = true) (h1 : bits 1 = false) :
    gateBool bits raw = gateBool bits post := by
  let S := support raw post
  let f : S → Bool := fun j => bits j.val
  have hlocal (j : ℕ) (hj : j ∈ S) : localBits S f j = bits j := by
    by_cases hz : j = 0
    · subst j; simp [localBits, h0]
    by_cases ho : j = 1
    · subst j; simp [localBits, h1]
    simp [localBits, hz, ho, hj, f]
  have hraw : gateBool (localBits S f) raw = gateBool bits raw := by
    apply gateBool_congr
    intro p hp
    obtain ⟨hleft,hright⟩ := raw_endpoint raw post p hp
    exact ⟨hlocal p.1 hleft, hlocal p.2 hright⟩
  have hpost : gateBool (localBits S f) post = gateBool bits post := by
    apply gateBool_congr
    intro p hp
    obtain ⟨hleft,hright⟩ := post_endpoint raw post p hp
    exact ⟨hlocal p.1 hleft, hlocal p.2 hright⟩
  have hall : ∀ f : S → Bool,
      gateBool (localBits S f) raw = gateBool (localBits S f) post := by
    simpa [normalCheck, S] using hcheck
  exact hraw.symm.trans ((hall f).trans hpost)

/-- A normalized corner row has the value of the *original* unsimplified
gate operation. This is the per-gate refinement step used when composing
the independently replayed native SHA call schedule. -/
theorem gate_row_refines_raw (raw post : List Term)
    (hcheck : normalCheck raw post = true)
    (bits : ℕ → Bool) (h0 : bits 0 = true) (h1 : bits 1 = false)
    (out : GF2_256)
    (hrow : termSum (fun j => AggregateNativeSHAGates.bit (bits j)) post + out = 0) :
    out = AggregateNativeSHAGates.bit (gateBool bits raw) := by
  have hn := normalCheck_sound raw post hcheck bits h0 h1
  have hv := (gate_row_iff bits post out).mp hrow
  rw [hn]
  exact hv

/-- The native zero-wire shortcut is semantically exact. -/
theorem zero_shortcut (raw : List Term)
    (hcheck : normalCheck raw [] = true)
    (bits : ℕ → Bool) (h0 : bits 0 = true) (h1 : bits 1 = false) :
    gateBool bits raw = bits 1 := by
  rw [normalCheck_sound raw [] hcheck bits h0 h1]
  simp [gateBool, h1]

/-- The native one-linear-term shortcut returns the preexisting wire. -/
theorem linear_shortcut (raw : List Term) (x : ℕ)
    (hcheck : normalCheck raw [(x,0)] = true)
    (bits : ℕ → Bool) (h0 : bits 0 = true) (h1 : bits 1 = false) :
    gateBool bits raw = bits x := by
  rw [normalCheck_sound raw [(x,0)] hcheck bits h0 h1]
  simp [gateBool, h0]

/-- The two consecutive rows of the native full adder refine its Boolean
sum and carry, even when the C++ emitter skips or cancels source terms. -/
theorem fullAdder_rows (a b carry : ℕ) (sumPost carryPost : List Term)
    (hsumCheck : normalCheck [(a,0),(b,0),(carry,0)] sumPost = true)
    (hcarryCheck : normalCheck [(a,b),(a,carry),(b,carry)] carryPost = true)
    (bits : ℕ → Bool) (h0 : bits 0 = true) (h1 : bits 1 = false)
    (sumOut carryOut : GF2_256)
    (hsumRow : termSum (fun j => AggregateNativeSHAGates.bit (bits j)) sumPost +
      sumOut = 0)
    (hcarryRow : termSum (fun j => AggregateNativeSHAGates.bit (bits j)) carryPost +
      carryOut = 0) :
    sumOut = AggregateNativeSHAGates.bit (bits a ^^ bits b ^^ bits carry) ∧
    carryOut = AggregateNativeSHAGates.bit (Bool.atLeastTwo (bits a) (bits b) (bits carry)) := by
  have hs := gate_row_refines_raw _ _ hsumCheck bits h0 h1 sumOut hsumRow
  have hc := gate_row_refines_raw _ _ hcarryCheck bits h0 h1 carryOut hcarryRow
  constructor
  · have hvalue : AggregateNativeSHAGates.bit
        (gateBool bits [(a,0),(b,0),(carry,0)]) =
        AggregateNativeSHAGates.bit (bits a ^^ bits b ^^ bits carry) := by
      rw [gateBool_correct, AggregateNativeSHAGates.xor3]
      simp [termSum, termValue, h0, AggregateNativeSHAGates.bit, add_assoc]
    exact hs.trans hvalue
  · have hvalue : AggregateNativeSHAGates.bit
        (gateBool bits [(a,b),(a,carry),(b,carry)]) =
        AggregateNativeSHAGates.bit (Bool.atLeastTwo (bits a) (bits b) (bits carry)) := by
      rw [gateBool_correct, AggregateNativeSHAGates.majority]
      simp [termSum, termValue, add_assoc]
    exact hc.trans hvalue

theorem gateBool_sum (bits : ℕ → Bool) (h0 : bits 0 = true)
    (a b carry : ℕ) :
    gateBool bits [(a,0),(b,0),(carry,0)] =
      ((bits a ^^ bits b) ^^ bits carry) := by
  cases ha : bits a <;>
    cases hb : bits b <;>
    cases hc : bits carry <;>
    simp [gateBool, h0, ha, hb, hc]

theorem gateBool_carry (bits : ℕ → Bool) (a b carry : ℕ) :
    gateBool bits [(a,b),(a,carry),(b,carry)] =
      Bool.atLeastTwo (bits a) (bits b) (bits carry) := by
  cases ha : bits a <;>
    cases hb : bits b <;>
    cases hc : bits carry <;>
    simp [gateBool, ha, hb, hc, Bool.atLeastTwo]

theorem gateBool_choice (bits : ℕ → Bool) (h0 : bits 0 = true)
    (e f g : ℕ) :
    gateBool bits [(g,0),(e,f),(e,g)] =
      ((bits e && bits f) ^^ ((!bits e) && bits g)) := by
  cases he : bits e <;>
    cases hf : bits f <;>
    cases hg : bits g <;>
    simp [gateBool, h0, he, hf, hg]

end GordieHowe.Folding.AggregateNativeSHANormalize
