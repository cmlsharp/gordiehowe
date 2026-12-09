-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHASchedule
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHALeaf

@[expose] public section

/-!
# Variable-block replay of the native quadratic SHA emitter

The replay has one `compressFromWords` call per padded 64-byte block.
It records the same gate, helper, round, expansion and feed records as the
checked two-block parent replay. The schedule checker compares every raw
row with a native trace and checks the complete wiring across all blocks.
-/

namespace GordieHowe.Folding.AggregateNativeSHAGenericSchedule

open AggregateNativeSHASchedule AggregateNativeSHATrace

def messageWordsFrom (slot : ℕ → Wire) (block : ℕ) : Array Word :=
  (List.range 16 |>.map fun j =>
    (List.range 32 |>.map fun i =>
      slot (512*block + 32*j + 8*(3-i/8) + i%8)).toArray).toArray

def compressPrefix (slot : ℕ → Wire) :
    (n : ℕ) → StateM Builder (Array Word)
  | 0 => pure initialState
  | n+1 => do
    let prior ← compressPrefix slot n
    compressFromWords prior n (messageWordsFrom slot n)

def outputWires (s : Array Word) : Array Wire :=
  (List.range 256 |>.map fun i =>
    (s[i/32]!)[8*(3-(i/8)%4)+i%8]!).toArray

def hashBlocks (slot : ℕ → Wire) (n : ℕ) : StateM Builder (Array Wire) := do
  let state ← compressPrefix slot n
  return outputWires state

def replayFrom (slot : ℕ → Wire) (n base : ℕ) : Array Wire × Builder :=
  (hashBlocks slot n).run { next := base }

def replay (slot : ℕ → Wire) (n : ℕ) : Array Wire × Builder :=
  replayFrom slot n 258

/-- The C++ byte-aligned `hash_bytes` padding, expressed as wire addresses.
`source` already includes any literal role byte. The input bits within each
byte are least-significant first. -/
def paddedSlot (source : Array Wire) (paddedBytes p : ℕ) : Wire :=
  if p < source.size then source[p]!
  else if p/8 = source.size/8 then lit (p%8 = 7)
  else if paddedBytes - 8 ≤ p/8 ∧ p/8 < paddedBytes then
    lit (source.size.testBit
      (8*(paddedBytes-1-p/8)+p%8))
  else 1

/-- The signed H tag is a literal. Nonce and column bits occupy consecutive
source wires 2 through 7681, before any SHA gate output is allocated. -/
def leafSource : Array Wire :=
  (List.range 7688 |>.map fun p =>
    if p < 8 then lit (p = 0) else p-6).toArray

theorem leafSource_size : leafSource.size = 7688 := by
  simp only [leafSource, List.size_toArray, List.length_map, List.length_range]

def leafSlot : ℕ → Wire := paddedSlot leafSource 1024

def leafReplay : Array Wire × Builder := replayFrom leafSlot 16 7682

/-- Every indexed helper record is checked against its generating gate calls;
the numeric round/expansion/feed constraints are parameterized by depth. -/
def helperCheck (slot : ℕ → Wire) (n : ℕ) (b : Builder) : Bool :=
  b.addsCheck &&
  b.sigmas.all (fun r => r.shapeCheck b) &&
  b.choices.all (fun r => r.shapeCheck b) &&
  b.majorities.all (fun r => r.shapeCheck b) &&
  b.rounds.all (fun r => decide (r.LayoutWith (messageWordsFrom slot) b)) &&
  b.expansions.all (fun r => r.shapeCheck b) &&
  b.feeds.all (fun r => r.shapeCheck b) &&
  decide (b.rounds.size = 64*n ∧ b.expansions.size = 48*n ∧
    b.feeds.size = n ∧
    (n = 0 ∨ (b.rounds[0]!).input = initialState) ∧
    (∀ i : Fin (64*n),
      (b.rounds[i.val]!).block = i.val/64 ∧
      (b.rounds[i.val]!).index = i.val%64) ∧
    (∀ i : Fin (64*n-1), i.val%64 < 63 →
      (b.rounds[i.val+1]!).input = (b.rounds[i.val]!).output) ∧
    (∀ i : Fin (48*n),
      let k := (i.val/48)*64+16+i.val%48
      let e := b.expansions[i.val]!
      e.block = i.val/48 ∧ e.index = 16+i.val%48 ∧
      (b.rounds[k]!).word = e.out ∧
      e.w16 = (b.rounds[k-16]!).word ∧
      e.w15 = (b.rounds[k-15]!).word ∧
      e.w7 = (b.rounds[k-7]!).word ∧
      e.w2 = (b.rounds[k-2]!).word) ∧
    (∀ i : Fin n,
      let feed := b.feeds[i.val]!
      feed.block = i.val ∧
      feed.input = (if i.val = 0 then initialState
        else (b.feeds[i.val-1]!).out) ∧
      (b.rounds[64*i.val]!).input = feed.input ∧
      feed.pre = (b.rounds[64*i.val+63]!).output))

def checkFrom (slot : ℕ → Wire) (n base : ℕ) (t : Trace)
    (digestWires : Array Wire) : Bool :=
  let (out,b) := replayFrom slot n base
  b.normalCheckAll && b.callsCheck t &&
  decide (b.next = t.base + t.gateCount ∧
    b.rows = (t.rows.toList.take t.gateCount).toArray ∧
    digestWires.size = 256 ∧
    ∀ i : Fin 256, out[i.val]! = digestWires[i.val]!) &&
  helperCheck slot n b

def check (slot : ℕ → Wire) (n : ℕ) (t : Trace)
    (digestWires : Array Wire) : Bool :=
  checkFrom slot n 258 t digestWires

def leafCheck (t : Trace) (digestWires : Array Wire) : Bool :=
  decide (t.base = 7682) && checkFrom leafSlot 16 7682 t digestWires

/-- Independently certify that the terminal output byte permutation reads the
last feed-forward state, including the final 16th compression block. -/
def leafFinalFeedCheck : Bool :=
  decide (∀ i : Fin 256,
    leafReplay.1[i.val]! =
      ((leafReplay.2.feeds[15]!).out[i.val/32]!)[
        8*(3-(i.val/8)%4)+i.val%8]!)

theorem leafFinalFeedCheck_sound (h : leafFinalFeedCheck = true)
    (i : Fin 256) :
    leafReplay.1[i.val]! =
      ((leafReplay.2.feeds[15]!).out[i.val/32]!)[
        8*(3-(i.val/8)%4)+i.val%8]! := by
  have hh : ∀ i : Fin 256,
      leafReplay.1[i.val]! =
        ((leafReplay.2.feeds[15]!).out[i.val/32]!)[
          8*(3-(i.val/8)%4)+i.val%8]! := by
    simpa only [leafFinalFeedCheck, decide_eq_true_eq] using h
  exact hh i

theorem check_sound (slot : ℕ → Wire) (n : ℕ) (t : Trace)
    (digestWires : Array Wire) (h : check slot n t digestWires = true) :
    let (out,b) := replay slot n
    b.normalCheckAll = true ∧ b.callsCheck t = true ∧
    (b.next = t.base + t.gateCount ∧
      b.rows = (t.rows.toList.take t.gateCount).toArray ∧
      digestWires.size = 256 ∧
      ∀ i : Fin 256, out[i.val]! = digestWires[i.val]!) ∧
    helperCheck slot n b = true := by
  have hh : (((replay slot n).2.normalCheckAll = true ∧
      (replay slot n).2.callsCheck t = true) ∧
      ((replay slot n).2.next = t.base + t.gateCount ∧
      (replay slot n).2.rows = (t.rows.toList.take t.gateCount).toArray ∧
      digestWires.size = 256 ∧
      ∀ i : Fin 256, (replay slot n).1[i.val]! = digestWires[i.val]!)) ∧
      helperCheck slot n (replay slot n).2 = true := by
    simpa only [check, checkFrom, replay, Bool.and_eq_true,
      decide_eq_true_eq] using h
  exact ⟨hh.1.1.1, hh.1.1.2, hh.1.2, hh.2⟩

theorem checkFrom_sound (slot : ℕ → Wire) (n base : ℕ)
    (t : Trace) (digestWires : Array Wire)
    (h : checkFrom slot n base t digestWires = true) :
    let (out,b) := replayFrom slot n base
    b.normalCheckAll = true ∧ b.callsCheck t = true ∧
    (b.next = t.base + t.gateCount ∧
      b.rows = (t.rows.toList.take t.gateCount).toArray ∧
      digestWires.size = 256 ∧
      ∀ i : Fin 256, out[i.val]! = digestWires[i.val]!) ∧
    helperCheck slot n b = true := by
  have hh : (((replayFrom slot n base).2.normalCheckAll = true ∧
      (replayFrom slot n base).2.callsCheck t = true) ∧
      ((replayFrom slot n base).2.next = t.base + t.gateCount ∧
      (replayFrom slot n base).2.rows =
        (t.rows.toList.take t.gateCount).toArray ∧
      digestWires.size = 256 ∧
      ∀ i : Fin 256,
        (replayFrom slot n base).1[i.val]! = digestWires[i.val]!)) ∧
      helperCheck slot n (replayFrom slot n base).2 = true := by
    simpa only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] using h
  exact ⟨hh.1.1.1, hh.1.1.2, hh.1.2, hh.2⟩

theorem leafCheck_sound (t : Trace) (digestWires : Array Wire)
    (h : leafCheck t digestWires = true) :
    let (out,b) := leafReplay
    t.base = 7682 ∧ b.normalCheckAll = true ∧
    b.callsCheck t = true ∧
    (b.next = t.base + t.gateCount ∧
      b.rows = (t.rows.toList.take t.gateCount).toArray ∧
      digestWires.size = 256 ∧
      ∀ i : Fin 256, out[i.val]! = digestWires[i.val]!) ∧
    helperCheck leafSlot 16 b = true := by
  have hh : t.base = 7682 ∧
      checkFrom leafSlot 16 7682 t digestWires = true := by
    simpa only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] using h
  have hs := checkFrom_sound leafSlot 16 7682 t digestWires hh.2
  exact ⟨hh.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩

theorem leafCheck_base (t : Trace) (digestWires : Array Wire)
    (h : leafCheck t digestWires = true) :
    t.base = 7682 := by
  have hh : t.base = 7682 ∧
      checkFrom leafSlot 16 7682 t digestWires = true := by
    simpa only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] using h
  exact hh.1

/-- Every replayed call, including public zero/one and linear shortcuts,
has the Boolean value of its raw C++ operator under any satisfying field
assignment. This theorem is independent of the number of SHA blocks. -/
theorem call_value (b : Builder) (t : Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (k : ℕ) (hk : k < b.calls.size) :
    v b.calls[k].out = AggregateNativeSHAGates.bit
      (AggregateNativeSHAEmitter.gateBool
        (AggregateNativeSHAEmitter.extractedBits v) b.calls[k].raw) := by
  let c := b.calls[k]
  let bits := AggregateNativeSHAEmitter.extractedBits v
  have hb0 : bits 0 = true := by
    simp [bits, AggregateNativeSHAEmitter.extractedBits, hone]
  have hb1 : bits 1 = false := by
    simp [bits, AggregateNativeSHAEmitter.extractedBits, hzero]
  have hn : AggregateNativeSHAEmitter.gateBool bits c.raw =
      AggregateNativeSHAEmitter.gateBool bits c.post := by
    have h := Array.all_eq_true.mp hnormal k hk
    exact AggregateNativeSHANormalize.normalCheck_sound
      c.raw c.post h bits hb0 hb1
  have hall := t.all_outputs_boolean htrace v hone hbase hrows
  have hc : match c.rowIndex with
      | none => c.out < t.base + t.gateCount ∧
          ((c.post = [] ∧ c.out = 1) ∨ c.post = [(c.out,0)])
      | some row => row < t.gateCount ∧
          c.out = t.base + row ∧
          t.row row = c.post ++ [(c.out,0)] := by
    have h := Array.all_eq_true.mp hcalls k hk
    cases hr : c.rowIndex <;>
      simpa [Builder.callsCheck, Call.shapeCheck, c, hr] using h
  cases hr : c.rowIndex with
  | none =>
      rw [hr] at hc
      rcases hc.2 with ⟨he,ho⟩ | hlin
      · have hraw : AggregateNativeSHAEmitter.gateBool bits c.raw = false := by
          rw [hn]
          simp [c, he, AggregateNativeSHAEmitter.gateBool]
        simpa [c, bits, ho, hraw, hzero, AggregateNativeSHAGates.bit]
      · have hv := AggregateNativeSHAEmitter.bit_extracted v c.out
          (hall c.out hc.1)
        rw [hlin] at hn
        simpa [c, bits, hlin, AggregateNativeSHAEmitter.gateBool, hb0, hn]
          using hv.symm
  | some row =>
      rw [hr] at hc
      let i : Fin t.gateCount := ⟨row, hc.1⟩
      have hpost : t.gate i = c.post := by
        unfold Trace.gate
        rw [hc.2.2]
        exact List.dropLast_concat
      have hv := t.output_value htrace v hone hbase hrows i
      have hout : c.out = t.base + i.val := hc.2.1
      rw [← hout, hpost] at hv
      simpa [c, bits, hn] using hv

theorem checked_call_value (slot : ℕ → Wire) (n : ℕ)
    (t : Trace) (htrace : t.shapeCheck = true)
    (digestWires : Array Wire)
    (hcheck : check slot n t digestWires = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (k : ℕ) (hk : k < (replay slot n).2.calls.size) :
    v (replay slot n).2.calls[k].out = AggregateNativeSHAGates.bit
      (AggregateNativeSHAEmitter.gateBool
        (AggregateNativeSHAEmitter.extractedBits v)
        (replay slot n).2.calls[k].raw) := by
  have hc := check_sound slot n t digestWires hcheck
  exact call_value (replay slot n).2 t htrace hc.1 hc.2.1
    v hone hzero hbase hrows k hk

end GordieHowe.Folding.AggregateNativeSHAGenericSchedule
