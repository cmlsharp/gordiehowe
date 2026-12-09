-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHATrace
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHANormalize

@[expose] public section

/-!
# Independent replay of the native two-block SHA gate schedule

This is a structural interpreter for the C++ calls in
`AggregateMerklePath::parent`. It does not read witness values. Wire zero is
one, wire one is zero, sibling inputs occupy wires 2 through 257, and every
nontrivial gate allocates one more wire. `scheduleCheck` compares every
emitted input corner and the 256 final digest wire addresses with a native
trace; no row is inferred from the witness or a golden trace hash.
-/

namespace GordieHowe.Folding.AggregateNativeSHASchedule

open AggregateNativeSHATrace

abbrev Wire := ℕ
abbrev Word := Array Wire
abbrev Term := Wire × Wire

def lit (b : Bool) : Wire := if b then 0 else 1

def canonical (p : Term) : Option Term :=
  if p.1 == 1 || p.2 == 1 then none
  else
    let (x,y) := if p.1 < p.2 then (p.2,p.1) else p
    some (x, if x == y then 0 else y)

def toggle (kept : Array Term) (p : Term) : Array Term :=
  match kept.findIdx? (· == p) with
  | none => kept.push p
  | some i => (kept.set! i kept.back!).pop

def kept (raw : List Term) : Array Term :=
  raw.foldl (fun acc p => match canonical p with
    | none => acc
    | some q => toggle acc q) #[]

structure Builder where
  next : ℕ := 258
  rows : Array Row := #[]
  calls : Array (List Term × List Term) := #[]
  deriving Repr

def gate (raw : List Term) : StateM Builder Wire := do
  let ts := kept raw
  let s ← get
  let s := { s with calls := s.calls.push (raw, ts.toList) }
  set s
  if ts.size == 0 then return 1
  if ts.size == 1 && (ts[0]!).2 == 0 then return (ts[0]!).1
  let out := s.next
  set (Builder.mk (out + 1) (s.rows.push (ts.toList ++ [(out,0)])) s.calls)
  return out

def constant (n : ℕ) : Word :=
  (List.range 32 |>.map fun i => lit (Nat.testBit n i)).toArray

def add (x y : Word) : StateM Builder Word := do
  let mut out := #[]
  let mut carry := 1
  for i in [0:32] do
    let a := x[i]!
    let b := y[i]!
    let sum ← gate [(a,0),(b,0),(carry,0)]
    out := out.push sum
    if i + 1 < 32 then
      carry ← gate [(a,b),(a,carry),(b,carry)]
  return out

def sigma (x : Word) (a b c : ℕ) (shift : Bool) : StateM Builder Word := do
  let mut out := #[]
  for i in [0:32] do
    let last := if shift && 32 ≤ i + c then 1 else x[(i+c)%32]!
    let w ← gate [(x[(i+a)%32]!,0),(x[(i+b)%32]!,0),(last,0)]
    out := out.push w
  return out

def msgSlot (position : ℕ) : Wire :=
  let byte := position / 8
  let bit := position % 8
  if byte == 0 then lit (Nat.testBit 2 bit)
  else if byte ≤ 32 then lit (Nat.testBit (byte-1) bit)
  else if byte ≤ 64 then 2 + 8*(byte-33) + bit
  else if byte == 65 then lit (Nat.testBit 128 bit)
  else if byte == 126 then lit (Nat.testBit 2 bit)
  else if byte == 127 then lit (Nat.testBit 8 bit)
  else 1

def messageWords (block : ℕ) : Array Word :=
  (List.range 16 |>.map fun j =>
    (List.range 32 |>.map fun i =>
      msgSlot (512*block + 32*j + 8*(3-i/8) + i%8)).toArray).toArray

def initialState : Array Word :=
  let s := V2WalletHash.SHA256.iv
  #[constant s.a.toNat, constant s.b.toNat, constant s.c.toNat,
    constant s.d.toNat, constant s.e.toNat, constant s.f.toNat,
    constant s.g.toNat, constant s.h.toNat]

def compress (iv : Array Word) (block : ℕ) : StateM Builder (Array Word) := do
  let mut w := messageWords block
  let mut a := iv[0]!
  let mut b := iv[1]!
  let mut c := iv[2]!
  let mut d := iv[3]!
  let mut e := iv[4]!
  let mut f := iv[5]!
  let mut g := iv[6]!
  let mut h := iv[7]!
  for t in [0:64] do
    if 16 ≤ t then
      let s0 ← sigma w[t-15]! 7 18 3 true
      let left ← add w[t-16]! s0
      let s1 ← sigma w[t-2]! 17 19 10 true
      let right ← add w[t-7]! s1
      let word ← add left right
      w := w.push word
    let mut ch := #[]
    let mut maj := #[]
    for i in [0:32] do
      let chi ← gate [(g[i]!,0),(e[i]!,f[i]!),(e[i]!,g[i]!)]
      ch := ch.push chi
      let maji ← gate [(a[i]!,b[i]!),(a[i]!,c[i]!),(b[i]!,c[i]!)]
      maj := maj.push maji
    let s1 ← sigma e 6 11 25 false
    let h_s1 ← add h s1
    let k := (V2WalletHash.SHA256.constants.get (Fin.ofNat 64 t)).toNat
    let k_w ← add (constant k) w[t]!
    let ch_k_w ← add ch k_w
    let t1 ← add h_s1 ch_k_w
    let s0 ← sigma a 2 13 22 false
    let t2 ← add s0 maj
    h := g
    g := f
    f := e
    e ← add d t1
    d := c
    c := b
    b := a
    a ← add t1 t2
  let out := #[a,b,c,d,e,f,g,h]
  let mut result := #[]
  for j in [0:8] do
    let word ← add out[j]! iv[j]!
    result := result.push word
  return result

def parent : StateM Builder (Array Wire) := do
  let after0 ← compress initialState 0
  let after1 ← compress after0 1
  return (List.range 256 |>.map fun i =>
    (after1[i/32]!)[8*(3-(i/8)%4)+i%8]!).toArray

def replay : Array Wire × Builder := parent.run {}

def Builder.normalCheckAll (b : Builder) : Bool :=
  b.calls.all fun c => AggregateNativeSHANormalize.normalCheck c.1 c.2

def fixtureLeft : GordieHowe.QROM.Digest 32 :=
  fun i => Fin.ofNat 256 i.val

def fixtureRight : GordieHowe.QROM.Digest 32 :=
  fun i => Fin.ofNat 256 (255 - i.val)

-- The reference computation for this public fixture was independently
-- checked by executing `AggregateNativeSHAParent.parent` under `lake env lean`.

def scheduleCheck (t : Trace) : Bool :=
  let (wires, b) := replay
  b.normalCheckAll && decide (b.next = t.base + t.gateCount ∧
    b.rows = (t.rows.toList.take t.gateCount).toArray ∧
    ∀ i : Fin 256, wires[i.val]! = t.digestWire i)

theorem scheduleCheck_normal (t : Trace) (h : scheduleCheck t = true) :
    replay.2.normalCheckAll = true := by
  have hh : replay.2.normalCheckAll = true ∧
      (replay.2.next = t.base + t.gateCount ∧
      replay.2.rows = (t.rows.toList.take t.gateCount).toArray ∧
      ∀ i : Fin 256, replay.1[i.val]! = t.digestWire i) := by
    simpa [scheduleCheck] using h
  exact hh.1

theorem scheduleCheck_sound (t : Trace) (h : scheduleCheck t = true) :
    replay.2.next = t.base + t.gateCount ∧
    replay.2.rows = (t.rows.toList.take t.gateCount).toArray ∧
    ∀ i : Fin 256, replay.1[i.val]! = t.digestWire i := by
  have hh : replay.2.normalCheckAll = true ∧
      (replay.2.next = t.base + t.gateCount ∧
      replay.2.rows = (t.rows.toList.take t.gateCount).toArray ∧
      ∀ i : Fin 256, replay.1[i.val]! = t.digestWire i) := by
    simpa [scheduleCheck] using h
  exact hh.2

theorem schedule_normalization_sound (t : Trace)
    (h : scheduleCheck t = true)
    (k : ℕ) (hk : k < replay.2.calls.size)
    (bits : ℕ → Bool) (h0 : bits 0 = true) (h1 : bits 1 = false) :
    AggregateNativeSHAEmitter.gateBool bits replay.2.calls[k].1 =
      AggregateNativeSHAEmitter.gateBool bits replay.2.calls[k].2 := by
  have hall := Array.all_eq_true.mp (scheduleCheck_normal t h) k hk
  exact AggregateNativeSHANormalize.normalCheck_sound _ _ hall bits h0 h1

/-- Every field assignment satisfying a checked native trace evaluates the
independently replayed SHA output wires to the pinned digest bits. The replay
matches all 87,318 gate rows, not only the final digest metadata. -/
theorem schedule_digest_of_rows (t : Trace)
    (htrace : t.check = true) (hschedule : scheduleCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hrows : ∀ k < t.rows.size,
      AggregateNativeSHAEmitter.termSum v (t.row k) = 0)
    (i : Fin 256) :
    v (replay.1[i.val]!) =
      AggregateNativeSHAGates.bit (expectedDigestBit i) := by
  rw [(scheduleCheck_sound t hschedule).2.2 i]
  exact t.terminal_digest_of_rows (t.check_terminal htrace) v hone hrows i

end GordieHowe.Folding.AggregateNativeSHASchedule
