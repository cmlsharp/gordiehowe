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

structure Call where
  raw : List Term
  post : List Term
  out : Wire
  rowIndex : Option ℕ
  deriving Repr, Inhabited

structure AddRecord where
  x : Word
  y : Word
  out : Word
  carries : Word
  sumCalls : Array ℕ
  carryCalls : Array ℕ
  deriving Repr, Inhabited

structure SigmaRecord where
  x : Word
  out : Word
  a : ℕ
  b : ℕ
  c : ℕ
  shift : Bool
  calls : Array ℕ
  deriving Repr, Inhabited

structure ChoiceRecord where
  e : Word
  f : Word
  g : Word
  out : Word
  calls : Array ℕ
  deriving Repr, Inhabited

structure MajorityRecord where
  a : Word
  b : Word
  c : Word
  out : Word
  calls : Array ℕ
  deriving Repr, Inhabited

/-- The helper-record interval and state words of one emitted compression round. -/
structure RoundRecord where
  block : ℕ
  index : ℕ
  input : Array Word
  word : Word
  constant : Word
  addStart : ℕ
  sigmaStart : ℕ
  choiceIndex : ℕ
  majorityIndex : ℕ
  output : Array Word
  deriving Repr, Inhabited

structure ExpansionRecord where
  block : ℕ
  index : ℕ
  w16 : Word
  w15 : Word
  w7 : Word
  w2 : Word
  addStart : ℕ
  sigmaStart : ℕ
  out : Word
  deriving Repr, Inhabited

structure FeedRecord where
  block : ℕ
  input : Array Word
  pre : Array Word
  addStart : ℕ
  out : Array Word
  deriving Repr, Inhabited

structure Builder where
  next : ℕ := 258
  rows : Array Row := #[]
  calls : Array Call := #[]
  adds : Array AddRecord := #[]
  sigmas : Array SigmaRecord := #[]
  choices : Array ChoiceRecord := #[]
  majorities : Array MajorityRecord := #[]
  rounds : Array RoundRecord := #[]
  expansions : Array ExpansionRecord := #[]
  feeds : Array FeedRecord := #[]
  deriving Repr

def gate (raw : List Term) : StateM Builder Wire := do
  let ts := kept raw
  let s ← get
  if ts.size == 0 then
    set { s with calls := s.calls.push ⟨raw, ts.toList, 1, none⟩ }
    return 1
  if ts.size == 1 && (ts[0]!).2 == 0 then
    let out := (ts[0]!).1
    set { s with calls := s.calls.push ⟨raw, ts.toList, out, none⟩ }
    return out
  let out := s.next
  let c : Call := ⟨raw, ts.toList, out, some s.rows.size⟩
  set { s with next := out + 1, rows := s.rows.push (ts.toList ++ [(out,0)]), calls := s.calls.push c }
  return out

def constant (n : ℕ) : Word :=
  (List.range 32 |>.map fun i => lit (Nat.testBit n i)).toArray

def add (x y : Word) : StateM Builder Word := do
  let mut out := #[]
  let mut carry := 1
  let mut carries := #[1]
  let mut sumCalls := #[]
  let mut carryCalls := #[]
  for i in [0:32] do
    let a := x[i]!
    let b := y[i]!
    let s ← get
    sumCalls := sumCalls.push s.calls.size
    let sum ← gate [(a,0),(b,0),(carry,0)]
    out := out.push sum
    if i + 1 < 32 then
      let s ← get
      carryCalls := carryCalls.push s.calls.size
      carry ← gate [(a,b),(a,carry),(b,carry)]
      carries := carries.push carry
  let s ← get
  set { s with adds := s.adds.push ⟨x,y,out,carries,sumCalls,carryCalls⟩ }
  return out

def sigma (x : Word) (a b c : ℕ) (shift : Bool) : StateM Builder Word := do
  let mut out := #[]
  let mut calls := #[]
  for i in [0:32] do
    let last := if shift && 32 ≤ i + c then 1 else x[(i+c)%32]!
    let s ← get
    calls := calls.push s.calls.size
    let w ← gate [(x[(i+a)%32]!,0),(x[(i+b)%32]!,0),(last,0)]
    out := out.push w
  let s ← get
  set { s with sigmas := s.sigmas.push ⟨x,out,a,b,c,shift,calls⟩ }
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

def compressFromWords (iv : Array Word) (block : ℕ)
    (words : Array Word) : StateM Builder (Array Word) := do
  let mut w := words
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
      let before ← get
      let addStart := before.adds.size
      let sigmaStart := before.sigmas.size
      let w16 := w[t-16]!
      let w15 := w[t-15]!
      let w7 := w[t-7]!
      let w2 := w[t-2]!
      let s0 ← sigma w[t-15]! 7 18 3 true
      let left ← add w[t-16]! s0
      let s1 ← sigma w[t-2]! 17 19 10 true
      let right ← add w[t-7]! s1
      let word ← add left right
      w := w.push word
      let after ← get
      let expansion : ExpansionRecord :=
        ⟨block,t,w16,w15,w7,w2,addStart,sigmaStart,word⟩
      set { after with expansions := after.expansions.push expansion }
    let input := #[a,b,c,d,e,f,g,h]
    let before ← get
    let addStart := before.adds.size
    let sigmaStart := before.sigmas.size
    let choiceIndex := before.choices.size
    let majorityIndex := before.majorities.size
    let mut ch := #[]
    let mut maj := #[]
    let mut chCalls := #[]
    let mut majCalls := #[]
    for i in [0:32] do
      let s ← get
      chCalls := chCalls.push s.calls.size
      let chi ← gate [(g[i]!,0),(e[i]!,f[i]!),(e[i]!,g[i]!)]
      ch := ch.push chi
      let s ← get
      majCalls := majCalls.push s.calls.size
      let maji ← gate [(a[i]!,b[i]!),(a[i]!,c[i]!),(b[i]!,c[i]!)]
      maj := maj.push maji
    let s ← get
    set { s with choices := s.choices.push ⟨e,f,g,ch,chCalls⟩, majorities := s.majorities.push ⟨a,b,c,maj,majCalls⟩ }
    let s1 ← sigma e 6 11 25 false
    let h_s1 ← add h s1
    let k := (V2WalletHash.SHA256.constants.get (Fin.ofNat 64 t)).toNat
    let kWord := constant k
    let k_w ← add kWord w[t]!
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
    let after ← get
    let round : RoundRecord := ⟨block,t,input,w[t]!,kWord,addStart,sigmaStart,
      choiceIndex,majorityIndex,#[a,b,c,d,e,f,g,h]⟩
    set { after with rounds := after.rounds.push round }
  let out := #[a,b,c,d,e,f,g,h]
  let beforeFeed ← get
  let feedStart := beforeFeed.adds.size
  let mut result := #[]
  for j in [0:8] do
    let word ← add out[j]! iv[j]!
    result := result.push word
  let afterFeed ← get
  let feed : FeedRecord := ⟨block,iv,out,feedStart,result⟩
  set { afterFeed with feeds := afterFeed.feeds.push feed }
  return result

def compress (iv : Array Word) (block : ℕ) : StateM Builder (Array Word) :=
  compressFromWords iv block (messageWords block)

def parent : StateM Builder (Array Wire) := do
  let after0 ← compress initialState 0
  let after1 ← compress after0 1
  return (List.range 256 |>.map fun i =>
    (after1[i/32]!)[8*(3-(i/8)%4)+i%8]!).toArray

def replay : Array Wire × Builder := parent.run {}

def Builder.normalCheckAll (b : Builder) : Bool :=
  b.calls.all fun c => AggregateNativeSHANormalize.normalCheck c.raw c.post

def Call.shapeCheck (c : Call) (t : Trace) : Bool :=
  match c.rowIndex with
  | none => decide (c.out < t.base + t.gateCount ∧
      ((c.post = [] ∧ c.out = 1) ∨ c.post = [(c.out,0)]))
  | some k => decide (k < t.gateCount ∧ c.out = t.base + k ∧
      t.row k = c.post ++ [(c.out,0)])

def Builder.callsCheck (b : Builder) (t : Trace) : Bool :=
  b.calls.all (fun c => c.shapeCheck t)

/-- Structural grouping of the two gate calls for each full-adder bit.
The final carry is discarded modulo 2^32, as in the C++ `add` function. -/
abbrev AddRecord.Layout (r : AddRecord) (b : Builder) : Prop :=
  r.x.size = 32 ∧ r.y.size = 32 ∧ r.out.size = 32 ∧
    r.carries.size = 32 ∧ r.sumCalls.size = 32 ∧
    r.carryCalls.size = 31 ∧ r.carries[0]! = 1 ∧
    (∀ i : Fin 32,
      r.sumCalls[i.val]! < b.calls.size ∧
      b.calls[r.sumCalls[i.val]!]!.raw =
        [(r.x[i.val]!,0),(r.y[i.val]!,0),(r.carries[i.val]!,0)] ∧
      b.calls[r.sumCalls[i.val]!]!.out = r.out[i.val]!) ∧
    (∀ i : Fin 31,
      r.carryCalls[i.val]! < b.calls.size ∧
      b.calls[r.carryCalls[i.val]!]!.raw =
        [(r.x[i.val]!,r.y[i.val]!),
          (r.x[i.val]!,r.carries[i.val]!),
          (r.y[i.val]!,r.carries[i.val]!)] ∧
      b.calls[r.carryCalls[i.val]!]!.out = r.carries[i.val+1]!)

def AddRecord.shapeCheck (r : AddRecord) (b : Builder) : Bool :=
  decide (r.Layout b)

def Builder.addsCheck (b : Builder) : Bool :=
  b.adds.all (fun r => r.shapeCheck b)

abbrev SigmaRecord.Layout (r : SigmaRecord) (b : Builder) : Prop :=
  r.x.size = 32 ∧ r.out.size = 32 ∧ r.calls.size = 32 ∧
  r.a < 32 ∧ r.b < 32 ∧ r.c < 32 ∧
  ∀ i : Fin 32,
    r.calls[i.val]! < b.calls.size ∧
    b.calls[r.calls[i.val]!]!.raw =
      [(r.x[(i.val+r.a)%32]!,0), (r.x[(i.val+r.b)%32]!,0),
        (if r.shift && 32 ≤ i.val+r.c then 1 else r.x[(i.val+r.c)%32]!,0)] ∧
    b.calls[r.calls[i.val]!]!.out = r.out[i.val]!

def SigmaRecord.shapeCheck (r : SigmaRecord) (b : Builder) : Bool :=
  decide (r.Layout b)

abbrev ChoiceRecord.Layout (r : ChoiceRecord) (b : Builder) : Prop :=
  r.e.size = 32 ∧ r.f.size = 32 ∧ r.g.size = 32 ∧
  r.out.size = 32 ∧ r.calls.size = 32 ∧
  ∀ i : Fin 32,
    r.calls[i.val]! < b.calls.size ∧
    b.calls[r.calls[i.val]!]!.raw =
      [(r.g[i.val]!,0),(r.e[i.val]!,r.f[i.val]!),
        (r.e[i.val]!,r.g[i.val]!)] ∧
    b.calls[r.calls[i.val]!]!.out = r.out[i.val]!

def ChoiceRecord.shapeCheck (r : ChoiceRecord) (b : Builder) : Bool :=
  decide (r.Layout b)

abbrev MajorityRecord.Layout (r : MajorityRecord) (b : Builder) : Prop :=
  r.a.size = 32 ∧ r.b.size = 32 ∧ r.c.size = 32 ∧
  r.out.size = 32 ∧ r.calls.size = 32 ∧
  ∀ i : Fin 32,
    r.calls[i.val]! < b.calls.size ∧
    b.calls[r.calls[i.val]!]!.raw =
      [(r.a[i.val]!,r.b[i.val]!),(r.a[i.val]!,r.c[i.val]!),
        (r.b[i.val]!,r.c[i.val]!)] ∧
    b.calls[r.calls[i.val]!]!.out = r.out[i.val]!

def MajorityRecord.shapeCheck (r : MajorityRecord) (b : Builder) : Bool :=
  decide (r.Layout b)

/-- Exact helper-to-state wiring of an emitted SHA-256 round. -/
abbrev RoundRecord.LayoutWith (words : ℕ → Array Word)
    (r : RoundRecord) (b : Builder) : Prop :=
  let ad := fun i : ℕ => b.adds[r.addStart+i]!
  let sg := fun i : ℕ => b.sigmas[r.sigmaStart+i]!
  let ch := b.choices[r.choiceIndex]!
  let mj := b.majorities[r.majorityIndex]!
  r.input.size = 8 ∧ r.output.size = 8 ∧
  r.addStart + 7 ≤ b.adds.size ∧ r.sigmaStart + 2 ≤ b.sigmas.size ∧
  r.choiceIndex < b.choices.size ∧ r.majorityIndex < b.majorities.size ∧
  (sg 0).x = r.input[4]! ∧ (sg 0).a = 6 ∧ (sg 0).b = 11 ∧
  (sg 0).c = 25 ∧ (sg 0).shift = false ∧
  ch.e = r.input[4]! ∧ ch.f = r.input[5]! ∧ ch.g = r.input[6]! ∧
  mj.a = r.input[0]! ∧ mj.b = r.input[1]! ∧ mj.c = r.input[2]! ∧
  (ad 0).x = r.input[7]! ∧ (ad 0).y = (sg 0).out ∧
  (ad 1).x = r.constant ∧ (ad 1).y = r.word ∧
  (ad 2).x = ch.out ∧ (ad 2).y = (ad 1).out ∧
  (ad 3).x = (ad 0).out ∧ (ad 3).y = (ad 2).out ∧
  (sg 1).x = r.input[0]! ∧ (sg 1).a = 2 ∧ (sg 1).b = 13 ∧
  (sg 1).c = 22 ∧ (sg 1).shift = false ∧
  (ad 4).x = (sg 1).out ∧ (ad 4).y = mj.out ∧
  (ad 5).x = r.input[3]! ∧ (ad 5).y = (ad 3).out ∧
  (ad 6).x = (ad 3).out ∧ (ad 6).y = (ad 4).out ∧
  r.output = #[(ad 6).out, r.input[0]!, r.input[1]!, r.input[2]!,
    (ad 5).out, r.input[4]!, r.input[5]!, r.input[6]!] ∧
  r.constant = AggregateNativeSHASchedule.constant
    ((V2WalletHash.SHA256.constants.get (Fin.ofNat 64 r.index)).toNat) ∧
  (r.index < 16 → r.word = (words r.block)[r.index]!)

abbrev RoundRecord.Layout (r : RoundRecord) (b : Builder) : Prop :=
  r.LayoutWith messageWords b

def RoundRecord.shapeCheck (r : RoundRecord) (b : Builder) : Bool :=
  decide (r.Layout b)

abbrev ExpansionRecord.Layout (r : ExpansionRecord) (b : Builder) : Prop :=
  let ad := fun i : ℕ => b.adds[r.addStart+i]!
  let sg := fun i : ℕ => b.sigmas[r.sigmaStart+i]!
  r.addStart + 3 ≤ b.adds.size ∧ r.sigmaStart + 2 ≤ b.sigmas.size ∧
  (sg 0).x = r.w15 ∧ (sg 0).a = 7 ∧ (sg 0).b = 18 ∧
  (sg 0).c = 3 ∧ (sg 0).shift = true ∧
  (ad 0).x = r.w16 ∧ (ad 0).y = (sg 0).out ∧
  (sg 1).x = r.w2 ∧ (sg 1).a = 17 ∧ (sg 1).b = 19 ∧
  (sg 1).c = 10 ∧ (sg 1).shift = true ∧
  (ad 1).x = r.w7 ∧ (ad 1).y = (sg 1).out ∧
  (ad 2).x = (ad 0).out ∧ (ad 2).y = (ad 1).out ∧
  r.out = (ad 2).out

def ExpansionRecord.shapeCheck (r : ExpansionRecord) (b : Builder) : Bool :=
  decide (r.Layout b)

def Builder.expansionsCheck (b : Builder) : Bool :=
  b.expansions.all (fun r => r.shapeCheck b) &&
    decide (b.expansions.size = 96 ∧ ∀ i : Fin 96,
      let k := (i.val / 48)*64 + 16 + i.val % 48
      let e := b.expansions[i.val]!
      e.block = i.val / 48 ∧ e.index = 16 + i.val % 48 ∧
      (b.rounds[k]!).word = e.out ∧
      e.w16 = (b.rounds[k-16]!).word ∧
      e.w15 = (b.rounds[k-15]!).word ∧
      e.w7 = (b.rounds[k-7]!).word ∧
      e.w2 = (b.rounds[k-2]!).word)

abbrev FeedRecord.Layout (r : FeedRecord) (b : Builder) : Prop :=
  r.input.size = 8 ∧ r.pre.size = 8 ∧ r.out.size = 8 ∧
  r.addStart + 8 ≤ b.adds.size ∧
  ∀ i : Fin 8,
    (b.adds[r.addStart+i.val]!).x = r.pre[i.val]! ∧
    (b.adds[r.addStart+i.val]!).y = r.input[i.val]! ∧
    (b.adds[r.addStart+i.val]!).out = r.out[i.val]!

def FeedRecord.shapeCheck (r : FeedRecord) (b : Builder) : Bool :=
  decide (r.Layout b)

def Builder.feedsCheck (b : Builder) : Bool :=
  b.feeds.all (fun r => r.shapeCheck b) &&
    decide (b.feeds.size = 2 ∧
      (b.feeds[0]!).block = 0 ∧ (b.feeds[1]!).block = 1 ∧
      (b.feeds[0]!).input = initialState ∧
      (b.rounds[0]!).input = initialState ∧
      (b.feeds[0]!).pre = (b.rounds[63]!).output ∧
      (b.feeds[1]!).input = (b.feeds[0]!).out ∧
      (b.rounds[64]!).input = (b.feeds[0]!).out ∧
      (b.feeds[1]!).pre = (b.rounds[127]!).output)

def Builder.roundsCheck (b : Builder) : Bool :=
  ((b.rounds.all (fun r => r.shapeCheck b) &&
    decide (b.rounds.size = 128 ∧ ∀ i : Fin 128,
      (b.rounds[i.val]!).block = i.val / 64 ∧
      (b.rounds[i.val]!).index = i.val % 64) &&
    decide (∀ i : Fin 127, i.val % 64 < 63 →
      (b.rounds[i.val+1]!).input = (b.rounds[i.val]!).output)) &&
    b.expansionsCheck) && b.feedsCheck

def Builder.helpersCheck (b : Builder) : Bool :=
  b.sigmas.all (fun r => r.shapeCheck b) &&
  b.choices.all (fun r => r.shapeCheck b) &&
  b.majorities.all (fun r => r.shapeCheck b) && b.roundsCheck

def fixtureLeft : GordieHowe.QROM.Digest 32 :=
  fun i => Fin.ofNat 256 i.val

def fixtureRight : GordieHowe.QROM.Digest 32 :=
  fun i => Fin.ofNat 256 (255 - i.val)

-- The reference computation for this public fixture was independently
-- checked by executing `AggregateNativeSHAParent.parent` under `lake env lean`.

def scheduleCheck (t : Trace) : Bool :=
  let (wires, b) := replay
  b.normalCheckAll && b.callsCheck t &&
    decide (b.next = t.base + t.gateCount ∧
    b.rows = (t.rows.toList.take t.gateCount).toArray ∧
    ∀ i : Fin 256, wires[i.val]! = t.digestWire i)

def fullCheck (t : Trace) : Bool :=
  scheduleCheck t && replay.2.addsCheck

def finalWireCheck : Bool :=
  decide (∀ i : Fin 256, replay.1[i.val]! =
    ((replay.2.feeds[1]!).out[i.val/32]!)[8*(3-(i.val/8)%4)+i.val%8]!)

def allCheck (t : Trace) : Bool :=
  (fullCheck t && replay.2.helpersCheck) && finalWireCheck

theorem allCheck_full (t : Trace) (h : allCheck t = true) :
    fullCheck t = true := by
  have hh : fullCheck t = true ∧ replay.2.helpersCheck = true := by
    have hp : (fullCheck t = true ∧ replay.2.helpersCheck = true) ∧
        finalWireCheck = true := by simpa [allCheck] using h
    exact hp.1
  exact hh.1

theorem allCheck_helpers (t : Trace) (h : allCheck t = true) :
    replay.2.helpersCheck = true := by
  have hh : fullCheck t = true ∧ replay.2.helpersCheck = true := by
    have hp : (fullCheck t = true ∧ replay.2.helpersCheck = true) ∧
        finalWireCheck = true := by simpa [allCheck] using h
    exact hp.1
  exact hh.2

theorem allCheck_final_wire (t : Trace) (h : allCheck t = true)
    (i : Fin 256) :
    replay.1[i.val]! =
      ((replay.2.feeds[1]!).out[i.val/32]!)[8*(3-(i.val/8)%4)+i.val%8]! := by
  have hp : (fullCheck t = true ∧ replay.2.helpersCheck = true) ∧
      finalWireCheck = true := by simpa [allCheck] using h
  have hc : ∀ i : Fin 256, replay.1[i.val]! =
      ((replay.2.feeds[1]!).out[i.val/32]!)[8*(3-(i.val/8)%4)+i.val%8]! := by
    simpa only [finalWireCheck, decide_eq_true_eq] using hp.2
  exact hc i

theorem allCheck_sigma_layout (t : Trace) (h : allCheck t = true)
    (j : ℕ) (hj : j < replay.2.sigmas.size) :
    (replay.2.sigmas[j]).Layout replay.2 := by
  have hh : (replay.2.sigmas.all (fun r => r.shapeCheck replay.2) = true ∧
      replay.2.choices.all (fun r => r.shapeCheck replay.2) = true) ∧
      replay.2.majorities.all (fun r => r.shapeCheck replay.2) = true := by
    have hc := allCheck_helpers t h
    simp only [Builder.helpersCheck, Bool.and_eq_true] at hc
    exact hc.1
  have hc := Array.all_eq_true.mp hh.1.1 j hj
  simpa only [SigmaRecord.shapeCheck, SigmaRecord.Layout,
    decide_eq_true_eq] using hc

theorem allCheck_choice_layout (t : Trace) (h : allCheck t = true)
    (j : ℕ) (hj : j < replay.2.choices.size) :
    (replay.2.choices[j]).Layout replay.2 := by
  have hh : (replay.2.sigmas.all (fun r => r.shapeCheck replay.2) = true ∧
      replay.2.choices.all (fun r => r.shapeCheck replay.2) = true) ∧
      replay.2.majorities.all (fun r => r.shapeCheck replay.2) = true := by
    have hc := allCheck_helpers t h
    simp only [Builder.helpersCheck, Bool.and_eq_true] at hc
    exact hc.1
  have hc := Array.all_eq_true.mp hh.1.2 j hj
  simpa only [ChoiceRecord.shapeCheck, ChoiceRecord.Layout,
    decide_eq_true_eq] using hc

theorem allCheck_majority_layout (t : Trace) (h : allCheck t = true)
    (j : ℕ) (hj : j < replay.2.majorities.size) :
    (replay.2.majorities[j]).Layout replay.2 := by
  have hh : (replay.2.sigmas.all (fun r => r.shapeCheck replay.2) = true ∧
      replay.2.choices.all (fun r => r.shapeCheck replay.2) = true) ∧
      replay.2.majorities.all (fun r => r.shapeCheck replay.2) = true := by
    have hc := allCheck_helpers t h
    simp only [Builder.helpersCheck, Bool.and_eq_true] at hc
    exact hc.1
  have hc := Array.all_eq_true.mp hh.2 j hj
  simpa only [MajorityRecord.shapeCheck, MajorityRecord.Layout,
    decide_eq_true_eq] using hc

theorem allCheck_round_layout (t : Trace) (h : allCheck t = true)
    (j : ℕ) (hj : j < replay.2.rounds.size) :
    (replay.2.rounds[j]).Layout replay.2 := by
  have hh : replay.2.roundsCheck = true := by
    have hc := allCheck_helpers t h
    simp only [Builder.helpersCheck, Bool.and_eq_true] at hc
    exact hc.2
  have hrounds : replay.2.rounds.all (fun r => r.shapeCheck replay.2) = true := by
    have hp : (((replay.2.rounds.all (fun r => r.shapeCheck replay.2) = true ∧
        decide (replay.2.rounds.size = 128 ∧ ∀ i : Fin 128,
          (replay.2.rounds[i.val]!).block = i.val / 64 ∧
          (replay.2.rounds[i.val]!).index = i.val % 64) = true) ∧
        decide (∀ i : Fin 127, i.val % 64 < 63 →
          (replay.2.rounds[i.val+1]!).input =
            (replay.2.rounds[i.val]!).output) = true) ∧
        replay.2.expansionsCheck = true) ∧ replay.2.feedsCheck = true := by
      simpa [Builder.roundsCheck] using hh
    exact hp.1.1.1.1
  have hr := Array.all_eq_true.mp hrounds j hj
  simpa only [RoundRecord.shapeCheck, RoundRecord.Layout,
    decide_eq_true_eq] using hr

theorem allCheck_round_next (t : Trace) (h : allCheck t = true)
    (i : Fin 127) (hi : i.val % 64 < 63) :
    (replay.2.rounds[i.val+1]!).input =
      (replay.2.rounds[i.val]!).output := by
  have hh := allCheck_helpers t h
  simp only [Builder.helpersCheck, Builder.roundsCheck, Bool.and_eq_true,
    decide_eq_true_eq] at hh
  exact hh.2.1.1.2 i hi

theorem allCheck_round_order (t : Trace) (h : allCheck t = true)
    (i : Fin 128) :
    (replay.2.rounds[i.val]!).block = i.val / 64 ∧
    (replay.2.rounds[i.val]!).index = i.val % 64 := by
  have hh := allCheck_helpers t h
  simp only [Builder.helpersCheck, Builder.roundsCheck, Bool.and_eq_true,
    decide_eq_true_eq] at hh
  exact hh.2.1.1.1.2.2 i

theorem allCheck_round_count (t : Trace) (h : allCheck t = true) :
    replay.2.rounds.size = 128 := by
  have hh := allCheck_helpers t h
  simp only [Builder.helpersCheck, Builder.roundsCheck, Bool.and_eq_true,
    decide_eq_true_eq] at hh
  exact hh.2.1.1.1.2.1

theorem allCheck_round_initial_word (t : Trace) (h : allCheck t = true)
    (j : ℕ) (hj : j < replay.2.rounds.size)
    (hindex : (replay.2.rounds[j]).index < 16) :
    (replay.2.rounds[j]).word =
      (messageWords (replay.2.rounds[j]).block)[(replay.2.rounds[j]).index]! := by
  have hl := allCheck_round_layout t h j hj
  rcases hl with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,hinput⟩⟩
  exact hinput hindex

theorem allCheck_round_initial_word_bang (t : Trace) (h : allCheck t = true)
    (i : Fin 128) (hi : i.val % 64 < 16) :
    (replay.2.rounds[i.val]!).word =
      (messageWords (i.val / 64))[i.val % 64]! := by
  have hcount := allCheck_round_count t h
  have hidx : i.val < replay.2.rounds.size := by
    rw [hcount]
    exact i.isLt
  have hb : replay.2.rounds[i.val] = replay.2.rounds[i.val]! := by
    rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
  have horder := allCheck_round_order t h i
  have hindex : (replay.2.rounds[i.val]).index < 16 := by
    rw [hb, horder.2]
    exact hi
  have hw := allCheck_round_initial_word t h i.val hidx hindex
  rw [hb, horder.1, horder.2] at hw
  exact hw

theorem allCheck_expansion_layout (t : Trace) (h : allCheck t = true)
    (j : ℕ) (hj : j < replay.2.expansions.size) :
    (replay.2.expansions[j]).Layout replay.2 := by
  have hh := allCheck_helpers t h
  simp only [Builder.helpersCheck, Builder.roundsCheck, Bool.and_eq_true] at hh
  have he := hh.2.1.2
  simp only [Builder.expansionsCheck, Bool.and_eq_true] at he
  have hj' := Array.all_eq_true.mp he.1 j hj
  simpa only [ExpansionRecord.shapeCheck, decide_eq_true_eq] using hj'

theorem allCheck_expansion_word (t : Trace) (h : allCheck t = true)
    (i : Fin 96) :
    (replay.2.rounds[(i.val / 48)*64 + 16 + i.val % 48]!).word =
      (replay.2.expansions[i.val]!).out := by
  have hh := allCheck_helpers t h
  simp only [Builder.helpersCheck, Builder.roundsCheck, Bool.and_eq_true] at hh
  have he := hh.2.1.2
  simp only [Builder.expansionsCheck, Bool.and_eq_true, decide_eq_true_eq] at he
  exact (he.2.2 i).2.2.1

theorem allCheck_expansion_prior (t : Trace) (h : allCheck t = true)
    (i : Fin 96) :
    let k := (i.val / 48)*64 + 16 + i.val % 48
    let e := replay.2.expansions[i.val]!
    e.w16 = (replay.2.rounds[k-16]!).word ∧
    e.w15 = (replay.2.rounds[k-15]!).word ∧
    e.w7 = (replay.2.rounds[k-7]!).word ∧
    e.w2 = (replay.2.rounds[k-2]!).word := by
  have hh := allCheck_helpers t h
  simp only [Builder.helpersCheck, Builder.roundsCheck, Bool.and_eq_true] at hh
  have he := hh.2.1.2
  simp only [Builder.expansionsCheck, Bool.and_eq_true,
    decide_eq_true_eq] at he
  exact (he.2.2 i).2.2.2

theorem allCheck_expansion_count (t : Trace) (h : allCheck t = true) :
    replay.2.expansions.size = 96 := by
  have hh := allCheck_helpers t h
  simp only [Builder.helpersCheck, Builder.roundsCheck, Bool.and_eq_true] at hh
  have he := hh.2.1.2
  simp only [Builder.expansionsCheck, Bool.and_eq_true,
    decide_eq_true_eq] at he
  exact he.2.1

theorem allCheck_feed_layout (t : Trace) (h : allCheck t = true)
    (j : ℕ) (hj : j < replay.2.feeds.size) :
    (replay.2.feeds[j]).Layout replay.2 := by
  have hh := allCheck_helpers t h
  simp only [Builder.helpersCheck, Builder.roundsCheck, Bool.and_eq_true] at hh
  have hf := hh.2.2
  simp only [Builder.feedsCheck, Bool.and_eq_true] at hf
  have hj' := Array.all_eq_true.mp hf.1 j hj
  simpa only [FeedRecord.shapeCheck, decide_eq_true_eq] using hj'

theorem allCheck_feed_chain (t : Trace) (h : allCheck t = true) :
    replay.2.feeds.size = 2 ∧
      (replay.2.feeds[0]!).block = 0 ∧
      (replay.2.feeds[1]!).block = 1 ∧
      (replay.2.feeds[0]!).input = initialState ∧
      (replay.2.rounds[0]!).input = initialState ∧
      (replay.2.feeds[0]!).pre = (replay.2.rounds[63]!).output ∧
      (replay.2.feeds[1]!).input = (replay.2.feeds[0]!).out ∧
      (replay.2.rounds[64]!).input = (replay.2.feeds[0]!).out ∧
      (replay.2.feeds[1]!).pre = (replay.2.rounds[127]!).output := by
  have hh := allCheck_helpers t h
  simp only [Builder.helpersCheck, Builder.roundsCheck, Bool.and_eq_true] at hh
  have hf := hh.2.2
  simp only [Builder.feedsCheck, Bool.and_eq_true,
    decide_eq_true_eq] at hf
  exact hf.2

theorem fullCheck_schedule (t : Trace) (h : fullCheck t = true) :
    scheduleCheck t = true := by
  have hh : scheduleCheck t = true ∧ replay.2.addsCheck = true := by
    simpa [fullCheck] using h
  exact hh.1

theorem fullCheck_adds (t : Trace) (h : fullCheck t = true) :
    replay.2.addsCheck = true := by
  have hh : scheduleCheck t = true ∧ replay.2.addsCheck = true := by
    simpa [fullCheck] using h
  exact hh.2

theorem fullCheck_add_layout (t : Trace) (h : fullCheck t = true)
    (j : ℕ) (hj : j < replay.2.adds.size) :
    (replay.2.adds[j]).Layout replay.2 := by
  have hall := Array.all_eq_true.mp (fullCheck_adds t h) j hj
  simpa [Builder.addsCheck, AddRecord.shapeCheck] using hall

theorem scheduleCheck_normal (t : Trace) (h : scheduleCheck t = true) :
    replay.2.normalCheckAll = true := by
  have hh : (replay.2.normalCheckAll = true ∧
      replay.2.callsCheck t = true) ∧
      (replay.2.next = t.base + t.gateCount ∧
      replay.2.rows = (t.rows.toList.take t.gateCount).toArray ∧
      ∀ i : Fin 256, replay.1[i.val]! = t.digestWire i) := by
    simpa [scheduleCheck] using h
  exact hh.1.1

theorem scheduleCheck_calls (t : Trace) (h : scheduleCheck t = true) :
    replay.2.callsCheck t = true := by
  have hh : (replay.2.normalCheckAll = true ∧
      replay.2.callsCheck t = true) ∧
      (replay.2.next = t.base + t.gateCount ∧
      replay.2.rows = (t.rows.toList.take t.gateCount).toArray ∧
      ∀ i : Fin 256, replay.1[i.val]! = t.digestWire i) := by
    simpa [scheduleCheck] using h
  exact hh.1.2

theorem scheduleCheck_sound (t : Trace) (h : scheduleCheck t = true) :
    replay.2.next = t.base + t.gateCount ∧
    replay.2.rows = (t.rows.toList.take t.gateCount).toArray ∧
    ∀ i : Fin 256, replay.1[i.val]! = t.digestWire i := by
  have hh : (replay.2.normalCheckAll = true ∧
      replay.2.callsCheck t = true) ∧
      (replay.2.next = t.base + t.gateCount ∧
      replay.2.rows = (t.rows.toList.take t.gateCount).toArray ∧
      ∀ i : Fin 256, replay.1[i.val]! = t.digestWire i) := by
    simpa [scheduleCheck] using h
  exact hh.2

theorem schedule_normalization_sound (t : Trace)
    (h : scheduleCheck t = true)
    (k : ℕ) (hk : k < replay.2.calls.size)
    (bits : ℕ → Bool) (h0 : bits 0 = true) (h1 : bits 1 = false) :
    AggregateNativeSHAEmitter.gateBool bits replay.2.calls[k].raw =
      AggregateNativeSHAEmitter.gateBool bits replay.2.calls[k].post := by
  have hall := Array.all_eq_true.mp (scheduleCheck_normal t h) k hk
  exact AggregateNativeSHANormalize.normalCheck_sound _ _ hall bits h0 h1

/-- Every replayed call has an authenticated source row at its recorded
index, or is exactly one of the two native shortcut forms. -/
theorem schedule_call_shape (t : Trace) (h : scheduleCheck t = true)
    (k : ℕ) (hk : k < replay.2.calls.size) :
    (match replay.2.calls[k].rowIndex with
      | none => replay.2.calls[k].out < t.base + t.gateCount ∧
          ((replay.2.calls[k].post = [] ∧ replay.2.calls[k].out = 1) ∨
            replay.2.calls[k].post = [(replay.2.calls[k].out,0)])
      | some row => row < t.gateCount ∧
          replay.2.calls[k].out = t.base + row ∧
          t.row row = replay.2.calls[k].post ++ [(replay.2.calls[k].out,0)]) := by
  have hc := Array.all_eq_true.mp (scheduleCheck_calls t h) k hk
  cases hr : replay.2.calls[k].rowIndex <;>
    simpa [Builder.callsCheck, Call.shapeCheck, hr] using hc

/-- Compositional semantic refinement of *every* replayed native gate call,
including zero and linear shortcuts. It applies to an arbitrary satisfying
field assignment, not merely the test witness. -/
theorem schedule_call_value (t : Trace)
    (htrace : t.shapeCheck = true) (hschedule : scheduleCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (k : ℕ) (hk : k < replay.2.calls.size) :
    v replay.2.calls[k].out = AggregateNativeSHAGates.bit
      (AggregateNativeSHAEmitter.gateBool
        (AggregateNativeSHAEmitter.extractedBits v) replay.2.calls[k].raw) := by
  let c := replay.2.calls[k]
  let bits := AggregateNativeSHAEmitter.extractedBits v
  have hb0 : bits 0 = true := by simp [bits, AggregateNativeSHAEmitter.extractedBits, hone]
  have hb1 : bits 1 = false := by simp [bits, AggregateNativeSHAEmitter.extractedBits, hzero]
  have hn : AggregateNativeSHAEmitter.gateBool bits c.raw =
      AggregateNativeSHAEmitter.gateBool bits c.post :=
    schedule_normalization_sound t hschedule k hk bits hb0 hb1
  have hall := t.all_outputs_boolean htrace v hone hbase hrows
  have hc := schedule_call_shape t hschedule k hk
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

theorem schedule_call_value! (t : Trace)
    (htrace : t.shapeCheck = true) (hschedule : scheduleCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (k : ℕ) (hk : k < replay.2.calls.size) :
    v replay.2.calls[k]!.out = AggregateNativeSHAGates.bit
      (AggregateNativeSHAEmitter.gateBool
        (AggregateNativeSHAEmitter.extractedBits v) replay.2.calls[k]!.raw) := by
  have h := schedule_call_value t htrace hschedule v hone hzero hbase hrows k hk
  simpa [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hk] using h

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
