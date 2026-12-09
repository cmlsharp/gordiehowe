-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.RootChild

@[expose] public section

/-!
# Source lane program for the H bit view map

This decodes `BitViewMap::params()` from `view_map.h`. For one table word,
`probe` injects each of its sixteen basis bits into every predicate
instance's forward lane program, pairs the resulting three operand lanes
with the skip point and its operand weights, then contracts with the
bit-phase equality basis. Linearity in characteristic two makes this the
word coefficient of `ViewMap::word_weights`, including repeated word
references and the paired 32-bit predicate lanes. No prover output is an
argument of the computation.
-/

namespace GordieHowe.Folding.SignedPaymentHViewMap

open GordieHowe

structure Space where
  kind : Nat
  node : Nat
  size : Nat
  deriving Inhabited

structure Term where
  kind : Nat
  src : Nat
  lane : Int
  rot : Nat
  mask : UInt64
  deriving Inhabited

structure Node where
  lanes : Nat
  start : Array Nat
  deriving Inhabited

structure Template where
  n : Nat
  terms : Array Term
  nodes : Array Node
  roots : Array Nat
  sources : Nat
  constants : Nat
  deriving Inhabited

structure Instance where
  template : Nat
  shift : Nat
  spaces : Array Nat
  bases : Array Int
  lane0 : Nat
  constants : Array (Array UInt64)
  deriving Inhabited

structure Map where
  spaces : Array Space
  word0 : Array Nat
  templates : Array Template
  instances : Array Instance
  deriving Inhabited

local instance : Inhabited GF2_128 := ⟨0⟩

def readU64 (raw : ByteArray) (offset : Nat) : Option (Nat × Nat) := do
  if offset + 8 > raw.size then none else
  let mut n := 0
  for j in [:8] do
    n := n + (raw[offset + j]!).toNat * 256 ^ j
  pure (n, offset + 8)

def signed64 (n : Nat) : Int :=
  if n < 2 ^ 63 then n else (n : Int) - 2 ^ 64

def readTerm (raw : ByteArray) (offset : Nat) : Option (Term × Nat) := do
  let (kind, offset) ← readU64 raw offset
  let (src, offset) ← readU64 raw offset
  let (lane, offset) ← readU64 raw offset
  let (rot, offset) ← readU64 raw offset
  let (mask, offset) ← readU64 raw offset
  pure (⟨kind, src, signed64 lane, rot, UInt64.ofNat mask⟩, offset)

def readNode (raw : ByteArray) (offset : Nat) : Option (Node × Nat) := do
  let (lanes, offset) ← readU64 raw offset
  let mut pos := offset
  let mut starts := #[]
  for _ in [:lanes + 1] do
    let (value, next) ← readU64 raw pos
    pos := next
    starts := starts.push value
  pure (⟨lanes, starts⟩, pos)

def readTemplate (raw : ByteArray) (offset : Nat) : Option (Template × Nat) := do
  let (n, offset) ← readU64 raw offset
  let (nnode, offset) ← readU64 raw offset
  let (nterm, offset) ← readU64 raw offset
  let mut pos := offset
  let mut terms := #[]
  for _ in [:nterm] do
    let (term, next) ← readTerm raw pos
    pos := next
    terms := terms.push term
  let mut nodes := #[]
  for _ in [:nnode] do
    let (node, next) ← readNode raw pos
    pos := next
    nodes := nodes.push node
  let mut roots := #[]
  for _ in [:3] do
    let (root, next) ← readU64 raw pos
    pos := next
    roots := roots.push root
  let sources := terms.foldl (fun m t => if t.kind = 1 then max m (t.src + 1) else m) 0
  let constants := terms.foldl (fun m t => if t.kind = 2 then max m (t.src + 1) else m) 0
  pure (⟨n, terms, nodes, roots, sources, constants⟩, pos)

def readInstance (raw : ByteArray) (templates : Array Template)
    (offset lane0 : Nat) : Option (Instance × Nat × Nat) := do
  let (ti, offset) ← readU64 raw offset
  let (shift, offset) ← readU64 raw offset
  let t ← templates[ti]?
  let mut pos := offset
  let mut spaces := #[]
  let mut bases := #[]
  for _ in [:t.sources] do
    let (sp, next) ← readU64 raw pos
    let (base, next) ← readU64 raw next
    spaces := spaces.push sp
    bases := bases.push (signed64 base)
    pos := next
  let mut constants := #[]
  for _ in [:t.constants] do
    let (count, next) ← readU64 raw pos
    pos := next
    if pos + 8 * count > raw.size then none else
    let mut lanes := #[]
    for _ in [:count] do
      let (value, next) ← readU64 raw pos
      pos := next
      lanes := lanes.push (UInt64.ofNat value)
    constants := constants.push lanes
  let lanes := (t.n + 63) / 64
  let first := if shift = 32 then lane0 - 1 else lane0
  pure (⟨ti, shift, spaces, bases, first, constants⟩, pos,
    if shift = 0 then lane0 + lanes else lane0)

/-- The exported static map is bounded by its source-known profile shape
and accepted only if every byte is consumed. -/
def parse (raw : ByteArray) : Option Map := do
  let (k, pos) ← readU64 raw 0
  let (width, pos) ← readU64 raw pos
  let (nspace, pos) ← readU64 raw pos
  if k != 3 || width != 16 || nspace != 256 then none else
  let mut pos := pos
  let mut spaces := #[]
  let mut word0 := #[]
  let mut words := 0
  for _ in [:nspace] do
    let (kind, next) ← readU64 raw pos
    let (node, next) ← readU64 raw next
    let (size, next) ← readU64 raw next
    pos := next
    spaces := spaces.push ⟨kind, node, size⟩
    word0 := word0.push words
    if kind = 0 then words := words + (size + 15) / 16
  if words != 247593 then none else
  let (ntemplate, next) ← readU64 raw pos
  pos := next
  if ntemplate != 48 then none else
  let mut templates := #[]
  for _ in [:ntemplate] do
    let (t, next) ← readTemplate raw pos
    pos := next
    templates := templates.push t
  let (ninstance, next) ← readU64 raw pos
  pos := next
  if ninstance != 961 then none else
  let mut instances := #[]
  let mut lane0 := 0
  for _ in [:ninstance] do
    let (i, next, lanes) ← readInstance raw templates pos lane0
    instances := instances.push i
    pos := next
    lane0 := lanes
  if pos != raw.size || lane0 != 60600 then none else
  pure ⟨spaces, word0, templates, instances⟩

def rotl (x : UInt64) (n : Nat) : UInt64 :=
  if n % 64 = 0 then x else
    (x <<< UInt64.ofNat (n % 64)) ||| (x >>> UInt64.ofNat (64 - n % 64))

def sourceWord (m : Map) (i : Instance) (src : Nat)
    (lane : Int) : Option Int := do
  let sp ← i.spaces[src]?
  let space ← m.spaces[sp]?
  if space.kind != 0 then none else
  let base ← i.bases[src]?
  let start ← m.word0[sp]?
  pure ((start : Int) + 4 * (base + lane))

def evalBit (m : Map) (i : Instance) (t : Template)
    (word bit : Nat) : Array (Array UInt64) := Id.run do
  let mut values : Array (Array UInt64) := #[]
  for node in t.nodes do
    let mut lanes := #[]
    for l in [:node.lanes] do
      let mut out : UInt64 := 0
      let lo := node.start[l]?.getD 0
      let hi := node.start[l+1]?.getD lo
      for q in [lo:hi] do
        let term := t.terms[q]!
        let mut source : UInt64 := 0
        if term.kind = 0 then
          if term.lane ≥ 0 then
            source := ((values[term.src]?.getD #[])[term.lane.toNat]?.getD 0)
        else if term.kind = 1 then
          if let some start := sourceWord m i term.src term.lane then
            let delta := (word : Int) - start
            if 0 ≤ delta && delta < 4 then
              source := (1 : UInt64) <<< UInt64.ofNat (16 * delta.toNat + bit)
        out := out ^^^ (rotl source term.rot &&& term.mask)
      lanes := lanes.push out
    values := values.push lanes
  return t.roots.map fun root => values[root]?.getD #[]

/-- `BitViewMap::forward` with table leaves set to zero: only static
instance lanes, all-ones terms and public spaces contribute. -/
def constantRoots (m : Map) (i : Instance) (t : Template)
    (publics : Array (Array UInt64)) : Array (Array UInt64) := Id.run do
  let mut values : Array (Array UInt64) := #[]
  for node in t.nodes do
    let mut lanes := #[]
    for l in [:node.lanes] do
      let mut out : UInt64 := 0
      let lo := node.start[l]?.getD 0
      let hi := node.start[l+1]?.getD lo
      for q in [lo:hi] do
        let term := t.terms[q]!
        let mut source : UInt64 := 0
        if term.kind = 0 then
          if term.lane ≥ 0 then
            source := ((values[term.src]?.getD #[])[term.lane.toNat]?.getD 0)
        else if term.kind = 1 then
          if let some sp := i.spaces[term.src]? then
            if (m.spaces[sp]?.getD default).kind = 1 then
              if let some base := i.bases[term.src]? then
                let pos := base + term.lane
                if pos ≥ 0 then
                  source := ((publics[sp]?.getD #[])[pos.toNat]?.getD 0)
        else if term.kind = 2 then
          if term.lane ≥ 0 then
            source := ((i.constants[term.src]?.getD #[])[term.lane.toNat]?.getD 0)
        else if term.kind = 3 then
          source := UInt64.ofNat (2 ^ 64 - 1)
        out := out ^^^ (rotl source term.rot &&& term.mask)
      lanes := lanes.push out
    values := values.push lanes
  return t.roots.map fun root => values[root]?.getD #[]

def eqAt (point : Array GF2_128) (index : Nat) : GF2_128 :=
  Id.run do
    let mut out : GF2_128 := 1
    for j in [:point.size] do
      let x := point[j]!
      out := out * (if Nat.testBit index j then x else 1 - x)
    return out

/-- Does instance `i`'s static leaf routing reference word `q`? This
precheck only skips zero contributions; `evalBit` performs the exact map. -/
def candidate (m : Map) (i : Instance) (t : Template) (q : Nat) : Bool :=
  t.terms.any fun term =>
    if term.kind != 1 then false else
    match sourceWord m i term.src term.lane with
    | none => false
    | some start =>
      let delta := (q : Int) - start
      if delta < 0 || delta ≥ 4 then false else
        let wordMask : UInt64 := 0xffff <<< UInt64.ofNat (16 * delta.toNat)
        rotl wordMask term.rot &&& term.mask != 0

/-- The H word coefficient at `q`, directly from the exported static map,
the skip Lagrange weights, 18 row-point coordinates, three operand
combination weights, and the 16 bit-phase equality values. -/
def probe (m : Map) (lb s u eq : Array GF2_128) (q : Nat) : Option GF2_128 := do
  if lb.size != 16 || s.size != 18 || u.size != 3 || eq.size != 16 || q ≥ 247593 then none else
  let low : Array GF2_128 := (List.range 64).toArray.map fun z =>
    eqAt (s.extract 0 2) (z / 16) * lb[z % 16]!
  let candidates := m.instances.filter fun i =>
    candidate m i (m.templates[i.template]!) q
  let mut out : GF2_128 := 0
  for b in [:16] do
    let mut bitSum : GF2_128 := 0
    for i in candidates do
      let t := m.templates[i.template]!
      let roots := evalBit m i t q b
      for j in [:3] do
        let lanes := roots[j]!
        for l in [:lanes.size] do
          let mask := lanes[l]!
          if mask != 0 then
            let laneWeight := u[j]! * eqAt (s.extract 2 18) (i.lane0 + l)
            for z in [:64] do
              if Nat.testBit mask.toNat z then
                bitSum := bitSum + laneWeight * low[(z + i.shift) % 64]!
    out := out + eq[b]! * bitSum
  pure out

/-- The constant in `BitViewMap::word_weights`: for each instance, the
constant output lanes are weighted by its row and skip point and three
operand challenges. `publics` is the packed bit-lane vector of the
compiler's 256 spaces; table spaces must contain empty arrays. -/
def publicConstant (m : Map) (lb s u : Array GF2_128)
    (publics : Array (Array UInt64)) : Option GF2_128 := do
  if lb.size != 16 || s.size != 18 || u.size != 3 ||
      publics.size != 256 then none else
  let low : Array GF2_128 := (List.range 64).toArray.map fun z =>
    eqAt (s.extract 0 2) (z / 16) * lb[z % 16]!
  let mut result : GF2_128 := 0
  for i in m.instances do
    let t := m.templates[i.template]!
    let roots := constantRoots m i t publics
    for j in [:3] do
      let lanes := roots[j]!
      for l in [:lanes.size] do
        let mask := lanes[l]! <<< UInt64.ofNat i.shift
        if mask != 0 then
          let mut inner : GF2_128 := 0
          for z in [:64] do
            if Nat.testBit mask.toNat z then inner := inner + low[z]!
          result := result + u[j]! * eqAt (s.extract 2 18) (i.lane0+l) * inner
  pure result

end GordieHowe.Folding.SignedPaymentHViewMap
