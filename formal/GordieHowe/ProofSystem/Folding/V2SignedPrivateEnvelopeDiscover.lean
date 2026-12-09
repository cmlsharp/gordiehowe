-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivateEnvelopeHeader

@[expose] public section

/-! Discover the signed private-column wallet layout from the received
canonical u32 headers. The caller fixes only the public block policy; no
wallet-specific run list or seed-41 controls are an input to this reader. -/

namespace GordieHowe.Folding.V2SignedPrivateEnvelopeDiscover

open GordieHowe.QROM
open V2WalletWirePublicLayout V2WalletWirePublicControls
open V2WalletWirePublicBlock V2SignedPrivateEnvelope
open V2SignedPrivateEnvelopeHeader

abbrev Byte := GordieHowe.QROM.Byte

structure Policy where
  rate : Rate
  count : Fin (2^32)
  hidden : Fin (2^32)
  terminal : Fin (2^32)
  nonempty : 0 < count.val
  hiddenPositive : 0 < hidden.val
  hiddenBound : hidden.val ≤ 34
  terminalMin : 16 ≤ terminal.val

def policyHeader (policy : Policy) : List Byte :=
  magic policy.rate ++ u32Bytes policy.count ++
    u32Bytes policy.hidden ++ u32Bytes policy.terminal

/-- Sparse public offsets are indexed once; the resulting array uses the
native zero/X=2 placeholders in all omitted positions. -/
def reconstructed (c : Controls) (hidden : ℕ)
    (complement : List Byte) : Array Byte := Id.run do
  let hiddenSet := Std.HashSet.ofList (V2SignedSurrogate.hiddenSlots c hidden)
  let fullSet := Std.HashSet.ofList (V2SignedSurrogate.fullStarts c hidden)
  let slots := publicSlotsFast c hidden
  let table : Std.HashMap ℕ Byte := Std.HashMap.ofList (slots.zip complement)
  return Array.ofFn fun i : Fin c.packetBytes =>
    if hiddenSet.contains i.val then
      if fullSet.contains i.val then 2 else 0
    else (table.get? i.val).getD 0

theorem reconstructed_size (c : Controls) (hidden : ℕ)
    (complement : List Byte) :
    (reconstructed c hidden complement).size = c.packetBytes := by
  simp [reconstructed]

/-- Check the actual packet offsets of all native u32 run counts and sibling
counts. The hash table makes the public-complement lookup linear in packet
size, followed by four constant-time reads per control word. -/
def controlWordsMatch (c : Controls) (hidden : ℕ)
    (complement : List Byte) : Bool := Id.run do
  let packet := reconstructed c hidden complement
  return (controlWords c).all fun q =>
    (List.range 4).all fun j =>
      packet[q.1 + j]? == (u32Bytes q.2)[j]?

theorem controlWordsMatch_offsets (c : Controls) (hidden : ℕ)
    (complement : List Byte)
    (h : controlWordsMatch c hidden complement = true)
    (q : ℕ × Fin (2^32)) (hq : q ∈ controlWords c)
    (j : ℕ) (hj : j < 4) :
    (reconstructed c hidden complement)[q.1 + j]? =
      (u32Bytes q.2)[j]? := by
  simp [controlWordsMatch, List.all_eq_true] at h
  exact h q.1 q.2 hq j hj

theorem controlWordsMatch_byte (c : Controls) (hidden : ℕ)
    (complement : List Byte)
    (hnative : HeaderChecks c c.packetBytes)
    (h : controlWordsMatch c hidden complement = true)
    (q : ℕ × Fin (2^32)) (hq : q ∈ controlWords c)
    (j : ℕ) (hj : j < 4) :
    (reconstructed c hidden complement)[q.1 + j]'(by
      rw [reconstructed_size]
      have hbound := hnative.2.2.2.2.2.2.2 q hq
      omega) =
      (u32Bytes q.2)[j]'(by simpa [u32Bytes_length] using hj) := by
  have hs := controlWordsMatch_offsets c hidden complement h q hq j hj
  have hp : q.1 + j < (reconstructed c hidden complement).size := by
    rw [reconstructed_size]
    have hbound := hnative.2.2.2.2.2.2.2 q hq
    omega
  have hu : j < (u32Bytes q.2).length := by
    simpa [u32Bytes_length] using hj
  rw [Array.getElem?_eq_getElem hp, List.getElem?_eq_getElem hu] at hs
  exact Option.some.inj hs

def validBool (c : Controls) : Bool :=
  decide ((c.aRuns.map Fin.val).sum = 1470) &&
  decide (((c.aRuns.dropLast).map Fin.val).sum < 1470) &&
  decide ((c.hRuns.map Fin.val).sum = 1836) &&
  decide (((c.hRuns.dropLast).map Fin.val).sum < 1836)

theorem validBool_sound (c : Controls) (h : validBool c = true) : Valid c := by
  simp only [validBool, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha, haLast⟩, hh⟩, hhLast⟩
  exact ⟨ha, haLast, hh, hhLast⟩

def headerBool (c : Controls) (packetBytes : ℕ) : Bool :=
  decide (c.packetBytes = packetBytes) &&
  (c.aRuns.drop 1).all (fun r => r.val != 0) &&
  (c.hRuns.drop 1).all (fun r => r.val != 0) &&
  decide (49 ≤ c.aSiblings.val) &&
  decide (c.aSiblings.val ≤ 49 * 13) &&
  decide (34 ≤ c.hSiblings.val) &&
  decide (c.hSiblings.val ≤ 34 * 15) &&
  (controlWords c).all (fun q => decide (q.1 + 4 ≤ packetBytes))

theorem headerBool_sound (c : Controls) (packetBytes : ℕ)
    (h : headerBool c packetBytes = true) : HeaderChecks c packetBytes := by
  simp only [headerBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hsize, haZero⟩, hhZero⟩, haMin⟩, haMax⟩,
    hhMin⟩, hhMax⟩, hwords⟩
  have ha : noLateZero c.aRuns := by
    exact List.all_eq_true.mpr haZero
  have hh : noLateZero c.hRuns := by
    exact List.all_eq_true.mpr hhZero
  exact ⟨hsize, ha, hh, haMin, haMax, hhMin, hhMax, hwords⟩

/-- The native run reader discovers a layout from the incoming LE32 packet
and auxiliary-header lengths. The existing strict lane reader then checks
the entire canonical header and reads the complement and leaf digests. -/
structure LaneResult (hidden : ℕ) (wire : List Byte) where
  plan : LanePlan
  lane : Lane
  tail : List Byte
  native : HeaderChecks plan.controls plan.controls.packetBytes
  words : controlWordsMatch plan.controls hidden lane.complement = true
  strict : readLane hidden plan wire = some (lane, tail)

theorem LaneResult.fits {hidden : ℕ} {wire : List Byte}
    (found : LaneResult hidden wire) :
    found.lane.Fits found.plan hidden :=
  (readLane_sound hidden found.plan wire found.lane found.tail found.strict).1

theorem LaneResult.physicalControl {hidden : ℕ} {wire : List Byte}
    (found : LaneResult hidden wire)
    (q : ℕ × Fin (2^32)) (hq : q ∈ controlWords found.plan.controls)
    (j : ℕ) (hj : j < 4) :
    (reconstructed found.plan.controls hidden found.lane.complement)[q.1 + j]'(by
        rw [reconstructed_size]
        have hbound := found.native.2.2.2.2.2.2.2 q hq
        omega) =
      (u32Bytes q.2)[j]'(by simpa [u32Bytes_length] using hj) :=
  controlWordsMatch_byte found.plan.controls hidden found.lane.complement
    found.native found.words q hq j hj

def discoverLane (hidden : ℕ) (wire : List Byte) :
    Option (LaneResult hidden wire) := do
  let (packetBytes, s) ← V2WalletWire.readU32 wire
  let (headerBytes, s) ← V2WalletWire.readU32 s
  if hcap : headerBytes ≤ 4 * (1470 + 1836 + 4) then
    let (header, _) ← readBytes headerBytes s
    let (c, rest) ← readHeader header
    guard rest.isEmpty
    if hpacketEq : c.packetBytes = packetBytes then
    if hauxEq : c.auxBytes = headerBytes then
    if hv : validBool c = true then
      if hp : c.packetBytes < 2^32 then
        if hh : c.auxBytes < 2^32 then
          if hnative : headerBool c packetBytes = true then
            let p : LanePlan := ⟨c, validBool_sound c hv, hp, hh, by omega⟩
            match hstrict : readLane hidden p wire with
            | none => none
            | some (lane, tail) =>
                if hwords : controlWordsMatch c hidden lane.complement = true then
                  some ⟨p, lane, tail,
                    by simpa [p, hpacketEq] using headerBool_sound c packetBytes hnative,
                    hwords, hstrict⟩
                else none
          else none
        else none
      else none
    else none
    else none
    else none
  else none

def discoverLanes (hidden : ℕ) : ℕ → List Byte →
    Option (List (LanePlan × Lane) × List Byte)
  | 0, wire => some ([], wire)
  | n + 1, wire => do
      let found ← discoverLane hidden wire
      let (pairs, tail) ← discoverLanes hidden n found.tail
      return ((found.plan, found.lane) :: pairs, tail)

theorem discoverLanes_length (hidden n : ℕ) (wire : List Byte)
    (pairs : List (LanePlan × Lane)) (tail : List Byte)
    (h : discoverLanes hidden n wire = some (pairs, tail)) :
    pairs.length = n := by
  induction n generalizing wire pairs with
  | zero => simp [discoverLanes] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | succ n ih =>
      unfold discoverLanes at h
      cases hd : discoverLane hidden wire with
      | none => simp [hd] at h
      | some found =>
          cases ht : discoverLanes hidden n found.tail with
          | none => simp [hd, ht] at h
          | some pair =>
              rcases pair with ⟨prior, tail'⟩
              simp [hd, ht] at h
              rcases h with ⟨rfl, rfl⟩
              simp [ih found.tail prior ht]

theorem discoverLanes_strict (hidden n : ℕ) (wire : List Byte)
    (pairs : List (LanePlan × Lane)) (tail : List Byte)
    (h : discoverLanes hidden n wire = some (pairs, tail)) :
    readLanes hidden (pairs.map Prod.fst) wire =
      some (pairs.map Prod.snd, tail) := by
  induction n generalizing wire pairs with
  | zero =>
      simp [discoverLanes] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | succ n ih =>
      unfold discoverLanes at h
      cases hd : discoverLane hidden wire with
      | none => simp [hd] at h
      | some found =>
          cases ht : discoverLanes hidden n found.tail with
          | none => simp [hd, ht] at h
          | some pair =>
              rcases pair with ⟨prior, tail'⟩
              simp [hd, ht] at h
              rcases h with ⟨rfl, rfl⟩
              simp only [List.map_cons, readLanes]
              simp [found.strict, ih found.tail prior ht]

theorem discoverLanes_native (hidden n : ℕ) (wire : List Byte)
    (pairs : List (LanePlan × Lane)) (tail : List Byte)
    (h : discoverLanes hidden n wire = some (pairs, tail)) :
    ∀ pair ∈ pairs,
      HeaderChecks pair.1.controls pair.1.controls.packetBytes ∧
      controlWordsMatch pair.1.controls hidden pair.2.complement = true := by
  induction n generalizing wire pairs with
  | zero =>
      simp [discoverLanes] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ n ih =>
      unfold discoverLanes at h
      cases hd : discoverLane hidden wire with
      | none => simp [hd] at h
      | some found =>
          cases ht : discoverLanes hidden n found.tail with
          | none => simp [hd, ht] at h
          | some pair =>
              rcases pair with ⟨prior, tail'⟩
              simp [hd, ht] at h
              rcases h with ⟨rfl, rfl⟩
              intro pair hp
              simp only [List.mem_cons] at hp
              rcases hp with heq | hmem
              · subst pair
                exact ⟨found.native, found.words⟩
              · exact ih found.tail prior ht pair hmem

def planOf (policy : Policy) (pairs : List (LanePlan × Lane))
    (hlen : pairs.length = policy.count.val) : Plan :=
  { rate := policy.rate
    hidden := policy.hidden
    terminal := policy.terminal
    lanes := pairs.map Prod.fst
    count := policy.count
    countEq := by simpa using hlen.symm
    nonempty := policy.nonempty
    hiddenPositive := policy.hiddenPositive
    hiddenBound := policy.hiddenBound
    terminalMin := policy.terminalMin }

theorem planOf_header (policy : Policy) (pairs : List (LanePlan × Lane))
    (hlen : pairs.length = policy.count.val) :
    blockHeader (planOf policy pairs hlen) = policyHeader policy := rfl

/-- The discovered plan is derived from the wire itself. The fixed policy
determines the 20-byte tag/count/q/terminal prefix; the outer proof length
is checked exactly after all lanes. -/
def discoverAll (policy : Policy) (wire : List Byte) :
    Option (Plan × List Lane × List Byte) := do
  let (header, rest) ← readBytes 20 wire
  if _htag : header = policyHeader policy then
    let (pairs, rest) ← discoverLanes policy.hidden.val policy.count.val rest
    if hlen : pairs.length = policy.count.val then
      let plan := planOf policy pairs hlen
      let (outerLength, outer) ← V2WalletWire.readU32 rest
      if _houter : outerLength = outer.length then
        return (plan, pairs.map Prod.snd, outer)
      else none
    else none
  else none

/-- Every accepted discovery is accepted by the original fixed-plan strict
envelope reader on the *same* input bytes. The returned plan is built from
native u32 words actually parsed from those bytes. -/
theorem discoverAll_strict (policy : Policy) (wire : List Byte)
    (plan : Plan) (lanes : List Lane) (outer : List Byte)
    (h : discoverAll policy wire = some (plan, lanes, outer)) :
    readAll plan wire = some (lanes, outer) := by
  unfold discoverAll at h
  cases hh : readBytes 20 wire with
  | none => simp [hh] at h
  | some pair =>
      rcases pair with ⟨header, rest⟩
      by_cases htag : header = policyHeader policy
      · cases hl : discoverLanes policy.hidden.val policy.count.val rest with
        | none => simp [hh, htag, hl] at h
        | some pair =>
            rcases pair with ⟨pairs, remaining⟩
            by_cases hlen : pairs.length = policy.count.val
            · cases ho : V2WalletWire.readU32 remaining with
              | none => simp [hh, htag, hl, hlen, ho] at h
              | some pair =>
                  rcases pair with ⟨outerLength, actualOuter⟩
                  by_cases houter : outerLength = actualOuter.length
                  · simp [hh, htag, hl, hlen, ho, houter] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    have hlanes := discoverLanes_strict policy.hidden.val
                      policy.count.val rest pairs remaining hl
                    simp [readAll, readPrefix, hh, htag, blockHeader,
                      policyHeader, planOf, hlanes, ho, houter]
                  · simp [hh, htag, hl, hlen, ho, houter] at h
            · simp [hh, htag, hl, hlen] at h
      · simp [hh, htag] at h

/-- In addition to strict envelope acceptance, every discovered lane has
passed the native run/zero/sibling/size checks and the physical public u32
word checks on the same received complement. -/
theorem discoverAll_native (policy : Policy) (wire : List Byte)
    (plan : Plan) (lanes : List Lane) (outer : List Byte)
    (h : discoverAll policy wire = some (plan, lanes, outer)) :
    ∃ pairs : List (LanePlan × Lane),
      plan.lanes = pairs.map Prod.fst ∧
      lanes = pairs.map Prod.snd ∧
      ∀ pair ∈ pairs,
        HeaderChecks pair.1.controls pair.1.controls.packetBytes ∧
        controlWordsMatch pair.1.controls policy.hidden.val
          pair.2.complement = true := by
  unfold discoverAll at h
  cases hh : readBytes 20 wire with
  | none => simp [hh] at h
  | some pair =>
      rcases pair with ⟨header, rest⟩
      by_cases htag : header = policyHeader policy
      · cases hl : discoverLanes policy.hidden.val policy.count.val rest with
        | none => simp [hh, htag, hl] at h
        | some pair =>
            rcases pair with ⟨pairs, remaining⟩
            by_cases hlen : pairs.length = policy.count.val
            · cases ho : V2WalletWire.readU32 remaining with
              | none => simp [hh, htag, hl, hlen, ho] at h
              | some pair =>
                  rcases pair with ⟨outerLength, actualOuter⟩
                  by_cases houter : outerLength = actualOuter.length
                  · simp [hh, htag, hl, hlen, ho, houter] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    exact ⟨pairs, rfl, rfl,
                      discoverLanes_native policy.hidden.val policy.count.val
                        rest pairs remaining hl⟩
                  · simp [hh, htag, hl, hlen, ho, houter] at h
            · simp [hh, htag, hl, hlen] at h
      · simp [hh, htag] at h

/-- Small kernel checks for the actual seed-41 control shape and two public
header corruptions. These exercise the computable predicates used during
discovery without evaluating a 126,828-byte wallet in the kernel. -/
example : validBool seed41Controls = true := by decide +kernel

example : headerBool seed41Controls 126828 = true := by decide +kernel

example : headerBool seed41Controls 126829 = false := by decide +kernel

example : headerBool { seed41Controls with aSiblings := 48 }
    ({ seed41Controls with aSiblings := 48 }.packetBytes) = false := by
  decide +kernel

example : validBool { seed41Controls with aRuns := [1470, 0] } = false := by
  decide +kernel

example : (readHeader seed41Controls.auxList).isSome = true := by
  decide +kernel

example : (readHeader (0 :: seed41Controls.auxList.drop 1)).isNone = true := by
  decide +kernel

end GordieHowe.Folding.V2SignedPrivateEnvelopeDiscover
