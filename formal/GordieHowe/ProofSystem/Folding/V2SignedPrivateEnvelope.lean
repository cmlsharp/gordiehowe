-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedSurrogate

@[expose] public section

/-! Strict framing of the standalone issued signed wallet aggregate. The
public plan fixes each native u32 run/sibling header and therefore the exact
complement of the omitted H nonce and column bytes. Cryptographic replay and
the outer quadratic proof are checked by their separate verifiers. -/

namespace GordieHowe.Folding.V2SignedPrivateEnvelope

open GordieHowe.QROM GordieHowe.SPBCS
open V2WalletWirePublicLayout V2WalletWirePublicControls V2SignedSurrogate

abbrev Byte := GordieHowe.QROM.Byte

inductive Rate where
  | full | half | quarter | eighth | sixteenth | thirtySecond
  deriving DecidableEq, Repr

def Rate.inverse : Rate → ℕ
  | .full => 0
  | .half => 2
  | .quarter => 4
  | .eighth => 8
  | .sixteenth => 16
  | .thirtySecond => 32

/-- C++ `16 + 8 + countr_zero(rate)` for the compact variant, with
version 2 at inverse rate zero. -/
def Rate.compactVersion : Rate → Byte
  | .full => 2
  | .half => 25
  | .quarter => 26
  | .eighth => 27
  | .sixteenth => 28
  | .thirtySecond => 29

def magic (rate : Rate) : List Byte :=
  [71, 72, 83, 87, 65, 71, 71, rate.compactVersion]

theorem magic_length (rate : Rate) : (magic rate).length = 8 := rfl

def readBytes (n : ℕ) (s : List Byte) : Option (List Byte × List Byte) :=
  if n ≤ s.length then some (s.take n, s.drop n) else none

theorem readBytes_append (a tail : List Byte) :
    readBytes a.length (a ++ tail) = some (a, tail) := by
  simp [readBytes]

theorem readBytes_sound (n : ℕ) (s a tail : List Byte)
    (h : readBytes n s = some (a, tail)) :
    a.length = n ∧ s = a ++ tail := by
  unfold readBytes at h
  split_ifs at h with hn
  · cases h
    exact ⟨List.length_take_of_le hn, (List.take_append_drop n s).symm⟩

/-- The exact emitted positions outside the native private-column gaps.
This index list is ordered by original packet offset, as in `receive`. -/
def publicSlots (c : Controls) (hidden : ℕ) : List ℕ :=
  (List.range c.packetBytes).filter (fun i => i ∉ hiddenSlots c hidden)

/-- Construct the set once per lane when reading an actual wallet file. -/
def publicSlotsFast (c : Controls) (hidden : ℕ) : List ℕ :=
  let omitted := Std.HashSet.ofList (hiddenSlots c hidden)
  (List.range c.packetBytes).filter fun i => !omitted.contains i

@[csimp] theorem publicSlots_fast : publicSlots = publicSlotsFast := by
  funext c hidden
  simp [publicSlots, publicSlotsFast]

structure LanePlan where
  controls : Controls
  valid : Valid controls
  packetBound : controls.packetBytes < 2^32
  headerBound : controls.auxBytes < 2^32
  headerCap : controls.auxBytes ≤ 4 * (1470 + 1836 + 4)

structure Plan where
  rate : Rate
  hidden : Fin (2^32)
  terminal : Fin (2^32)
  lanes : List LanePlan
  count : Fin (2^32)
  countEq : count.val = lanes.length
  nonempty : 0 < count.val
  hiddenPositive : 0 < hidden.val
  hiddenBound : hidden.val ≤ 34
  terminalMin : 16 ≤ terminal.val

structure Lane where
  complement : List Byte
  claimedDigests : List Byte

def Lane.Fits (p : LanePlan) (hidden : ℕ) (l : Lane) : Prop :=
  l.complement.length = (publicSlots p.controls hidden).length ∧
  l.claimedDigests.length = 32 * hidden

def laneHeader (p : LanePlan) : List Byte :=
  u32Bytes ⟨p.controls.packetBytes, p.packetBound⟩ ++
    u32Bytes ⟨p.controls.auxBytes, p.headerBound⟩ ++
    p.controls.auxList

theorem laneHeader_length (p : LanePlan) :
    (laneHeader p).length = 8 + p.controls.auxBytes := by
  simp [laneHeader, u32Bytes_length, p.controls.auxList_length]
  omega

def laneBytes (p : LanePlan) (l : Lane) : List Byte :=
  laneHeader p ++ l.complement ++ l.claimedDigests

theorem laneHeader_native (p : LanePlan) (tail : List Byte) :
    V2WalletWire.readU32 (laneHeader p ++ tail) =
      some (p.controls.packetBytes,
        u32Bytes ⟨p.controls.auxBytes, p.headerBound⟩ ++
          p.controls.auxList ++ tail) := by
  simp [laneHeader, u32Bytes_read, List.append_assoc]

def readLane (hidden : ℕ) (p : LanePlan) (s : List Byte) :
    Option (Lane × List Byte) := do
  let (header, s) ← readBytes (8 + p.controls.auxBytes) s
  guard (header == laneHeader p)
  let (complement, s) ← readBytes (publicSlots p.controls hidden).length s
  let (claimedDigests, s) ← readBytes (32 * hidden) s
  return (⟨complement, claimedDigests⟩, s)

theorem readLane_append (hidden : ℕ) (p : LanePlan) (l : Lane)
    (hfits : l.Fits p hidden) (tail : List Byte) :
    readLane hidden p (laneBytes p l ++ tail) = some (l, tail) := by
  rcases hfits with ⟨hcomp, hclaims⟩
  have hh : readBytes (8 + p.controls.auxBytes)
      (laneHeader p ++ (l.complement ++ (l.claimedDigests ++ tail))) =
      some (laneHeader p, l.complement ++ (l.claimedDigests ++ tail)) := by
    simpa [laneHeader_length] using
      readBytes_append (laneHeader p) (l.complement ++ (l.claimedDigests ++ tail))
  have hc : readBytes (publicSlots p.controls hidden).length
      (l.complement ++ (l.claimedDigests ++ tail)) =
      some (l.complement, l.claimedDigests ++ tail) := by
    simpa [hcomp] using readBytes_append l.complement (l.claimedDigests ++ tail)
  have hd : readBytes (32 * hidden) (l.claimedDigests ++ tail) =
      some (l.claimedDigests, tail) := by
    simpa [hclaims] using readBytes_append l.claimedDigests tail
  simp [readLane, laneBytes, hh, hc, hd]

/-- A successfully decoded lane consumes exactly its native LE32 length,
public control header, transmitted complement and 32-byte leaf digests. -/
theorem readLane_sound (hidden : ℕ) (p : LanePlan)
    (s : List Byte) (l : Lane) (tail : List Byte)
    (h : readLane hidden p s = some (l, tail)) :
    l.Fits p hidden ∧ s = laneBytes p l ++ tail := by
  unfold readLane at h
  cases hh : readBytes (8 + p.controls.auxBytes) s with
  | none => simp [hh] at h
  | some pair =>
      rcases pair with ⟨header, s1⟩
      by_cases heq : header = laneHeader p
      · subst header
        cases hc : readBytes (publicSlots p.controls hidden).length s1 with
        | none => simp [hh, hc] at h
        | some pair =>
            rcases pair with ⟨complement, s2⟩
            cases hd : readBytes (32 * hidden) s2 with
            | none => simp [hh, hc, hd] at h
            | some pair =>
                rcases pair with ⟨claimed, s3⟩
                simp [hh, hc, hd] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                obtain ⟨_, hs⟩ := readBytes_sound _ _ _ _ hh
                obtain ⟨hcLen, hs1⟩ := readBytes_sound _ _ _ _ hc
                obtain ⟨hdLen, hs2⟩ := readBytes_sound _ _ _ _ hd
                exact ⟨⟨hcLen, hdLen⟩, by
                  rw [hs, hs1, hs2]
                  simp [laneBytes, List.append_assoc]⟩
      · simp [hh, heq] at h

def laneBytesAll : List LanePlan → List Lane → List Byte
  | [], _ => []
  | _, [] => []
  | p :: ps, l :: ls => laneBytes p l ++ laneBytesAll ps ls

def readLanes (hidden : ℕ) : List LanePlan → List Byte →
    Option (List Lane × List Byte)
  | [], s => some ([], s)
  | p :: ps, s => do
      let (lane, s) ← readLane hidden p s
      let (lanes, s) ← readLanes hidden ps s
      return (lane :: lanes, s)

inductive Fits (hidden : ℕ) : List LanePlan → List Lane → Prop where
  | nil : Fits hidden [] []
  | cons {p ps l ls} (h : l.Fits p hidden)
      (tail : Fits hidden ps ls) : Fits hidden (p :: ps) (l :: ls)

theorem readLanes_append (hidden : ℕ) {ps : List LanePlan} {ls : List Lane}
    (hfits : Fits hidden ps ls) (tail : List Byte) :
    readLanes hidden ps (laneBytesAll ps ls ++ tail) = some (ls, tail) := by
  induction hfits with
  | nil => rfl
  | @cons p ps l ls h ht ih =>
      simp only [laneBytesAll, List.append_assoc, readLanes]
      rw [readLane_append hidden p l h (laneBytesAll ps ls ++ tail)]
      simp [ih]

theorem readLanes_sound (hidden : ℕ) (plans : List LanePlan)
    (s : List Byte) (lanes : List Lane) (tail : List Byte)
    (h : readLanes hidden plans s = some (lanes, tail)) :
    Fits hidden plans lanes ∧ s = laneBytesAll plans lanes ++ tail := by
  induction plans generalizing s lanes with
  | nil =>
      simp [readLanes] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨Fits.nil, rfl⟩
  | cons p ps ih =>
      unfold readLanes at h
      cases hh : readLane hidden p s with
      | none => simp [hh] at h
      | some pair =>
          rcases pair with ⟨lane, s1⟩
          cases ht : readLanes hidden ps s1 with
          | none => simp [hh, ht] at h
          | some pair =>
              rcases pair with ⟨restLanes, s2⟩
              simp [hh, ht] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hfit, hs⟩ := readLane_sound hidden p s lane s1 hh
              obtain ⟨hfits, hs1⟩ := ih s1 restLanes ht
              refine ⟨Fits.cons hfit hfits, ?_⟩
              rw [hs, hs1]
              simp [laneBytesAll, List.append_assoc]

def blockHeader (p : Plan) : List Byte :=
  magic p.rate ++ u32Bytes p.count ++ u32Bytes p.hidden ++
    u32Bytes p.terminal

theorem blockHeader_length (p : Plan) : (blockHeader p).length = 20 := by
  simp [blockHeader, magic_length, u32Bytes_length]

def prefixBytes (p : Plan) (lanes : List Lane) : List Byte :=
  blockHeader p ++ laneBytesAll p.lanes lanes

def readPrefix (p : Plan) (s : List Byte) :
    Option (List Lane × List Byte) := do
  let (tag, s) ← readBytes 20 s
  guard (tag == blockHeader p)
  readLanes p.hidden.val p.lanes s

theorem readPrefix_append (p : Plan) (lanes : List Lane)
    (hfits : Fits p.hidden.val p.lanes lanes) (tail : List Byte) :
    readPrefix p (prefixBytes p lanes ++ tail) = some (lanes, tail) := by
  have hh : readBytes 20
      (blockHeader p ++ (laneBytesAll p.lanes lanes ++ tail)) =
      some (blockHeader p, laneBytesAll p.lanes lanes ++ tail) := by
    simpa [blockHeader_length] using
      readBytes_append (blockHeader p) (laneBytesAll p.lanes lanes ++ tail)
  simp [readPrefix, prefixBytes, List.append_assoc, hh,
    readLanes_append p.hidden.val hfits tail]

/-- Successful parsing pins the *entire* consumed standalone prefix: its
20-byte tag/policy/count header, every lane's checked control header, all
public complement bytes, and exactly `hidden` 32-byte leaf digests. -/
theorem readPrefix_sound (p : Plan) (s : List Byte)
    (lanes : List Lane) (tail : List Byte)
    (h : readPrefix p s = some (lanes, tail)) :
    Fits p.hidden.val p.lanes lanes ∧ s = prefixBytes p lanes ++ tail := by
  unfold readPrefix at h
  cases hh : readBytes 20 s with
  | none => simp [hh] at h
  | some pair =>
      rcases pair with ⟨header, s1⟩
      by_cases heq : header = blockHeader p
      · subst header
        cases ht : readLanes p.hidden.val p.lanes s1 with
        | none => simp [hh, ht] at h
        | some pair =>
            rcases pair with ⟨actual, s2⟩
            simp [hh, ht] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨_, hs⟩ := readBytes_sound _ _ _ _ hh
            obtain ⟨hfits, hs1⟩ := readLanes_sound _ _ _ _ _ ht
            refine ⟨hfits, ?_⟩
            rw [hs, hs1]
            simp [prefixBytes, List.append_assoc]
      · simp [hh, heq] at h

def readPrefixArray (p : Plan) (wire : ByteArray) :
    Option (List Lane × List Byte) :=
  readPrefix p (wire.data.toList.map UInt8.toFin)

/-- The public disclosure bytes obtained from a successful native-width
envelope parse are the exact prefix of the original byte array. -/
theorem readPrefixArray_sound (p : Plan) (wire : ByteArray)
    (lanes : List Lane) (tail : List Byte)
    (h : readPrefixArray p wire = some (lanes, tail)) :
    Fits p.hidden.val p.lanes lanes ∧
      wire = V2WalletWireParseRows.proofOfList
        (prefixBytes p lanes ++ tail) := by
  obtain ⟨hfits, hbytes⟩ := readPrefix_sound p
    (wire.data.toList.map UInt8.toFin) lanes tail h
  exact ⟨hfits, V2WalletWireParseRows.proof_eq_proofOfList wire _ hbytes⟩

def readAll (p : Plan) (s : List Byte) : Option (List Lane × List Byte) := do
  let (lanes, s) ← readPrefix p s
  let (outerLength, s) ← V2WalletWire.readU32 s
  guard (outerLength == s.length)
  return (lanes, s)

def wireBytes (p : Plan) (lanes : List Lane) (outer : List Byte)
    (houter : outer.length < 2^32) : List Byte :=
  prefixBytes p lanes ++ u32Bytes ⟨outer.length, houter⟩ ++ outer

theorem readAll_wire (p : Plan) (lanes : List Lane) (outer : List Byte)
    (hfits : Fits p.hidden.val p.lanes lanes)
    (houter : outer.length < 2^32) :
    readAll p (wireBytes p lanes outer houter) = some (lanes, outer) := by
  simp [readAll, wireBytes, readPrefix_append p lanes hfits,
    V2WalletWirePublicLayout.u32Bytes_read]

/-- With the same four-byte outer length, one appended byte is rejected.
The outer proof verifier separately checks the exact `outer` contents. -/
theorem readAll_trailing (p : Plan) (lanes : List Lane) (outer : List Byte)
    (hfits : Fits p.hidden.val p.lanes lanes)
    (houter : outer.length < 2^32) (extra : Byte) :
    readAll p (wireBytes p lanes outer houter ++ [extra]) = none := by
  simp [readAll, wireBytes, readPrefix_append p lanes hfits,
    V2WalletWirePublicLayout.u32Bytes_read]

end GordieHowe.Folding.V2SignedPrivateEnvelope
