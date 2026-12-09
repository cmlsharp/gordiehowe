-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivateEnvelope
public import GordieHowe.ProofSystem.Folding.V2WalletWirePublicBlock

@[expose] public section

/-! Decode the native writer-order run controls from the same eight-byte
length-framed lane header accepted by the standalone envelope reader. -/

namespace GordieHowe.Folding.V2SignedPrivateEnvelopeHeader

open GordieHowe.QROM
open V2SignedPrivateEnvelope V2WalletWirePublicLayout
open V2WalletWirePublicBlock V2WalletWirePublicControls V2WalletWirePublicRunReader

abbrev Byte := GordieHowe.QROM.Byte

theorem laneHeader_drop8 (p : LanePlan) (tail : List Byte) :
    (laneHeader p ++ tail).drop 8 = p.controls.auxList ++ tail := by
  have hlength :
      (u32Bytes ⟨p.controls.packetBytes, p.packetBound⟩ ++
        u32Bytes ⟨p.controls.auxBytes, p.headerBound⟩).length = 8 := by
    simp [u32Bytes_length]
  change ((u32Bytes ⟨p.controls.packetBytes, p.packetBound⟩ ++
      u32Bytes ⟨p.controls.auxBytes, p.headerBound⟩) ++
      (p.controls.auxList ++ tail)).drop 8 = _
  rw [← hlength]
  exact List.drop_append_length

theorem readLane_controls (hidden : ℕ) (p : LanePlan)
    (haPlan : RunPlan 1470 p.controls.aRuns)
    (hhPlan : RunPlan 1836 p.controls.hRuns)
    (haBound : p.controls.aRuns.length ≤ 1471)
    (hhBound : p.controls.hRuns.length ≤ 1837)
    (s : List Byte) (lane : Lane) (tail : List Byte)
    (hread : readLane hidden p s = some (lane, tail)) :
    readHeader (s.drop 8) =
      some (p.controls, lane.complement ++ lane.claimedDigests ++ tail) := by
  obtain ⟨_, hbytes⟩ := readLane_sound hidden p s lane tail hread
  rw [hbytes]
  have hdrop := laneHeader_drop8 p
    (lane.complement ++ lane.claimedDigests ++ tail)
  have hwire : laneBytes p lane ++ tail =
      laneHeader p ++
        (lane.complement ++ lane.claimedDigests ++ tail) := by
    simp [laneBytes, List.append_assoc]
  rw [hwire, hdrop]
  exact readHeader_auxList p.controls haPlan hhPlan haBound hhBound _

theorem readLane_first_length (hidden : ℕ) (p : LanePlan)
    (s : List Byte) (lane : Lane) (tail : List Byte)
    (hread : readLane hidden p s = some (lane, tail)) :
    V2WalletWire.readU32 s =
      some (p.controls.packetBytes,
        u32Bytes ⟨p.controls.auxBytes, p.headerBound⟩ ++
          p.controls.auxList ++ lane.complement ++ lane.claimedDigests ++ tail) := by
  obtain ⟨_, hbytes⟩ := readLane_sound hidden p s lane tail hread
  rw [hbytes]
  have hwire : laneBytes p lane ++ tail =
      laneHeader p ++
        (lane.complement ++ lane.claimedDigests ++ tail) := by
    simp [laneBytes, List.append_assoc]
  rw [hwire]
  simpa only [List.append_assoc] using laneHeader_native p
    (lane.complement ++ lane.claimedDigests ++ tail)

theorem readLane_second_length (hidden : ℕ) (p : LanePlan)
    (s : List Byte) (lane : Lane) (tail : List Byte)
    (hread : readLane hidden p s = some (lane, tail)) :
    V2WalletWire.readU32 (s.drop 4) =
      some (p.controls.auxBytes,
        p.controls.auxList ++ lane.complement ++ lane.claimedDigests ++ tail) := by
  obtain ⟨_, hbytes⟩ := readLane_sound hidden p s lane tail hread
  rw [hbytes]
  have hwire : laneBytes p lane ++ tail =
      laneHeader p ++
        (lane.complement ++ lane.claimedDigests ++ tail) := by
    simp [laneBytes, List.append_assoc]
  rw [hwire]
  have hfirst :
      (u32Bytes ⟨p.controls.packetBytes, p.packetBound⟩).length = 4 :=
    u32Bytes_length _
  change V2WalletWire.readU32
    ((u32Bytes ⟨p.controls.packetBytes, p.packetBound⟩ ++
      (u32Bytes ⟨p.controls.auxBytes, p.headerBound⟩ ++
        (p.controls.auxList ++
          (lane.complement ++ lane.claimedDigests ++ tail)))).drop 4) = _
  rw [← hfirst, List.drop_append_length]
  simpa only [List.append_assoc] using
    u32Bytes_read ⟨p.controls.auxBytes, p.headerBound⟩
      (p.controls.auxList ++ lane.complement ++ lane.claimedDigests ++ tail)

/-- Reinsert the public complement into its original byte positions. The
native surrogate supplies a zero byte at a private position, except for the
first byte of a full GF(2^128) word, which is the canonical encoding of X. -/
def inflate (c : Controls) (hidden : ℕ) : List ℕ → List Byte → List Byte
  | [], _ => []
  | i :: is, pub =>
      if i ∈ V2SignedSurrogate.hiddenSlots c hidden then
        (if i ∈ V2SignedSurrogate.fullStarts c hidden then 2 else 0) ::
          inflate c hidden is pub
      else
        pub.headD 0 :: inflate c hidden is (pub.drop 1)

/-- Extract the complement from a packet aligned to the original offsets. -/
def project (c : Controls) (hidden : ℕ) : List ℕ → List Byte → List Byte
  | [], _ => []
  | _, [] => []
  | i :: is, b :: bs =>
      if i ∈ V2SignedSurrogate.hiddenSlots c hidden then
        project c hidden is bs
      else b :: project c hidden is bs

theorem inflate_length (c : Controls) (hidden : ℕ)
    (positions : List ℕ) (pub : List Byte) :
    (inflate c hidden positions pub).length = positions.length := by
  induction positions generalizing pub with
  | nil => rfl
  | cons i is ih =>
      simp only [inflate]
      split_ifs <;> simp [ih]

/-- A lane with the exact complement width expands to a packet of the
declared width; projecting its public positions returns precisely the bytes
carried on the wire. -/
theorem project_inflate (c : Controls) (hidden : ℕ)
    (positions : List ℕ) (pub : List Byte)
    (hpub : pub.length =
      (positions.filter (fun i => i ∉ V2SignedSurrogate.hiddenSlots c hidden)).length) :
    project c hidden positions (inflate c hidden positions pub) = pub := by
  induction positions generalizing pub with
  | nil =>
      have : pub = [] := by simpa using hpub
      subst pub
      rfl
  | cons i is ih =>
      by_cases hi : i ∈ V2SignedSurrogate.hiddenSlots c hidden
      · have hrest : pub.length =
            (is.filter (fun i => i ∉ V2SignedSurrogate.hiddenSlots c hidden)).length := by
          simpa [hi] using hpub
        simpa [inflate, project, hi] using ih pub hrest
      · cases pub with
        | nil => simp [hi] at hpub
        | cons b bs =>
            have hrest : bs.length =
                (is.filter (fun i => i ∉ V2SignedSurrogate.hiddenSlots c hidden)).length := by
              simpa [hi] using hpub
            simpa [inflate, project, hi] using congrArg (b :: ·) (ih bs hrest)

def surrogate (p : LanePlan) (hidden : ℕ) (l : Lane) : List Byte :=
  inflate p.controls hidden (List.range p.controls.packetBytes) l.complement

theorem surrogate_length (p : LanePlan) (hidden : ℕ) (l : Lane) :
    (surrogate p hidden l).length = p.controls.packetBytes := by
  simp [surrogate, inflate_length]

theorem surrogate_public (p : LanePlan) (hidden : ℕ) (l : Lane)
    (hfits : l.Fits p hidden) :
    project p.controls hidden (List.range p.controls.packetBytes)
      (surrogate p hidden l) = l.complement := by
  exact project_inflate p.controls hidden _ l.complement hfits.1

theorem readLane_surrogate_public (hidden : ℕ) (p : LanePlan)
    (s : List Byte) (l : Lane) (tail : List Byte)
    (hread : readLane hidden p s = some (l, tail)) :
    project p.controls hidden (List.range p.controls.packetBytes)
      (surrogate p hidden l) = l.complement := by
  exact surrogate_public p hidden l (readLane_sound hidden p s l tail hread).1

def mask (c : Controls) (hidden : ℕ) (positions : List ℕ)
    (original : List Byte) : List Byte :=
  List.zipWith (fun i b =>
    if i ∈ V2SignedSurrogate.hiddenSlots c hidden then
      if i ∈ V2SignedSurrogate.fullStarts c hidden then 2 else 0
    else b) positions original

theorem inflate_project (c : Controls) (hidden : ℕ)
    (positions : List ℕ) (original : List Byte)
    (hlen : positions.length = original.length) :
    inflate c hidden positions (project c hidden positions original) =
      mask c hidden positions original := by
  induction positions generalizing original with
  | nil =>
      cases original with
      | nil => rfl
      | cons b bs => simp at hlen
  | cons i is ih =>
      cases original with
      | nil => simp at hlen
      | cons b bs =>
          have ht : is.length = bs.length := by simpa using hlen
          by_cases hi : i ∈ V2SignedSurrogate.hiddenSlots c hidden
          · simpa [inflate, project, mask, hi] using
              congrArg (fun tail => (if i ∈ V2SignedSurrogate.fullStarts c hidden
                then (2 : Byte) else 0) :: tail) (ih bs ht)
          · simpa [inflate, project, mask, hi] using
              congrArg (b :: ·) (ih bs ht)

theorem mask_range_eq_native (c : Controls) (hidden : ℕ)
    (original : List Byte) :
    mask c hidden (List.range original.length) original =
      V2SignedSurrogate.bytes c hidden original := by
  apply List.ext_get
  · simp [mask, V2SignedSurrogate.bytes]
  · intro i hi hj
    simp [mask, V2SignedSurrogate.bytes]

/-- If the transmitted complement is the projection of an original packet,
the expanded public surrogate is exactly the existing native surrogate map. -/
theorem surrogate_eq_native (p : LanePlan) (hidden : ℕ) (l : Lane)
    (original : List Byte)
    (hlen : original.length = p.controls.packetBytes)
    (hpublic : project p.controls hidden
      (List.range p.controls.packetBytes) original = l.complement) :
    surrogate p hidden l = V2SignedSurrogate.bytes p.controls hidden original := by
  have hpublic' : project p.controls hidden
      (List.range original.length) original = l.complement := by
    simpa [hlen] using hpublic
  calc
    surrogate p hidden l =
        inflate p.controls hidden (List.range original.length)
          (project p.controls hidden (List.range original.length) original) := by
      simpa only [surrogate, hlen] using congrArg
        (inflate p.controls hidden (List.range p.controls.packetBytes)) hpublic.symm
    _ = mask p.controls hidden (List.range original.length) original :=
      inflate_project p.controls hidden _ original (by simp)
    _ = V2SignedSurrogate.bytes p.controls hidden original :=
      mask_range_eq_native p.controls hidden original

end GordieHowe.Folding.V2SignedPrivateEnvelopeHeader
