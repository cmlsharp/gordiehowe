-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWirePriorClose

@[expose] public section

/-!
Public source map for every byte appended by the native signed branch replay.
The atoms identify fixed tags/lengths, physical proof-field bytes, and the
41 bytes emitted by a prior close point. The map contains no packet values.
-/

namespace GordieHowe.Folding.V2WalletWireEventSlots

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open V2WalletWireBranches V2WalletWireLengthSchedule
open V2WalletWireSystem V2WalletWireNativeTranscript

abbrev Byte := GordieHowe.QROM.Byte

inductive Atom where
  | fixed (b : Byte)
  | physical (offset : ℕ)
  | close (site byte : ℕ)
  deriving DecidableEq

def fixed (bytes : List Byte) : List Atom := bytes.map Atom.fixed
def physical (offset count : ℕ) : List Atom :=
  (List.range count).map (fun k => .physical (offset + k))
def close (site : ℕ) : List Atom :=
  (List.range 41).map (fun k => .close site k)

theorem fixed_length (bytes : List Byte) : (fixed bytes).length = bytes.length := by
  simp [fixed]
theorem physical_length (offset count : ℕ) :
    (physical offset count).length = count := by simp [physical]
theorem close_length (site : ℕ) : (close site).length = 41 := by simp [close]

def physicalUsed : List Event → ℕ
  | [] => 0
  | .field :: tail => 16 + physicalUsed tail
  | .array n :: tail => n * 16 + physicalUsed tail
  | _ :: tail => physicalUsed tail

def closeUsed : List Event → ℕ
  | [] => 0
  | .closePoint :: tail => 1 + closeUsed tail
  | _ :: tail => closeUsed tail

def suffixLength : List Event → ℕ
  | [] => 0
  | ev :: tail => writeLength ev + suffixLength tail

/-- The compiler mirrors every constructor of `V2WalletWireBranches.replay`.
Field offsets and close indices are public counters. -/
def emit : List Event → ℕ → ℕ → List Atom
  | [], _, _ => []
  | .closePoint :: tail, fieldOffset, site =>
      close site ++ emit tail fieldOffset (site + 1)
  | .fieldZero :: tail, fieldOffset, site =>
      fixed ([tagFieldElem] ++ List.replicate 16 0) ++
        emit tail fieldOffset site
  | .zeroBytes n :: tail, fieldOffset, site =>
      fixed (bstrWrite (List.replicate n 0)) ++
        emit tail fieldOffset site
  | .field :: tail, fieldOffset, site =>
      fixed [tagFieldElem] ++ physical fieldOffset 16 ++
        emit tail (fieldOffset + 16) site
  | .array n :: tail, fieldOffset, site =>
      fixed (tagArray :: le64 n) ++ physical fieldOffset (n * 16) ++
        emit tail (fieldOffset + n * 16) site
  | .label s :: tail, fieldOffset, site =>
      fixed (bstrWrite (ascii s)) ++ emit tail fieldOffset site

def value (seed : Fin 32 → Byte) (physical : List Byte)
    (points : List (List Byte)) : Atom → Byte
  | .fixed b => b
  | .physical offset => physical.getD offset 0
  | .close site byte => (closePoint seed (points.getD site [])).getD byte 0

theorem getD_drop {α : Type} (l : List α) (offset k : ℕ) (d : α) :
    (l.drop offset).getD k d = l.getD (offset + k) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem fixed_value (seed : Fin 32 → Byte) (physical : List Byte)
    (points : List (List Byte)) (bytes : List Byte) :
    (fixed bytes).map (value seed physical points) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b tail ih =>
    simp only [fixed, List.map_cons]
    congr 1

theorem close_value (seed : Fin 32 → Byte) (physical : List Byte)
    (points : List (List Byte)) (site : ℕ) :
    (close site).map (value seed physical points) =
      closePoint seed (points.getD site []) := by
  apply List.ext_getElem
  · simp [close, V2WalletCryptoPacket.closePoint_length]
  · intro i hi hj
    simp only [close, List.getElem_map, List.getElem_range, value]
    rw [List.getD_eq_getElem (l := closePoint seed (points.getD site []))
      (d := 0) (n := i) (by
        rw [V2WalletCryptoPacket.closePoint_length]
        simpa [close] using hi)]

theorem physical_value_of_takeFin (seed : Fin 32 → Byte)
    (full : List Byte) (points : List (List Byte))
    (offset count : ℕ) (v : Fin count → Byte) (rest : List Byte)
    (h : GordieHowe.SPBCS.Enc.takeFin count (full.drop offset) = some (v, rest)) :
    (physical offset count).map (value seed full points) = List.ofFn v := by
  have hsplit := GordieHowe.SPBCS.Enc.eq_of_takeFin h
  apply List.ext_getElem
  · simp [physical]
  · intro i hi hj
    have hiCount : i < count := by simpa [physical] using hi
    simp only [physical, List.getElem_map, List.getElem_range, value,
      List.getElem_ofFn]
    rw [← getD_drop full offset i 0, hsplit]
    rw [List.getD_append (l := List.ofFn v) (l' := rest)
      (d := 0) (n := i) (by simpa using hiCount)]
    rw [List.getD_eq_getElem (l := List.ofFn v) (d := 0) (n := i)
      (by simpa using hiCount)]
    simp

theorem close_mem (site c byte : ℕ)
    (h : Atom.close c byte ∈ close site) :
    c = site ∧ byte < 41 := by
  rcases List.mem_map.mp h with ⟨k, hk, heq⟩
  cases heq
  exact ⟨rfl, by simpa [List.mem_range] using hk⟩

theorem noClose_fixed (bytes : List Byte) (c byte : ℕ) :
    Atom.close c byte ∉ fixed bytes := by
  intro h
  rcases List.mem_map.mp h with ⟨b, _, heq⟩
  cases heq

theorem noClose_physical (offset count c byte : ℕ) :
    Atom.close c byte ∉ physical offset count := by
  intro h
  rcases List.mem_map.mp h with ⟨k, _, heq⟩
  cases heq

theorem physical_mem (offset count k : ℕ)
    (h : Atom.physical k ∈ physical offset count) :
    offset ≤ k ∧ k < offset + count := by
  rcases List.mem_map.mp h with ⟨i, hi, heq⟩
  cases heq
  have hb : i < count := by simpa [List.mem_range] using hi
  omega

theorem noPhysical_close (site k : ℕ) :
    Atom.physical k ∉ close site := by
  intro h
  rcases List.mem_map.mp h with ⟨i, _, heq⟩
  cases heq

theorem noPhysical_fixed (bytes : List Byte) (k : ℕ) :
    Atom.physical k ∉ fixed bytes := by
  intro h
  rcases List.mem_map.mp h with ⟨b, _, heq⟩
  cases heq

theorem emit_physical_bounds (events : List Event)
    (fieldOffset site k : ℕ)
    (h : Atom.physical k ∈ emit events fieldOffset site) :
    fieldOffset ≤ k ∧ k < fieldOffset + physicalUsed events := by
  induction events generalizing fieldOffset site with
  | nil => simp [emit] at h
  | cons event tail ih =>
    cases event with
    | closePoint =>
      rcases List.mem_append.mp h with hfront | htail
      · exact False.elim (noPhysical_close _ _ hfront)
      · exact ih fieldOffset (site + 1) htail
    | fieldZero =>
      rcases List.mem_append.mp h with hfront | htail
      · exact False.elim (noPhysical_fixed _ _ hfront)
      · exact ih fieldOffset site htail
    | zeroBytes n =>
      rcases List.mem_append.mp h with hfront | htail
      · exact False.elim (noPhysical_fixed _ _ hfront)
      · exact ih fieldOffset site htail
    | field =>
      rcases List.mem_append.mp h with hfront | htail
      · rcases List.mem_append.mp hfront with hfixed | hphysical
        · exact False.elim (noPhysical_fixed _ _ hfixed)
        · obtain ⟨hlo, hhi⟩ := physical_mem fieldOffset 16 k hphysical
          simp only [physicalUsed]
          omega
      · obtain ⟨hlo, hhi⟩ := ih (fieldOffset + 16) site htail
        simp only [physicalUsed]
        omega
    | array n =>
      rcases List.mem_append.mp h with hfront | htail
      · rcases List.mem_append.mp hfront with hfixed | hphysical
        · exact False.elim (noPhysical_fixed _ _ hfixed)
        · obtain ⟨hlo, hhi⟩ := physical_mem fieldOffset (n * 16) k hphysical
          simp only [physicalUsed]
          omega
      · obtain ⟨hlo, hhi⟩ := ih (fieldOffset + n * 16) site htail
        simp only [physicalUsed]
        omega
    | label s =>
      rcases List.mem_append.mp h with hfront | htail
      · exact False.elim (noPhysical_fixed _ _ hfront)
      · exact ih fieldOffset site htail

theorem emit_close_bounds (events : List Event) (fieldOffset site c byte : ℕ)
    (h : Atom.close c byte ∈ emit events fieldOffset site) :
    site ≤ c ∧ c < site + closeUsed events ∧ byte < 41 := by
  induction events generalizing fieldOffset site with
  | nil => simp [emit] at h
  | cons event tail ih =>
    cases event with
    | closePoint =>
      rcases List.mem_append.mp h with hfront | htail
      · obtain ⟨rfl, hb⟩ := close_mem site c byte hfront
        simp [closeUsed, hb]
      · obtain ⟨hlo, hhi, hb⟩ := ih fieldOffset (site + 1) htail
        simp only [closeUsed]
        omega
    | fieldZero =>
      rcases List.mem_append.mp h with hfront | htail
      · exact False.elim (noClose_fixed _ _ _ hfront)
      · exact ih fieldOffset site htail
    | zeroBytes n =>
      rcases List.mem_append.mp h with hfront | htail
      · exact False.elim (noClose_fixed _ _ _ hfront)
      · exact ih fieldOffset site htail
    | field =>
      rcases List.mem_append.mp h with hfront | htail
      · rcases List.mem_append.mp hfront with hfixed | hphysical
        · exact False.elim (noClose_fixed _ _ _ hfixed)
        · exact False.elim (noClose_physical _ _ _ _ hphysical)
      · exact ih (fieldOffset + 16) site htail
    | array n =>
      rcases List.mem_append.mp h with hfront | htail
      · rcases List.mem_append.mp hfront with hfixed | hphysical
        · exact False.elim (noClose_fixed _ _ _ hfixed)
        · exact False.elim (noClose_physical _ _ _ _ hphysical)
      · exact ih (fieldOffset + n * 16) site htail
    | label s =>
      rcases List.mem_append.mp h with hfront | htail
      · exact False.elim (noClose_fixed _ _ _ hfront)
      · exact ih fieldOffset site htail

theorem physicalUsed_fieldsUsed (events : List Event) :
    physicalUsed events = 16 * fieldsUsed events := by
  induction events with
  | nil => rfl
  | cons event tail ih =>
    cases event <;> simp [physicalUsed, fieldsUsed, ih] <;> omega

theorem closeUsed_pointLengths (events : List Event) (start : ℕ) :
    closeUsed events = (pointLengths events start).length := by
  induction events generalizing start with
  | nil => rfl
  | cons event tail ih =>
    cases event with
    | closePoint =>
      simp only [closeUsed, pointLengths, List.length_cons]
      rw [ih (start + 41)]
      omega
    | fieldZero => exact ih _
    | zeroBytes n => exact ih _
    | field => exact ih _
    | array n => exact ih _
    | label s => exact ih _

theorem replayPoints_physical_length (seed : Fin 32 → Byte)
    (events : List Event) (prior bytes endTr rest : List Byte)
    (points : List (List Byte))
    (h : V2WalletWireGkrTrace.replayPoints seed events prior bytes =
      some (endTr, rest, points)) :
    bytes.length = physicalUsed events + rest.length := by
  induction events generalizing prior bytes endTr rest points with
  | nil =>
    simp [V2WalletWireGkrTrace.replayPoints] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [physicalUsed]
  | cons event tail ih =>
    cases event with
    | closePoint =>
      simp only [V2WalletWireGkrTrace.replayPoints] at h
      cases ht : V2WalletWireGkrTrace.replayPoints seed tail
          (prior ++ closePoint seed prior) bytes with
      | none => simp [ht] at h
      | some triple =>
        rcases triple with ⟨tr, rem, pts⟩
        simp [ht] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ih _ _ _ _ _ ht
    | fieldZero =>
      exact ih _ _ _ _ _ (by simpa only [V2WalletWireGkrTrace.replayPoints] using h)
    | zeroBytes n =>
      exact ih _ _ _ _ _ (by simpa only [V2WalletWireGkrTrace.replayPoints] using h)
    | field =>
      simp only [V2WalletWireGkrTrace.replayPoints] at h
      cases hv : GordieHowe.SPBCS.Enc.takeFin 16 bytes with
      | none => simp [hv] at h
      | some pair =>
        rcases pair with ⟨v, after⟩
        simp [hv] at h
        have hsplit := GordieHowe.SPBCS.Enc.eq_of_takeFin hv
        have htail := ih _ _ _ _ _ h
        rw [hsplit]
        simp [physicalUsed, htail]
        omega
    | array n =>
      simp only [V2WalletWireGkrTrace.replayPoints] at h
      cases hv : GordieHowe.SPBCS.Enc.takeFin (n * 16) bytes with
      | none => simp [hv] at h
      | some pair =>
        rcases pair with ⟨v, after⟩
        simp [hv] at h
        have hsplit := GordieHowe.SPBCS.Enc.eq_of_takeFin hv
        have htail := ih _ _ _ _ _ h
        rw [hsplit]
        simp [physicalUsed, htail]
        omega
    | label s =>
      exact ih _ _ _ _ _ (by simpa only [V2WalletWireGkrTrace.replayPoints] using h)

theorem endLength_eq (events : List Event) (start : ℕ) :
    endLength events start = start + suffixLength events := by
  induction events generalizing start with
  | nil => simp [endLength, suffixLength]
  | cons ev tail ih =>
    simp only [endLength, List.foldl_cons, suffixLength]
    rw [← endLength, ih]
    omega

theorem emit_length (events : List Event) (fieldOffset site : ℕ) :
    (emit events fieldOffset site).length = suffixLength events := by
  induction events generalizing fieldOffset site with
  | nil => rfl
  | cons ev tail ih =>
    cases ev <;>
      simp [emit, suffixLength, writeLength, fixed_length,
        physical_length, close_length, V2WalletWireLengthSchedule.bstrWrite_length,
        ih] <;> omega

theorem atom_at_mem (events : List Event) (fieldOffset site : ℕ)
    (i : Fin (suffixLength events)) :
    (emit events fieldOffset site).getD i.val (.fixed 0) ∈
      emit events fieldOffset site := by
  have hi : i.val < (emit events fieldOffset site).length := by
    rw [emit_length]
    exact i.isLt
  rw [List.getD_eq_getElem (l := emit events fieldOffset site)
    (d := .fixed 0) hi]
  exact List.getElem_mem hi

theorem atom_at_physical_bound (events : List Event)
    (i : Fin (suffixLength events)) (offset : ℕ)
    (h : (emit events 0 0).getD i.val (.fixed 0) = .physical offset) :
    offset < physicalUsed events := by
  have hm : Atom.physical offset ∈ emit events 0 0 := by
    rw [← h]
    exact atom_at_mem events 0 0 i
  have hb := emit_physical_bounds events 0 0 offset hm
  omega

theorem atom_at_close_bound (events : List Event)
    (i : Fin (suffixLength events)) (site byte : ℕ)
    (h : (emit events 0 0).getD i.val (.fixed 0) = .close site byte) :
    site < closeUsed events ∧ byte < 41 := by
  have hm : Atom.close site byte ∈ emit events 0 0 := by
    rw [← h]
    exact atom_at_mem events 0 0 i
  have hb := emit_close_bounds events 0 0 site byte hm
  omega

/-- The public atom map reconstructs every byte of a successful native
branch replay from the original physical field slice and recorded close
points. This includes fixed tags, lengths, zero runs, labels, and field
payloads in their physical order. -/
theorem emit_correct (seed : Fin 32 → Byte)
    (events : List Event) (fullBytes : List Byte)
    (fullPoints : List (List Byte)) (fieldOffset site : ℕ)
    (prior bytes endTr rest : List Byte) (points : List (List Byte))
    (hbytes : fullBytes.drop fieldOffset = bytes)
    (hpoints : fullPoints.drop site = points)
    (h : V2WalletWireGkrTrace.replayPoints seed events prior bytes =
      some (endTr, rest, points)) :
    endTr = prior ++ (emit events fieldOffset site).map
      (value seed fullBytes fullPoints) := by
  induction events generalizing fieldOffset site prior bytes endTr rest points with
  | nil =>
    simp [V2WalletWireGkrTrace.replayPoints] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [emit]
  | cons event tail ih =>
    cases event with
    | closePoint =>
      simp only [V2WalletWireGkrTrace.replayPoints] at h
      cases ht : V2WalletWireGkrTrace.replayPoints seed tail
          (prior ++ closePoint seed prior) bytes with
      | none => simp [ht] at h
      | some triple =>
        rcases triple with ⟨tr, rem, pts⟩
        simp [ht] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have htailPoints : fullPoints.drop (site + 1) = pts := by
          rw [List.drop_add_one_eq_tail_drop, hpoints]
          rfl
        have hhead : fullPoints.getD site [] = prior := by
          have hh := getD_drop fullPoints site 0 ([] : List Byte)
          simp only [Nat.add_zero] at hh
          rw [← hh, hpoints]
          rfl
        have hs := ih fieldOffset (site + 1)
          (prior ++ closePoint seed prior) bytes tr rem pts hbytes htailPoints ht
        simp only [emit, List.map_append, close_value, hhead]
        simpa only [List.append_assoc] using hs
    | fieldZero =>
      have ht := ih fieldOffset site
        (prior ++ [tagFieldElem] ++ List.replicate 16 0) bytes endTr rest points
        hbytes hpoints (by simpa only [V2WalletWireGkrTrace.replayPoints] using h)
      simpa [emit, fixed_value, List.append_assoc] using ht
    | zeroBytes n =>
      have ht := ih fieldOffset site
        (prior ++ bstrWrite (List.replicate n 0)) bytes endTr rest points
        hbytes hpoints (by simpa only [V2WalletWireGkrTrace.replayPoints] using h)
      simpa [emit, fixed_value, List.append_assoc] using ht
    | field =>
      simp only [V2WalletWireGkrTrace.replayPoints] at h
      cases hv : GordieHowe.SPBCS.Enc.takeFin 16 bytes with
      | none => simp [hv] at h
      | some pair =>
        rcases pair with ⟨v, after⟩
        simp [hv] at h
        have hsplit := GordieHowe.SPBCS.Enc.eq_of_takeFin hv
        have hnext : fullBytes.drop (fieldOffset + 16) = after := by
          rw [← List.drop_drop]
          rw [hbytes, hsplit]
          simp
        have hspan := physical_value_of_takeFin seed fullBytes fullPoints
          fieldOffset 16 v after (by rw [hbytes]; exact hv)
        have ht := ih (fieldOffset + 16) site
          (prior ++ (tagFieldElem :: List.ofFn v)) after endTr rest points
          hnext hpoints h
        simpa [emit, fixed_value, hspan, List.append_assoc] using ht
    | array n =>
      simp only [V2WalletWireGkrTrace.replayPoints] at h
      cases hv : GordieHowe.SPBCS.Enc.takeFin (n * 16) bytes with
      | none => simp [hv] at h
      | some pair =>
        rcases pair with ⟨v, after⟩
        simp [hv] at h
        have hsplit := GordieHowe.SPBCS.Enc.eq_of_takeFin hv
        have hnext : fullBytes.drop (fieldOffset + n * 16) = after := by
          rw [← List.drop_drop]
          rw [hbytes, hsplit]
          simp
        have hspan := physical_value_of_takeFin seed fullBytes fullPoints
          fieldOffset (n * 16) v after (by rw [hbytes]; exact hv)
        have ht := ih (fieldOffset + n * 16) site
          (prior ++ (tagArray :: le64 n ++ List.ofFn v)) after endTr rest points
          hnext hpoints h
        simpa [emit, fixed_value, hspan, List.append_assoc] using ht
    | label s =>
      have ht := ih fieldOffset site
        (prior ++ bstrWrite (ascii s)) bytes endTr rest points
        hbytes hpoints (by simpa only [V2WalletWireGkrTrace.replayPoints] using h)
      simpa [emit, fixed_value, List.append_assoc] using ht

theorem replay_event_byte (seed : Fin 32 → Byte)
    (events : List Event) (prior physical endTr rest : List Byte)
    (points : List (List Byte))
    (h : V2WalletWireGkrTrace.replayPoints seed events prior physical =
      some (endTr, rest, points))
    (i : Fin (suffixLength events)) :
    endTr.getD (prior.length + i.val) 0 =
      value seed physical points ((emit events 0 0).getD i.val (.fixed 0)) := by
  have hfull := emit_correct seed events physical points 0 0
    prior physical endTr rest points (by simp) (by simp) h
  rw [hfull]
  rw [List.getD_append_right (l := prior)
    (l' := (emit events 0 0).map (value seed physical points))
    (d := 0) (n := prior.length + i.val) (by omega)]
  simp only [Nat.add_sub_cancel_left]
  have hi : i.val < (emit events 0 0).length := by
    rw [emit_length]
    exact i.isLt
  rw [List.getD_eq_getElem
    (l := (emit events 0 0).map (value seed physical points))
    (d := 0) (n := i.val) (by simpa using hi)]
  rw [List.getElem_map]
  rw [List.getD_eq_getElem (l := emit events 0 0) (d := .fixed 0) hi]

end GordieHowe.Folding.V2WalletWireEventSlots
