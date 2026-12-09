-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWirePointTape
public import GordieHowe.ProofSystem.Folding.V2WalletWireMainLength

@[expose] public section

/-! A finite family of close-point circuits over one shared physical byte tape. -/

namespace GordieHowe.Folding.V2WalletWireSharedClose

open GordieHowe.QROM V2SHA256GateCore
open V2WalletWirePointTape V2WalletCryptoNativeSlots
open scoped Classical

abbrev LocalCell (C : ℕ) := V2WalletCryptoClosePointFixed.Cell (32 + C) C
abbrev Cell (C n : ℕ) := (Fin n × LocalCell C) ⊕ (Fin (32 + C) × Fin 8)

def siteCell {C n : ℕ} (i : Fin n) (z : LocalCell C) : Cell C n := .inl (i, z)
def tapeCell {C n : ℕ} (z : Fin (32 + C) × Fin 8) : Cell C n := .inr z

/-- Local copies share the same physical tape variable. All other SHA,
cSHAKE, selector, and write cells remain private to their close site. -/
def siteMap {C n : ℕ} (i : Fin n) : LocalCell C → Cell C n
  | .inl (.inl (.inl (.inr z))) => tapeCell z
  | z => siteCell i z

noncomputable def copies (K : Type) [Field K] (C n : ℕ) :
    QuadraticSystem K (Cell C n) where
  Eq := Fin n × (V2WalletWirePointTape.siteCircuit K C).Eq
  polynomial z := MvPolynomial.rename (siteMap z.1)
    ((V2WalletWirePointTape.siteCircuit K C).polynomial z.2)
  degree z := (MvPolynomial.totalDegree_rename_le
    (siteMap z.1) ((V2WalletWirePointTape.siteCircuit K C).polynomial z.2)).trans
      ((V2WalletWirePointTape.siteCircuit K C).degree z.2)

theorem copies_holds {K : Type} [Field K] (C n : ℕ)
    (a : Cell C n → K) :
    (copies K C n).Holds a ↔
      ∀ i : Fin n, (V2WalletWirePointTape.siteCircuit K C).Holds
        (a ∘ siteMap i) := by
  simp only [QuadraticSystem.Holds, copies, MvPolynomial.eval_rename,
    Prod.forall]

def lengthCell {C n : ℕ} (i : Fin n) (z : Fin (C + 1)) : Cell C n :=
  siteMap i (V2WalletCryptoClosePointFixed.coreCell
    (V2WalletCryptoActiveXof.shaCell
      (V2WalletCryptoActivePacket.lengthCell z)))

noncomputable def lengths (K : Type) [Field K] (C n : ℕ)
    (schedule : Fin n → ℕ) : QuadraticSystem K (Cell C n) where
  Eq := Fin n × Fin (C + 1)
  polynomial z := MvPolynomial.X (lengthCell z.1 z.2) -
    MvPolynomial.C (boolVal (z.2.val = schedule z.1))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

theorem lengths_holds {K : Type} [Field K] (C n : ℕ)
    (schedule : Fin n → ℕ) (a : Cell C n → K) :
    (lengths K C n schedule).Holds a ↔
      ∀ i : Fin n, ∀ z : Fin (C + 1),
        a (lengthCell i z) = boolVal (z.val = schedule i) := by
  simp only [QuadraticSystem.Holds, lengths, MvPolynomial.eval_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero, Prod.forall]

/-- Fixed geometry: C, number of close points, and their active lengths are
public. The committed tape bytes are variables shared by every hash copy. -/
noncomputable def circuit (K : Type) [Field K] (C n : ℕ)
    (schedule : Fin n → ℕ) : QuadraticSystem K (Cell C n) :=
  (copies K C n).and (lengths K C n schedule)

theorem parts {K : Type} [Field K] (C n : ℕ)
    (schedule : Fin n → ℕ) (a : Cell C n → K)
    (h : (circuit K C n schedule).Holds a) :
    (∀ i : Fin n, (V2WalletWirePointTape.siteCircuit K C).Holds
      (a ∘ siteMap i)) ∧
    (∀ i : Fin n, ∀ z : Fin (C + 1),
      a (lengthCell i z) = boolVal (z.val = schedule i)) := by
  exact ⟨(copies_holds C n a).mp ((QuadraticSystem.holds_and _ _ _).mp h).1,
    (lengths_holds C n schedule a).mp ((QuadraticSystem.holds_and _ _ _).mp h).2⟩

def nativeSchedule (events : List V2WalletWireBranches.Event) (start n : ℕ) :
    Fin n → ℕ :=
  fun i => (V2WalletWireLengthSchedule.pointLengths events start).getD i.val 0

theorem schedule_replay (seed : Fin 32 → GordieHowe.QROM.Byte)
    (events : List V2WalletWireBranches.Event) (start : ℕ)
    (prior bytes endTr rest : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hstart : prior.length = start)
    (h : V2WalletWireGkrTrace.replayPoints seed events prior bytes =
      some (endTr, rest, points)) (i : Fin points.length) :
    (points[i.val]).length = nativeSchedule events start points.length i := by
  have hmap := (V2WalletWireLengthSchedule.replayPoints_lengths
    seed events prior bytes endTr rest points h).2
  rw [hstart] at hmap
  have hget := congrArg (fun l : List ℕ => l.getD i.val 0) hmap
  change (points.map List.length).getD i.val (List.length ([] : List GordieHowe.QROM.Byte)) =
    _ at hget
  rw [List.getD_map, List.getD_eq_getElem (l := points) (d := []) i.isLt] at hget
  exact hget

/-- A satisfying assignment of one shared finite relation computes every
native close point of the successful replay from the same committed tape. -/
theorem sound_replay {K : Type} [Field K]
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (events : List V2WalletWireBranches.Event) (start C : ℕ)
    (prior bytes endTr rest : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hstart : prior.length = start)
    (h : V2WalletWireGkrTrace.replayPoints seed events prior bytes =
      some (endTr, rest, points))
    (hcapacity : C = V2WalletWireLengthSchedule.endLength events start)
    (a : Cell C points.length → K)
    (hc : (circuit K C points.length
      (nativeSchedule events start points.length)).Holds a)
    (hglobal : ∀ z : Fin (32 + C) × Fin 8,
      a (tapeCell z) = boolVal ((BitVec.ofNat 8
        (V2WalletCryptoNativeSlots.slotTape seed
          (fun i : Fin C => endTr.getD i.val 0) z.1).val).getLsbD z.2.val))
    (i : Fin points.length) (j : Fin 41) (t : Fin 8) :
    a (siteCell i (V2WalletCryptoClosePointFixed.writeCell (j, t))) =
      boolVal ((BitVec.ofNat 8
        ((V2WalletWireNativeTranscript.closePoint seed (points[i.val])).getD
          j.val 0).val).getLsbD t.val) := by
  obtain ⟨hcopies, hlengths⟩ := parts C points.length
    (nativeSchedule events start points.length) a hc
  have hsched := schedule_replay seed events start prior bytes endTr rest
    points hstart h i
  have hslot : ∀ z : Fin (32 + C) × Fin 8,
      (a ∘ siteMap i)
        (V2WalletCryptoClosePointFixed.coreCell
          (V2WalletCryptoActiveXof.shaCell
            (V2WalletCryptoActivePacket.tapeCell z))) =
        boolVal ((BitVec.ofNat 8
          (V2WalletCryptoNativeSlots.slotTape seed
            (fun k : Fin C => endTr.getD k.val 0) z.1).val).getLsbD z.2.val) := by
    intro z
    exact hglobal z
  have hlength : ∀ z : Fin (C + 1),
      (a ∘ siteMap i)
        (V2WalletCryptoClosePointFixed.coreCell
          (V2WalletCryptoActiveXof.shaCell
            (V2WalletCryptoActivePacket.lengthCell z))) =
        boolVal (z.val = (points[i.val]).length) := by
    intro z
    rw [show (a ∘ siteMap i)
        (V2WalletCryptoClosePointFixed.coreCell
          (V2WalletCryptoActiveXof.shaCell
            (V2WalletCryptoActivePacket.lengthCell z))) =
        a (lengthCell i z) from rfl, hlengths i z, hsched]
  have hp : points[i.val] ∈ points := List.getElem_mem i.isLt
  have hout := V2WalletWirePointTape.site_sound seed events start prior bytes
    endTr rest points hstart h (points[i.val]) hp C hcapacity
    (a ∘ siteMap i) (hcopies i) hslot hlength j t
  exact hout

noncomputable def honest {K : Type} [Field K]
    (seed : Fin 32 → GordieHowe.QROM.Byte) (C n : ℕ)
    (endTr : List GordieHowe.QROM.Byte)
    (point : Fin n → List GordieHowe.QROM.Byte)
    (hLen : ∀ i, (point i).length ≤ C) : Cell C n → K
  | .inl (i, z) =>
      V2WalletCryptoClosePointFixed.honest (32 + C) C (point i).length
        (hLen i) (prefixAddress C) (seedAddress C)
        (slotTape seed (fun k : Fin C => endTr.getD k.val 0)) z
  | .inr z =>
      boolVal ((BitVec.ofNat 8
        (slotTape seed (fun k : Fin C => endTr.getD k.val 0) z.1).val).getLsbD z.2.val)

theorem honest_site {K : Type} [Field K]
    (seed : Fin 32 → GordieHowe.QROM.Byte) (C n : ℕ)
    (endTr : List GordieHowe.QROM.Byte)
    (point : Fin n → List GordieHowe.QROM.Byte)
    (hLen : ∀ i, (point i).length ≤ C) (i : Fin n) :
    honest (K := K) seed C n endTr point hLen ∘ siteMap i =
      V2WalletCryptoClosePointFixed.honest (32 + C) C (point i).length
        (hLen i) (prefixAddress C) (seedAddress C)
        (slotTape seed (fun k : Fin C => endTr.getD k.val 0)) := by
  funext z
  cases z with
  | inl x =>
    cases x with
    | inl y =>
      cases y with
      | inl q =>
        cases q with
        | inl v => rfl
        | inr v => rfl
      | inr v => rfl
    | inr v => rfl
  | inr v => rfl

/-- The whole native point sequence has an honest assignment to one fixed
quadratic system. This includes all SHA/cSHAKE gates, typed write bytes,
shared input tape cells, and public active-length selectors. -/
theorem honest_replay {K : Type} [Field K]
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (events : List V2WalletWireBranches.Event) (start C : ℕ)
    (prior bytes endTr rest : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hstart : prior.length = start)
    (h : V2WalletWireGkrTrace.replayPoints seed events prior bytes =
      some (endTr, rest, points))
    (hcapacity : C = V2WalletWireLengthSchedule.endLength events start) :
    ∃ a : Cell C points.length → K,
      (circuit K C points.length
        (nativeSchedule events start points.length)).Holds a ∧
      (∀ z : Fin (32 + C) × Fin 8,
        a (tapeCell z) = boolVal ((BitVec.ofNat 8
          (slotTape seed (fun i : Fin C => endTr.getD i.val 0) z.1).val).getLsbD z.2.val)) ∧
      ∀ i : Fin points.length, ∀ j : Fin 41, ∀ t : Fin 8,
        a (siteCell i (V2WalletCryptoClosePointFixed.writeCell (j, t))) =
          boolVal ((BitVec.ofNat 8
            ((V2WalletWireNativeTranscript.closePoint seed (points[i.val])).getD
              j.val 0).val).getLsbD t.val) := by
  let point : Fin points.length → List GordieHowe.QROM.Byte :=
    fun i => points[i.val]
  have hLen : ∀ i, (point i).length ≤ C := by
    intro i
    change (points[i.val]).length ≤ C
    have hp : points[i.val] ∈ points := List.getElem_mem i.isLt
    have hb := V2WalletWirePointTape.point_length_le seed events prior bytes
      endTr rest points h (points[i.val]) hp
    rw [hstart] at hb
    omega
  let a : Cell C points.length → K := honest seed C points.length endTr point hLen
  have hc : (circuit K C points.length
      (nativeSchedule events start points.length)).Holds a := by
    apply (QuadraticSystem.holds_and _ _ _).mpr
    constructor
    · apply (copies_holds C points.length a).mpr
      intro i
      rw [honest_site]
      exact V2WalletCryptoClosePointFixed.honest_holds
        (32 + C) C (point i).length (hLen i) (prefixAddress C)
        (seedAddress C) (slotTape seed (fun k : Fin C => endTr.getD k.val 0))
    · apply (lengths_holds C points.length
        (nativeSchedule events start points.length) a).mpr
      intro i z
      change (a ∘ siteMap i)
        (V2WalletCryptoClosePointFixed.coreCell
          (V2WalletCryptoActiveXof.shaCell
            (V2WalletCryptoActivePacket.lengthCell z))) = _
      rw [honest_site]
      change boolVal (z.val = (point i).length) = _
      rw [schedule_replay seed events start prior bytes endTr rest points
        hstart h i]
  have hglobal : ∀ z : Fin (32 + C) × Fin 8,
      a (tapeCell z) = boolVal ((BitVec.ofNat 8
        (slotTape seed (fun i : Fin C => endTr.getD i.val 0) z.1).val).getLsbD z.2.val) := by
    intro z
    rfl
  refine ⟨a, hc, hglobal, ?_⟩
  intro i j t
  exact sound_replay seed events start C prior bytes endTr rest points
    hstart h hcapacity a hc hglobal i j t

noncomputable def signedACircuit (K : Type) [Field K] :
    QuadraticSystem K (Cell 314397 196) :=
  circuit K 314397 196
    (nativeSchedule V2WalletWireBranches.aGkrEvents 25587 196)

noncomputable def signedHCircuit (K : Type) [Field K] :
    QuadraticSystem K (Cell 107634 176) :=
  circuit K 107634 176
    (nativeSchedule V2WalletWireBranches.hGkrEvents 25581 176)

theorem honest_fixed {K : Type} [Field K]
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (events : List V2WalletWireBranches.Event) (start C n : ℕ)
    (prior bytes endTr rest : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hstart : prior.length = start)
    (h : V2WalletWireGkrTrace.replayPoints seed events prior bytes =
      some (endTr, rest, points))
    (hcap : C = V2WalletWireLengthSchedule.endLength events start)
    (hcount : points.length = n) :
    ∃ a : Cell C n → K,
      (circuit K C n (nativeSchedule events start n)).Holds a ∧
      ∀ z : Fin (32 + C) × Fin 8,
        a (tapeCell z) = boolVal ((BitVec.ofNat 8
          (slotTape seed (fun i : Fin C => endTr.getD i.val 0) z.1).val).getLsbD z.2.val) := by
  obtain ⟨a, ha, hglobal, _⟩ := honest_replay (K := K) seed events start C
    prior bytes endTr rest points hstart h hcap
  let P (m : ℕ) : Prop := ∃ b : Cell C m → K,
    (circuit K C m (nativeSchedule events start m)).Holds b ∧
    ∀ z : Fin (32 + C) × Fin 8,
      b (tapeCell z) = boolVal ((BitVec.ofNat 8
        (slotTape seed (fun i : Fin C => endTr.getD i.val 0) z.1).val).getLsbD z.2.val)
  have hp : P points.length := ⟨a, ha, hglobal⟩
  exact hcount ▸ hp

set_option maxRecDepth 8192 in
theorem signedA_replay_geometry
    (packet : V2WalletWireSystem.Packet 32)
    (main : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hmain : main.length = 25479)
    (h : V2WalletWireGkrTrace.gkrPoints packet main .A = some points) :
    ∃ physical endTr,
      V2WalletWireGkrTrace.replayPoints packet.seed V2WalletWireBranches.aGkrEvents
        (V2WalletWireBranches.nestedPrefix main .A 1) physical =
        some (endTr, [], points) ∧
      endTr.length = 314397 ∧ points.length = 196 := by
  obtain ⟨physical, endTr, hr, hend, _⟩ :=
    V2WalletWirePointTape.gkrPoints_A_fixed packet main points hmain h
  have hstart : (V2WalletWireBranches.nestedPrefix main .A 1).length = 25587 := by
    have hs := (V2WalletWirePointTape.nestedPrefix_gkr_length main).1
    omega
  have hmap := (V2WalletWireLengthSchedule.replayPoints_lengths packet.seed
    V2WalletWireBranches.aGkrEvents
    (V2WalletWireBranches.nestedPrefix main .A 1) physical endTr [] points hr).2
  rw [hstart] at hmap
  have hcount := congrArg List.length hmap
  simp only [List.length_map] at hcount
  have hn : (V2WalletWireLengthSchedule.pointLengths
      V2WalletWireBranches.aGkrEvents 25587).length = 196 := by decide
  rw [hn] at hcount
  exact ⟨physical, endTr, hr, hend, hcount⟩

set_option maxRecDepth 8192 in
theorem signedH_replay_geometry
    (packet : V2WalletWireSystem.Packet 32)
    (main : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hmain : main.length = 25479)
    (h : V2WalletWireGkrTrace.gkrPoints packet main .H = some points) :
    ∃ physical endTr,
      V2WalletWireGkrTrace.replayPoints packet.seed V2WalletWireBranches.hGkrEvents
        (V2WalletWireBranches.nestedPrefix main .H 1) physical =
        some (endTr, [], points) ∧
      endTr.length = 107634 ∧ points.length = 176 := by
  obtain ⟨physical, endTr, hr, hend, _⟩ :=
    V2WalletWirePointTape.gkrPoints_H_fixed packet main points hmain h
  have hstart : (V2WalletWireBranches.nestedPrefix main .H 1).length = 25581 := by
    have hs := (V2WalletWirePointTape.nestedPrefix_gkr_length main).2
    omega
  have hmap := (V2WalletWireLengthSchedule.replayPoints_lengths packet.seed
    V2WalletWireBranches.hGkrEvents
    (V2WalletWireBranches.nestedPrefix main .H 1) physical endTr [] points hr).2
  rw [hstart] at hmap
  have hcount := congrArg List.length hmap
  simp only [List.length_map] at hcount
  have hn : (V2WalletWireLengthSchedule.pointLengths
      V2WalletWireBranches.hGkrEvents 25581).length = 176 := by decide
  rw [hn] at hcount
  exact ⟨physical, endTr, hr, hend, hcount⟩

theorem signedA_honest_native {K : Type} [Field K]
    (packet : V2WalletWireSystem.Packet 32)
    (main : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hmain : main.length = 25479)
    (h : V2WalletWireGkrTrace.gkrPoints packet main .A = some points) :
    ∃ physical endTr,
      V2WalletWireGkrTrace.replayPoints packet.seed V2WalletWireBranches.aGkrEvents
        (V2WalletWireBranches.nestedPrefix main .A 1) physical =
        some (endTr, [], points) ∧
      endTr.length = 314397 ∧ points.length = 196 ∧
      ∃ a : Cell 314397 196 → K,
        (signedACircuit K).Holds a ∧
        ∀ z : Fin (32 + 314397) × Fin 8,
          a (tapeCell z) = boolVal ((BitVec.ofNat 8
            (slotTape packet.seed
              (fun i : Fin 314397 => endTr.getD i.val 0) z.1).val).getLsbD z.2.val) := by
  obtain ⟨physical, endTr, hr, hend, hcount⟩ :=
    signedA_replay_geometry packet main points hmain h
  have hstart : (V2WalletWireBranches.nestedPrefix main .A 1).length = 25587 := by
    have hs := (V2WalletWirePointTape.nestedPrefix_gkr_length main).1
    omega
  have hcap : 314397 = V2WalletWireLengthSchedule.endLength
      V2WalletWireBranches.aGkrEvents 25587 :=
    V2WalletWirePointTape.signed_gkr_final_lengths.1.symm
  obtain ⟨a, ha, hsource⟩ := honest_fixed (K := K) packet.seed
    V2WalletWireBranches.aGkrEvents 25587 314397 196
    (V2WalletWireBranches.nestedPrefix main .A 1) physical endTr [] points
    hstart hr hcap hcount
  exact ⟨physical, endTr, hr, hend, hcount, a,
    by simpa only [signedACircuit] using ha, hsource⟩

theorem signedH_honest_native {K : Type} [Field K]
    (packet : V2WalletWireSystem.Packet 32)
    (main : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hmain : main.length = 25479)
    (h : V2WalletWireGkrTrace.gkrPoints packet main .H = some points) :
    ∃ physical endTr,
      V2WalletWireGkrTrace.replayPoints packet.seed V2WalletWireBranches.hGkrEvents
        (V2WalletWireBranches.nestedPrefix main .H 1) physical =
        some (endTr, [], points) ∧
      endTr.length = 107634 ∧ points.length = 176 ∧
      ∃ a : Cell 107634 176 → K,
        (signedHCircuit K).Holds a ∧
        ∀ z : Fin (32 + 107634) × Fin 8,
          a (tapeCell z) = boolVal ((BitVec.ofNat 8
            (slotTape packet.seed
              (fun i : Fin 107634 => endTr.getD i.val 0) z.1).val).getLsbD z.2.val) := by
  obtain ⟨physical, endTr, hr, hend, hcount⟩ :=
    signedH_replay_geometry packet main points hmain h
  have hstart : (V2WalletWireBranches.nestedPrefix main .H 1).length = 25581 := by
    have hs := (V2WalletWirePointTape.nestedPrefix_gkr_length main).2
    omega
  have hcap : 107634 = V2WalletWireLengthSchedule.endLength
      V2WalletWireBranches.hGkrEvents 25581 :=
    V2WalletWirePointTape.signed_gkr_final_lengths.2.symm
  obtain ⟨a, ha, hsource⟩ := honest_fixed (K := K) packet.seed
    V2WalletWireBranches.hGkrEvents 25581 107634 176
    (V2WalletWireBranches.nestedPrefix main .H 1) physical endTr [] points
    hstart hr hcap hcount
  exact ⟨physical, endTr, hr, hend, hcount, a,
    by simpa only [signedHCircuit] using ha, hsource⟩

theorem signedA_honest {K : Type} [Field K]
    (packet : V2WalletWireSystem.Packet 32)
    (main : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hmain : main.length = 25479)
    (h : V2WalletWireGkrTrace.gkrPoints packet main .A = some points) :
    ∃ endTr : List GordieHowe.QROM.Byte, endTr.length = 314397 ∧
      ∃ a : Cell 314397 196 → K,
        (signedACircuit K).Holds a ∧
        ∀ z : Fin (32 + 314397) × Fin 8,
          a (tapeCell z) = boolVal ((BitVec.ofNat 8
            (slotTape packet.seed
              (fun i : Fin 314397 => endTr.getD i.val 0) z.1).val).getLsbD z.2.val) := by
  obtain ⟨physical, endTr, hr, hend, hcount⟩ :=
    signedA_replay_geometry packet main points hmain h
  have hstart : (V2WalletWireBranches.nestedPrefix main .A 1).length = 25587 := by
    have hs := (V2WalletWirePointTape.nestedPrefix_gkr_length main).1
    omega
  have hcap : 314397 = V2WalletWireLengthSchedule.endLength
      V2WalletWireBranches.aGkrEvents 25587 :=
    V2WalletWirePointTape.signed_gkr_final_lengths.1.symm
  obtain ⟨a, ha, hglobal, _⟩ := honest_replay (K := K) packet.seed
    V2WalletWireBranches.aGkrEvents 25587 314397
    (V2WalletWireBranches.nestedPrefix main .A 1) physical endTr [] points
    hstart hr hcap
  let P (n : ℕ) : Prop := ∃ b : Cell 314397 n → K,
    (circuit K 314397 n
      (nativeSchedule V2WalletWireBranches.aGkrEvents 25587 n)).Holds b ∧
    ∀ z : Fin (32 + 314397) × Fin 8,
      b (tapeCell z) = boolVal ((BitVec.ofNat 8
        (slotTape packet.seed
          (fun i : Fin 314397 => endTr.getD i.val 0) z.1).val).getLsbD z.2.val)
  have hp : P points.length := ⟨a, ha, hglobal⟩
  have hf : P 196 := hcount ▸ hp
  exact ⟨endTr, hend, by simpa only [P, signedACircuit] using hf⟩

theorem signedH_honest {K : Type} [Field K]
    (packet : V2WalletWireSystem.Packet 32)
    (main : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hmain : main.length = 25479)
    (h : V2WalletWireGkrTrace.gkrPoints packet main .H = some points) :
    ∃ endTr : List GordieHowe.QROM.Byte, endTr.length = 107634 ∧
      ∃ a : Cell 107634 176 → K,
        (signedHCircuit K).Holds a ∧
        ∀ z : Fin (32 + 107634) × Fin 8,
          a (tapeCell z) = boolVal ((BitVec.ofNat 8
            (slotTape packet.seed
              (fun i : Fin 107634 => endTr.getD i.val 0) z.1).val).getLsbD z.2.val) := by
  obtain ⟨physical, endTr, hr, hend, hcount⟩ :=
    signedH_replay_geometry packet main points hmain h
  have hstart : (V2WalletWireBranches.nestedPrefix main .H 1).length = 25581 := by
    have hs := (V2WalletWirePointTape.nestedPrefix_gkr_length main).2
    omega
  have hcap : 107634 = V2WalletWireLengthSchedule.endLength
      V2WalletWireBranches.hGkrEvents 25581 :=
    V2WalletWirePointTape.signed_gkr_final_lengths.2.symm
  obtain ⟨a, ha, hglobal, _⟩ := honest_replay (K := K) packet.seed
    V2WalletWireBranches.hGkrEvents 25581 107634
    (V2WalletWireBranches.nestedPrefix main .H 1) physical endTr [] points
    hstart hr hcap
  let P (n : ℕ) : Prop := ∃ b : Cell 107634 n → K,
    (circuit K 107634 n
      (nativeSchedule V2WalletWireBranches.hGkrEvents 25581 n)).Holds b ∧
    ∀ z : Fin (32 + 107634) × Fin 8,
      b (tapeCell z) = boolVal ((BitVec.ofNat 8
        (slotTape packet.seed
          (fun i : Fin 107634 => endTr.getD i.val 0) z.1).val).getLsbD z.2.val)
  have hp : P points.length := ⟨a, ha, hglobal⟩
  have hf : P 176 := hcount ▸ hp
  exact ⟨endTr, hend, by simpa only [P, signedHCircuit] using hf⟩

/-- The public main-prefix length follows from successful strict native
parsing. No length assumption is supplied by the caller. -/
theorem signedA_from_prefixes {K : Type} [Field K]
    (packet : V2WalletWireSystem.Packet 32) (statement : ByteArray)
    (sys : V2WalletWireNativeTranscript.SystemMeta)
    (ps : List (List GordieHowe.QROM.Byte))
    (main : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hps : V2WalletWireNativeTranscript.prefixes packet statement sys = some ps)
    (hlast : ps.getLast? = some main)
    (hgkr : V2WalletWireGkrTrace.gkrPoints packet main .A = some points) :
    ∃ endTr : List GordieHowe.QROM.Byte, endTr.length = 314397 ∧
      ∃ a : Cell 314397 196 → K,
        (signedACircuit K).Holds a ∧
        ∀ z : Fin (32 + 314397) × Fin 8,
          a (tapeCell z) = boolVal ((BitVec.ofNat 8
            (slotTape packet.seed
              (fun i : Fin 314397 => endTr.getD i.val 0) z.1).val).getLsbD z.2.val) := by
  exact signedA_honest packet main points
    (V2WalletWireMainLength.prefixes_last_length packet statement sys ps main hps hlast)
    hgkr

theorem signedH_from_prefixes {K : Type} [Field K]
    (packet : V2WalletWireSystem.Packet 32) (statement : ByteArray)
    (sys : V2WalletWireNativeTranscript.SystemMeta)
    (ps : List (List GordieHowe.QROM.Byte))
    (main : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hps : V2WalletWireNativeTranscript.prefixes packet statement sys = some ps)
    (hlast : ps.getLast? = some main)
    (hgkr : V2WalletWireGkrTrace.gkrPoints packet main .H = some points) :
    ∃ endTr : List GordieHowe.QROM.Byte, endTr.length = 107634 ∧
      ∃ a : Cell 107634 176 → K,
        (signedHCircuit K).Holds a ∧
        ∀ z : Fin (32 + 107634) × Fin 8,
          a (tapeCell z) = boolVal ((BitVec.ofNat 8
            (slotTape packet.seed
              (fun i : Fin 107634 => endTr.getD i.val 0) z.1).val).getLsbD z.2.val) := by
  exact signedH_honest packet main points
    (V2WalletWireMainLength.prefixes_last_length packet statement sys ps main hps hlast)
    hgkr

/-- The same successful pre-gamma replay used by the compiled verifier
supplies the exact GKR point list. No separate trace success is assumed. -/
theorem signedA_from_preGamma {K : Type} [Field K]
    (packet : V2WalletWireSystem.Packet 32) (statement : ByteArray)
    (sys : V2WalletWireNativeTranscript.SystemMeta)
    (ps : List (List GordieHowe.QROM.Byte))
    (main pre : List GordieHowe.QROM.Byte)
    (hps : V2WalletWireNativeTranscript.prefixes packet statement sys = some ps)
    (hlast : ps.getLast? = some main)
    (hpre : V2WalletWireBranches.preGamma packet main .A = some pre) :
    ∃ points : List (List GordieHowe.QROM.Byte),
      V2WalletWireGkrTrace.gkrPoints packet main .A = some points ∧
      ∃ endTr : List GordieHowe.QROM.Byte, endTr.length = 314397 ∧
        ∃ a : Cell 314397 196 → K,
          (signedACircuit K).Holds a ∧
          ∀ z : Fin (32 + 314397) × Fin 8,
            a (tapeCell z) = boolVal ((BitVec.ofNat 8
              (slotTape packet.seed
                (fun i : Fin 314397 => endTr.getD i.val 0) z.1).val).getLsbD z.2.val) := by
  obtain ⟨points, hgkr⟩ :=
    V2WalletWirePointTape.preGamma_gkrPoints packet main .A pre hpre
  exact ⟨points, hgkr,
    signedA_from_prefixes packet statement sys ps main points hps hlast hgkr⟩

theorem signedH_from_preGamma {K : Type} [Field K]
    (packet : V2WalletWireSystem.Packet 32) (statement : ByteArray)
    (sys : V2WalletWireNativeTranscript.SystemMeta)
    (ps : List (List GordieHowe.QROM.Byte))
    (main pre : List GordieHowe.QROM.Byte)
    (hps : V2WalletWireNativeTranscript.prefixes packet statement sys = some ps)
    (hlast : ps.getLast? = some main)
    (hpre : V2WalletWireBranches.preGamma packet main .H = some pre) :
    ∃ points : List (List GordieHowe.QROM.Byte),
      V2WalletWireGkrTrace.gkrPoints packet main .H = some points ∧
      ∃ endTr : List GordieHowe.QROM.Byte, endTr.length = 107634 ∧
        ∃ a : Cell 107634 176 → K,
          (signedHCircuit K).Holds a ∧
          ∀ z : Fin (32 + 107634) × Fin 8,
            a (tapeCell z) = boolVal ((BitVec.ofNat 8
              (slotTape packet.seed
                (fun i : Fin 107634 => endTr.getD i.val 0) z.1).val).getLsbD z.2.val) := by
  obtain ⟨points, hgkr⟩ :=
    V2WalletWirePointTape.preGamma_gkrPoints packet main .H pre hpre
  exact ⟨points, hgkr,
    signedH_from_prefixes packet statement sys ps main points hps hlast hgkr⟩

end GordieHowe.Folding.V2WalletWireSharedClose
