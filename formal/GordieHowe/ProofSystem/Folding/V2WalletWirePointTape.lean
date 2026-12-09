-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireLengthSchedule
public import GordieHowe.ProofSystem.Folding.V2WalletCryptoClosePointFixed
public import GordieHowe.ProofSystem.Folding.V2WalletCryptoNativeSlots

@[expose] public section

/-! One fixed transcript tape contains all challenge prefixes in a branch. -/

namespace GordieHowe.Folding.V2WalletWirePointTape

set_option maxHeartbeats 800000 in

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open V2WalletWireBranches V2WalletWireGkrTrace
open V2WalletWireNativeTranscript V2WalletWireLengthSchedule
open V2WalletHash
open V2WalletWireSystem
open V2WalletCryptoNativeSlots

abbrev Byte := GordieHowe.QROM.Byte

theorem replayPoints_prefix (seed : Fin 32 → Byte)
    (events : List Event) (prior bytes endTr rest : List Byte)
    (points : List (List Byte))
    (h : replayPoints seed events prior bytes = some (endTr, rest, points)) :
    (∃ tail, endTr = prior ++ tail) ∧
    ∀ point ∈ points, ∃ tail, endTr = point ++ tail := by
  induction events generalizing prior bytes endTr rest points with
  | nil =>
    simp [replayPoints] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨[], by simp⟩, by simp⟩
  | cons event tail ih =>
    cases event with
    | closePoint =>
      simp only [replayPoints] at h
      cases hp : replayPoints seed tail (prior ++ closePoint seed prior) bytes with
      | none => simp [hp] at h
      | some x =>
        rcases x with ⟨tr, rem, pts⟩
        simp [hp] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨⟨suffix, hs⟩, hpts⟩ := ih _ _ _ _ _ hp
        refine ⟨⟨closePoint seed prior ++ suffix, by simpa [List.append_assoc] using hs⟩,
          ?_⟩
        intro point hmem
        rcases List.mem_cons.mp hmem with heq | hmem
        · subst point
          exact ⟨closePoint seed prior ++ suffix, by simpa [List.append_assoc] using hs⟩
        · exact hpts point hmem
    | fieldZero =>
      obtain ⟨⟨suffix, hs⟩, hpts⟩ := ih _ _ _ _ _
        (by simpa only [replayPoints] using h)
      exact ⟨⟨([GordieHowe.SPBCS.Enc.tagFieldElem] ++ List.replicate 16 0) ++ suffix,
        by simpa [List.append_assoc] using hs⟩, hpts⟩

    | zeroBytes n =>
      obtain ⟨⟨suffix, hs⟩, hpts⟩ := ih _ _ _ _ _
        (by simpa only [replayPoints] using h)
      exact ⟨⟨bstrWrite (List.replicate n 0) ++ suffix,
        by simpa [List.append_assoc] using hs⟩, hpts⟩
    | field =>
      simp only [replayPoints] at h
      cases ht : GordieHowe.SPBCS.Enc.takeFin 16 bytes with
      | none => simp [ht] at h
      | some x =>
        rcases x with ⟨v, rem⟩
        simp [ht] at h
        obtain ⟨⟨suffix, hs⟩, hpts⟩ := ih _ _ _ _ _
          h
        exact ⟨⟨(GordieHowe.SPBCS.Enc.tagFieldElem :: List.ofFn v) ++ suffix,
          by simpa [List.append_assoc] using hs⟩, hpts⟩
    | array n =>
      simp only [replayPoints] at h
      cases ht : GordieHowe.SPBCS.Enc.takeFin (n * 16) bytes with
      | none => simp [ht] at h
      | some x =>
        rcases x with ⟨v, rem⟩
        simp [ht] at h
        obtain ⟨⟨suffix, hs⟩, hpts⟩ := ih _ _ _ _ _
          h
        exact ⟨⟨(GordieHowe.SPBCS.Enc.tagArray ::
            GordieHowe.SPBCS.Enc.le64 n ++ List.ofFn v) ++ suffix,
          by simpa [List.append_assoc] using hs⟩, hpts⟩
    | label s =>
      obtain ⟨⟨suffix, hs⟩, hpts⟩ := ih _ _ _ _ _
        (by simpa only [replayPoints] using h)
      exact ⟨⟨bstrWrite (ascii s) ++ suffix,
        by simpa [List.append_assoc] using hs⟩, hpts⟩

/-- Recording challenge points cannot fail when the native replay succeeds. -/
theorem replayPoints_complete (seed : Fin 32 → Byte)
    (events : List Event) (prior bytes endTr rest : List Byte)
    (h : replay seed events prior bytes = some (endTr, rest)) :
    ∃ points, replayPoints seed events prior bytes =
      some (endTr, rest, points) := by
  induction events generalizing prior bytes endTr rest with
  | nil =>
    simp [replay] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl⟩
  | cons event tail ih =>
    cases event with
    | closePoint =>
      have ht : replay seed tail (prior ++ closePoint seed prior) bytes =
          some (endTr, rest) := by simpa only [replay] using h
      obtain ⟨pts, hp⟩ := ih _ _ _ _ ht
      exact ⟨prior :: pts, by simp only [replayPoints, hp]; rfl⟩
    | fieldZero =>
      have ht : replay seed tail
          (prior ++ [GordieHowe.SPBCS.Enc.tagFieldElem] ++ List.replicate 16 0)
          bytes = some (endTr, rest) := by simpa only [replay] using h
      obtain ⟨pts, hp⟩ := ih _ _ _ _ ht
      exact ⟨pts, by simpa only [replayPoints] using hp⟩
    | zeroBytes n =>
      have ht : replay seed tail (prior ++ bstrWrite (List.replicate n 0)) bytes =
          some (endTr, rest) := by simpa only [replay] using h
      obtain ⟨pts, hp⟩ := ih _ _ _ _ ht
      exact ⟨pts, by simpa only [replayPoints] using hp⟩
    | field =>
      simp only [replay] at h
      cases hv : GordieHowe.SPBCS.Enc.takeFin 16 bytes with
      | none => simp [hv] at h
      | some pair =>
        rcases pair with ⟨v, after⟩
        have ht : replay seed tail
            (prior ++ (GordieHowe.SPBCS.Enc.tagFieldElem :: List.ofFn v))
            after = some (endTr, rest) := by simpa [hv] using h
        obtain ⟨pts, hp⟩ := ih _ _ _ _ ht
        refine ⟨pts, ?_⟩
        simp only [replayPoints, hv]
        exact hp
    | array n =>
      simp only [replay] at h
      cases hv : GordieHowe.SPBCS.Enc.takeFin (n * 16) bytes with
      | none => simp [hv] at h
      | some pair =>
        rcases pair with ⟨v, after⟩
        have ht : replay seed tail
            (prior ++ (GordieHowe.SPBCS.Enc.tagArray ::
              GordieHowe.SPBCS.Enc.le64 n ++ List.ofFn v))
            after = some (endTr, rest) := by simpa [hv] using h
        obtain ⟨pts, hp⟩ := ih _ _ _ _ ht
        refine ⟨pts, ?_⟩
        simp only [replayPoints, hv]
        exact hp
    | label s =>
      have ht : replay seed tail (prior ++ bstrWrite (ascii s)) bytes =
          some (endTr, rest) := by simpa only [replay] using h
      obtain ⟨pts, hp⟩ := ih _ _ _ _ ht
      exact ⟨pts, by simpa only [replayPoints] using hp⟩

theorem point_length_le (seed : Fin 32 → Byte)
    (events : List Event) (prior bytes endTr rest : List Byte)
    (points : List (List Byte))
    (h : replayPoints seed events prior bytes = some (endTr, rest, points))
    (point : List Byte) (hp : point ∈ points) :
    point.length ≤ endLength events prior.length := by
  obtain ⟨suffix, hs⟩ := (replayPoints_prefix seed events prior bytes endTr rest points h).2
    point hp
  have hlen := (replayPoints_lengths seed events prior bytes endTr rest points h).1
  rw [← hlen, hs, List.length_append]
  omega

/-- A single physical byte tape stores the whole final transcript. Each
challenge selects its own prefix by length from that same tape. -/
theorem selectedMessage_slotTape (seed : Fin 32 → Byte)
    (endTr : List Byte) (L : ℕ) (hL : L ≤ endTr.length) :
    V2SHA256ActivePad.selectedMessage endTr.length L hL
      (slotTape seed (fun i : Fin endTr.length => endTr.getD i.val 0) ∘
        prefixAddress endTr.length) = endTr.take L := by
  simp only [V2SHA256ActivePad.selectedMessage, V2WalletCryptoTape.message,
    ]
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left hL]
  · intro i hi hj
    have hiL : i < L := by simpa using hi
    simp only [List.getElem_ofFn, List.getElem_take, Function.comp_apply,
      prefix_slotTape]
    exact List.getD_eq_getElem (l := endTr) (d := 0) (n := i) (by omega)

theorem selectedMessage_point (seed : Fin 32 → Byte)
    (events : List Event) (prior bytes endTr rest : List Byte)
    (points : List (List Byte))
    (h : replayPoints seed events prior bytes = some (endTr, rest, points))
    (point : List Byte) (hp : point ∈ points) :
    ∃ hL : point.length ≤ endTr.length,
      V2SHA256ActivePad.selectedMessage endTr.length point.length hL
        (slotTape seed (fun i : Fin endTr.length => endTr.getD i.val 0) ∘
          prefixAddress endTr.length) = point := by
  obtain ⟨suffix, hs⟩ :=
    (replayPoints_prefix seed events prior bytes endTr rest points h).2 point hp
  have hL : point.length ≤ endTr.length := by
    rw [hs, List.length_append]
    omega
  refine ⟨hL, ?_⟩
  rw [selectedMessage_slotTape]
  rw [hs]
  simp

theorem selectedMessage_slotTape_capacity (seed : Fin 32 → Byte)
    (C : ℕ) (endTr : List Byte) (L : ℕ)
    (hC : endTr.length ≤ C) (hL : L ≤ endTr.length) :
    V2SHA256ActivePad.selectedMessage C L (hL.trans hC)
      (slotTape seed (fun i : Fin C => endTr.getD i.val 0) ∘
        prefixAddress C) = endTr.take L := by
  simp only [V2SHA256ActivePad.selectedMessage, V2WalletCryptoTape.message]
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left hL]
  · intro i hi hj
    have hiL : i < L := by simpa using hi
    simp only [List.getElem_ofFn, List.getElem_take, Function.comp_apply,
      prefix_slotTape]
    exact List.getD_eq_getElem (l := endTr) (d := 0) (n := i) (by omega)

/-- A single public-capacity circuit shape covers every close point of a
successful native branch trace. Its source is the shared final transcript
and packet seed at fixed byte addresses. -/
noncomputable def siteCircuit (K : Type) [Field K] (C : ℕ) :
    QuadraticSystem K (V2WalletCryptoClosePointFixed.Cell (32 + C) C) :=
  V2WalletCryptoClosePointFixed.circuit K (32 + C) C
    (prefixAddress C) (seedAddress C)

theorem site_sound {K : Type} [Field K]
    (seed : Fin 32 → Byte) (events : List Event)
    (start : ℕ) (prior bytes endTr rest : List Byte)
    (points : List (List Byte))
    (hstart : prior.length = start)
    (h : replayPoints seed events prior bytes = some (endTr, rest, points))
    (point : List Byte) (hp : point ∈ points)
    (C : ℕ) (hcapacity : C = endLength events start)
    (a : V2WalletCryptoClosePointFixed.Cell (32 + C) C → K)
    (hc : (siteCircuit K C).Holds a)
    (hslot : ∀ z : Fin (32 + C) × Fin 8,
      a (V2WalletCryptoClosePointFixed.coreCell
        (V2WalletCryptoActiveXof.shaCell
          (V2WalletCryptoActivePacket.tapeCell z))) =
        V2SHA256GateCore.boolVal ((BitVec.ofNat 8
          (slotTape seed (fun i : Fin C => endTr.getD i.val 0) z.1).val).getLsbD z.2.val))
    (hlength : ∀ z : Fin (C + 1),
      a (V2WalletCryptoClosePointFixed.coreCell
        (V2WalletCryptoActiveXof.shaCell
          (V2WalletCryptoActivePacket.lengthCell z))) =
        V2SHA256GateCore.boolVal (z.val = point.length))
    (i : Fin 41) (j : Fin 8) :
    a (V2WalletCryptoClosePointFixed.writeCell (i, j)) =
      V2SHA256GateCore.boolVal ((BitVec.ofNat 8
        ((closePoint seed point).getD i.val 0).val).getLsbD j.val) := by
  have hC : endTr.length = C := by
    have hlen := (replayPoints_lengths seed events prior bytes endTr rest points h).1
    rw [hstart] at hlen
    omega
  have hprefix :=
    (replayPoints_prefix seed events prior bytes endTr rest points h).2 point hp
  obtain ⟨suffix, hs⟩ := hprefix
  have hL : point.length ≤ C := by
    rw [← hC, hs, List.length_append]
    omega
  have hmsg : V2SHA256ActivePad.selectedMessage C point.length hL
      (slotTape seed (fun i : Fin C => endTr.getD i.val 0) ∘
        prefixAddress C) = point := by
    have hpoint : point.length ≤ endTr.length := by
      rw [hs, List.length_append]
      omega
    calc
      _ = endTr.take point.length := by
        simpa using selectedMessage_slotTape_capacity seed C endTr point.length
          (by omega) hpoint
      _ = point := by rw [hs]; simp
  have hseed : slotTape seed (fun i : Fin C => endTr.getD i.val 0) ∘
      seedAddress C = seed := by
    funext z
    exact seed_slotTape seed (fun i : Fin C => endTr.getD i.val 0) z
  have hout := V2WalletCryptoClosePointFixed.sound_write_bit
    (32 + C) C point.length hL (prefixAddress C) (seedAddress C)
    (slotTape seed (fun i : Fin C => endTr.getD i.val 0)) a
    (by simpa only [siteCircuit] using hc) hslot hlength i j
  rw [hseed, hmsg] at hout
  exact hout

/-- Every actual native close site has an honest assignment of the same
public-capacity quadratic relation, using the final branch transcript and
the original packet seed as its source tape. -/
theorem site_honest {K : Type} [Field K]
    (seed : Fin 32 → Byte) (events : List Event)
    (start : ℕ) (prior bytes endTr rest : List Byte)
    (points : List (List Byte))
    (hstart : prior.length = start)
    (h : replayPoints seed events prior bytes = some (endTr, rest, points))
    (point : List Byte) (hp : point ∈ points)
    (C : ℕ) (hcapacity : C = endLength events start) :
    ∃ a : V2WalletCryptoClosePointFixed.Cell (32 + C) C → K,
      (siteCircuit K C).Holds a ∧
      (∀ z : Fin (32 + C) × Fin 8,
        a (V2WalletCryptoClosePointFixed.coreCell
          (V2WalletCryptoActiveXof.shaCell
            (V2WalletCryptoActivePacket.tapeCell z))) =
          V2SHA256GateCore.boolVal ((BitVec.ofNat 8
            (slotTape seed (fun i : Fin C => endTr.getD i.val 0) z.1).val).getLsbD z.2.val)) ∧
      (∀ z : Fin (C + 1),
        a (V2WalletCryptoClosePointFixed.coreCell
          (V2WalletCryptoActiveXof.shaCell
            (V2WalletCryptoActivePacket.lengthCell z))) =
          V2SHA256GateCore.boolVal (z.val = point.length)) ∧
      ∀ i : Fin 41, ∀ j : Fin 8,
        a (V2WalletCryptoClosePointFixed.writeCell (i, j)) =
          V2SHA256GateCore.boolVal ((BitVec.ofNat 8
            ((closePoint seed point).getD i.val 0).val).getLsbD j.val) := by
  have hL : point.length ≤ C := by
    have hb := point_length_le seed events prior bytes endTr rest points h point hp
    rw [hstart] at hb
    omega
  let packet : Fin (32 + C) → Byte :=
    slotTape seed (fun i : Fin C => endTr.getD i.val 0)
  let a : V2WalletCryptoClosePointFixed.Cell (32 + C) C → K :=
    V2WalletCryptoClosePointFixed.honest (32 + C) C point.length hL
      (prefixAddress C) (seedAddress C) packet
  have hc : (siteCircuit K C).Holds a := by
    exact V2WalletCryptoClosePointFixed.honest_holds
      (32 + C) C point.length hL (prefixAddress C) (seedAddress C) packet
  have hslot : ∀ z : Fin (32 + C) × Fin 8,
      a (V2WalletCryptoClosePointFixed.coreCell
        (V2WalletCryptoActiveXof.shaCell
          (V2WalletCryptoActivePacket.tapeCell z))) =
        V2SHA256GateCore.boolVal ((BitVec.ofNat 8 (packet z.1).val).getLsbD z.2.val) := by
    intro z
    rfl
  have hlength : ∀ z : Fin (C + 1),
      a (V2WalletCryptoClosePointFixed.coreCell
        (V2WalletCryptoActiveXof.shaCell
          (V2WalletCryptoActivePacket.lengthCell z))) =
        V2SHA256GateCore.boolVal (z.val = point.length) := by
    intro z
    rfl
  refine ⟨a, hc, hslot, hlength, ?_⟩
  intro i j
  exact site_sound seed events start prior bytes endTr rest points hstart h point hp
    C hcapacity a hc hslot hlength i j

theorem nestedPrefix_gkr_length (main : List Byte) :
    (nestedPrefix main V2WalletWireSigned.Domain.A 1).length = main.length + 108 ∧
    (nestedPrefix main V2WalletWireSigned.Domain.H 1).length = main.length + 102 := by
  constructor <;>
    simp [nestedPrefix, bstrWrite_length, branchPayload,
      V2WalletWireSigned.Domain.fieldName, ascii] <;>
    decide +kernel

set_option maxRecDepth 8192 in
theorem signed_gkr_final_lengths :
    endLength aGkrEvents 25587 = 314397 ∧
    endLength hGkrEvents 25581 = 107634 := by
  decide

/-- The point list used by the signed verifier is extracted from a real
successful native branch replay, with its physical field bytes and empty
remainder. -/
theorem gkrPoints_replay_source (packet : V2WalletWireSystem.Packet 32)
    (main : List Byte) (side : V2WalletWireSigned.Domain)
    (points : List (List Byte))
    (h : gkrPoints packet main side = some points) :
    ∃ domainBytes batch physical endTr,
      packet.domains[if side = .A then 0 else 1]? = some domainBytes ∧
      messages side domainBytes = some (batch, physical) ∧
      replayPoints packet.seed
        (if side = .A then aGkrEvents else hGkrEvents)
        (nestedPrefix main side 1) physical = some (endTr, [], points) := by
  unfold gkrPoints at h
  cases hd : packet.domains[if side = .A then 0 else 1]? with
  | none => simp [hd] at h
  | some domainBytes =>
    cases hm : messages side domainBytes with
    | none => simp [hd, hm] at h
    | some pair =>
      rcases pair with ⟨batch, physical⟩
      cases hr : replayPoints packet.seed
          (if side = .A then aGkrEvents else hGkrEvents)
          (nestedPrefix main side 1) physical with
      | none => simp [hd, hm, hr] at h
      | some result =>
        rcases result with ⟨endTr, rest, pts⟩
        simp [hd, hm, hr] at h
        rcases h with ⟨hrest, hpts⟩
        exact ⟨domainBytes, batch, physical, endTr, rfl, hm,
          by simpa [hrest, hpts] using hr⟩

theorem gkrPoints_replay (packet : V2WalletWireSystem.Packet 32)
    (main : List Byte) (side : V2WalletWireSigned.Domain)
    (points : List (List Byte))
    (h : gkrPoints packet main side = some points) :
    ∃ physical endTr,
      replayPoints packet.seed
        (if side = .A then aGkrEvents else hGkrEvents)
        (nestedPrefix main side 1) physical = some (endTr, [], points) := by
  obtain ⟨_, _, physical, endTr, _, _, hr⟩ :=
    gkrPoints_replay_source packet main side points h
  exact ⟨physical, endTr, hr⟩

theorem replayBranch_gkrPoints (packet : V2WalletWireSystem.Packet 32)
    (main : List Byte) (side : V2WalletWireSigned.Domain)
    (branch : List Byte)
    (h : replayBranch packet main side (1 : Fin 2) = some branch) :
    ∃ points, gkrPoints packet main side = some points := by
  unfold replayBranch at h
  cases hd : packet.domains[if side = .A then 0 else 1]? with
  | none => simp [hd] at h
  | some domainBytes =>
    cases hm : messages side domainBytes with
    | none => simp [hd, hm] at h
    | some pair =>
      rcases pair with ⟨batch, physical⟩
      cases hr : replay packet.seed
          (if side = .A then aGkrEvents else hGkrEvents)
          (nestedPrefix main side 1) physical with
      | none => simp [hd, hm, hr] at h
      | some result =>
        rcases result with ⟨endTr, rest⟩
        simp [hd, hm, hr] at h
        obtain ⟨hrest, _⟩ := h
        obtain ⟨points, hp⟩ := replayPoints_complete packet.seed
          (if side = .A then aGkrEvents else hGkrEvents)
          (nestedPrefix main side 1) physical endTr rest hr
        refine ⟨points, ?_⟩
        simp [gkrPoints, hd, hm, hp, hrest]

theorem joinedSuffix_branch1 (packet : V2WalletWireSystem.Packet 32)
    (main : List Byte) (side : V2WalletWireSigned.Domain)
    (joined : List Byte)
    (h : joinedSuffix packet main side = some joined) :
    ∃ branch, replayBranch packet main side (1 : Fin 2) = some branch := by
  unfold joinedSuffix at h
  cases h0 : replayBranch packet main side (0 : Fin 2) with
  | none => simp [h0] at h
  | some b0 =>
    cases h1 : replayBranch packet main side (1 : Fin 2) with
    | none => simp [h0, h1] at h
    | some b1 => exact ⟨b1, rfl⟩

theorem preGamma_gkrPoints (packet : V2WalletWireSystem.Packet 32)
    (main : List Byte) (side : V2WalletWireSigned.Domain)
    (pre : List Byte)
    (h : preGamma packet main side = some pre) :
    ∃ points, gkrPoints packet main side = some points := by
  unfold preGamma at h
  cases hs : preGammaSuffix packet main side with
  | none => simp [hs] at h
  | some suffix =>
    have hjoin : ∃ joined, joinedSuffix packet main side = some joined := by
      unfold preGammaSuffix at hs
      cases hj : joinedSuffix packet main side with
      | none => simp [hj] at hs
      | some joined => exact ⟨joined, rfl⟩
    obtain ⟨joined, hj⟩ := hjoin
    obtain ⟨branch, hb⟩ := joinedSuffix_branch1 packet main side joined hj
    exact replayBranch_gkrPoints packet main side branch hb

theorem gkrPoints_A_fixed (packet : V2WalletWireSystem.Packet 32)
    (main : List Byte) (points : List (List Byte))
    (hmain : main.length = 25479)
    (h : gkrPoints packet main .A = some points) :
    ∃ physical endTr,
      replayPoints packet.seed aGkrEvents (nestedPrefix main .A 1) physical =
        some (endTr, [], points) ∧
      endTr.length = 314397 ∧
      ∀ point ∈ points, ∃ tail, endTr = point ++ tail := by
  obtain ⟨physical, endTr, hr⟩ := gkrPoints_replay packet main .A points h
  have hstart : (nestedPrefix main .A 1).length = 25587 := by
    have hs := (nestedPrefix_gkr_length main).1
    omega
  have hend := (replayPoints_lengths packet.seed aGkrEvents
    (nestedPrefix main .A 1) physical endTr [] points hr).1
  have hcap := signed_gkr_final_lengths.1
  rw [hstart, hcap] at hend
  exact ⟨physical, endTr, hr, hend,
    (replayPoints_prefix packet.seed aGkrEvents
      (nestedPrefix main .A 1) physical endTr [] points hr).2⟩

theorem gkrPoints_H_fixed (packet : V2WalletWireSystem.Packet 32)
    (main : List Byte) (points : List (List Byte))
    (hmain : main.length = 25479)
    (h : gkrPoints packet main .H = some points) :
    ∃ physical endTr,
      replayPoints packet.seed hGkrEvents (nestedPrefix main .H 1) physical =
        some (endTr, [], points) ∧
      endTr.length = 107634 ∧
      ∀ point ∈ points, ∃ tail, endTr = point ++ tail := by
  obtain ⟨physical, endTr, hr⟩ := gkrPoints_replay packet main .H points h
  have hstart : (nestedPrefix main .H 1).length = 25581 := by
    have hs := (nestedPrefix_gkr_length main).2
    omega
  have hend := (replayPoints_lengths packet.seed hGkrEvents
    (nestedPrefix main .H 1) physical endTr [] points hr).1
  have hcap := signed_gkr_final_lengths.2
  rw [hstart, hcap] at hend
  exact ⟨physical, endTr, hr, hend,
    (replayPoints_prefix packet.seed hGkrEvents
      (nestedPrefix main .H 1) physical endTr [] points hr).2⟩


end GordieHowe.Folding.V2WalletWirePointTape
