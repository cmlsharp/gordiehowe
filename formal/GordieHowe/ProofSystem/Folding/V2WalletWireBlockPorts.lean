-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireEventDomain
public import GordieHowe.ProofSystem.Folding.WalletBlockRouting

@[expose] public section

/-! Source-byte addresses of the native signed packet inside an ordered
wallet block. The packet's private section lengths determine these addresses;
the block itself retains the public lane order and per-lane byte capacities. -/

namespace GordieHowe.Folding.V2WalletWireBlockPorts

open GordieHowe.QROM GordieHowe.SPBCS
open V2WalletWireSystem V2WalletWireSigned WalletBlockRouting
open scoped Classical

abbrev Byte := GordieHowe.QROM.Byte

def walletProof {B : ℕ} (len : Fin B → Fin (2^64))
    (v : Slot len → Byte) (j : Fin B) : ByteArray :=
  ByteArray.mk (((List.ofFn fun i : Fin (len j).val => v ⟨j, i⟩).map
    UInt8.ofFin).toArray)

theorem walletProof_bytes {B : ℕ} (len : Fin B → Fin (2^64))
    (v : Slot len → Byte) (j : Fin B) :
    (walletProof len v j).data.toList.map UInt8.toFin =
      List.ofFn (fun i : Fin (len j).val => v ⟨j, i⟩) := by
  simp [walletProof]
  funext i
  rfl

theorem getD_middle {α : Type} (a b c : List α) (d : α) (i : ℕ)
    (hi : i < b.length) :
    (a ++ b ++ c).getD (a.length + i) d = b.getD i d := by
  rw [List.append_assoc]
  rw [List.getD_append_right a (b ++ c) d (a.length + i) (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact List.getD_append b c d i hi

theorem flatten_split {α : Type} (xs : List (List α)) (i : Fin xs.length) :
    xs.flatten = (xs.take i.val).flatten ++ xs[i] ++
      (xs.drop (i.val + 1)).flatten := by
  have h : xs = xs.take i.val ++ xs[i] :: xs.drop (i.val + 1) := by
    calc
      xs = xs.take i.val ++ xs.drop i.val := (List.take_append_drop i.val xs).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons i.isLt]
        simp only [Fin.getElem_fin]
  simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using
    (congrArg List.flatten h)

theorem readSections_length (readers : List V2WalletWireOuter.DomainReader)
    (bytes : List Byte) (sections : List (List Byte)) (rest : List Byte)
    (h : readSections readers bytes = some (sections, rest)) :
    sections.length = readers.length := by
  induction readers generalizing bytes sections rest with
  | nil => simp [readSections] at h; simp [h]
  | cons r rs ih =>
    cases hr : r bytes with
    | none => simp [readSections, hr] at h
    | some after =>
      simp [readSections, hr] at h
      obtain ⟨_, h⟩ := h
      cases hs : readSections rs after with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨s,t⟩
        simp [hs] at h
        obtain ⟨h1,_⟩ := h
        rw [← h1]
        simp [ih after s t hs]

theorem readPacket_domains_length (k : ℕ)
    (readMessages : V2WalletWireOuter.DomainReader)
    (readers : List V2WalletWireOuter.DomainReader)
    (proof : ByteArray) (p : Packet k)
    (h : readPacket k readMessages readers proof = some p) :
    p.domains.length = readers.length := by
  simp [readPacket, Option.bind_eq_some_iff] at h
  rcases h with ⟨a, b, _, a1, _, _, a2, b1, hsections, a3, _, _, rfl⟩
  exact readSections_length readers _ _ _ hsections

theorem signed_domains_two (proof : ByteArray) (p : Packet 32)
    (h : readNativeSignedProof proof = some p) :
    p.domains.length = 2 := by
  exact readPacket_domains_length 32 readPhaseMessages _ proof p h

def domainStart (packet : Packet 32) (i : Fin packet.domains.length) : ℕ :=
  32 + packet.messages.length + (packet.domains.take i.val).flatten.length

theorem partition_seed_byte (packet : Packet 32) (raw : List Byte)
    (h : raw = List.ofFn packet.seed ++ packet.messages ++
      packet.domains.flatten ++ List.ofFn packet.sealBytes)
    (i : Fin 32) : raw.getD i.val 0 = packet.seed i := by
  rw [h]
  simp only [List.append_assoc]
  rw [List.getD_append (List.ofFn packet.seed)
    (packet.messages ++ (packet.domains.flatten ++ List.ofFn packet.sealBytes))
    0 i.val (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getD_eq_getElem (l := List.ofFn packet.seed) (d := 0)
    (n := i.val) (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

theorem partition_domain_byte (packet : Packet 32) (raw : List Byte)
    (h : raw = List.ofFn packet.seed ++ packet.messages ++
      packet.domains.flatten ++ List.ofFn packet.sealBytes)
    (i : Fin packet.domains.length)
    (z : Fin (packet.domains[i]).length) :
    raw.getD (domainStart packet i + z.val) 0 =
      (packet.domains[i]).getD z.val 0 := by
  let before := List.ofFn packet.seed ++ packet.messages ++
    (packet.domains.take i.val).flatten
  have hsplit := flatten_split packet.domains i
  have hfull : raw = before ++ packet.domains[i] ++
      ((packet.domains.drop (i.val + 1)).flatten ++
        List.ofFn packet.sealBytes) := by
    rw [h, hsplit]
    simp only [before, List.append_assoc]
  have hbefore : before.length = domainStart packet i := by
    simp only [before, domainStart, List.length_append, List.length_ofFn]
  rw [hfull, ← hbefore]
  exact getD_middle before packet.domains[i]
    ((packet.domains.drop (i.val + 1)).flatten ++
      List.ofFn packet.sealBytes) 0 z.val z.isLt

theorem walletProof_byte {B : ℕ} (len : Fin B → Fin (2^64))
    (v : Slot len → Byte) (j : Fin B)
    (n : ℕ) (hn : n < (len j).val) :
    ((walletProof len v j).data.toList.map UInt8.toFin).getD n 0 =
      v ⟨j, ⟨n, hn⟩⟩ := by
  rw [walletProof_bytes]
  rw [List.getD_eq_getElem (l := List.ofFn (fun i : Fin (len j).val => v ⟨j, i⟩))
    (d := 0) (by simp; exact hn)]
  simp

theorem native_seed_slot {B : ℕ} (len : Fin B → Fin (2^64))
    (v : Slot len → Byte) (j : Fin B)
    (packet : Packet 32)
    (hparse : readNativeSignedProof (walletProof len v j) = some packet)
    (i : Fin 32) :
    ∃ hi : i.val < (len j).val,
      packet.seed i = v ⟨j, ⟨i.val, hi⟩⟩ := by
  have hp := readNativeSignedProof_partition (walletProof len v j) hparse
  have hlen : 32 ≤ (len j).val := by
    have hpart := congrArg List.length hp
    simp only [walletProof_bytes, List.length_ofFn] at hpart
    simp at hpart
    omega
  refine ⟨by omega, ?_⟩
  exact (partition_seed_byte packet _ hp i).symm.trans
    (walletProof_byte len v j i.val (by omega))

theorem native_domain_slot {B : ℕ} (len : Fin B → Fin (2^64))
    (v : Slot len → Byte) (j : Fin B)
    (packet : Packet 32)
    (hparse : readNativeSignedProof (walletProof len v j) = some packet)
    (i : Fin packet.domains.length)
    (z : Fin (packet.domains[i]).length) :
    ∃ hz : domainStart packet i + z.val < (len j).val,
      (packet.domains[i]).getD z.val 0 =
        v ⟨j, ⟨domainStart packet i + z.val, hz⟩⟩ := by
  have hp := readNativeSignedProof_partition (walletProof len v j) hparse
  have hlen : domainStart packet i + z.val < (len j).val := by
    have hpart := congrArg List.length hp
    simp only [walletProof_bytes, List.length_ofFn] at hpart
    have hdomain : domainStart packet i + z.val <
        (List.ofFn packet.seed ++ packet.messages ++
          packet.domains.flatten ++ List.ofFn packet.sealBytes).length := by
      have hs := flatten_split packet.domains i
      rw [hs]
      simp [domainStart]
      omega
    omega
  refine ⟨hlen, ?_⟩
  exact (partition_domain_byte packet _ hp i z).symm.trans
    (walletProof_byte len v j _ hlen)

theorem getElem?_source {α : Type} (xs : List α) (i : ℕ) (x : α)
    (h : xs[i]? = some x) :
    ∃ hi : i < xs.length, xs[i]'hi = x := by
  by_cases hi : i < xs.length
  · refine ⟨hi, ?_⟩
    simpa only [List.getElem?_eq_getElem hi, Option.some.injEq] using h
  · have hge : xs.length ≤ i := by omega
    simp [List.getElem?_eq_none hge] at h

/-- For any selected lane, each physical GKR source bit of the honest hash
Part resolves to a byte slot in that lane's ordered wallet packet. The
address includes the actual parsed phase and preceding domain lengths. -/
theorem hashPart_physical_slot {K : Type} [Field K]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (v : Slot len → Byte) (j : Fin B)
    {packet : Packet 32} {statement : ByteArray}
    {sys : V2WalletWireNativeTranscript.SystemMeta}
    {side : V2WalletWireSigned.Domain}
    {events : List V2WalletWireBranches.Event} {start n : ℕ}
    {checks : QuadraticSystem K
      (V2WalletWireEventCircuit.Cell events start n (V2WalletWireEventSlots.physicalUsed events))}
    (p : V2WalletWireEventPart.HashPart K packet statement sys side events start n checks)
    (hparse : readNativeSignedProof (walletProof len v j) = some packet)
    (z : Fin (V2WalletWireEventSlots.physicalUsed events) × Fin 8) :
    ∃ (domainIndex : Fin packet.domains.length),
      domainIndex.val = (if side = .A then 0 else 1) ∧
      ∃ hslot : domainStart packet domainIndex +
          (16 * (if side = .A then 29 else 63) + 32 + z.1.val) < (len j).val,
        p.assignment (V2WalletWireEventCircuit.physicalCell z) =
          V2SHA256GateCore.boolVal ((BitVec.ofNat 8
            (v ⟨j, ⟨domainStart packet domainIndex +
              (16 * (if side = .A then 29 else 63) + 32 + z.1.val), hslot⟩⟩).val).getLsbD z.2.val) := by
  let off := 16 * (if side = .A then 29 else 63) + 32
  obtain ⟨hi, hd⟩ := getElem?_source packet.domains
    (if side = .A then 0 else 1) p.domainBytes p.domain_ok
  let domainIndex : Fin packet.domains.length := ⟨_, hi⟩
  have hd' : packet.domains[domainIndex] = p.domainBytes := by
    simpa only [domainIndex, Fin.getElem_fin] using hd
  have hz : off + z.1.val < p.domainBytes.length := by
    have hzi : z.1.val < p.physical.length := by
      rw [p.physical_count]
      exact z.1.isLt
    rw [p.physical_packet_slice, List.length_take, List.length_drop] at hzi
    dsimp [off]
    omega
  let zi : Fin (packet.domains[domainIndex]).length :=
    ⟨off + z.1.val, by rw [hd']; exact hz⟩
  obtain ⟨hslot, hbyte⟩ := native_domain_slot len v j packet hparse domainIndex zi
  refine ⟨domainIndex, rfl, ?_, ?_⟩
  · simpa only [zi, off, Nat.add_assoc] using hslot
  · rw [p.physical_packet_bit z]
    rw [← hd']
    simpa only [zi, off, Nat.add_assoc] using
      congrArg (fun b : Byte => V2SHA256GateCore.boolVal
        ((BitVec.ofNat 8 b.val).getLsbD z.2.val)) hbyte

/-- Every wallet byte slot appears at one address of the ordered padded
block layout, including all lanes selected by the proof's public schedule. -/
theorem slot_location_exists {B m : ℕ}
    (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (slot : Slot len) :
    ∃ pos : Fin (m * 32),
      WalletBlockRouting.locations len fits pos = .inr slot := by
  rcases slot with ⟨j, i⟩
  have hinner : (Sum.inr (⟨j, i⟩ : Slot len) : WalletBlockRouting.Ref len) ∈
      (Enc.le64 (len j).val).map Sum.inl ++
        List.ofFn (fun k : Fin (len j).val =>
          (Sum.inr (⟨j, k⟩ : Slot len) : WalletBlockRouting.Ref len)) := by
    apply List.mem_append.mpr
    right
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have houter :
      ((Enc.le64 (len j).val).map Sum.inl ++
        List.ofFn (fun k : Fin (len j).val =>
          (Sum.inr (⟨j, k⟩ : Slot len) : WalletBlockRouting.Ref len))) ∈
      List.ofFn (fun q : Fin B =>
        (Enc.le64 (len q).val).map Sum.inl ++
          List.ofFn (fun k : Fin (len q).val =>
            (Sum.inr (⟨q, k⟩ : Slot len) : WalletBlockRouting.Ref len))) := by
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  have hmem : (Sum.inr (⟨j, i⟩ : Slot len) : WalletBlockRouting.Ref len) ∈
      WalletBlockRouting.layout len := by
    exact List.mem_flatten.mpr ⟨_, houter, hinner⟩
  obtain ⟨k, hk, hval⟩ := List.mem_iff_getElem.mp hmem
  let pos : Fin (m * 32) := ⟨k, by omega⟩
  refine ⟨pos, ?_⟩
  unfold WalletBlockRouting.locations
  simp only [pos]
  rw [List.get_eq_getElem]
  simpa only [Fin.val_cast, Fin.val_mk, List.getElem_append_left hk] using hval

end GordieHowe.Folding.V2WalletWireBlockPorts
