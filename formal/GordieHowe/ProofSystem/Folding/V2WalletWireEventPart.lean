-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireEventCircuit

@[expose] public section

/-!
Inhabited fixed native hash-replay Parts for each signed wallet domain.
These Parts cover the complete branch GKR transcript byte producer and all
its close-point SHA/cSHAKE calls. The outer packet decoder and nonhash
verifier equations are separate source-to-coordinate obligations.
-/

namespace GordieHowe.Folding.V2WalletWireEventPart

set_option maxRecDepth 8192

open GordieHowe.QROM GordieHowe.SPBCS V2SHA256GateCore
open V2WalletWirePriorClose V2WalletWireEventSlots V2WalletWireEventCircuit
open V2WalletWireSharedClose V2WalletCryptoNativeSlots
open V2WalletWireNativeTranscript V2SignedOpeningPair
open scoped Classical

abbrev Byte := GordieHowe.QROM.Byte

structure HashPart (F : Type) [Field F]
    (packet : V2WalletWireSystem.Packet 32) (statement : ByteArray)
    (sys : SystemMeta) (side : V2WalletWireSigned.Domain)
    (events : List V2WalletWireBranches.Event) (start n : ℕ)
    (checks : QuadraticSystem F
      (V2WalletWireEventCircuit.Cell events start n (physicalUsed events))) where
  ps : List (List Byte)
  main : List Byte
  pre : List Byte
  points : List (List Byte)
  domainBytes : List Byte
  batch : List Byte
  physical : List Byte
  finalTape : List Byte
  prefixes_ok : prefixes packet statement sys = some ps
  main_ok : ps.getLast? = some main
  pre_ok : V2WalletWireBranches.preGamma packet main side = some pre
  points_ok : V2WalletWireGkrTrace.gkrPoints packet main side = some points
  domain_ok : packet.domains[if side = .A then 0 else 1]? = some domainBytes
  messages_ok : V2WalletWireBranches.messages side domainBytes = some (batch, physical)
  replay_ok : V2WalletWireGkrTrace.replayPoints packet.seed events
    (V2WalletWireBranches.nestedPrefix main side 1) physical =
      some (finalTape, [], points)
  start_ok : (V2WalletWireBranches.nestedPrefix main side 1).length = start
  points_count : points.length = n
  physical_count : physical.length = physicalUsed events
  final_length : finalTape.length = Capacity events start
  assignment : V2WalletWireEventCircuit.Cell events start n (physicalUsed events) → F
  holds : checks.Holds assignment
  prior_source : ∀ z : Fin start × Fin 8,
    assignment (priorCell z) = boolVal ((BitVec.ofNat 8
      ((V2WalletWireBranches.nestedPrefix main side 1).getD z.1.val 0).val).getLsbD z.2.val)
  physical_source : ∀ z : Fin (physicalUsed events) × Fin 8,
    assignment (physicalCell z) = boolVal ((BitVec.ofNat 8
      (physical.getD z.1.val 0).val).getLsbD z.2.val)
  tape_source : ∀ z : Fin (32 + Capacity events start) × Fin 8,
    assignment (baseCell (V2WalletWireSharedClose.tapeCell z)) =
      boolVal ((BitVec.ofNat 8
        (slotTape packet.seed
          (fun i : Fin (Capacity events start) => finalTape.getD i.val 0)
          z.1).val).getLsbD z.2.val)

abbrev AHashPart (F : Type) [Field F]
    (packet : V2WalletWireSystem.Packet 32) (statement : ByteArray)
    (sys : SystemMeta) :=
  HashPart F packet statement sys .A V2WalletWireBranches.aGkrEvents 25587 196
    (V2WalletWireEventCircuit.signedACircuit F)

abbrev HHashPart (F : Type) [Field F]
    (packet : V2WalletWireSystem.Packet 32) (statement : ByteArray)
    (sys : SystemMeta) :=
  HashPart F packet statement sys .H V2WalletWireBranches.hGkrEvents 25581 176
    (V2WalletWireEventCircuit.signedHCircuit F)

theorem checkedSlice_source (bytes slice : List Byte) (offset count : ℕ)
    (h : checkedSlice bytes offset count = some slice) :
    slice = (bytes.drop offset).take count := by
  unfold checkedSlice at h
  split_ifs at h
  · exact Option.some.inj h |>.symm

theorem getD_take_drop {α : Type} (l : List α) (offset count i : ℕ)
    (d : α) (hi : i < count) :
    ((l.drop offset).take count).getD i d = l.getD (offset + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hi]

theorem HashPart.physical_packet_slice {F : Type} [Field F]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : SystemMeta} {side : V2WalletWireSigned.Domain}
    {events : List V2WalletWireBranches.Event} {start n : ℕ}
    {checks : QuadraticSystem F
      (V2WalletWireEventCircuit.Cell events start n (physicalUsed events))}
    (p : HashPart F packet statement sys side events start n checks) :
    p.physical =
      (p.domainBytes.drop (16 * (if side = .A then 29 else 63) + 32)).take
        (16 * (if side = .A then 374 else 335)) := by
  have hm := p.messages_ok
  cases side with
  | A =>
    change ((checkedSlice p.domainBytes 0 464).bind fun batch =>
      (checkedSlice p.domainBytes 496 5984).bind fun physical =>
        some (batch, physical)) = some (p.batch, p.physical) at hm
    cases hb : checkedSlice p.domainBytes 0 464 with
    | none => simp [hb] at hm
    | some batch =>
      cases hg : checkedSlice p.domainBytes 496 5984 with
      | none => simp [hb, hg] at hm
      | some physical =>
        simp [hb, hg] at hm
        simpa using hm.2.symm.trans (checkedSlice_source _ _ _ _ hg)
  | H =>
    change ((checkedSlice p.domainBytes 0 1008).bind fun batch =>
      (checkedSlice p.domainBytes 1040 5360).bind fun physical =>
        some (batch, physical)) = some (p.batch, p.physical) at hm
    cases hb : checkedSlice p.domainBytes 0 1008 with
    | none => simp [hb] at hm
    | some batch =>
      cases hg : checkedSlice p.domainBytes 1040 5360 with
      | none => simp [hb, hg] at hm
      | some physical =>
        simp [hb, hg] at hm
        simpa using hm.2.symm.trans (checkedSlice_source _ _ _ _ hg)

theorem HashPart.physical_packet_bit {F : Type} [Field F]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : SystemMeta} {side : V2WalletWireSigned.Domain}
    {events : List V2WalletWireBranches.Event} {start n : ℕ}
    {checks : QuadraticSystem F
      (V2WalletWireEventCircuit.Cell events start n (physicalUsed events))}
    (p : HashPart F packet statement sys side events start n checks)
    (z : Fin (physicalUsed events) × Fin 8) :
    p.assignment (physicalCell z) =
      boolVal ((BitVec.ofNat 8
        (p.domainBytes.getD
          (16 * (if side = .A then 29 else 63) + 32 + z.1.val) 0).val).getLsbD z.2.val) := by
  have hi : z.1.val < 16 * (if side = .A then 374 else 335) := by
    have hz : z.1.val < p.physical.length := by
      rw [p.physical_count]
      exact z.1.isLt
    rw [p.physical_packet_slice, List.length_take] at hz
    omega
  rw [p.physical_source z, p.physical_packet_slice,
    getD_take_drop _ _ _ _ _ hi]

theorem HashPart.close_bit {F : Type} [Field F]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : SystemMeta} {side : V2WalletWireSigned.Domain}
    {events : List V2WalletWireBranches.Event} {start n : ℕ}
    (p : HashPart F packet statement sys side events start n
      (V2WalletWireEventCircuit.circuit F events start n (physicalUsed events)
        (V2WalletWireSharedClose.nativeSchedule events start n)))
    (i : Fin n) (j : Fin 41) (t : Fin 8) :
    p.assignment (baseCell
      (V2WalletWireSharedClose.siteCell i
        (V2WalletCryptoClosePointFixed.writeCell (j, t)))) =
      boolVal ((BitVec.ofNat 8
        ((closePoint packet.seed (p.points.getD i.val [])).getD j.val 0).val).getLsbD t.val) := by
  obtain ⟨hbase, _, _⟩ := V2WalletWireEventCircuit.parts events start n
    (physicalUsed events) (V2WalletWireSharedClose.nativeSchedule events start n)
    p.assignment p.holds
  obtain ⟨hcopies, hlengths⟩ := V2WalletWireSharedClose.parts
    (Capacity events start) n
    (V2WalletWireSharedClose.nativeSchedule events start n)
    (p.assignment ∘ baseCell) hbase
  have hi : i.val < p.points.length := by
    rw [p.points_count]
    exact i.isLt
  let ip : Fin p.points.length := ⟨i.val, hi⟩
  have hp : p.points.getD i.val [] ∈ p.points := by
    rw [List.getD_eq_getElem (l := p.points) (d := []) hi]
    exact List.getElem_mem hi
  have hsched : (p.points.getD i.val []).length =
      V2WalletWireSharedClose.nativeSchedule events start n i := by
    have hs := V2WalletWireSharedClose.schedule_replay packet.seed events start
      (V2WalletWireBranches.nestedPrefix p.main side 1) p.physical
      p.finalTape [] p.points p.start_ok p.replay_ok ip
    rw [List.getD_eq_getElem (l := p.points) (d := []) hi]
    simpa [V2WalletWireSharedClose.nativeSchedule, ip] using hs
  have hslot : ∀ z : Fin (32 + Capacity events start) × Fin 8,
      ((p.assignment ∘ baseCell) ∘ V2WalletWireSharedClose.siteMap i)
        (V2WalletCryptoClosePointFixed.coreCell
          (V2WalletCryptoActiveXof.shaCell
            (V2WalletCryptoActivePacket.tapeCell z))) =
        boolVal ((BitVec.ofNat 8
          (slotTape packet.seed
            (fun k : Fin (Capacity events start) => p.finalTape.getD k.val 0)
            z.1).val).getLsbD z.2.val) := by
    intro z
    exact p.tape_source z
  have hlength : ∀ z : Fin (Capacity events start + 1),
      ((p.assignment ∘ baseCell) ∘ V2WalletWireSharedClose.siteMap i)
        (V2WalletCryptoClosePointFixed.coreCell
          (V2WalletCryptoActiveXof.shaCell
            (V2WalletCryptoActivePacket.lengthCell z))) =
        boolVal (z.val = (p.points.getD i.val []).length) := by
    intro z
    change (p.assignment ∘ baseCell) (V2WalletWireSharedClose.lengthCell i z) = _
    rw [hlengths i z, hsched]
  have hcap : Capacity events start =
      V2WalletWireLengthSchedule.endLength events start :=
    (V2WalletWireEventSlots.endLength_eq events start).symm
  exact V2WalletWirePointTape.site_sound packet.seed events start
    (V2WalletWireBranches.nestedPrefix p.main side 1) p.physical
    p.finalTape [] p.points p.start_ok p.replay_ok
    (p.points.getD i.val []) hp (Capacity events start) hcap
    ((p.assignment ∘ baseCell) ∘ V2WalletWireSharedClose.siteMap i)
    (hcopies i) hslot hlength j t

theorem HashPart.event_byte {F : Type} [Field F]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : SystemMeta} {side : V2WalletWireSigned.Domain}
    {events : List V2WalletWireBranches.Event} {start n : ℕ}
    (p : HashPart F packet statement sys side events start n
      (V2WalletWireEventCircuit.circuit F events start n (physicalUsed events)
        (V2WalletWireSharedClose.nativeSchedule events start n)))
    (z : Fin (suffixLength events) × Fin 8) :
    p.assignment (eventTape z) =
      boolVal ((BitVec.ofNat 8
        (value packet.seed p.physical p.points
          ((emit events 0 0).getD z.1.val (.fixed 0))).val).getLsbD z.2.val) := by
  obtain ⟨_, _, hlinks⟩ := V2WalletWireEventCircuit.parts events start n
    (physicalUsed events) (V2WalletWireSharedClose.nativeSchedule events start n)
    p.assignment p.holds
  cases hatom : (emit events 0 0).getD z.1.val (.fixed 0) with
  | fixed b =>
    have hv := V2WalletWireEventCircuit.event_fixed_bit events start n
      (physicalUsed events) p.assignment hlinks z b hatom
    simpa [value] using hv
  | physical offset =>
    have hbound := atom_at_physical_bound events z.1 offset hatom
    have hv := V2WalletWireEventCircuit.event_physical_bit events start n
      (physicalUsed events) p.assignment hlinks z offset hatom hbound
    rw [hv, p.physical_source (⟨offset, hbound⟩, z.2)]
    simp [value]
  | close site byte =>
    obtain ⟨hsite0, hbyte⟩ := atom_at_close_bound events z.1 site byte hatom
    have hcount : closeUsed events = n := by
      have hmap := (V2WalletWireLengthSchedule.replayPoints_lengths packet.seed
        events (V2WalletWireBranches.nestedPrefix p.main side 1) p.physical
        p.finalTape [] p.points p.replay_ok).2
      rw [p.start_ok] at hmap
      have hl := congrArg List.length hmap
      simp only [List.length_map] at hl
      rw [← V2WalletWireEventSlots.closeUsed_pointLengths events start] at hl
      exact hl.symm.trans p.points_count
    have hsite : site < n := by rw [← hcount]; exact hsite0
    have hv := V2WalletWireEventCircuit.event_close_bit events start n
      (physicalUsed events) p.assignment hlinks z site byte hatom hsite hbyte
    rw [hv, HashPart.close_bit p ⟨site, hsite⟩ ⟨byte, hbyte⟩ z.2]
    simp [value]

theorem HashPart.transcript_event_byte {F : Type} [Field F]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : SystemMeta} {side : V2WalletWireSigned.Domain}
    {events : List V2WalletWireBranches.Event} {start n : ℕ}
    (p : HashPart F packet statement sys side events start n
      (V2WalletWireEventCircuit.circuit F events start n (physicalUsed events)
        (V2WalletWireSharedClose.nativeSchedule events start n)))
    (z : Fin (suffixLength events) × Fin 8) :
    p.assignment (eventTape z) =
      boolVal ((BitVec.ofNat 8
        (p.finalTape.getD (start + z.1.val) 0).val).getLsbD z.2.val) := by
  have hb := V2WalletWireEventSlots.replay_event_byte packet.seed events
    (V2WalletWireBranches.nestedPrefix p.main side 1) p.physical
    p.finalTape [] p.points p.replay_ok z.1
  rw [p.start_ok] at hb
  rw [hb]
  exact HashPart.event_byte p z

theorem HashPart.transcript_prior_byte {F : Type} [Field F]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : SystemMeta} {side : V2WalletWireSigned.Domain}
    {events : List V2WalletWireBranches.Event} {start n : ℕ}
    (p : HashPart F packet statement sys side events start n
      (V2WalletWireEventCircuit.circuit F events start n (physicalUsed events)
        (V2WalletWireSharedClose.nativeSchedule events start n)))
    (z : Fin start × Fin 8) :
    p.assignment (priorTape z) =
      boolVal ((BitVec.ofNat 8
        ((V2WalletWireBranches.nestedPrefix p.main side 1).getD z.1.val 0).val).getLsbD z.2.val) := by
  obtain ⟨_, hprior, _⟩ := V2WalletWireEventCircuit.parts events start n
    (physicalUsed events) (V2WalletWireSharedClose.nativeSchedule events start n)
    p.assignment p.holds
  exact (V2WalletWireEventCircuit.prior_bit events start n (physicalUsed events)
    p.assignment hprior z).trans (p.prior_source z)

theorem aPrior_hashPart_exists {F : Type} [Field F]
    (sys : SystemMeta) (R : Reductions)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GoldilocksExt2 29 3 17 463 32)
    (h : prior 17 sys CReader.goldilocksExt2 .A 2 R.A x domain =
      some boundary) :
    Nonempty (AHashPart F x.2 x.1 sys) := by
  obtain ⟨ps, main, pre, hps, hmain, hpre⟩ :=
    V2WalletWirePriorClose.prior_sources 17 sys CReader.goldilocksExt2
      .A 2 R.A x domain boundary h
  obtain ⟨points, hgkr⟩ :=
    V2WalletWirePointTape.preGamma_gkrPoints x.2 main .A pre hpre
  obtain ⟨domainBytes, batch, physical, endTr, hdomain, hmessages, hr⟩ :=
    V2WalletWirePointTape.gkrPoints_replay_source x.2 main .A points hgkr
  have hstart : (V2WalletWireBranches.nestedPrefix main .A 1).length = 25587 := by
    have hs := (V2WalletWirePointTape.nestedPrefix_gkr_length main).1
    have hm := V2WalletWireMainLength.prefixes_last_length x.2 x.1 sys ps main hps hmain
    omega
  have hmap := (V2WalletWireLengthSchedule.replayPoints_lengths x.2.seed
    V2WalletWireBranches.aGkrEvents
    (V2WalletWireBranches.nestedPrefix main .A 1) physical endTr [] points hr).2
  rw [hstart] at hmap
  have hcount : points.length = 196 := by
    have hl := congrArg List.length hmap
    simp only [List.length_map] at hl
    have hn : (V2WalletWireLengthSchedule.pointLengths
        V2WalletWireBranches.aGkrEvents 25587).length = 196 := by decide
    omega
  obtain ⟨a, ha, hprior, hphysical, htape⟩ :=
    V2WalletWireEventCircuit.honest_fixed (K := F) x.2.seed
      V2WalletWireBranches.aGkrEvents 25587 196
      (V2WalletWireBranches.nestedPrefix main .A 1) physical endTr points
      hstart hr hcount
  have hphys : physical.length = physicalUsed V2WalletWireBranches.aGkrEvents := by
    have hp := replayPoints_physical_length x.2.seed
      V2WalletWireBranches.aGkrEvents
      (V2WalletWireBranches.nestedPrefix main .A 1) physical endTr [] points hr
    simpa using hp
  have hfinal : endTr.length = Capacity V2WalletWireBranches.aGkrEvents 25587 := by
    have hlen := (V2WalletWireLengthSchedule.replayPoints_lengths x.2.seed
      V2WalletWireBranches.aGkrEvents
      (V2WalletWireBranches.nestedPrefix main .A 1) physical endTr [] points hr).1
    rw [hstart] at hlen
    exact hlen.trans (V2WalletWireEventSlots.endLength_eq _ _)
  exact ⟨⟨ps, main, pre, points, domainBytes, batch, physical, endTr,
    hps, hmain, hpre, hgkr, hdomain, hmessages,
    hr, hstart, hcount, hphys, hfinal, a,
    by simpa only [V2WalletWireEventCircuit.signedACircuit] using ha,
    hprior, hphysical, htape⟩⟩

noncomputable def aPrior_hashPart {F : Type} [Field F]
    (sys : SystemMeta) (R : Reductions)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GoldilocksExt2 29 3 17 463 32)
    (h : prior 17 sys CReader.goldilocksExt2 .A 2 R.A x domain =
      some boundary) : AHashPart F x.2 x.1 sys :=
  Classical.choice (aPrior_hashPart_exists sys R x domain boundary h)

theorem hPrior_hashPart_exists {F : Type} [Field F]
    (sys : SystemMeta) (R : Reductions)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GF2_128 53 11 29 619 32)
    (h : prior 29 sys CReader.gf2_128 .H 3 R.H x domain =
      some boundary) :
    Nonempty (HHashPart F x.2 x.1 sys) := by
  obtain ⟨ps, main, pre, hps, hmain, hpre⟩ :=
    V2WalletWirePriorClose.prior_sources 29 sys CReader.gf2_128
      .H 3 R.H x domain boundary h
  obtain ⟨points, hgkr⟩ :=
    V2WalletWirePointTape.preGamma_gkrPoints x.2 main .H pre hpre
  obtain ⟨domainBytes, batch, physical, endTr, hdomain, hmessages, hr⟩ :=
    V2WalletWirePointTape.gkrPoints_replay_source x.2 main .H points hgkr
  have hstart : (V2WalletWireBranches.nestedPrefix main .H 1).length = 25581 := by
    have hs := (V2WalletWirePointTape.nestedPrefix_gkr_length main).2
    have hm := V2WalletWireMainLength.prefixes_last_length x.2 x.1 sys ps main hps hmain
    omega
  have hmap := (V2WalletWireLengthSchedule.replayPoints_lengths x.2.seed
    V2WalletWireBranches.hGkrEvents
    (V2WalletWireBranches.nestedPrefix main .H 1) physical endTr [] points hr).2
  rw [hstart] at hmap
  have hcount : points.length = 176 := by
    have hl := congrArg List.length hmap
    simp only [List.length_map] at hl
    have hn : (V2WalletWireLengthSchedule.pointLengths
        V2WalletWireBranches.hGkrEvents 25581).length = 176 := by decide
    omega
  obtain ⟨a, ha, hprior, hphysical, htape⟩ :=
    V2WalletWireEventCircuit.honest_fixed (K := F) x.2.seed
      V2WalletWireBranches.hGkrEvents 25581 176
      (V2WalletWireBranches.nestedPrefix main .H 1) physical endTr points
      hstart hr hcount
  have hphys : physical.length = physicalUsed V2WalletWireBranches.hGkrEvents := by
    have hp := replayPoints_physical_length x.2.seed
      V2WalletWireBranches.hGkrEvents
      (V2WalletWireBranches.nestedPrefix main .H 1) physical endTr [] points hr
    simpa using hp
  have hfinal : endTr.length = Capacity V2WalletWireBranches.hGkrEvents 25581 := by
    have hlen := (V2WalletWireLengthSchedule.replayPoints_lengths x.2.seed
      V2WalletWireBranches.hGkrEvents
      (V2WalletWireBranches.nestedPrefix main .H 1) physical endTr [] points hr).1
    rw [hstart] at hlen
    exact hlen.trans (V2WalletWireEventSlots.endLength_eq _ _)
  exact ⟨⟨ps, main, pre, points, domainBytes, batch, physical, endTr,
    hps, hmain, hpre, hgkr, hdomain, hmessages,
    hr, hstart, hcount, hphys, hfinal, a,
    by simpa only [V2WalletWireEventCircuit.signedHCircuit] using ha,
    hprior, hphysical, htape⟩⟩

noncomputable def hPrior_hashPart {F : Type} [Field F]
    (sys : SystemMeta) (R : Reductions)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GF2_128 53 11 29 619 32)
    (h : prior 29 sys CReader.gf2_128 .H 3 R.H x domain =
      some boundary) : HHashPart F x.2 x.1 sys :=
  Classical.choice (hPrior_hashPart_exists sys R x domain boundary h)

end GordieHowe.Folding.V2WalletWireEventPart
