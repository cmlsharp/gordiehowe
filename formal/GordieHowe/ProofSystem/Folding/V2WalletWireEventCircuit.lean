-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireEventSlots

@[expose] public section

/-! Finite linear links from native replay atoms to one shared hash tape. -/

namespace GordieHowe.Folding.V2WalletWireEventCircuit

open GordieHowe.QROM V2SHA256GateCore
open V2WalletWireEventSlots V2WalletWireSharedClose
open scoped Classical

abbrev Capacity (events : List V2WalletWireBranches.Event) (start : ℕ) :=
  start + suffixLength events

abbrev Cell (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) :=
  V2WalletWireSharedClose.Cell (Capacity events start) n ⊕
    ((Fin start × Fin 8) ⊕ (Fin physical × Fin 8))

def baseCell {events : List V2WalletWireBranches.Event}
    {start n physical : ℕ}
    (z : V2WalletWireSharedClose.Cell (Capacity events start) n) :
    Cell events start n physical := .inl z
def priorCell {events : List V2WalletWireBranches.Event}
    {start n physical : ℕ} (z : Fin start × Fin 8) :
    Cell events start n physical := .inr (.inl z)
def physicalCell {events : List V2WalletWireBranches.Event}
    {start n physical : ℕ} (z : Fin physical × Fin 8) :
    Cell events start n physical := .inr (.inr z)

def priorTape {events : List V2WalletWireBranches.Event}
    {start n physical : ℕ} (z : Fin start × Fin 8) :
    Cell events start n physical :=
  baseCell (V2WalletWireSharedClose.tapeCell
    (⟨32 + z.1.val, by have := z.1.isLt; simp [Capacity]; omega⟩, z.2))

def eventTape {events : List V2WalletWireBranches.Event}
    {start n physical : ℕ} (z : Fin (suffixLength events) × Fin 8) :
    Cell events start n physical :=
  baseCell (V2WalletWireSharedClose.tapeCell
    (⟨32 + start + z.1.val, by have := z.1.isLt; simp [Capacity]; omega⟩, z.2))

noncomputable def atomPolynomial (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) (atom : Atom) (j : Fin 8) :
    MvPolynomial (Cell events start n physical) K :=
  match atom with
  | .fixed b => MvPolynomial.C
      (boolVal ((BitVec.ofNat 8 b.val).getLsbD j.val))
  | .physical offset =>
      if h : offset < physical then
        MvPolynomial.X (physicalCell (⟨offset, h⟩, j))
      else 0
  | .close site byte =>
      if hs : site < n then
        if hb : byte < 41 then
          MvPolynomial.X (baseCell
            (V2WalletWireSharedClose.siteCell ⟨site, hs⟩
              (V2WalletCryptoClosePointFixed.writeCell (⟨byte, hb⟩, j))))
        else 0
      else 0

theorem atomPolynomial_degree (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) (atom : Atom) (j : Fin 8) :
    (atomPolynomial K events start n physical atom j).totalDegree ≤ 1 := by
  cases atom with
  | fixed b => simp [atomPolynomial]
  | physical offset =>
    by_cases h : offset < physical <;> simp [atomPolynomial, h]
  | close site byte =>
    by_cases hs : site < n <;> by_cases hb : byte < 41 <;>
      simp [atomPolynomial, hs, hb]

noncomputable def priorLinks (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) :
    QuadraticSystem K (Cell events start n physical) where
  Eq := Fin start × Fin 8
  polynomial z := MvPolynomial.X (priorTape z) - MvPolynomial.X (priorCell z)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def eventLinks (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) :
    QuadraticSystem K (Cell events start n physical) where
  Eq := Fin (suffixLength events) × Fin 8
  polynomial z := MvPolynomial.X (eventTape z) -
    atomPolynomial K events start n physical
      ((emit events 0 0).getD z.1.val (.fixed 0)) z.2
  degree z := by
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (by simp [atomPolynomial_degree])

noncomputable def circuit (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) (schedule : Fin n → ℕ) :
    QuadraticSystem K (Cell events start n physical) :=
  (((V2WalletWireSharedClose.circuit K (Capacity events start) n schedule).rename
    baseCell).and (priorLinks K events start n physical)).and
    (eventLinks K events start n physical)

theorem parts {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) (schedule : Fin n → ℕ)
    (a : Cell events start n physical → K)
    (h : (circuit K events start n physical schedule).Holds a) :
    (V2WalletWireSharedClose.circuit K (Capacity events start) n schedule).Holds
      (a ∘ baseCell) ∧
    (priorLinks K events start n physical).Holds a ∧
    (eventLinks K events start n physical).Holds a := by
  have hp := (QuadraticSystem.holds_and _ _ _).mp h
  have hq := (QuadraticSystem.holds_and _ _ _).mp hp.1
  exact ⟨(QuadraticSystem.holds_rename _ _ _).mp hq.1, hq.2, hp.2⟩

theorem prior_bit {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ)
    (a : Cell events start n physical → K)
    (h : (priorLinks K events start n physical).Holds a)
    (z : Fin start × Fin 8) :
    a (priorTape z) = a (priorCell z) := by
  have heq := h z
  simp only [priorLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
  exact sub_eq_zero.mp heq

theorem event_bit {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ)
    (a : Cell events start n physical → K)
    (h : (eventLinks K events start n physical).Holds a)
    (z : Fin (suffixLength events) × Fin 8) :
    a (eventTape z) = MvPolynomial.eval a
      (atomPolynomial K events start n physical
        ((emit events 0 0).getD z.1.val (.fixed 0)) z.2) := by
  have heq := h z
  simp only [eventLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
  exact sub_eq_zero.mp heq

theorem event_fixed_bit {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ)
    (a : Cell events start n physical → K)
    (h : (eventLinks K events start n physical).Holds a)
    (z : Fin (suffixLength events) × Fin 8) (b : GordieHowe.QROM.Byte)
    (hatom : (emit events 0 0).getD z.1.val (.fixed 0) = .fixed b) :
    a (eventTape z) = boolVal ((BitVec.ofNat 8 b.val).getLsbD z.2.val) := by
  rw [event_bit events start n physical a h z, hatom]
  simp [atomPolynomial]

theorem event_physical_bit {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ)
    (a : Cell events start n physical → K)
    (h : (eventLinks K events start n physical).Holds a)
    (z : Fin (suffixLength events) × Fin 8) (offset : ℕ)
    (hatom : (emit events 0 0).getD z.1.val (.fixed 0) = .physical offset)
    (hbound : offset < physical) :
    a (eventTape z) = a (physicalCell (⟨offset, hbound⟩, z.2)) := by
  rw [event_bit events start n physical a h z, hatom]
  simp [atomPolynomial, hbound]

theorem event_close_bit {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ)
    (a : Cell events start n physical → K)
    (h : (eventLinks K events start n physical).Holds a)
    (z : Fin (suffixLength events) × Fin 8) (site byte : ℕ)
    (hatom : (emit events 0 0).getD z.1.val (.fixed 0) = .close site byte)
    (hsite : site < n) (hbyte : byte < 41) :
    a (eventTape z) = a (baseCell
      (V2WalletWireSharedClose.siteCell ⟨site, hsite⟩
        (V2WalletCryptoClosePointFixed.writeCell (⟨byte, hbyte⟩, z.2)))) := by
  rw [event_bit events start n physical a h z, hatom]
  simp [atomPolynomial, hsite, hbyte]

theorem prior_equation_count (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) :
    Fintype.card (priorLinks K events start n physical).Eq = 8 * start := by
  change Fintype.card (Fin start × Fin 8) = 8 * start
  simp [Nat.mul_comm]

theorem event_equation_count (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) :
    Fintype.card (eventLinks K events start n physical).Eq =
      8 * suffixLength events := by
  change Fintype.card (Fin (suffixLength events) × Fin 8) =
    8 * suffixLength events
  simp [Nat.mul_comm]

theorem honest_replay {K : Type} [Field K]
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (events : List V2WalletWireBranches.Event) (start : ℕ)
    (prior physical endTr rest : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hstart : prior.length = start)
    (h : V2WalletWireGkrTrace.replayPoints seed events prior physical =
      some (endTr, rest, points)) :
    ∃ a : Cell events start points.length physical.length → K,
      (circuit K events start points.length physical.length
        (V2WalletWireSharedClose.nativeSchedule events start points.length)).Holds a ∧
      (∀ z : Fin start × Fin 8,
        a (priorCell z) = boolVal ((BitVec.ofNat 8
          (prior.getD z.1.val 0).val).getLsbD z.2.val)) ∧
      (∀ z : Fin physical.length × Fin 8,
        a (physicalCell z) = boolVal ((BitVec.ofNat 8
          (physical.getD z.1.val 0).val).getLsbD z.2.val)) ∧
      ∀ z : Fin (32 + Capacity events start) × Fin 8,
        a (baseCell (V2WalletWireSharedClose.tapeCell z)) =
          boolVal ((BitVec.ofNat 8
            (V2WalletCryptoNativeSlots.slotTape seed
              (fun i : Fin (Capacity events start) => endTr.getD i.val 0)
              z.1).val).getLsbD z.2.val) := by
  have hcap : Capacity events start =
      V2WalletWireLengthSchedule.endLength events start :=
    (V2WalletWireEventSlots.endLength_eq events start).symm
  obtain ⟨base, hbase, hsource, hout⟩ :=
    V2WalletWireSharedClose.honest_replay (K := K) seed events start
      (Capacity events start) prior physical endTr rest points hstart h hcap
  let a : Cell events start points.length physical.length → K
    | .inl z => base z
    | .inr (.inl (i, j)) => boolVal ((BitVec.ofNat 8
        (prior.getD i.val 0).val).getLsbD j.val)
    | .inr (.inr (i, j)) => boolVal ((BitVec.ofNat 8
        (physical.getD i.val 0).val).getLsbD j.val)
  have hfull := V2WalletWireEventSlots.emit_correct seed events physical points
    0 0 prior physical endTr rest points (by simp) (by simp) h
  have hprior : (priorLinks K events start points.length physical.length).Holds a := by
    intro z
    simp only [priorLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hs := hsource (⟨32 + z.1.val, by
      have := z.1.isLt
      simp [Capacity]
      omega⟩, z.2)
    change a (priorTape z) = _
    rw [show a (priorTape z) = base (V2WalletWireSharedClose.tapeCell
      (⟨32 + z.1.val, by have := z.1.isLt; simp [Capacity]; omega⟩, z.2)) from rfl]
    rw [hs]
    have hpref : V2WalletCryptoNativeSlots.slotTape seed
        (fun i : Fin (Capacity events start) => endTr.getD i.val 0)
        ⟨32 + z.1.val, by have := z.1.isLt; simp [Capacity]; omega⟩ =
        endTr.getD z.1.val 0 := by
      exact V2WalletCryptoNativeSlots.prefix_slotTape seed
        (fun i : Fin (Capacity events start) => endTr.getD i.val 0)
        ⟨z.1.val, by have := z.1.isLt; simp [Capacity]; omega⟩
    rw [hpref, hfull]
    rw [List.getD_append (l := prior)
      (l' := (emit events 0 0).map (value seed physical points))
      (d := 0) (n := z.1.val) (by rw [hstart]; exact z.1.isLt)]
    rfl
  have hevent : (eventLinks K events start points.length physical.length).Holds a := by
    intro z
    simp only [eventLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hs := hsource (⟨32 + start + z.1.val, by
      have := z.1.isLt
      simp [Capacity]
      omega⟩, z.2)
    change a (eventTape z) = _
    rw [show a (eventTape z) = base (V2WalletWireSharedClose.tapeCell
      (⟨32 + start + z.1.val, by have := z.1.isLt; simp [Capacity]; omega⟩, z.2))
      from rfl]
    rw [hs]
    have hpref : V2WalletCryptoNativeSlots.slotTape seed
        (fun i : Fin (Capacity events start) => endTr.getD i.val 0)
        ⟨32 + start + z.1.val, by have := z.1.isLt; simp [Capacity]; omega⟩ =
        endTr.getD (start + z.1.val) 0 := by
      simpa [V2WalletCryptoNativeSlots.prefixAddress, Nat.add_assoc] using
        (V2WalletCryptoNativeSlots.prefix_slotTape seed
        (fun i : Fin (Capacity events start) => endTr.getD i.val 0)
        ⟨start + z.1.val, by have := z.1.isLt; dsimp [Capacity]; omega⟩)
    rw [hpref]
    have hidx : start + z.1.val = prior.length + z.1.val := by omega
    rw [hidx]
    rw [V2WalletWireEventSlots.replay_event_byte seed events prior physical
      endTr rest points h z.1]
    cases hatom : (emit events 0 0).getD z.1.val (.fixed 0) with
    | fixed b => simp [atomPolynomial, value]
    | physical offset =>
      have hbound : offset < physical.length := by
        have hb := V2WalletWireEventSlots.atom_at_physical_bound events z.1 offset hatom
        have hl := V2WalletWireEventSlots.replayPoints_physical_length
          seed events prior physical endTr rest points h
        omega
      simp [atomPolynomial, value, hbound, a, physicalCell]
    | close site byte =>
      obtain ⟨hsite0, hbyte⟩ :=
        V2WalletWireEventSlots.atom_at_close_bound events z.1 site byte hatom
      have hcount : closeUsed events = points.length := by
        have hmap := (V2WalletWireLengthSchedule.replayPoints_lengths
          seed events prior physical endTr rest points h).2
        rw [hstart] at hmap
        have hlen := congrArg List.length hmap
        simp only [List.length_map] at hlen
        rw [← V2WalletWireEventSlots.closeUsed_pointLengths events start] at hlen
        exact hlen.symm
      have hsite : site < points.length := by omega
      have ho := hout ⟨site, hsite⟩ ⟨byte, hbyte⟩ z.2
      simpa [atomPolynomial, value, hsite, hbyte, a, baseCell,
        List.getD_eq_getElem (l := points) (d := []) hsite]
        using ho.symm
  have hc : (circuit K events start points.length physical.length
      (V2WalletWireSharedClose.nativeSchedule events start points.length)).Holds a := by
    apply (QuadraticSystem.holds_and _ _ _).mpr
    constructor
    · apply (QuadraticSystem.holds_and _ _ _).mpr
      exact ⟨(QuadraticSystem.holds_rename _ _ _).mpr hbase, hprior⟩
    · exact hevent
  exact ⟨a, hc, (by intro z; rfl), (by intro z; rfl), hsource⟩

noncomputable def signedACircuit (K : Type) [Field K] :=
  circuit K V2WalletWireBranches.aGkrEvents 25587 196
    (physicalUsed V2WalletWireBranches.aGkrEvents)
    (V2WalletWireSharedClose.nativeSchedule
      V2WalletWireBranches.aGkrEvents 25587 196)

noncomputable def signedHCircuit (K : Type) [Field K] :=
  circuit K V2WalletWireBranches.hGkrEvents 25581 176
    (physicalUsed V2WalletWireBranches.hGkrEvents)
    (V2WalletWireSharedClose.nativeSchedule
      V2WalletWireBranches.hGkrEvents 25581 176)

set_option maxRecDepth 8192 in
theorem signed_event_geometry :
    physicalUsed V2WalletWireBranches.aGkrEvents = 5984 ∧
    physicalUsed V2WalletWireBranches.hGkrEvents = 5360 ∧
    closeUsed V2WalletWireBranches.aGkrEvents = 196 ∧
    closeUsed V2WalletWireBranches.hGkrEvents = 176 ∧
    suffixLength V2WalletWireBranches.aGkrEvents = 288810 ∧
    suffixLength V2WalletWireBranches.hGkrEvents = 82053 := by
  decide

theorem signed_event_link_counts (K : Type) [Field K] :
    Fintype.card (priorLinks K V2WalletWireBranches.aGkrEvents
      25587 196 5984).Eq = 204696 ∧
    Fintype.card (eventLinks K V2WalletWireBranches.aGkrEvents
      25587 196 5984).Eq = 2310480 ∧
    Fintype.card (priorLinks K V2WalletWireBranches.hGkrEvents
      25581 176 5360).Eq = 204648 ∧
    Fintype.card (eventLinks K V2WalletWireBranches.hGkrEvents
      25581 176 5360).Eq = 656424 := by
  simp [prior_equation_count, event_equation_count, signed_event_geometry]

theorem honest_fixed {K : Type} [Field K]
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (events : List V2WalletWireBranches.Event) (start n : ℕ)
    (prior physical endTr : List GordieHowe.QROM.Byte)
    (points : List (List GordieHowe.QROM.Byte))
    (hstart : prior.length = start)
    (h : V2WalletWireGkrTrace.replayPoints seed events prior physical =
      some (endTr, [], points))
    (hcount : points.length = n) :
    ∃ a : Cell events start n (physicalUsed events) → K,
      (circuit K events start n (physicalUsed events)
        (V2WalletWireSharedClose.nativeSchedule events start n)).Holds a ∧
      (∀ z : Fin start × Fin 8,
        a (priorCell z) = boolVal ((BitVec.ofNat 8
          (prior.getD z.1.val 0).val).getLsbD z.2.val)) ∧
      (∀ z : Fin (physicalUsed events) × Fin 8,
        a (physicalCell z) = boolVal ((BitVec.ofNat 8
          (physical.getD z.1.val 0).val).getLsbD z.2.val)) ∧
      ∀ z : Fin (32 + Capacity events start) × Fin 8,
        a (baseCell (V2WalletWireSharedClose.tapeCell z)) =
          boolVal ((BitVec.ofNat 8
            (V2WalletCryptoNativeSlots.slotTape seed
              (fun i : Fin (Capacity events start) => endTr.getD i.val 0)
              z.1).val).getLsbD z.2.val) := by
  have hphys : physical.length = physicalUsed events := by
    have hp := replayPoints_physical_length seed events prior physical endTr [] points h
    simpa using hp
  obtain ⟨a, ha, hprior, hphysical, htape⟩ :=
    honest_replay (K := K) seed events start prior physical endTr [] points hstart h
  let P (sites phys : ℕ) : Prop :=
    ∃ b : Cell events start sites phys → K,
      (circuit K events start sites phys
        (V2WalletWireSharedClose.nativeSchedule events start sites)).Holds b ∧
      (∀ z : Fin start × Fin 8,
        b (priorCell z) = boolVal ((BitVec.ofNat 8
          (prior.getD z.1.val 0).val).getLsbD z.2.val)) ∧
      (∀ z : Fin phys × Fin 8,
        b (physicalCell z) = boolVal ((BitVec.ofNat 8
          (physical.getD z.1.val 0).val).getLsbD z.2.val)) ∧
      ∀ z : Fin (32 + Capacity events start) × Fin 8,
        b (baseCell (V2WalletWireSharedClose.tapeCell z)) =
          boolVal ((BitVec.ofNat 8
            (V2WalletCryptoNativeSlots.slotTape seed
              (fun i : Fin (Capacity events start) => endTr.getD i.val 0)
              z.1).val).getLsbD z.2.val)
  have hp : P points.length physical.length := ⟨a, ha, hprior, hphysical, htape⟩
  have hs : P n physical.length := hcount ▸ hp
  exact hphys ▸ hs

end GordieHowe.Folding.V2WalletWireEventCircuit
