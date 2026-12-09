-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireEventPart

@[expose] public section

/-! The parsed packet seed is a separate source port of the signed GKR
hash-replay circuit. Its 256 bits are linked to the first 32 shared tape
bytes, so the SHA and cSHAKE sites use the same seed cells. -/

namespace GordieHowe.Folding.V2WalletWireEventSeed

open GordieHowe.QROM GordieHowe.SPBCS V2SHA256GateCore
open V2WalletWireEventCircuit V2WalletWireEventSlots
open V2WalletWireEventPart V2WalletWireSharedClose
open V2WalletCryptoNativeSlots
open scoped Classical

abbrev Cell (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) :=
  V2WalletWireEventCircuit.Cell events start n physical ⊕ (Fin 32 × Fin 8)

def eventCell {events : List V2WalletWireBranches.Event}
    {start n physical : ℕ}
    (z : V2WalletWireEventCircuit.Cell events start n physical) :
    Cell events start n physical := .inl z

def seedCell {events : List V2WalletWireBranches.Event}
    {start n physical : ℕ} (z : Fin 32 × Fin 8) :
    Cell events start n physical := .inr z

def seedTape {events : List V2WalletWireBranches.Event}
    {start n physical : ℕ} (z : Fin 32 × Fin 8) :
    Cell events start n physical :=
  eventCell (baseCell (V2WalletWireSharedClose.tapeCell
    (⟨z.1.val, by have := z.1.isLt; omega⟩, z.2)))

noncomputable def seedLinks (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) :
    QuadraticSystem K (Cell events start n physical) where
  Eq := Fin 32 × Fin 8
  polynomial z := MvPolynomial.X (seedTape z) - MvPolynomial.X (seedCell z)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def circuit (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) (schedule : Fin n → ℕ) :
    QuadraticSystem K (Cell events start n physical) :=
  (V2WalletWireEventCircuit.circuit K events start n physical schedule).rename
    eventCell |>.and (seedLinks K events start n physical)

theorem parts {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) (schedule : Fin n → ℕ)
    (a : Cell events start n physical → K)
    (h : (circuit K events start n physical schedule).Holds a) :
    (V2WalletWireEventCircuit.circuit K events start n physical schedule).Holds
      (a ∘ eventCell) ∧
    (seedLinks K events start n physical).Holds a := by
  obtain ⟨he, hs⟩ := (QuadraticSystem.holds_and _ _ _).mp h
  exact ⟨(QuadraticSystem.holds_rename _ _ _).mp he, hs⟩

theorem seed_bit {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ)
    (a : Cell events start n physical → K)
    (h : (seedLinks K events start n physical).Holds a)
    (z : Fin 32 × Fin 8) :
    a (seedTape z) = a (seedCell z) := by
  have heq := h z
  simp only [seedLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
  exact sub_eq_zero.mp heq

theorem seed_equation_count (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical : ℕ) :
    Fintype.card (seedLinks K events start n physical).Eq = 256 := by
  change Fintype.card (Fin 32 × Fin 8) = 256
  simp

/-- Every honest native replay extends to the packet-seed-linked system.
The event assignment is reused exactly; no hash site is copied. -/
theorem extend_honest {K : Type} [Field K]
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (events : List V2WalletWireBranches.Event) (start n physical : ℕ)
    (schedule : Fin n → ℕ)
    (a : V2WalletWireEventCircuit.Cell events start n physical → K)
    (h : (V2WalletWireEventCircuit.circuit K events start n physical schedule).Holds a)
    (hseed : ∀ z : Fin 32 × Fin 8,
      a (baseCell (V2WalletWireSharedClose.tapeCell
        (⟨z.1.val, by have := z.1.isLt; omega⟩, z.2))) =
        boolVal ((BitVec.ofNat 8 (seed z.1).val).getLsbD z.2.val)) :
    ∃ a' : Cell events start n physical → K,
      (circuit K events start n physical schedule).Holds a' ∧
      (∀ z, a' (eventCell z) = a z) ∧
      ∀ z : Fin 32 × Fin 8,
        a' (seedCell z) =
          boolVal ((BitVec.ofNat 8 (seed z.1).val).getLsbD z.2.val) := by
  let a' : Cell events start n physical → K
    | .inl z => a z
    | .inr z => boolVal ((BitVec.ofNat 8 (seed z.1).val).getLsbD z.2.val)
  refine ⟨a', ?_, (by intro z; rfl), (by intro z; rfl)⟩
  apply (QuadraticSystem.holds_and _ _ _).mpr
  constructor
  · exact (QuadraticSystem.holds_rename _ _ _).mpr h
  · intro z
    simp only [seedLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    exact hseed z

theorem HashPart.extend_seed {K : Type} [Field K]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : V2WalletWireNativeTranscript.SystemMeta}
    {side : V2WalletWireSigned.Domain}
    {events : List V2WalletWireBranches.Event} {start n : ℕ}
    (p : HashPart K packet statement sys side events start n
      (V2WalletWireEventCircuit.circuit K events start n (physicalUsed events)
        (V2WalletWireSharedClose.nativeSchedule events start n))) :
    ∃ a' : Cell events start n (physicalUsed events) → K,
      (circuit K events start n (physicalUsed events)
        (V2WalletWireSharedClose.nativeSchedule events start n)).Holds a' ∧
      (∀ z, a' (eventCell z) = p.assignment z) ∧
      ∀ z : Fin 32 × Fin 8,
        a' (seedCell z) =
          boolVal ((BitVec.ofNat 8 (packet.seed z.1).val).getLsbD z.2.val) := by
  apply extend_honest packet.seed events start n (physicalUsed events)
    (V2WalletWireSharedClose.nativeSchedule events start n) p.assignment p.holds
  intro z
  have hs := p.tape_source
    (⟨z.1.val, by have := z.1.isLt; omega⟩, z.2)
  have haddr : (⟨z.1.val, by have := z.1.isLt; omega⟩ :
      Fin (32 + Capacity events start)) =
      V2WalletCryptoNativeSlots.seedAddress (Capacity events start) z.1 := by
    apply Fin.ext
    rfl
  rw [haddr, V2WalletCryptoNativeSlots.seed_slotTape] at hs
  exact hs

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

theorem aPrior_seedCircuit_exists {K : Type} [Field K]
    (sys : V2WalletWireNativeTranscript.SystemMeta)
    (R : V2SignedOpeningPair.Reductions)
    (x : V2SignedOpeningPair.Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GoldilocksExt2 29 3 17 463 32)
    (h : V2SignedOpeningPair.prior 17 sys CReader.goldilocksExt2
      .A 2 R.A x domain = some boundary) :
    ∃ a : Cell V2WalletWireBranches.aGkrEvents 25587 196
        (physicalUsed V2WalletWireBranches.aGkrEvents) → K,
      (signedACircuit K).Holds a ∧
      ∀ z : Fin 32 × Fin 8,
        a (seedCell z) =
          boolVal ((BitVec.ofNat 8 (x.2.seed z.1).val).getLsbD z.2.val) := by
  let p := V2WalletWireEventPart.aPrior_hashPart (F := K) sys R x domain boundary h
  obtain ⟨a, ha, _, hs⟩ := HashPart.extend_seed p
  exact ⟨a, by simpa only [signedACircuit] using ha, hs⟩

theorem hPrior_seedCircuit_exists {K : Type} [Field K]
    (sys : V2WalletWireNativeTranscript.SystemMeta)
    (R : V2SignedOpeningPair.Reductions)
    (x : V2SignedOpeningPair.Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GF2_128 53 11 29 619 32)
    (h : V2SignedOpeningPair.prior 29 sys CReader.gf2_128
      .H 3 R.H x domain = some boundary) :
    ∃ a : Cell V2WalletWireBranches.hGkrEvents 25581 176
        (physicalUsed V2WalletWireBranches.hGkrEvents) → K,
      (signedHCircuit K).Holds a ∧
      ∀ z : Fin 32 × Fin 8,
        a (seedCell z) =
          boolVal ((BitVec.ofNat 8 (x.2.seed z.1).val).getLsbD z.2.val) := by
  let p := V2WalletWireEventPart.hPrior_hashPart (F := K) sys R x domain boundary h
  obtain ⟨a, ha, _, hs⟩ := HashPart.extend_seed p
  exact ⟨a, by simpa only [signedHCircuit] using ha, hs⟩

end GordieHowe.Folding.V2WalletWireEventSeed
