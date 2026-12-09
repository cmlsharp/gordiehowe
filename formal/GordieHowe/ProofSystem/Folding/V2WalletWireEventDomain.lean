-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireEventSeed

@[expose] public section

/-! Fixed outer-prefix ports of each parsed signed domain section. The
physical GKR proof bytes are addressed inside the same parsed section that
the native verifier reads; the sections also contain later component bytes. -/

namespace GordieHowe.Folding.V2WalletWireEventDomain

set_option maxRecDepth 8192

open GordieHowe.QROM GordieHowe.SPBCS V2SHA256GateCore
open V2WalletWireEventSlots V2WalletWireEventCircuit
open V2WalletWireEventSeed V2WalletWireEventPart
open scoped Classical

abbrev Cell (events : List V2WalletWireBranches.Event)
    (start n physical domainCap : ℕ) :=
  V2WalletWireEventSeed.Cell events start n physical ⊕
    (Fin domainCap × Fin 8)

def seedLayer {events : List V2WalletWireBranches.Event}
    {start n physical domainCap : ℕ}
    (z : V2WalletWireEventSeed.Cell events start n physical) :
    Cell events start n physical domainCap := .inl z

def domainCell {events : List V2WalletWireBranches.Event}
    {start n physical domainCap : ℕ}
    (z : Fin domainCap × Fin 8) :
    Cell events start n physical domainCap := .inr z

def physicalPort {events : List V2WalletWireBranches.Event}
    {start n physical domainCap : ℕ}
    (z : Fin physical × Fin 8) :
    Cell events start n physical domainCap :=
  seedLayer (V2WalletWireEventSeed.eventCell
    (V2WalletWireEventCircuit.physicalCell z))

def domainPort {events : List V2WalletWireBranches.Event}
    {start n physical domainCap : ℕ}
    (offset : ℕ) (hbound : offset + physical ≤ domainCap)
    (z : Fin physical × Fin 8) :
    Cell events start n physical domainCap :=
  domainCell (⟨offset + z.1.val, by have := z.1.isLt; omega⟩, z.2)

noncomputable def physicalLinks (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap offset : ℕ)
    (hbound : offset + physical ≤ domainCap) :
    QuadraticSystem K (Cell events start n physical domainCap) where
  Eq := Fin physical × Fin 8
  polynomial z := MvPolynomial.X (physicalPort z) -
    MvPolynomial.X (domainPort offset hbound z)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def circuit (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap offset : ℕ)
    (hbound : offset + physical ≤ domainCap)
    (schedule : Fin n → ℕ) :
    QuadraticSystem K (Cell events start n physical domainCap) :=
  ((V2WalletWireEventSeed.circuit K events start n physical schedule).rename
    seedLayer).and
    (physicalLinks K events start n physical domainCap offset hbound)

theorem parts {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap offset : ℕ)
    (hbound : offset + physical ≤ domainCap)
    (schedule : Fin n → ℕ)
    (a : Cell events start n physical domainCap → K)
    (h : (circuit K events start n physical domainCap offset hbound schedule).Holds a) :
    (V2WalletWireEventSeed.circuit K events start n physical schedule).Holds
      (a ∘ seedLayer) ∧
    (physicalLinks K events start n physical domainCap offset hbound).Holds a := by
  obtain ⟨hs, hp⟩ := (QuadraticSystem.holds_and _ _ _).mp h
  exact ⟨(QuadraticSystem.holds_rename _ _ _).mp hs, hp⟩

theorem physical_bit {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap offset : ℕ)
    (hbound : offset + physical ≤ domainCap)
    (a : Cell events start n physical domainCap → K)
    (h : (physicalLinks K events start n physical domainCap offset hbound).Holds a)
    (z : Fin physical × Fin 8) :
    a (physicalPort z) = a (domainPort offset hbound z) := by
  have heq := h z
  simp only [physicalLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
  exact sub_eq_zero.mp heq

theorem physical_equation_count (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap offset : ℕ)
    (hbound : offset + physical ≤ domainCap) :
    Fintype.card (physicalLinks K events start n physical domainCap offset hbound).Eq =
      8 * physical := by
  change Fintype.card (Fin physical × Fin 8) = 8 * physical
  simp [Nat.mul_comm]

theorem extend_honest {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap offset : ℕ)
    (hbound : offset + physical ≤ domainCap)
    (schedule : Fin n → ℕ)
    (domainBytes : List GordieHowe.QROM.Byte)
    (a : V2WalletWireEventSeed.Cell events start n physical → K)
    (h : (V2WalletWireEventSeed.circuit K events start n physical schedule).Holds a)
    (hphysical : ∀ z : Fin physical × Fin 8,
      a (V2WalletWireEventSeed.eventCell
        (V2WalletWireEventCircuit.physicalCell z)) =
        boolVal ((BitVec.ofNat 8
          (domainBytes.getD (offset + z.1.val) 0).val).getLsbD z.2.val)) :
    ∃ a' : Cell events start n physical domainCap → K,
      (circuit K events start n physical domainCap offset hbound schedule).Holds a' ∧
      (∀ z, a' (seedLayer z) = a z) ∧
      ∀ z : Fin domainCap × Fin 8,
        a' (domainCell z) =
          boolVal ((BitVec.ofNat 8
            (domainBytes.getD z.1.val 0).val).getLsbD z.2.val) := by
  let a' : Cell events start n physical domainCap → K
    | .inl z => a z
    | .inr z => boolVal ((BitVec.ofNat 8
        (domainBytes.getD z.1.val 0).val).getLsbD z.2.val)
  refine ⟨a', ?_, (by intro z; rfl), (by intro z; rfl)⟩
  apply (QuadraticSystem.holds_and _ _ _).mpr
  constructor
  · exact (QuadraticSystem.holds_rename _ _ _).mpr h
  · intro z
    simp only [physicalLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    exact hphysical z

theorem HashPart.extend_domain {K : Type} [Field K]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : V2WalletWireNativeTranscript.SystemMeta}
    {side : V2WalletWireSigned.Domain}
    {events : List V2WalletWireBranches.Event} {start n : ℕ}
    (p : HashPart K packet statement sys side events start n
      (V2WalletWireEventCircuit.circuit K events start n (physicalUsed events)
        (V2WalletWireSharedClose.nativeSchedule events start n)))
    (domainCap offset : ℕ)
    (hbound : offset + physicalUsed events ≤ domainCap)
    (haddr : offset = 16 * (if side = .A then 29 else 63) + 32) :
    ∃ a : Cell events start n (physicalUsed events) domainCap → K,
      (circuit K events start n (physicalUsed events) domainCap offset
        hbound (V2WalletWireSharedClose.nativeSchedule events start n)).Holds a ∧
      (∀ z : Fin 32 × Fin 8,
        a (seedLayer (V2WalletWireEventSeed.seedCell z)) =
          boolVal ((BitVec.ofNat 8 (packet.seed z.1).val).getLsbD z.2.val)) ∧
      ∀ z : Fin domainCap × Fin 8,
        a (domainCell z) =
          boolVal ((BitVec.ofNat 8
            (p.domainBytes.getD z.1.val 0).val).getLsbD z.2.val) := by
  obtain ⟨aSeed, haSeed, haEvent, hseed⟩ := V2WalletWireEventSeed.HashPart.extend_seed p
  have hphysical : ∀ z : Fin (physicalUsed events) × Fin 8,
      aSeed (V2WalletWireEventSeed.eventCell
        (V2WalletWireEventCircuit.physicalCell z)) =
        boolVal ((BitVec.ofNat 8
          (p.domainBytes.getD (offset + z.1.val) 0).val).getLsbD z.2.val) := by
    intro z
    rw [haEvent]
    rw [p.physical_packet_bit z, haddr]
  obtain ⟨a, ha, haSeedMap, hdomain⟩ :=
    extend_honest events start n (physicalUsed events) domainCap offset hbound
      (V2WalletWireSharedClose.nativeSchedule events start n)
      p.domainBytes aSeed haSeed hphysical
  exact ⟨a, ha, (by intro z; rw [haSeedMap]; exact hseed z), hdomain⟩

theorem aBound : 496 + physicalUsed V2WalletWireBranches.aGkrEvents ≤ 6512 := by
  rw [V2WalletWireEventCircuit.signed_event_geometry.1]
  decide

theorem hBound : 1040 + physicalUsed V2WalletWireBranches.hGkrEvents ≤ 6800 := by
  rw [V2WalletWireEventCircuit.signed_event_geometry.2.1]
  decide

theorem signed_outer_prefix_caps :
    V2WalletWireOuter.before 16 V2WalletWireSigned.aOuter = 6512 ∧
    V2WalletWireOuter.before 16 V2WalletWireSigned.hOuter = 6800 := by
  decide +kernel

noncomputable def signedACircuit (K : Type) [Field K] :
    QuadraticSystem K
      (Cell V2WalletWireBranches.aGkrEvents 25587 196
        (physicalUsed V2WalletWireBranches.aGkrEvents) 6512) :=
  circuit K V2WalletWireBranches.aGkrEvents 25587 196
    (physicalUsed V2WalletWireBranches.aGkrEvents) 6512 496
    aBound (V2WalletWireSharedClose.nativeSchedule
      V2WalletWireBranches.aGkrEvents 25587 196)

noncomputable def signedHCircuit (K : Type) [Field K] :
    QuadraticSystem K
      (Cell V2WalletWireBranches.hGkrEvents 25581 176
        (physicalUsed V2WalletWireBranches.hGkrEvents) 6800) :=
  circuit K V2WalletWireBranches.hGkrEvents 25581 176
    (physicalUsed V2WalletWireBranches.hGkrEvents) 6800 1040
    hBound (V2WalletWireSharedClose.nativeSchedule
      V2WalletWireBranches.hGkrEvents 25581 176)

theorem aPrior_domainCircuit_exists {K : Type} [Field K]
    (sys : V2WalletWireNativeTranscript.SystemMeta)
    (R : V2SignedOpeningPair.Reductions)
    (x : V2SignedOpeningPair.Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GoldilocksExt2 29 3 17 463 32)
    (h : V2SignedOpeningPair.prior 17 sys CReader.goldilocksExt2
      .A 2 R.A x domain = some boundary) :
    ∃ domainBytes : List GordieHowe.QROM.Byte,
      ∃ a : Cell V2WalletWireBranches.aGkrEvents 25587 196
        (physicalUsed V2WalletWireBranches.aGkrEvents) 6512 → K,
        x.2.domains[0]? = some domainBytes ∧
        (signedACircuit K).Holds a ∧
        (∀ z : Fin 32 × Fin 8,
          a (seedLayer (V2WalletWireEventSeed.seedCell z)) =
            boolVal ((BitVec.ofNat 8 (x.2.seed z.1).val).getLsbD z.2.val)) ∧
        ∀ z : Fin 6512 × Fin 8,
          a (domainCell z) =
            boolVal ((BitVec.ofNat 8
              (domainBytes.getD z.1.val 0).val).getLsbD z.2.val) := by
  let p := V2WalletWireEventPart.aPrior_hashPart (F := K) sys R x domain boundary h
  obtain ⟨a, ha, hs, hd⟩ := HashPart.extend_domain p 6512 496 aBound (by decide)
  exact ⟨p.domainBytes, a, by simpa using p.domain_ok,
    by simpa only [signedACircuit] using ha, hs, hd⟩

theorem hPrior_domainCircuit_exists {K : Type} [Field K]
    (sys : V2WalletWireNativeTranscript.SystemMeta)
    (R : V2SignedOpeningPair.Reductions)
    (x : V2SignedOpeningPair.Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GF2_128 53 11 29 619 32)
    (h : V2SignedOpeningPair.prior 29 sys CReader.gf2_128
      .H 3 R.H x domain = some boundary) :
    ∃ domainBytes : List GordieHowe.QROM.Byte,
      ∃ a : Cell V2WalletWireBranches.hGkrEvents 25581 176
        (physicalUsed V2WalletWireBranches.hGkrEvents) 6800 → K,
        x.2.domains[1]? = some domainBytes ∧
        (signedHCircuit K).Holds a ∧
        (∀ z : Fin 32 × Fin 8,
          a (seedLayer (V2WalletWireEventSeed.seedCell z)) =
            boolVal ((BitVec.ofNat 8 (x.2.seed z.1).val).getLsbD z.2.val)) ∧
        ∀ z : Fin 6800 × Fin 8,
          a (domainCell z) =
            boolVal ((BitVec.ofNat 8
              (domainBytes.getD z.1.val 0).val).getLsbD z.2.val) := by
  let p := V2WalletWireEventPart.hPrior_hashPart (F := K) sys R x domain boundary h
  obtain ⟨a, ha, hs, hd⟩ := HashPart.extend_domain p 6800 1040 hBound (by decide)
  exact ⟨p.domainBytes, a, by simpa using p.domain_ok,
    by simpa only [signedHCircuit] using ha, hs, hd⟩

end GordieHowe.Folding.V2WalletWireEventDomain
