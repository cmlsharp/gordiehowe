-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWirePrivateOffset

@[expose] public section

/-! Shared source ports for a fixed hash replay and a private-offset packet
window. The window is selected once, then all SHA/cSHAKE physical cells use
those same bytes. -/

namespace GordieHowe.Folding.V2WalletWirePhysicalWindow

open V2WalletWireEventSlots
open V2WalletWireBlockPorts WalletBlockRouting
open GordieHowe.SPBCS V2SignedOpeningPair
open scoped Classical

abbrev Cell (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W : ℕ) :=
  V2WalletWireEventDomain.Cell events start n physical domainCap ⊕
    V2WalletWirePrivateOffset.Cell P W

def hashCell {events : List V2WalletWireBranches.Event}
    {start n physical domainCap P W : ℕ}
    (z : V2WalletWireEventDomain.Cell events start n physical domainCap) :
    Cell events start n physical domainCap P W := .inl z

def windowCell {events : List V2WalletWireBranches.Event}
    {start n physical domainCap P W : ℕ}
    (z : V2WalletWirePrivateOffset.Cell P W) :
    Cell events start n physical domainCap P W := .inr z

noncomputable def domainLinks (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W : ℕ)
    (hcap : W ≤ domainCap) :
    QuadraticSystem K (Cell events start n physical domainCap P W) where
  Eq := Fin W × Fin 8
  polynomial z :=
    MvPolynomial.X (hashCell (V2WalletWireEventDomain.domainCell
      (Fin.castLE hcap z.1, z.2))) -
    MvPolynomial.X (windowCell (V2WalletWirePrivateOffset.windowCell z))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def seedLinks (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W : ℕ)
    (hseed : 32 ≤ P) :
    QuadraticSystem K (Cell events start n physical domainCap P W) where
  Eq := Fin 32 × Fin 8
  polynomial z :=
    MvPolynomial.X (hashCell (V2WalletWireEventDomain.seedLayer
      (V2WalletWireEventSeed.seedCell z))) -
    MvPolynomial.X (windowCell (V2WalletWirePrivateOffset.packetCell
      (Fin.castLE hseed z.1, z.2)))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def links (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W : ℕ)
    (hcap : W ≤ domainCap) (hseed : 32 ≤ P) :
    QuadraticSystem K (Cell events start n physical domainCap P W) :=
  (domainLinks K events start n physical domainCap P W hcap).and
    (seedLinks K events start n physical domainCap P W hseed)

noncomputable def circuit (K : Type) [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W : ℕ)
    (hW : W ≤ P) (hcap : W ≤ domainCap) (hseed : 32 ≤ P)
    (hash : QuadraticSystem K
      (V2WalletWireEventDomain.Cell events start n physical domainCap)) :
    QuadraticSystem K (Cell events start n physical domainCap P W) :=
  (((hash.rename hashCell).and
    ((V2WalletWirePrivateOffset.circuit K P W hW).rename windowCell)).and
    (links K events start n physical domainCap P W hcap hseed))

theorem parts {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W : ℕ)
    (hW : W ≤ P) (hcap : W ≤ domainCap) (hseed : 32 ≤ P)
    (hash : QuadraticSystem K
      (V2WalletWireEventDomain.Cell events start n physical domainCap))
    (a : Cell events start n physical domainCap P W → K)
    (h : (circuit K events start n physical domainCap P W hW hcap hseed hash).Holds a) :
    hash.Holds (a ∘ hashCell) ∧
    (V2WalletWirePrivateOffset.circuit K P W hW).Holds (a ∘ windowCell) ∧
    (domainLinks K events start n physical domainCap P W hcap).Holds a ∧
    (seedLinks K events start n physical domainCap P W hseed).Holds a := by
  obtain ⟨hparts, hlinks⟩ := (QuadraticSystem.holds_and _ _ _).mp h
  obtain ⟨hh, hw⟩ := (QuadraticSystem.holds_and _ _ _).mp hparts
  obtain ⟨hd, hs⟩ := (QuadraticSystem.holds_and _ _ _).mp hlinks
  exact ⟨(QuadraticSystem.holds_rename _ _ _).mp hh,
    (QuadraticSystem.holds_rename _ _ _).mp hw, hd, hs⟩

theorem domain_bit {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W : ℕ)
    (hcap : W ≤ domainCap)
    (a : Cell events start n physical domainCap P W → K)
    (h : (domainLinks K events start n physical domainCap P W hcap).Holds a)
    (z : Fin W × Fin 8) :
    a (hashCell (V2WalletWireEventDomain.domainCell
      (Fin.castLE hcap z.1, z.2))) =
      a (windowCell (V2WalletWirePrivateOffset.windowCell z)) := by
  have heq := h z
  simp only [domainLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
  exact sub_eq_zero.mp heq

theorem seed_bit {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W : ℕ)
    (hseed : 32 ≤ P)
    (a : Cell events start n physical domainCap P W → K)
    (h : (seedLinks K events start n physical domainCap P W hseed).Holds a)
    (z : Fin 32 × Fin 8) :
    a (hashCell (V2WalletWireEventDomain.seedLayer
      (V2WalletWireEventSeed.seedCell z))) =
      a (windowCell (V2WalletWirePrivateOffset.packetCell
        (Fin.castLE hseed z.1, z.2))) := by
  have heq := h z
  simp only [seedLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
  exact sub_eq_zero.mp heq

theorem links_honest {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W : ℕ)
    (hcap : W ≤ domainCap) (hseed : 32 ≤ P)
    (aHash : V2WalletWireEventDomain.Cell events start n physical domainCap → K)
    (aWindow : V2WalletWirePrivateOffset.Cell P W → K)
    (hdomain : ∀ z : Fin W × Fin 8,
      aHash (V2WalletWireEventDomain.domainCell
        (Fin.castLE hcap z.1, z.2)) =
        aWindow (V2WalletWirePrivateOffset.windowCell z))
    (hseedEq : ∀ z : Fin 32 × Fin 8,
      aHash (V2WalletWireEventDomain.seedLayer
        (V2WalletWireEventSeed.seedCell z)) =
        aWindow (V2WalletWirePrivateOffset.packetCell
          (Fin.castLE hseed z.1, z.2))) :
    (links K events start n physical domainCap P W hcap hseed).Holds
      (Sum.elim aHash aWindow) := by
  apply (QuadraticSystem.holds_and _ _ _).mpr
  constructor
  · intro z
    simp only [domainLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    exact sub_eq_zero.mpr (hdomain z)
  · intro z
    simp only [seedLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    exact sub_eq_zero.mpr (hseedEq z)

theorem circuit_honest {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W : ℕ)
    (hW : W ≤ P) (hcap : W ≤ domainCap) (hseed : 32 ≤ P)
    (hash : QuadraticSystem K
      (V2WalletWireEventDomain.Cell events start n physical domainCap))
    (aHash : V2WalletWireEventDomain.Cell events start n physical domainCap → K)
    (aWindow : V2WalletWirePrivateOffset.Cell P W → K)
    (hh : hash.Holds aHash)
    (hw : (V2WalletWirePrivateOffset.circuit K P W hW).Holds aWindow)
    (hdomain : ∀ z : Fin W × Fin 8,
      aHash (V2WalletWireEventDomain.domainCell
        (Fin.castLE hcap z.1, z.2)) =
        aWindow (V2WalletWirePrivateOffset.windowCell z))
    (hseedEq : ∀ z : Fin 32 × Fin 8,
      aHash (V2WalletWireEventDomain.seedLayer
        (V2WalletWireEventSeed.seedCell z)) =
        aWindow (V2WalletWirePrivateOffset.packetCell
          (Fin.castLE hseed z.1, z.2))) :
    (circuit K events start n physical domainCap P W hW hcap hseed hash).Holds
      (Sum.elim aHash aWindow) := by
  apply (QuadraticSystem.holds_and _ _ _).mpr
  constructor
  · apply (QuadraticSystem.holds_and _ _ _).mpr
    exact ⟨(QuadraticSystem.holds_rename _ _ _).mpr hh,
      (QuadraticSystem.holds_rename _ _ _).mpr hw⟩
  · exact links_honest events start n physical domainCap P W hcap hseed
      aHash aWindow hdomain hseedEq

theorem HashPart.native_window_honest {K : Type} [Field K]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (v : Slot len → GordieHowe.QROM.Byte) (j : Fin B)
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : V2WalletWireNativeTranscript.SystemMeta}
    {side : V2WalletWireSigned.Domain}
    {events : List V2WalletWireBranches.Event} {start n : ℕ}
    (p : V2WalletWireEventPart.HashPart K packet statement sys side events start n
      (V2WalletWireEventCircuit.circuit K events start n (physicalUsed events)
        (V2WalletWireSharedClose.nativeSchedule events start n)))
    (hparse : V2WalletWireSigned.readNativeSignedProof
      (walletProof len v j) = some packet)
    (domainCap physicalOffset W : ℕ)
    (hbound : physicalOffset + physicalUsed events ≤ domainCap)
    (haddr : physicalOffset = 16 * (if side = .A then 29 else 63) + 32)
    (hcap : W ≤ domainCap) (hseed : 32 ≤ (len j).val)
    (hW : W ≤ p.domainBytes.length) :
    ∃ hpacketW : W ≤ (len j).val,
      ∃ a : Cell events start n (physicalUsed events) domainCap (len j).val W → K,
        (circuit K events start n (physicalUsed events) domainCap
          (len j).val W hpacketW hcap hseed
          (V2WalletWireEventDomain.circuit K events start n
            (physicalUsed events) domainCap physicalOffset hbound
            (V2WalletWireSharedClose.nativeSchedule events start n))).Holds a := by
  obtain ⟨hi, hd⟩ := getElem?_source packet.domains
    (if side = .A then 0 else 1) p.domainBytes p.domain_ok
  let domainIndex : Fin packet.domains.length := ⟨_, hi⟩
  have hd' : packet.domains[domainIndex] = p.domainBytes := by
    simpa only [domainIndex, Fin.getElem_fin] using hd
  have hW' : W ≤ (packet.domains[domainIndex]).length := by
    rw [hd']
    exact hW
  obtain ⟨hpacketW, offset, _, hw, hwindow⟩ :=
    V2WalletWirePrivateOffset.native_domain_honest (K := K)
      len v j packet hparse domainIndex W hW'
  obtain ⟨aHash, hh, hhashSeed, hdomain⟩ :=
    V2WalletWireEventDomain.HashPart.extend_domain p domainCap physicalOffset
      hbound haddr
  let aWindow := V2WalletWirePrivateOffset.honest (K := K)
    (len j).val W hpacketW offset (fun q => v ⟨j,q⟩)
  have hlinkDomain : ∀ z : Fin W × Fin 8,
      aHash (V2WalletWireEventDomain.domainCell
        (Fin.castLE hcap z.1, z.2)) =
        aWindow (V2WalletWirePrivateOffset.windowCell z) := by
    intro z
    rw [hdomain (Fin.castLE hcap z.1, z.2)]
    rw [hd'] at hwindow
    exact (hwindow z).symm
  have hlinkSeed : ∀ z : Fin 32 × Fin 8,
      aHash (V2WalletWireEventDomain.seedLayer
        (V2WalletWireEventSeed.seedCell z)) =
        aWindow (V2WalletWirePrivateOffset.packetCell
          (Fin.castLE hseed z.1, z.2)) := by
    intro z
    obtain ⟨hslot, hbyte⟩ := native_seed_slot len v j packet hparse z.1
    rw [hhashSeed z]
    change (V2SHA256GateCore.boolVal
      ((BitVec.ofNat 8 (packet.seed z.1).val).getLsbD z.2.val) : K) =
      V2SHA256GateCore.boolVal ((BitVec.ofNat 8
        (v ⟨j, Fin.castLE hseed z.1⟩).val).getLsbD z.2.val)
    have hslotEq : (Fin.castLE hseed z.1 : Fin (len j).val) = ⟨z.1.val, hslot⟩ := by
      apply Fin.ext
      rfl
    rw [hslotEq, hbyte]
  refine ⟨hpacketW, Sum.elim aHash aWindow, ?_⟩
  exact circuit_honest events start n (physicalUsed events) domainCap
    (len j).val W hpacketW hcap hseed _ aHash aWindow hh hw
    hlinkDomain hlinkSeed

/-- Arbitrary satisfying assignments bind every hash physical byte to the
selected ordered packet window when the marker and raw packet source ports
are fixed. This is the local soundness step used by the outer packet parser. -/
theorem physical_sound {K : Type} [Field K]
    (events : List V2WalletWireBranches.Event)
    (start n physical domainCap P W physicalOffset : ℕ)
    (hbound : physicalOffset + physical ≤ domainCap)
    (hcover : physicalOffset + physical ≤ W)
    (hW : W ≤ P) (hcap : W ≤ domainCap) (hseed : 32 ≤ P)
    (schedule : Fin n → ℕ)
    (offset : Fin (P - W + 1))
    (packet : Fin P → GordieHowe.QROM.Byte)
    (a : Cell events start n physical domainCap P W → K)
    (h : (circuit K events start n physical domainCap P W hW hcap hseed
      (V2WalletWireEventDomain.circuit K events start n physical domainCap
        physicalOffset hbound schedule)).Holds a)
    (hselector : ∀ s : Fin (P - W + 1),
      a (windowCell (V2WalletWirePrivateOffset.selectedCell hW s)) =
        V2SHA256GateCore.boolVal (s = offset))
    (hpacket : ∀ z : Fin P × Fin 8,
      a (windowCell (V2WalletWirePrivateOffset.packetCell z)) =
        V2SHA256GateCore.boolVal ((BitVec.ofNat 8
          (packet z.1).val).getLsbD z.2.val))
    (z : Fin physical × Fin 8) :
    a (hashCell (V2WalletWireEventDomain.physicalPort z)) =
      V2SHA256GateCore.boolVal ((BitVec.ofNat 8
        (packet (V2WalletWirePrivateOffset.packetAddress hW offset
          ⟨physicalOffset + z.1.val, by have := z.1.isLt; omega⟩)).val).getLsbD z.2.val) := by
  obtain ⟨hhash, hwindow, hdlink, _⟩ :=
    parts events start n physical domainCap P W hW hcap hseed _ a h
  obtain ⟨_, hphysical⟩ :=
    V2WalletWireEventDomain.parts events start n physical domainCap
      physicalOffset hbound schedule (a ∘ hashCell) hhash
  let wi : Fin W := ⟨physicalOffset + z.1.val, by have := z.1.isLt; omega⟩
  have hp := V2WalletWireEventDomain.physical_bit events start n physical
    domainCap physicalOffset hbound (a ∘ hashCell) hphysical z
  have hd := domain_bit events start n physical domainCap P W hcap a hdlink
    (wi, z.2)
  have hw := V2WalletWirePrivateOffset.window_sound P W hW offset packet
    (a ∘ windowCell) hwindow hselector hpacket (wi, z.2)
  calc
    a (hashCell (V2WalletWireEventDomain.physicalPort z)) =
        a (hashCell (V2WalletWireEventDomain.domainPort
          physicalOffset hbound z)) := hp
    _ = a (hashCell (V2WalletWireEventDomain.domainCell
          (Fin.castLE hcap wi, z.2))) := by congr 1
    _ = a (windowCell (V2WalletWirePrivateOffset.windowCell (wi, z.2))) := hd
    _ = _ := hw

theorem aGkr_domain_min {K : Type} [Field K]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : V2WalletWireNativeTranscript.SystemMeta}
    (p : V2WalletWireEventPart.AHashPart K packet statement sys) :
    6480 ≤ p.domainBytes.length := by
  have hphys := p.physical_count
  rw [p.physical_packet_slice, List.length_take, List.length_drop] at hphys
  have hnum := V2WalletWireEventCircuit.signed_event_geometry.1
  rw [hnum] at hphys
  simp only [↓reduceIte] at hphys
  norm_num at hphys
  omega

theorem hGkr_domain_min {K : Type} [Field K]
    {packet : V2WalletWireSystem.Packet 32} {statement : ByteArray}
    {sys : V2WalletWireNativeTranscript.SystemMeta}
    (p : V2WalletWireEventPart.HHashPart K packet statement sys) :
    6400 ≤ p.domainBytes.length := by
  have hphys := p.physical_count
  rw [p.physical_packet_slice, List.length_take, List.length_drop] at hphys
  have hnum := V2WalletWireEventCircuit.signed_event_geometry.2.1
  rw [hnum] at hphys
  norm_num at hphys
  omega

noncomputable def signedACircuit (K : Type) [Field K]
    (P : ℕ) (hP : 6480 ≤ P) :
    QuadraticSystem K
      (Cell V2WalletWireBranches.aGkrEvents 25587 196
        (physicalUsed V2WalletWireBranches.aGkrEvents) 6512 P 6480) :=
  circuit K V2WalletWireBranches.aGkrEvents 25587 196
    (physicalUsed V2WalletWireBranches.aGkrEvents) 6512 P 6480
    hP (by decide) (by omega) (V2WalletWireEventDomain.signedACircuit K)

noncomputable def signedHCircuit (K : Type) [Field K]
    (P : ℕ) (hP : 6400 ≤ P) :
    QuadraticSystem K
      (Cell V2WalletWireBranches.hGkrEvents 25581 176
        (physicalUsed V2WalletWireBranches.hGkrEvents) 6800 P 6400) :=
  circuit K V2WalletWireBranches.hGkrEvents 25581 176
    (physicalUsed V2WalletWireBranches.hGkrEvents) 6800 P 6400
    hP (by decide) (by omega) (V2WalletWireEventDomain.signedHCircuit K)

theorem aPrior_windowCircuit_exists {K : Type} [Field K]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (v : Slot len → GordieHowe.QROM.Byte) (j : Fin B)
    (sys : V2WalletWireNativeTranscript.SystemMeta) (R : Reductions)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GoldilocksExt2 29 3 17 463 32)
    (hprior : prior 17 sys CReader.goldilocksExt2
      .A 2 R.A x domain = some boundary)
    (hparse : V2WalletWireSigned.readNativeSignedProof
      (walletProof len v j) = some x.2) :
    ∃ hP : 6480 ≤ (len j).val,
      ∃ a : Cell V2WalletWireBranches.aGkrEvents 25587 196
        (physicalUsed V2WalletWireBranches.aGkrEvents) 6512 (len j).val 6480 → K,
        (signedACircuit K (len j).val hP).Holds a := by
  let p := V2WalletWireEventPart.aPrior_hashPart (F := K)
    sys R x domain boundary hprior
  have hseed : 32 ≤ (len j).val := by
    obtain ⟨hi,_⟩ := native_seed_slot len v j x.2 hparse (⟨31, by decide⟩ : Fin 32)
    change 31 < (len j).val at hi
    omega
  obtain ⟨hP, a, ha⟩ := HashPart.native_window_honest len v j p hparse
    6512 496 6480 V2WalletWireEventDomain.aBound
    (by decide) (by decide) hseed (aGkr_domain_min p)
  exact ⟨hP, a, by simpa only [signedACircuit,
    V2WalletWireEventDomain.signedACircuit] using ha⟩

theorem hPrior_windowCircuit_exists {K : Type} [Field K]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (v : Slot len → GordieHowe.QROM.Byte) (j : Fin B)
    (sys : V2WalletWireNativeTranscript.SystemMeta) (R : Reductions)
    (x : Context) (domain : ByteArray)
    (boundary : V2OpeningReplay.Boundary GF2_128 53 11 29 619 32)
    (hprior : prior 29 sys CReader.gf2_128
      .H 3 R.H x domain = some boundary)
    (hparse : V2WalletWireSigned.readNativeSignedProof
      (walletProof len v j) = some x.2) :
    ∃ hP : 6400 ≤ (len j).val,
      ∃ a : Cell V2WalletWireBranches.hGkrEvents 25581 176
        (physicalUsed V2WalletWireBranches.hGkrEvents) 6800 (len j).val 6400 → K,
        (signedHCircuit K (len j).val hP).Holds a := by
  let p := V2WalletWireEventPart.hPrior_hashPart (F := K)
    sys R x domain boundary hprior
  have hseed : 32 ≤ (len j).val := by
    obtain ⟨hi,_⟩ := native_seed_slot len v j x.2 hparse (⟨31, by decide⟩ : Fin 32)
    change 31 < (len j).val at hi
    omega
  obtain ⟨hP, a, ha⟩ := HashPart.native_window_honest len v j p hparse
    6800 1040 6400 V2WalletWireEventDomain.hBound
    (by decide) (by decide) hseed (hGkr_domain_min p)
  exact ⟨hP, a, by simpa only [signedHCircuit,
    V2WalletWireEventDomain.signedHCircuit] using ha⟩

end GordieHowe.Folding.V2WalletWirePhysicalWindow
