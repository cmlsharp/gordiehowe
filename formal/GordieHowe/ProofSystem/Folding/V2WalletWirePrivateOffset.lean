-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireBlockPorts

@[expose] public section

/-! A fixed quadratic read window from a packet with a private byte start.
The selector is shared by every output bit. Its marker recurrence is the
same characteristic-independent one used for private SHA prefix lengths. -/

namespace GordieHowe.Folding.V2WalletWirePrivateOffset

open GordieHowe.QROM V2SHA256GateCore
open V2WalletWireBlockPorts WalletBlockRouting V2WalletWireSigned
open scoped Classical

abbrev Cell (P W : ℕ) :=
  V2SHA256ActivePad.MarkerCell (P - W) ⊕
    ((Fin P × Fin 8) ⊕ (Fin W × Fin 8))

def markerCell {P W : ℕ}
    (z : V2SHA256ActivePad.MarkerCell (P - W)) : Cell P W := .inl z
def packetCell {P W : ℕ} (z : Fin P × Fin 8) : Cell P W := .inr (.inl z)
def windowCell {P W : ℕ} (z : Fin W × Fin 8) : Cell P W := .inr (.inr z)

def selectedCell {P W : ℕ}
    (_hW : W ≤ P) (offset : Fin (P - W + 1)) : Cell P W :=
  markerCell (V2SHA256ActivePad.stopCell offset)

def packetAddress {P W : ℕ} (hW : W ≤ P)
    (offset : Fin (P - W + 1)) (i : Fin W) : Fin P :=
  ⟨offset.val + i.val, by have := offset.isLt; have := i.isLt; omega⟩

noncomputable def lookupPolynomial (K : Type) [Field K]
    (P W : ℕ) (hW : W ≤ P) (z : Fin W × Fin 8) :
    MvPolynomial (Cell P W) K :=
  ∑ offset : Fin (P - W + 1),
    MvPolynomial.X (selectedCell hW offset) *
      MvPolynomial.X (packetCell (packetAddress hW offset z.1, z.2))

theorem lookupPolynomial_degree (K : Type) [Field K]
    (P W : ℕ) (hW : W ≤ P) (z : Fin W × Fin 8) :
    (lookupPolynomial K P W hW z).totalDegree ≤ 2 := by
  unfold lookupPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro offset _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

noncomputable def lookupLinks (K : Type) [Field K]
    (P W : ℕ) (hW : W ≤ P) : QuadraticSystem K (Cell P W) where
  Eq := Fin W × Fin 8
  polynomial z := MvPolynomial.X (windowCell z) -
    lookupPolynomial K P W hW z
  degree z := (MvPolynomial.totalDegree_sub _ _).trans
    ((max_le_iff).mpr ⟨by simp, lookupPolynomial_degree K P W hW z⟩)

noncomputable def circuit (K : Type) [Field K]
    (P W : ℕ) (hW : W ≤ P) : QuadraticSystem K (Cell P W) :=
  ((V2SHA256ActivePad.markerCircuit K (P - W)).rename markerCell).and
    (lookupLinks K P W hW)

theorem parts {K : Type} [Field K]
    (P W : ℕ) (hW : W ≤ P) (a : Cell P W → K)
    (h : (circuit K P W hW).Holds a) :
    (V2SHA256ActivePad.markerCircuit K (P - W)).Holds
      (a ∘ markerCell) ∧
    (lookupLinks K P W hW).Holds a := by
  obtain ⟨hm, hl⟩ := (QuadraticSystem.holds_and _ _ _).mp h
  exact ⟨(QuadraticSystem.holds_rename _ _ _).mp hm, hl⟩

theorem window_sound {K : Type} [Field K]
    (P W : ℕ) (hW : W ≤ P)
    (offset : Fin (P - W + 1))
    (packet : Fin P → GordieHowe.QROM.Byte)
    (a : Cell P W → K)
    (h : (circuit K P W hW).Holds a)
    (hselector : ∀ s : Fin (P - W + 1),
      a (selectedCell hW s) = boolVal (s = offset))
    (hpacket : ∀ z : Fin P × Fin 8,
      a (packetCell z) =
        boolVal ((BitVec.ofNat 8 (packet z.1).val).getLsbD z.2.val))
    (z : Fin W × Fin 8) :
    a (windowCell z) =
      boolVal ((BitVec.ofNat 8
        (packet (packetAddress hW offset z.1)).val).getLsbD z.2.val) := by
  have heq := (parts P W hW a h).2 z
  simp only [lookupLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    lookupPolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_mul] at heq
  simp only [hselector] at heq
  simp [boolVal] at heq
  exact (sub_eq_zero.mp heq).trans (hpacket (packetAddress hW offset z.1, z.2))

def honest {K : Type} [Field K]
    (P W : ℕ) (hW : W ≤ P)
    (offset : Fin (P - W + 1))
    (packet : Fin P → GordieHowe.QROM.Byte) : Cell P W → K
  | .inl z => V2SHA256ActivePad.honestMarker (P - W) offset.val
      (by have := offset.isLt; omega) z
  | .inr (.inl (i, j)) =>
      boolVal ((BitVec.ofNat 8 (packet i).val).getLsbD j.val)
  | .inr (.inr (i, j)) =>
      boolVal ((BitVec.ofNat 8
        (packet (packetAddress hW offset i)).val).getLsbD j.val)

theorem honest_holds {K : Type} [Field K]
    (P W : ℕ) (hW : W ≤ P)
    (offset : Fin (P - W + 1))
    (packet : Fin P → GordieHowe.QROM.Byte) :
    (circuit K P W hW).Holds (honest P W hW offset packet) := by
  apply (QuadraticSystem.holds_and _ _ _).mpr
  constructor
  · apply (QuadraticSystem.holds_rename _ _ _).mpr
    exact V2SHA256ActivePad.marker_honest (P - W) offset.val
      (by have := offset.isLt; omega)
  · intro z
    simp only [lookupLinks, MvPolynomial.eval_sub, MvPolynomial.eval_X,
      lookupPolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_mul]
    apply sub_eq_zero.mpr
    have hsel (s : Fin (P - W + 1)) :
        honest (K := K) P W hW offset packet (selectedCell hW s) =
          (boolVal (s = offset) : K) := by
      change (boolVal (s.val = offset.val) : K) = boolVal (s = offset)
      simp [Fin.ext_iff]
    simp only [hsel]
    simp [honest, boolVal]
    rfl

theorem native_domain_capacity {B : ℕ}
    (len : Fin B → Fin (2^64))
    (v : Slot len → GordieHowe.QROM.Byte) (j : Fin B)
    (packet : V2WalletWireSystem.Packet 32)
    (hparse : readNativeSignedProof (walletProof len v j) = some packet)
    (i : Fin packet.domains.length) (W : ℕ)
    (hW : W ≤ (packet.domains[i]).length) :
    domainStart packet i + W ≤ (len j).val := by
  have hp := readNativeSignedProof_partition (walletProof len v j) hparse
  have hlen := congrArg List.length hp
  simp only [walletProof_bytes, List.length_ofFn] at hlen
  rw [flatten_split packet.domains i] at hlen
  simp only [List.length_append, List.length_ofFn] at hlen
  dsimp [domainStart]
  omega

/-- The native parser supplies the private selector index for a fixed
window circuit. Every window bit is the exact byte of that parsed section;
the packet and domain lengths enter only the honest assignment. -/
theorem native_domain_honest {K : Type} [Field K]
    {B : ℕ} (len : Fin B → Fin (2^64))
    (v : Slot len → GordieHowe.QROM.Byte) (j : Fin B)
    (packet : V2WalletWireSystem.Packet 32)
    (hparse : readNativeSignedProof (walletProof len v j) = some packet)
    (i : Fin packet.domains.length) (W : ℕ)
    (hW : W ≤ (packet.domains[i]).length) :
    ∃ hcap : W ≤ (len j).val,
      ∃ offset : Fin ((len j).val - W + 1),
        offset.val = domainStart packet i ∧
        (circuit K (len j).val W hcap).Holds
          (honest (len j).val W hcap offset (fun q => v ⟨j,q⟩)) ∧
        ∀ z : Fin W × Fin 8,
          honest (K := K) (len j).val W hcap offset
            (fun q => v ⟨j,q⟩) (windowCell z) =
              boolVal ((BitVec.ofNat 8
                ((packet.domains[i]).getD z.1.val 0).val).getLsbD z.2.val) := by
  have hwindow := native_domain_capacity len v j packet hparse i W hW
  have hcap : W ≤ (len j).val := by omega
  let offset : Fin ((len j).val - W + 1) :=
    ⟨domainStart packet i, by omega⟩
  refine ⟨hcap, offset, rfl, honest_holds (len j).val W hcap offset _, ?_⟩
  intro z
  let zi : Fin (packet.domains[i]).length := ⟨z.1.val, by omega⟩
  obtain ⟨hslot, hbyte⟩ :=
    native_domain_slot len v j packet hparse i zi
  change (boolVal ((BitVec.ofNat 8
    (v ⟨j, packetAddress hcap offset z.1⟩).val).getLsbD z.2.val) : K) = _
  have haddr : packetAddress hcap offset z.1 =
      (⟨domainStart packet i + z.1.val, hslot⟩ : Fin (len j).val) := by
    apply Fin.ext
    rfl
  rw [haddr, hbyte]

end GordieHowe.Folding.V2WalletWirePrivateOffset
