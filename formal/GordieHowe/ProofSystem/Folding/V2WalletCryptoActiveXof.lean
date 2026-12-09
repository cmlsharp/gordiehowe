-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletCryptoActivePacket
public import GordieHowe.ProofSystem.Folding.V2CSHAKEAbsorb
public import GordieHowe.ProofSystem.Folding.V2WalletCryptoPacket

@[expose] public section

/-! Fixed-capacity private-length SHA close followed by native wallet cSHAKE. -/

namespace GordieHowe.Folding.V2WalletCryptoActiveXof

open GordieHowe.QROM V2WalletHash V2SHA256GateCore
open scoped Classical

abbrev XofCell (m : ℕ) := Option (V2FiniteGateDAG.Cell (V2CSHAKEFixed.roots m))
abbrev Cell (S C m : ℕ) := V2WalletCryptoActivePacket.Cell S C ⊕ XofCell m

def shaCell {S C m : ℕ} (z : V2WalletCryptoActivePacket.Cell S C) : Cell S C m :=
  .inl z
def xofCell {S C m : ℕ} (z : XofCell m) : Cell S C m := .inr z

noncomputable def xofSourceCell {S C m : ℕ}
    (z : V2CSHAKEFixed.Source) : Cell S C m :=
  xofCell (V2FiniteGateDAG.embed (V2CSHAKEFixed.roots m) (.input z))

noncomputable def xofOutputCell {S C m : ℕ}
    (i : Fin m) (j : Fin 8) : Cell S C m :=
  xofCell (V2FiniteGateDAG.embed (V2CSHAKEFixed.roots m)
    (V2CSHAKEFixed.outputGate i j))

noncomputable def keyLink (K : Type) [Field K] (S C m : ℕ) :
    QuadraticSystem K (Cell S C m) where
  Eq := Fin 32 × Fin 8
  polynomial z := MvPolynomial.X
    (xofSourceCell (⟨z.1.val, by omega⟩, z.2)) -
    MvPolynomial.X (shaCell (V2WalletCryptoActivePacket.digestCell z.1 z.2))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def seedLink (K : Type) [Field K] (S C m : ℕ)
    (seedAddress : Fin 32 → Fin S) : QuadraticSystem K (Cell S C m) where
  Eq := Fin 32 × Fin 8
  polynomial z := MvPolynomial.X
    (xofSourceCell (⟨32 + z.1.val, by omega⟩, z.2)) -
    MvPolynomial.X
      (shaCell (V2WalletCryptoActivePacket.tapeCell (seedAddress z.1, z.2)))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- The fixed system depends on public capacity, XOF output count, and
physical slot maps. Transcript bytes, seed bytes, and active length remain
private committed cells. -/
noncomputable def circuit (K : Type) [Field K] (S C m : ℕ)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S) :
    QuadraticSystem K (Cell S C m) :=
  (((V2WalletCryptoActivePacket.circuit K S C address).rename shaCell).and
    ((V2CSHAKEFixed.circuit K m).rename xofCell)).and
    (keyLink K S C m) |>.and (seedLink K S C m seedAddress)

theorem parts {K : Type} [Field K] (S C m : ℕ)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (a : Cell S C m → K)
    (h : (circuit K S C m address seedAddress).Holds a) :
    (((V2WalletCryptoActivePacket.circuit K S C address).Holds (a ∘ shaCell) ∧
      (V2CSHAKEFixed.circuit K m).Holds (a ∘ xofCell)) ∧
      (keyLink K S C m).Holds a) ∧
      (seedLink K S C m seedAddress).Holds a := by
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using h

theorem sound_bit {K : Type} [Field K]
    (S C L m : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (packet : Fin S → Byte)
    (a : Cell S C m → K)
    (h : (circuit K S C m address seedAddress).Holds a)
    (hslot : ∀ z : Fin S × Fin 8,
      a (shaCell (V2WalletCryptoActivePacket.tapeCell z)) =
        boolVal ((BitVec.ofNat 8 (packet z.1).val).getLsbD z.2.val))
    (hlength : ∀ z : Fin (C + 1),
      a (shaCell (V2WalletCryptoActivePacket.lengthCell z)) =
        boolVal (z.val = L))
    (i : Fin m) (j : Fin 8) :
    a (xofOutputCell i j) =
      boolVal ((BitVec.ofNat 8
        (fsXof (m := m)
          (SHA256.digest (V2SHA256ActivePad.selectedMessage C L hL
            (packet ∘ address))) (packet ∘ seedAddress) i).val).getLsbD j.val) := by
  let msg := V2SHA256ActivePad.selectedMessage C L hL (packet ∘ address)
  let key := SHA256.digest msg
  let seed : FiatShamirSalt 32 := packet ∘ seedAddress
  have hp := parts S C m address seedAddress a h
  have hkey (k : Fin 32) (t : Fin 8) :
      a (xofSourceCell (⟨k.val, by omega⟩, t)) =
        boolVal ((BitVec.ofNat 8 (key k).val).getLsbD t.val) := by
    have heq := hp.1.2 (k, t)
    simp only [keyLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
    exact (sub_eq_zero.mp heq).trans
      (V2WalletCryptoActivePacket.sound_digest_bit S C L hL address packet
        (a ∘ shaCell) hp.1.1.1 hslot hlength k t)
  have hseed (k : Fin 32) (t : Fin 8) :
      a (xofSourceCell (⟨32 + k.val, by omega⟩, t)) =
        boolVal ((BitVec.ofNat 8 (seed k).val).getLsbD t.val) := by
    have heq := hp.2 (k, t)
    simp only [seedLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
    exact (sub_eq_zero.mp heq).trans (hslot (seedAddress k, t))
  have hsource :
      inputBits ((a ∘ xofCell) ∘ V2FiniteGateDAG.embed (V2CSHAKEFixed.roots m)) =
        V2CSHAKEFixed.walletSourceBits key seed := by
    funext z
    obtain ⟨k, t⟩ := z
    change decide (a (xofSourceCell (k, t)) = 1) = _
    by_cases hk : k.val < 32
    · let v : Fin 32 := ⟨k.val, hk⟩
      have heq : (⟨v.val, by omega⟩ : Fin 64) = k := Fin.ext rfl
      rw [← heq, hkey v t, V2WalletCryptoPacket.walletSourceBits_key]
      cases (BitVec.ofNat 8 (key v).val).getLsbD t.val <;>
        simp [boolVal]
    · let v : Fin 32 := ⟨k.val - 32, by have := k.isLt; omega⟩
      have heq : (⟨32 + v.val, by omega⟩ : Fin 64) = k := Fin.ext (by
        dsimp [v]; omega)
      rw [← heq, hseed v t, V2WalletCryptoPacket.walletSourceBits_salt]
      cases (BitVec.ofNat 8 (seed v).val).getLsbD t.val <;>
        simp [boolVal]
  exact V2CSHAKEAbsorb.sound_fsXof key seed (a ∘ xofCell)
    hp.1.1.2 hsource i j

noncomputable def honest {K : Type} [Field K]
    (S C L m : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (packet : Fin S → Byte) : Cell S C m → K
  | .inl z => V2WalletCryptoActivePacket.honest S C L hL address packet z
  | .inr z => V2FiniteGateDAG.honest (V2CSHAKEFixed.roots m)
      (V2CSHAKEFixed.walletSourceBits
        (SHA256.digest (V2SHA256ActivePad.selectedMessage C L hL
          (packet ∘ address))) (packet ∘ seedAddress)) z

theorem honest_holds {K : Type} [Field K]
    (S C L m : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (packet : Fin S → Byte) :
    (circuit K S C m address seedAddress).Holds
      (honest S C L m hL address seedAddress packet) := by
  let a : Cell S C m → K := honest S C L m hL address seedAddress packet
  let msg := V2SHA256ActivePad.selectedMessage C L hL (packet ∘ address)
  let key := SHA256.digest msg
  let seed : FiatShamirSalt 32 := packet ∘ seedAddress
  have hc : (V2WalletCryptoActivePacket.circuit K S C address).Holds
      (a ∘ shaCell) := V2WalletCryptoActivePacket.honest_holds S C L hL address packet
  have hx : (V2CSHAKEFixed.circuit K m).Holds (a ∘ xofCell) :=
    V2CSHAKEFixed.wallet_honest_holds m key seed
  have hslot : ∀ z : Fin S × Fin 8,
      (a ∘ shaCell) (V2WalletCryptoActivePacket.tapeCell z) =
        boolVal ((BitVec.ofNat 8 (packet z.1).val).getLsbD z.2.val) := by
    intro z
    rfl
  have hlength : ∀ z : Fin (C + 1),
      (a ∘ shaCell) (V2WalletCryptoActivePacket.lengthCell z) =
        boolVal (z.val = L) := by
    intro z
    rfl
  have hk : (keyLink K S C m).Holds a := by
    intro ⟨i, j⟩
    simp only [keyLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hleft : a (xofSourceCell (⟨i.val, by omega⟩, j)) =
        boolVal ((BitVec.ofNat 8 (key i).val).getLsbD j.val) := by
      simp only [xofSourceCell, xofCell, a, honest]
      rw [V2FiniteGateDAG.honest_embed _ _ _
        (V2FiniteGateDAG.input_mem _ _)]
      simp only [V2SHA256GateCore.honest, Gate.eval]
      rw [V2WalletCryptoPacket.walletSourceBits_key]
    have hright := V2WalletCryptoActivePacket.sound_digest_bit S C L hL
      address packet (a ∘ shaCell) hc hslot hlength i j
    exact hleft.trans hright.symm
  have hs : (seedLink K S C m seedAddress).Holds a := by
    intro ⟨i, j⟩
    simp only [seedLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hleft : a (xofSourceCell (⟨32 + i.val, by omega⟩, j)) =
        boolVal ((BitVec.ofNat 8 (seed i).val).getLsbD j.val) := by
      simp only [xofSourceCell, xofCell, a, honest]
      rw [V2FiniteGateDAG.honest_embed _ _ _
        (V2FiniteGateDAG.input_mem _ _)]
      simp only [V2SHA256GateCore.honest, Gate.eval]
      rw [V2WalletCryptoPacket.walletSourceBits_salt]
    exact hleft
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using
      (show (((V2WalletCryptoActivePacket.circuit K S C address).Holds
        (a ∘ shaCell) ∧
        (V2CSHAKEFixed.circuit K m).Holds (a ∘ xofCell)) ∧
        (keyLink K S C m).Holds a) ∧
        (seedLink K S C m seedAddress).Holds a from
          ⟨⟨⟨hc, hx⟩, hk⟩, hs⟩)

end GordieHowe.Folding.V2WalletCryptoActiveXof
