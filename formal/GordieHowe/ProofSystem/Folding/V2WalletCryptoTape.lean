-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletCryptoIncremental

@[expose] public section

/-! Public-length wallet transcript slots and SHA close padding. -/

namespace GordieHowe.Folding.V2WalletCryptoTape

open GordieHowe.QROM V2WalletHash V2SHA256GateCore
open scoped Classical

def message {S L : ℕ} (tape : Fin S → Byte) (address : Fin L → Fin S) :
    List Byte := List.ofFn (tape ∘ address)

def zeroPad (L : ℕ) : List Byte := SHA256.pad (List.replicate L 0)

theorem pad_length {S L : ℕ} (tape : Fin S → Byte) (address : Fin L → Fin S) :
    (SHA256.pad (message tape address)).length = (zeroPad L).length := by
  simp [SHA256.pad, zeroPad, message]

theorem pad_suffix {S L : ℕ} (tape : Fin S → Byte) (address : Fin L → Fin S)
    (j : ℕ) (hj : j < (SHA256.pad (message tape address)).length)
    (hL : L ≤ j) :
    (SHA256.pad (message tape address))[j] =
      (zeroPad L)[j]'(by rw [← pad_length tape address]; exact hj) := by
  let tail : List Byte :=
    [(128 : Byte)] ++ List.replicate ((119 - L % 64) % 64) (0 : Byte) ++
      (List.finRange 8).map (fun i => Fin.ofNat 256 ((8 * L) >>> (8 * (7-i.val))))
  have hmsg : SHA256.pad (message tape address) = message tape address ++ tail := by
    simp [SHA256.pad, tail, message]
  have hzero : zeroPad L = List.replicate L 0 ++ tail := by
    simp [zeroPad, SHA256.pad, tail]
  have hlen : (message tape address).length = L := by simp [message]
  calc
    (SHA256.pad (message tape address))[j] =
        (SHA256.pad (message tape address)).getD j 0 :=
      (List.getD_eq_getElem (SHA256.pad (message tape address)) (0 : Byte) hj).symm
    _ = tail.getD (j - L) 0 := by
      have hLmsg : (message tape address).length ≤ j := by simpa [hlen] using hL
      rw [hmsg, List.getD_append_right _ _ _ _ hLmsg, hlen]
    _ = (zeroPad L).getD j 0 := by
      have hLzero : (List.replicate L (0 : Byte)).length ≤ j := by simpa using hL
      rw [hzero, List.getD_append_right _ _ _ _ hLzero]
      simp
    _ = (zeroPad L)[j]'(by rw [← pad_length tape address]; exact hj) :=
      List.getD_eq_getElem (zeroPad L) (0 : Byte) _

theorem pad_prefix {S L : ℕ} (tape : Fin S → Byte) (address : Fin L → Fin S)
    (j : Fin L) :
    (SHA256.pad (message tape address))[j.val]'(by
      simp [SHA256.pad, message]; omega) = tape (address j) := by
  simp [SHA256.pad, message, List.getElem_append]

/-- The SHA close-byte template is determined by the public transcript length.
Only positions before `L` read private tape cells. -/
def templateByte {S L : ℕ} (tape : Fin S → Byte)
    (address : Fin L → Fin S) (k : ℕ) : Byte :=
  if h : k < L then tape (address ⟨k, h⟩) else (zeroPad L).getD k 0

theorem templateByte_native {S L : ℕ} (tape : Fin S → Byte)
    (address : Fin L → Fin S) (k : ℕ)
    (hk : k < (SHA256.pad (message tape address)).length) :
    templateByte tape address k =
      (SHA256.pad (message tape address))[k] := by
  by_cases hL : k < L
  · simp only [templateByte, dif_pos hL]
    exact (pad_prefix tape address ⟨k, hL⟩).symm
  · simp only [templateByte, dif_neg hL]
    rw [List.getD_eq_getElem (zeroPad L) (0 : Byte)
      (by rw [← pad_length tape address]; exact hk)]
    exact (pad_suffix tape address k hk (by omega)).symm

def remaining (L q : ℕ) : ℕ := (zeroPad L).length / 64 - q

theorem remaining_native {S L : ℕ} (tape : Fin S → Byte)
    (address : Fin L → Fin S) (q : ℕ) :
    remaining L q = (SHA256.pad (message tape address)).toArray.size / 64 - q := by
  simp [remaining, pad_length tape address]

abbrev Cell (S L q m : ℕ) :=
  V2WalletCryptoIncremental.Cell (remaining L q) m ⊕ (Fin S × Fin 8)

def innerCell {S L q m : ℕ}
    (z : V2WalletCryptoIncremental.Cell (remaining L q) m) : Cell S L q m := .inl z
def tapeCell {S L q m : ℕ} (z : Fin S × Fin 8) : Cell S L q m := .inr z

noncomputable def shaByteCell {S L q m : ℕ}
    (b : Fin (remaining L q)) (off : Fin 64) (j : Fin 8) : Cell S L q m :=
  innerCell (V2WalletCryptoIncremental.shaSourceCell (.inr (b, off, j)))

noncomputable def seedCell {S L q m : ℕ}
    (i : Fin 32) (j : Fin 8) : Cell S L q m :=
  innerCell (V2WalletCryptoIncremental.seedCell (i, j))

noncomputable def outputCell {S L q m : ℕ}
    (i : Fin m) (j : Fin 8) : Cell S L q m :=
  innerCell (V2WalletCryptoIncremental.xofOutputCell i j)

def byteIndex (q : ℕ) (b : ℕ) (off : ℕ) : ℕ := 64 * (q + b) + off

/-- Every SHA suffix bit is wired either to a selected physical transcript
byte cell or to the exact public SHA padding byte for that length. -/
noncomputable def shaTapeLink (K : Type) [Field K] (S L q m : ℕ)
    (address : Fin L → Fin S) : QuadraticSystem K (Cell S L q m) where
  Eq := Fin (remaining L q) × Fin 64 × Fin 8
  polynomial z :=
    let k := byteIndex q z.1.val z.2.1.val
    if h : k < L then
      MvPolynomial.X (shaByteCell z.1 z.2.1 z.2.2) -
        MvPolynomial.X (tapeCell (address ⟨k, h⟩, z.2.2))
    else
      MvPolynomial.X (shaByteCell z.1 z.2.1 z.2.2) -
        MvPolynomial.C (boolVal
          ((BitVec.ofNat 8 ((zeroPad L).getD k 0).val).getLsbD z.2.2.val))
  degree z := by
    dsimp
    split_ifs <;> exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- The cSHAKE salt shares the packet's committed physical seed bytes. -/
noncomputable def seedTapeLink (K : Type) [Field K] (S L q m : ℕ)
    (seedAddress : Fin 32 → Fin S) : QuadraticSystem K (Cell S L q m) where
  Eq := Fin 32 × Fin 8
  polynomial z := MvPolynomial.X (seedCell z.1 z.2) -
    MvPolynomial.X (tapeCell (seedAddress z.1, z.2))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- A single finite quadratic system whose source addressing and shape are
public. The selected transcript and seed bytes are private committed cells. -/
noncomputable def circuit (K : Type) [Field K] (S L q m : ℕ)
    (address : Fin L → Fin S) (seedAddress : Fin 32 → Fin S) :
    QuadraticSystem K (Cell S L q m) :=
  (((V2WalletCryptoIncremental.circuit K (remaining L q) m).rename innerCell).and
    (shaTapeLink K S L q m address)).and
    (seedTapeLink K S L q m seedAddress)

theorem parts {K : Type} [Field K] (S L q m : ℕ)
    (address : Fin L → Fin S) (seedAddress : Fin 32 → Fin S)
    (a : Cell S L q m → K)
    (h : (circuit K S L q m address seedAddress).Holds a) :
    ((V2WalletCryptoIncremental.circuit K (remaining L q) m).Holds
      (a ∘ innerCell) ∧
      (shaTapeLink K S L q m address).Holds a) ∧
      (seedTapeLink K S L q m seedAddress).Holds a := by
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using h

theorem link_count (L q m : ℕ) :
    Fintype.card (Fin (remaining L q) × Fin 64 × Fin 8) +
      Fintype.card (Fin 32 × Fin 8) =
      512 * remaining L q + 256 := by simp; omega

/-- Satisfying tape links extract the native XOF on the byte sequence selected
by public transcript addresses, using a reusable SHA midstate. -/
theorem sound_bit {K : Type} [Field K]
    (S L q m : ℕ) (address : Fin L → Fin S)
    (seedAddress : Fin 32 → Fin S) (tape : Fin S → Byte)
    (hq : q ≤ (zeroPad L).length / 64)
    (a : Cell S L q m → K)
    (h : (circuit K S L q m address seedAddress).Holds a)
    (hslot : ∀ z : Fin S × Fin 8,
      a (tapeCell z) =
        boolVal ((BitVec.ofNat 8 (tape z.1).val).getLsbD z.2.val))
    (hmid : ∀ w : Fin 8, ∀ j : Fin 32,
      inputBits (((a ∘ innerCell) ∘ V2WalletCryptoIncremental.shaCell) ∘
        V2FiniteGateDAG.embed (V2SHA256Continuation.roots (remaining L q)))
        (.inl (w, j)) =
      (V2SHA256RoundGates.stateWord
        (V2SHA256Midstate.prefixState
          (SHA256.pad (message tape address)).toArray q) w).toBitVec.getLsbD j.val)
    (i : Fin m) (j : Fin 8) :
    a (outputCell i j) =
      boolVal ((BitVec.ofNat 8
        (fsXof (m := m) (SHA256.digest (message tape address))
          (tape ∘ seedAddress) i).val).getLsbD j.val) := by
  let msg := message tape address
  have hp := parts S L q m address seedAddress a h
  have hq' : q ≤ (SHA256.pad msg).toArray.size / 64 := by
    have hlen : (SHA256.pad msg).toArray.size = (zeroPad L).length := by
      simpa only [msg, List.size_toArray] using pad_length tape address
    rw [hlen]
    exact hq
  have htotal : q + remaining L q = (zeroPad L).length / 64 := by
    dsimp [remaining]
    omega
  have hmultiple : (zeroPad L).length % 64 = 0 := by
    exact SHA256.pad_multiple (List.replicate L 0)
  have hlength : (SHA256.pad msg).length = (zeroPad L).length := by
    exact pad_length tape address
  have hbound (b : Fin (remaining L q)) (off : Fin 64) :
      64 * (q + b.val) + off.val < (SHA256.pad msg).toArray.size := by
    have hb := b.isLt
    have ho := off.isLt
    simp only [List.size_toArray]
    omega
  have hbytes : ∀ b : Fin (remaining L q), ∀ off : Fin 64, ∀ t : Fin 8,
      inputBits (((a ∘ innerCell) ∘ V2WalletCryptoIncremental.shaCell) ∘
        V2FiniteGateDAG.embed (V2SHA256Continuation.roots (remaining L q)))
        (.inr (b, off, t)) =
      (BitVec.ofNat 8
        ((SHA256.pad msg).toArray[64 * (q + b.val) + off.val]'(hbound b off)).val).getLsbD t.val := by
    intro b off t
    let k := byteIndex q b.val off.val
    have hk : k < (SHA256.pad msg).length := by
      simpa only [k, byteIndex, List.size_toArray] using hbound b off
    have heq := hp.1.2 (b, off, t)
    have hfield : a (shaByteCell b off t) =
        boolVal ((BitVec.ofNat 8 (templateByte tape address k).val).getLsbD t.val) := by
      by_cases hL : k < L
      · have hL' : byteIndex q b.val off.val < L := hL
        simp only [shaTapeLink, dif_pos hL',
          MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
        exact (sub_eq_zero.mp heq).trans (by
          simpa only [templateByte, dif_pos hL] using hslot (address ⟨k, hL⟩, t))
      · have hL' : ¬ byteIndex q b.val off.val < L := hL
        simp only [shaTapeLink, dif_neg hL',
          MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at heq
        simpa only [templateByte, dif_neg hL] using sub_eq_zero.mp heq
    have hnative := templateByte_native tape address k hk
    rw [hnative] at hfield
    have hfield' : a (shaByteCell b off t) =
        boolVal ((BitVec.ofNat 8
          ((SHA256.pad msg).toArray[64 * (q + b.val) + off.val]'(by
            simpa only [k, byteIndex, List.size_toArray] using hk)).val).getLsbD t.val) := by
      simpa only [msg, k, byteIndex, List.getElem_toArray] using hfield
    change decide (a (shaByteCell b off t) = 1) = _
    cases bit : (BitVec.ofNat 8
      ((SHA256.pad msg).toArray[64 * (q + b.val) + off.val]'(by
        simpa only [k, byteIndex, List.size_toArray] using hk)).val).getLsbD t.val <;>
      simp only [BitVec.getLsbD] at bit <;>
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show ((SHA256.pad msg).toArray[64 * (q + b.val) + off.val]'(hbound b off)).val < 2 ^ 8 by
          exact Fin.isLt _)] at bit <;>
      simp only [List.getElem_toArray] at bit <;>
      simp [boolVal, bit] at hfield' ⊢ <;>
      simp [hfield']
  have hseed : ∀ z : V2WalletCryptoIncremental.SeedCell,
      (a ∘ innerCell) (V2WalletCryptoIncremental.seedCell z) =
        boolVal ((BitVec.ofNat 8 ((tape ∘ seedAddress) z.1).val).getLsbD z.2.val) := by
    intro ⟨s, t⟩
    have hs := hp.2 (s, t)
    simp only [seedTapeLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at hs
    exact (sub_eq_zero.mp hs).trans (hslot (seedAddress s, t))
  have hfull := V2WalletCryptoIncremental.sound_bit_shape msg (tape ∘ seedAddress)
    q m (remaining L q) (remaining_native tape address q) hq' (a ∘ innerCell)
    hp.1.1 hmid hbytes
    hseed i j
  simpa only [outputCell, Function.comp_apply, msg] using hfull

end GordieHowe.Folding.V2WalletCryptoTape
