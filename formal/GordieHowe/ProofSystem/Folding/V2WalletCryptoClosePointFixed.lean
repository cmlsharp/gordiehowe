-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletCryptoActiveXof

@[expose] public section

/-! Fixed-shape native 41-byte `BasicTranscript::close_point` output. -/

namespace GordieHowe.Folding.V2WalletCryptoClosePointFixed

open GordieHowe.QROM GordieHowe.SPBCS.Enc V2WalletHash
open V2SHA256GateCore V2WalletWireNativeTranscript
open scoped Classical

abbrev Cell (S C : ℕ) :=
  V2WalletCryptoActiveXof.Cell S C 32 ⊕ (Fin 41 × Fin 8)

def coreCell {S C : ℕ}
    (z : V2WalletCryptoActiveXof.Cell S C 32) : Cell S C := .inl z
def writeCell {S C : ℕ} (z : Fin 41 × Fin 8) : Cell S C := .inr z

def header : List Byte := tagAbsorb :: le64 32

theorem header_length : header.length = 9 := by simp [header]

def headerByte (i : Fin 9) : Byte := header[i.val]'(by rw [header_length]; exact i.isLt)

noncomputable def writeLinks (K : Type) [Field K] (S C : ℕ) :
    QuadraticSystem K (Cell S C) where
  Eq := Fin 41 × Fin 8
  polynomial z :=
    if hi : z.1.val < 9 then
      MvPolynomial.X (writeCell z) -
        MvPolynomial.C (boolVal
          ((BitVec.ofNat 8 (headerByte ⟨z.1.val, hi⟩).val).getLsbD z.2.val))
    else
      MvPolynomial.X (writeCell z) -
        MvPolynomial.X (coreCell
          (V2WalletCryptoActiveXof.xofOutputCell
            ⟨z.1.val - 9, by have := z.1.isLt; omega⟩ z.2))
  degree z := by
    split_ifs <;> exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- The hash and its physical typed transcript write share one finite
quadratic system. Its shape depends only on public capacities and addresses. -/
noncomputable def circuit (K : Type) [Field K] (S C : ℕ)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S) :
    QuadraticSystem K (Cell S C) :=
  ((V2WalletCryptoActiveXof.circuit K S C 32 address seedAddress).rename
    coreCell).and (writeLinks K S C)

theorem parts {K : Type} [Field K] (S C : ℕ)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (a : Cell S C → K) (h : (circuit K S C address seedAddress).Holds a) :
    (V2WalletCryptoActiveXof.circuit K S C 32 address seedAddress).Holds
      (a ∘ coreCell) ∧ (writeLinks K S C).Holds a := by
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using h

theorem write_bit {K : Type} [Field K] (S C : ℕ)
    (a : Cell S C → K) (h : (writeLinks K S C).Holds a)
    (i : Fin 41) (j : Fin 8) :
    a (writeCell (i, j)) =
      if hi : i.val < 9 then
        boolVal ((BitVec.ofNat 8 (headerByte ⟨i.val, hi⟩).val).getLsbD j.val)
      else a (coreCell (V2WalletCryptoActiveXof.xofOutputCell
        ⟨i.val - 9, by have := i.isLt; omega⟩ j)) := by
  change ∀ z : Fin 41 × Fin 8,
    MvPolynomial.eval a ((writeLinks K S C).polynomial z) = 0 at h
  have heq := h (i, j)
  by_cases hi : i.val < 9
  · simp only [writeLinks, dite_eq_left hi, MvPolynomial.eval_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C] at heq
    simpa only [dite_eq_left hi] using sub_eq_zero.mp heq
  · simp only [writeLinks, dite_eq_right hi, MvPolynomial.eval_sub,
      MvPolynomial.eval_X] at heq
    simpa only [dite_eq_right hi] using sub_eq_zero.mp heq

theorem write_equation_count (K : Type) [Field K] (S C : ℕ) :
    Fintype.card (writeLinks K S C).Eq = 328 := by
  change Fintype.card (Fin 41 × Fin 8) = 328
  simp

def nativeByte (before : List Byte) (seed : Fin 32 → Byte)
    (i : Fin 41) : Byte :=
  if hi : i.val < 9 then headerByte ⟨i.val, hi⟩
  else (fsXof (m := 32) (SHA256.digest before) seed)
    ⟨i.val - 9, by have := i.isLt; omega⟩

theorem closePoint_as_bytes (before : List Byte) (seed : Fin 32 → Byte) :
    closePoint seed before =
      header ++ List.ofFn (fsXof (m := 32) (SHA256.digest before) seed) := by
  simp [closePoint, header]

theorem nativeByte_closePoint (before : List Byte) (seed : Fin 32 → Byte)
    (i : Fin 41) :
    nativeByte before seed i =
      (closePoint seed before).getD i.val 0 := by
  rw [closePoint_as_bytes]
  by_cases hi : i.val < 9
  · simp only [nativeByte, dite_eq_left hi, headerByte]
    rw [List.getD_eq_getElem _ _ (by
      simp [header_length])]
    rw [List.getElem_append_left (by simpa only [header_length] using hi)]
  · simp only [nativeByte, dite_eq_right hi]
    rw [List.getD_append_right _ _ _ _ (by rw [header_length]; omega)]
    rw [header_length]
    have hk : i.val - 9 < (List.ofFn
        (fsXof (m := 32) (SHA256.digest before) seed)).length := by
      simp; have := i.isLt; omega
    rw [List.getD_eq_getElem _ _ hk]
    simp only [List.getElem_ofFn]

theorem sound_write_bit {K : Type} [Field K]
    (S C L : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (packet : Fin S → Byte)
    (a : Cell S C → K)
    (h : (circuit K S C address seedAddress).Holds a)
    (hslot : ∀ z : Fin S × Fin 8,
      a (coreCell (V2WalletCryptoActiveXof.shaCell
        (V2WalletCryptoActivePacket.tapeCell z))) =
        boolVal ((BitVec.ofNat 8 (packet z.1).val).getLsbD z.2.val))
    (hlength : ∀ z : Fin (C + 1),
      a (coreCell (V2WalletCryptoActiveXof.shaCell
        (V2WalletCryptoActivePacket.lengthCell z))) =
        boolVal (z.val = L))
    (i : Fin 41) (j : Fin 8) :
    a (writeCell (i, j)) =
      boolVal ((BitVec.ofNat 8
        ((closePoint (packet ∘ seedAddress)
          (V2SHA256ActivePad.selectedMessage C L hL (packet ∘ address))).getD
          i.val 0).val).getLsbD j.val) := by
  obtain ⟨hcore, hwrite⟩ := parts S C address seedAddress a h
  rw [← nativeByte_closePoint]
  have hw := write_bit S C a hwrite i j
  by_cases hi : i.val < 9
  · simpa only [nativeByte, dite_eq_left hi] using hw
  · have hx := V2WalletCryptoActiveXof.sound_bit S C L 32 hL address
      seedAddress packet (a ∘ coreCell) hcore hslot hlength
      ⟨i.val - 9, by have := i.isLt; omega⟩ j
    rw [hw]
    simpa only [dite_eq_right hi, nativeByte, Function.comp_apply] using hx

noncomputable def honest {K : Type} [Field K]
    (S C L : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (packet : Fin S → Byte) : Cell S C → K
  | .inl z => V2WalletCryptoActiveXof.honest S C L 32 hL address seedAddress packet z
  | .inr (i, j) => boolVal ((BitVec.ofNat 8
      (nativeByte (V2SHA256ActivePad.selectedMessage C L hL (packet ∘ address))
        (packet ∘ seedAddress) i).val).getLsbD j.val)

theorem honest_holds {K : Type} [Field K]
    (S C L : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (packet : Fin S → Byte) :
    (circuit K S C address seedAddress).Holds
      (honest S C L hL address seedAddress packet) := by
  let a : Cell S C → K := honest S C L hL address seedAddress packet
  have hcore : (V2WalletCryptoActiveXof.circuit K S C 32 address seedAddress).Holds
      (a ∘ coreCell) :=
    V2WalletCryptoActiveXof.honest_holds S C L 32 hL address seedAddress packet
  have hslot : ∀ z : Fin S × Fin 8,
      (a ∘ coreCell) (V2WalletCryptoActiveXof.shaCell
        (V2WalletCryptoActivePacket.tapeCell z)) =
        boolVal ((BitVec.ofNat 8 (packet z.1).val).getLsbD z.2.val) := by
    intro z
    rfl
  have hlength : ∀ z : Fin (C + 1),
      (a ∘ coreCell) (V2WalletCryptoActiveXof.shaCell
        (V2WalletCryptoActivePacket.lengthCell z)) =
        boolVal (z.val = L) := by
    intro z
    rfl
  have hwrite : (writeLinks K S C).Holds a := by
    intro ⟨i, j⟩
    by_cases hi : i.val < 9
    · simp only [writeLinks, dite_eq_left hi, MvPolynomial.eval_sub,
        MvPolynomial.eval_X, MvPolynomial.eval_C]
      apply sub_eq_zero.mpr
      simp only [a, honest, writeCell, nativeByte, dite_eq_left hi]
    · have hx := V2WalletCryptoActiveXof.sound_bit S C L 32 hL address
        seedAddress packet (a ∘ coreCell) hcore hslot hlength
        ⟨i.val - 9, by have := i.isLt; omega⟩ j
      simp only [writeLinks, dite_eq_right hi, MvPolynomial.eval_sub,
        MvPolynomial.eval_X]
      apply sub_eq_zero.mpr
      exact (by simpa only [a, honest, writeCell, coreCell,
        nativeByte, dite_eq_right hi, Function.comp_apply] using hx.symm)
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using (show
      (V2WalletCryptoActiveXof.circuit K S C 32 address seedAddress).Holds
        (a ∘ coreCell) ∧ (writeLinks K S C).Holds a from ⟨hcore, hwrite⟩)

end GordieHowe.Folding.V2WalletCryptoClosePointFixed
