-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletCryptoActiveXof

@[expose] public section

/-! Native little-endian write lengths as private active selectors. -/

namespace GordieHowe.Folding.V2WalletCryptoLengthDecode

open GordieHowe.QROM GordieHowe.SPBCS.Enc
open V2SHA256GateCore
open scoped Classical

abbrev Source := Fin 8 × Fin 8

def coord (t : Fin 64) : Source :=
  (⟨t.val / 8, by have := t.isLt; omega⟩,
    ⟨t.val % 8, Nat.mod_lt _ (by decide)⟩)

def atBit (L : ℕ) (z : Source) : Bool :=
  (BitVec.ofNat 8 ((le64 L)[z.1.val]'(by simp)).val).getLsbD z.2.val

def testGate (L : ℕ) (t : Fin 64) : Gate Source :=
  if atBit L (coord t) then .input (coord t) else .inv (.input (coord t))

def equalGate (L : ℕ) : Gate Source :=
  (List.finRange 64).foldl (fun g t => .band g (testGate L t)) .one

def nativeBits (L : ℕ) (z : Source) : Bool := atBit L z

theorem testGate_eval (L : ℕ) (bits : Source → Bool) (t : Fin 64) :
    (testGate L t).eval bits =
      decide (bits (coord t) = atBit L (coord t)) := by
  unfold testGate
  cases h : atBit L (coord t) <;>
    cases hb : bits (coord t) <;>
      simp [Gate.eval, h, hb]

theorem equalGate_eval (L : ℕ) (bits : Source → Bool) :
    (equalGate L).eval bits =
      (List.finRange 64).all
        (fun t => decide (bits (coord t) = atBit L (coord t))) := by
  unfold equalGate
  have hfold (ls : List (Fin 64)) (g : Gate Source) :
      (ls.foldl (fun g t => Gate.band g (testGate L t)) g).eval bits =
        ((g.eval bits) && ls.all
          (fun t => decide (bits (coord t) = atBit L (coord t)))) := by
    induction ls generalizing g with
    | nil => simp [Gate.eval]
    | cons t ts ih =>
      simp only [List.foldl_cons, List.all_cons]
      rw [ih]
      simp only [Gate.eval, testGate_eval]
      exact Bool.and_assoc _ _ _
  simpa [Gate.eval] using
    hfold (List.finRange 64) .one

theorem coord_surjective (z : Source) :
    ∃ t : Fin 64, coord t = z := by
  refine ⟨⟨8 * z.1.val + z.2.val, by
    have := z.1.isLt; have := z.2.isLt; omega⟩, ?_⟩
  apply Prod.ext
  · apply Fin.ext
    simp [coord]
    omega
  · apply Fin.ext
    simp [coord]

theorem nativeBits_eq_of_all (L M : ℕ)
    (h : (List.finRange 64).all
      (fun t => decide (nativeBits L (coord t) = atBit M (coord t))) = true) :
    le64 L = le64 M := by
  have hpoint (z : Source) : atBit L z = atBit M z := by
    obtain ⟨t, rfl⟩ := coord_surjective z
    have ht := (List.all_eq_true.mp h) t (List.mem_finRange t)
    exact of_decide_eq_true ht
  apply List.ext_getElem
  · simp
  · intro b hb₁ hb₂
    have hb : b < 8 := by simpa using hb₁
    let z : Fin 8 := ⟨b, hb⟩
    apply Fin.ext
    have hvec : BitVec.ofNat 8 ((le64 L)[b]'hb₁).val =
        BitVec.ofNat 8 ((le64 M)[b]'hb₂).val := by
      apply BitVec.eq_of_getLsbD_eq
      intro t ht
      exact hpoint (z, ⟨t, ht⟩)
    have hval := congrArg BitVec.toNat hvec
    simpa only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Fin.isLt ((le64 L)[b]'hb₁)),
      Nat.mod_eq_of_lt (Fin.isLt ((le64 M)[b]'hb₂))] using hval

theorem equalGate_native (C L : ℕ) (hC : C < 2 ^ 64)
    (hL : L ≤ C) (t : Fin (C + 1)) :
    (equalGate t.val).eval (nativeBits L) = decide (t.val = L) := by
  rw [equalGate_eval]
  by_cases ht : t.val = L
  · subst L
    simp [nativeBits]
  · simp only [ht, decide_false]
    apply Bool.eq_false_iff.mpr
    intro hall
    have hbytes := nativeBits_eq_of_all L t.val hall
    have heq := le64_inj (by omega) (by have := t.isLt; omega) hbytes
    exact ht heq.symm

noncomputable irreducible_def roots (C : ℕ) : Finset (Gate Source) :=
  Finset.univ.image (fun z : Fin (C + 1) => equalGate z.val)

noncomputable def lengthCircuit (K : Type) [Field K] (C : ℕ) :
    QuadraticSystem K (Option (V2FiniteGateDAG.Cell (roots C))) :=
  V2FiniteGateDAG.circuit (K := K) (roots C)

abbrev Cell (S C m : ℕ) :=
  V2WalletCryptoActiveXof.Cell S C m ⊕
    Option (V2FiniteGateDAG.Cell (roots C))

def activeCell {S C m : ℕ}
    (z : V2WalletCryptoActiveXof.Cell S C m) : Cell S C m := .inl z
def decoderCell {S C m : ℕ}
    (z : Option (V2FiniteGateDAG.Cell (roots C))) : Cell S C m := .inr z

noncomputable def decoderInputCell {S C m : ℕ} (z : Source) : Cell S C m :=
  decoderCell (V2FiniteGateDAG.embed (roots C) (.input z))

noncomputable def decoderOutputCell {S C m : ℕ}
    (z : Fin (C + 1)) : Cell S C m :=
  decoderCell (V2FiniteGateDAG.embed (roots C) (equalGate z.val))

noncomputable def lengthByteLink (K : Type) [Field K] (S C m : ℕ)
    (lengthAddress : Fin 8 → Fin S) : QuadraticSystem K (Cell S C m) where
  Eq := Source
  polynomial z := MvPolynomial.X (decoderInputCell z) -
    MvPolynomial.X (activeCell
      (V2WalletCryptoActiveXof.shaCell
        (V2WalletCryptoActivePacket.tapeCell (lengthAddress z.1, z.2))))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def selectorLink (K : Type) [Field K] (S C m : ℕ) :
    QuadraticSystem K (Cell S C m) where
  Eq := Fin (C + 1)
  polynomial z := MvPolynomial.X
    (activeCell (V2WalletCryptoActiveXof.shaCell
      (V2WalletCryptoActivePacket.lengthCell z))) -
    MvPolynomial.X (decoderOutputCell z)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- The fixed-capacity wallet SHA→cSHAKE circuit with a native 8-byte
little-endian write length decoder on the same committed packet cells. -/
noncomputable def circuit (K : Type) [Field K] (S C m : ℕ)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (lengthAddress : Fin 8 → Fin S) : QuadraticSystem K (Cell S C m) :=
  ((((V2WalletCryptoActiveXof.circuit K S C m address seedAddress).rename activeCell).and
    ((lengthCircuit K C).rename decoderCell)).and
    (lengthByteLink K S C m lengthAddress)).and (selectorLink K S C m)

theorem parts {K : Type} [Field K] (S C m : ℕ)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (lengthAddress : Fin 8 → Fin S)
    (a : Cell S C m → K)
    (h : (circuit K S C m address seedAddress lengthAddress).Holds a) :
    (((V2WalletCryptoActiveXof.circuit K S C m address seedAddress).Holds
      (a ∘ activeCell) ∧
      (lengthCircuit K C).Holds (a ∘ decoderCell)) ∧
      (lengthByteLink K S C m lengthAddress).Holds a) ∧
      (selectorLink K S C m).Holds a := by
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using h

theorem sound_bit {K : Type} [Field K]
    (S C L m : ℕ) (hC : C < 2 ^ 64) (hL : L ≤ C)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (lengthAddress : Fin 8 → Fin S) (packet : Fin S → Byte)
    (a : Cell S C m → K)
    (h : (circuit K S C m address seedAddress lengthAddress).Holds a)
    (hslot : ∀ z : Fin S × Fin 8,
      a (activeCell (V2WalletCryptoActiveXof.shaCell
        (V2WalletCryptoActivePacket.tapeCell z))) =
        boolVal ((BitVec.ofNat 8 (packet z.1).val).getLsbD z.2.val))
    (hheader : ∀ b : Fin 8, packet (lengthAddress b) =
      (le64 L)[b.val]'(by simp))
    (i : Fin m) (j : Fin 8) :
    a (activeCell (V2WalletCryptoActiveXof.xofOutputCell i j)) =
      boolVal ((BitVec.ofNat 8
        (V2WalletHash.fsXof (m := m)
          (V2WalletHash.SHA256.digest
            (V2SHA256ActivePad.selectedMessage C L hL (packet ∘ address)))
          (packet ∘ seedAddress) i).val).getLsbD j.val) := by
  have hp := parts S C m address seedAddress lengthAddress a h
  have hsource : inputBits ((a ∘ decoderCell) ∘
      V2FiniteGateDAG.embed (roots C)) = nativeBits L := by
    funext z
    have heq := hp.1.2 z
    simp only [lengthByteLink, MvPolynomial.eval_sub,
      MvPolynomial.eval_X] at heq
    have hv := (sub_eq_zero.mp heq).trans (hslot (lengthAddress z.1, z.2))
    have hbyte := hheader z.1
    change decide (a (decoderInputCell z) = 1) = _
    rw [hv, hbyte]
    cases atBit L z <;> simp [nativeBits, atBit, boolVal]
  have hselector (z : Fin (C + 1)) :
      a (activeCell (V2WalletCryptoActiveXof.shaCell
        (V2WalletCryptoActivePacket.lengthCell z))) =
        boolVal (z.val = L) := by
    have heq := hp.2 z
    simp only [selectorLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
    have hr : equalGate z.val ∈ roots C := by
      rw [roots]
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
    have hs := V2FiniteGateDAG.sound (roots C) (a ∘ decoderCell)
      hp.1.1.2 (equalGate z.val) hr
    rw [hsource, equalGate_native C L hC hL z] at hs
    exact (sub_eq_zero.mp heq).trans hs
  exact V2WalletCryptoActiveXof.sound_bit S C L m hL address seedAddress
    packet (a ∘ activeCell) hp.1.1.1 hslot hselector i j

noncomputable def honest {K : Type} [Field K]
    (S C L m : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (packet : Fin S → Byte) : Cell S C m → K
  | .inl z => V2WalletCryptoActiveXof.honest S C L m hL address seedAddress packet z
  | .inr z => V2FiniteGateDAG.honest (roots C) (nativeBits L) z

set_option maxRecDepth 8192 in
theorem honest_holds {K : Type} [Field K]
    (S C L m : ℕ) (hC : C < 2 ^ 64) (hL : L ≤ C)
    (address : Fin C → Fin S) (seedAddress : Fin 32 → Fin S)
    (lengthAddress : Fin 8 → Fin S) (packet : Fin S → Byte)
    (hheader : ∀ b : Fin 8, packet (lengthAddress b) =
      (le64 L)[b.val]'(by simp)) :
    (circuit K S C m address seedAddress lengthAddress).Holds
      (honest S C L m hL address seedAddress packet) := by
  let a : Cell S C m → K := honest S C L m hL address seedAddress packet
  have hc : (V2WalletCryptoActiveXof.circuit K S C m address seedAddress).Holds
      (a ∘ activeCell) :=
    V2WalletCryptoActiveXof.honest_holds S C L m hL address seedAddress packet
  have hd : (lengthCircuit K C).Holds (a ∘ decoderCell) :=
    V2FiniteGateDAG.honest_holds (roots C) (nativeBits L)
  have hb : (lengthByteLink K S C m lengthAddress).Holds a := by
    intro ⟨b, j⟩
    simp only [lengthByteLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hx : a (decoderInputCell (b, j)) =
        boolVal (atBit L (b, j)) := by
      simp only [decoderInputCell, decoderCell, a, honest]
      rw [V2FiniteGateDAG.honest_embed _ _ _
        (V2FiniteGateDAG.input_mem _ _)]
      rfl
    rw [hx]
    simp only [a, honest, activeCell, V2WalletCryptoActiveXof.shaCell,
      V2WalletCryptoActivePacket.tapeCell,
      V2WalletCryptoActiveXof.honest, V2WalletCryptoActivePacket.honest]
    rw [hheader b]
    rfl
  have hs : (selectorLink K S C m).Holds a := by
    intro z
    simp only [selectorLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hr : equalGate z.val ∈ roots C := by
      rw [roots]
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
    have hx : a (decoderOutputCell z) =
        boolVal ((equalGate z.val).eval (nativeBits L)) := by
      simp only [decoderOutputCell, decoderCell, a, honest]
      exact V2FiniteGateDAG.honest_embed _ _ _
        (by
          apply Finset.mem_union_left
          exact Finset.mem_biUnion.mpr
            ⟨equalGate z.val, hr, Gate.mem_subterms_self _⟩)
    rw [equalGate_native C L hC hL z] at hx
    exact hx.symm
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using
      (show (((V2WalletCryptoActiveXof.circuit K S C m address seedAddress).Holds
        (a ∘ activeCell) ∧
        (lengthCircuit K C).Holds (a ∘ decoderCell)) ∧
        (lengthByteLink K S C m lengthAddress).Holds a) ∧
        (selectorLink K S C m).Holds a from ⟨⟨⟨hc, hd⟩, hb⟩, hs⟩)

end GordieHowe.Folding.V2WalletCryptoLengthDecode
