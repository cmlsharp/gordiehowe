-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWirePublicLayout

@[expose] public section

/-! Fixed-address quadratic checks for the public signed-V2 run and sibling
controls. The public controls choose the circuit geometry; every byte is
checked against the original packet at its exact native location. -/

namespace GordieHowe.Folding.V2WalletWirePublicControls

open GordieHowe.QROM V2SHA256GateCore
open V2WalletWirePublicLayout
open scoped Classical

abbrev Byte := GordieHowe.QROM.Byte

def runHeaders (full sub : ℕ) : ℕ → Bool → List (Fin (2^32)) →
    List (ℕ × Fin (2^32))
  | _, _, [] => []
  | base, false, r :: rs =>
      (base, r) :: runHeaders full sub (base + 4 + full * r.val) true rs
  | base, true, r :: rs =>
      (base, r) :: runHeaders full sub (base + 4 + sub * r.val) false rs

def runEnd (full sub : ℕ) : ℕ → Bool → List (Fin (2^32)) → ℕ
  | base, _, [] => base
  | base, false, r :: rs =>
      runEnd full sub (base + 4 + full * r.val) true rs
  | base, true, r :: rs =>
      runEnd full sub (base + 4 + sub * r.val) false rs

theorem runEnd_eq (full sub : ℕ) (runs : List (Fin (2^32))) :
    ∀ (base : ℕ) (flag : Bool),
      runEnd full sub base flag runs =
        base + 4 * runs.length +
          V2WalletWirePublicLayout.runPayloadBytes full sub flag
            (runs.map Fin.val) := by
  induction runs with
  | nil => intro base flag; simp [runEnd, V2WalletWirePublicLayout.runPayloadBytes]
  | cons r rs ih =>
      intro base flag
      cases flag <;>
        simp [runEnd, V2WalletWirePublicLayout.runPayloadBytes, ih] <;>
        omega

theorem runHeaders_length (full sub base : ℕ) (flag : Bool)
    (runs : List (Fin (2^32))) :
    (runHeaders full sub base flag runs).length = runs.length := by
  induction runs generalizing base flag with
  | nil => simp [runHeaders]
  | cons r rs ih => cases flag <;> simp [runHeaders, ih]

def aRunStart (c : Controls) : ℕ :=
  c.aStart + 6512 + 8464 + 8496 + 3136

def hRunStart (c : Controls) : ℕ :=
  c.hStart + 6800 + 10912 + 10784 + 2176

def controlWords (c : Controls) : List (ℕ × Fin (2^32)) :=
  runHeaders 16 8 (aRunStart c) false c.aRuns ++
    [(runEnd 16 8 (aRunStart c) false c.aRuns, c.aSiblings)] ++
    runHeaders 16 2 (hRunStart c) false c.hRuns ++
    [(runEnd 16 2 (hRunStart c) false c.hRuns, c.hSiblings)]

theorem controlWords_length (c : Controls) :
    (controlWords c).length = c.aRuns.length + 1 + c.hRuns.length + 1 := by
  simp only [controlWords, List.length_append, List.length_cons,
    List.length_nil]
  rw [runHeaders_length, runHeaders_length]

def Valid (c : Controls) : Prop :=
  (c.aRuns.map Fin.val).sum = 1470 ∧
  ((c.aRuns.dropLast).map Fin.val).sum < 1470 ∧
  (c.hRuns.map Fin.val).sum = 1836 ∧
  ((c.hRuns.dropLast).map Fin.val).sum < 1836

theorem seed41_valid : Valid seed41Controls := by
  norm_num [Valid, seed41Controls]

theorem aSibling_end (c : Controls) :
    runEnd 16 8 (aRunStart c) false c.aRuns +
      4 + 32 * c.aSiblings.val = c.hStart := by
  rw [runEnd_eq]
  simp only [aRunStart, Controls.hStart, Controls.aStart,
    Controls.aDomainBytes, V2WalletWirePublicLayout.componentBytes,
    List.length_map]
  omega

theorem hSibling_end (c : Controls) :
    runEnd 16 2 (hRunStart c) false c.hRuns +
      4 + 32 * c.hSiblings.val + 32 = c.packetBytes := by
  rw [runEnd_eq]
  simp only [hRunStart, Controls.packetBytes,
    Controls.hDomainBytes, V2WalletWirePublicLayout.componentBytes,
    List.length_map]
  omega

theorem seed41_control_positions :
    ((controlWords seed41Controls).map Prod.fst) =
      [27936, 28724, 29120, 51076, 89784, 90332, 90404, 118696] := by
  decide +kernel

theorem seed41_control_values :
    ((controlWords seed41Controls).map (fun q => q.2.val)) =
      [49, 49, 1372, 251, 34, 34, 1768, 253] := by
  decide +kernel

theorem seed41_control_count : (controlWords seed41Controls).length = 8 := by
  decide +kernel

theorem seed41_control_bounds :
    ∀ q ∈ controlWords seed41Controls, q.1 + 4 ≤ 126828 := by
  decide +kernel

noncomputable def circuit (K : Type) [Field K]
    (P : ℕ) [NeZero P] (c : Controls) : QuadraticSystem K (Fin P × Fin 8) where
  Eq := Fin (controlWords c).length × Fin 4 × Fin 8
  polynomial z :=
    let q := (controlWords c)[z.1]
    MvPolynomial.X (Fin.ofNat P (q.1 + z.2.1.val), z.2.2) -
      MvPolynomial.C (boolVal
        ((BitVec.ofNat 8 ((u32Bytes q.2).getD z.2.1.val 0).val).getLsbD z.2.2.val))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

theorem circuit_sound {K : Type} [Field K]
    (P : ℕ) [NeZero P] (c : Controls) (a : (Fin P × Fin 8) → K)
    (h : (circuit K P c).Holds a)
    (z : Fin (controlWords c).length × Fin 4 × Fin 8) :
    a (Fin.ofNat P ((controlWords c)[z.1].1 + z.2.1.val), z.2.2) =
      boolVal ((BitVec.ofNat 8
        ((u32Bytes (controlWords c)[z.1].2).getD z.2.1.val 0).val).getLsbD z.2.2.val) := by
  have heq := h z
  simp only [circuit, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C] at heq
  exact sub_eq_zero.mp heq

theorem circuit_equation_count (K : Type) [Field K]
    (P : ℕ) [NeZero P] (c : Controls) :
    Fintype.card (circuit K P c).Eq = 32 * (controlWords c).length := by
  change Fintype.card (Fin (controlWords c).length × Fin 4 × Fin 8) = _
  simp
  omega

theorem seed41_equation_count (K : Type) [Field K] :
    Fintype.card (circuit K 126828 seed41Controls).Eq = 256 := by
  rw [circuit_equation_count, seed41_control_count]

def packetBits {K : Type} [Field K] (P : ℕ)
    (packet : Fin P → Byte) : (Fin P × Fin 8) → K :=
  fun z => boolVal ((BitVec.ofNat 8 (packet z.1).val).getLsbD z.2.val)

/-- The native on-wire u32 words are represented by their actual four bytes,
not by a separate copy of a claimed integer. -/
def OnWire (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte) : Prop :=
  ∀ z : Fin (controlWords c).length × Fin 4,
    packet (Fin.ofNat P ((controlWords c)[z.1].1 + z.2.val)) =
      (u32Bytes (controlWords c)[z.1].2).getD z.2.val 0

theorem honest_holds {K : Type} [Field K]
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (hwire : OnWire P c packet) :
    (circuit K P c).Holds (packetBits P packet) := by
  intro z
  simp only [circuit, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  apply sub_eq_zero.mpr
  exact congrArg (fun b : Byte =>
    (boolVal ((BitVec.ofNat 8 b.val).getLsbD z.2.2.val) : K))
      (hwire (z.1, z.2.1))

theorem sound_packet_bit {K : Type} [Field K]
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (a : (Fin P × Fin 8) → K)
    (h : (circuit K P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packet z)
    (z : Fin (controlWords c).length × Fin 4 × Fin 8) :
    (boolVal ((BitVec.ofNat 8
      (packet (Fin.ofNat P ((controlWords c)[z.1].1 + z.2.1.val))).val).getLsbD
        z.2.2.val) : K) =
      boolVal ((BitVec.ofNat 8
        ((u32Bytes (controlWords c)[z.1].2).getD z.2.1.val 0).val).getLsbD
        z.2.2.val) := by
  change packetBits P packet
    (Fin.ofNat P ((controlWords c)[z.1].1 + z.2.1.val), z.2.2) = _
  rw [← hpacket]
  exact circuit_sound P c a h z

theorem boolVal_injective {K : Type} [Field K] :
    Function.Injective (boolVal (K := K)) := by
  intro x y h
  cases x <;> cases y <;> simp [boolVal] at h ⊢

/-- An arbitrary satisfying assignment tied to the packet's byte bits forces
all published control words to be their exact on-wire bytes. -/
theorem sound_onWire {K : Type} [Field K]
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (a : (Fin P × Fin 8) → K)
    (h : (circuit K P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packet z) :
    OnWire P c packet := by
  intro z
  apply Fin.ext
  have hv : BitVec.ofNat 8
      (packet (Fin.ofNat P ((controlWords c)[z.1].1 + z.2.val))).val =
      BitVec.ofNat 8 ((u32Bytes (controlWords c)[z.1].2).getD z.2.val 0).val := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    exact boolVal_injective
      (sound_packet_bit P c packet a h hpacket (z.1, z.2, ⟨j, hj⟩))
  have hval := congrArg BitVec.toNat hv
  simpa only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Fin.isLt (packet (Fin.ofNat P
      ((controlWords c)[z.1].1 + z.2.val)))),
    Nat.mod_eq_of_lt (Fin.isLt
      ((u32Bytes (controlWords c)[z.1].2).getD z.2.val 0))] using hval

theorem take_control_word (P : ℕ) [NeZero P]
    (packet : Fin P → Byte) (pos : ℕ) (word : Fin (2^32))
    (hbound : pos + 4 ≤ P)
    (hbytes : ∀ i : Fin 4,
      packet (Fin.ofNat P (pos + i.val)) =
        (u32Bytes word).getD i.val 0) :
    ((List.ofFn packet).drop pos).take 4 = u32Bytes word := by
  apply List.ext_getElem
  · simp [u32Bytes_length]
    omega
  · intro i hi₁ hi₂
    have hi : i < 4 := by simpa [u32Bytes_length] using hi₂
    have hpos : pos + i < P := by omega
    have heq := hbytes ⟨i, hi⟩
    rw [List.getD_eq_getElem (u32Bytes word) (0 : Byte)
      (by simpa [u32Bytes_length] using hi)] at heq
    simpa only [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      Fin.ofNat, Nat.mod_eq_of_lt hpos] using heq

theorem read_control_word (P : ℕ) [NeZero P]
    (packet : Fin P → Byte) (pos : ℕ) (word : Fin (2^32))
    (hbound : pos + 4 ≤ P)
    (hbytes : ∀ i : Fin 4,
      packet (Fin.ofNat P (pos + i.val)) =
        (u32Bytes word).getD i.val 0) :
    V2WalletWire.readU32 ((List.ofFn packet).drop pos) =
      some (word.val, (List.ofFn packet).drop (pos + 4)) := by
  have ht := take_control_word P packet pos word hbound hbytes
  have hs := List.drop_take_append_drop (List.ofFn packet) pos 4
  rw [ht] at hs
  rw [← hs]
  exact u32Bytes_read word _

/-- The four checked bytes at any listed location decode to the public u32
through the same `readU32` function used by the native parser. -/
theorem onWire_native_read (P : ℕ) [NeZero P]
    (c : Controls) (packet : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (hwire : OnWire P c packet)
    (i : Fin (controlWords c).length) :
    V2WalletWire.readU32
      ((List.ofFn packet).drop (controlWords c)[i].1) =
      some ((controlWords c)[i].2.val,
        (List.ofFn packet).drop ((controlWords c)[i].1 + 4)) := by
  apply read_control_word P packet (controlWords c)[i].1
    (controlWords c)[i].2
  · exact hbound _ (List.getElem_mem ..)
  · intro k
    exact hwire (i, k)

theorem circuit_native_read {K : Type} [Field K]
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → K)
    (h : (circuit K P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packet z)
    (i : Fin (controlWords c).length) :
    V2WalletWire.readU32
      ((List.ofFn packet).drop (controlWords c)[i].1) =
      some ((controlWords c)[i].2.val,
        (List.ofFn packet).drop ((controlWords c)[i].1 + 4)) := by
  exact onWire_native_read P c packet hbound
    (sound_onWire P c packet a h hpacket) i

theorem circuit_native_read_mem {K : Type} [Field K]
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → K)
    (h : (circuit K P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packet z)
    (q : ℕ × Fin (2^32)) (hq : q ∈ controlWords c) :
    V2WalletWire.readU32 ((List.ofFn packet).drop q.1) =
      some (q.2.val, (List.ofFn packet).drop (q.1 + 4)) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  exact circuit_native_read P c packet hbound a h hpacket ⟨i, hi⟩

/-- Decode the packet byte at each source cell directly from its committed
field bit. The fixed control equations force their own bits to be Boolean. -/
def decodedPacket {K : Type} [Field K] [DecidableEq K]
    (P : ℕ) (a : (Fin P × Fin 8) → K) : Fin P → Byte :=
  fun i => WalletBlockReader.packByte (fun j => decide (a (i, j) = 1))

theorem decoded_onWire {K : Type} [Field K] [DecidableEq K]
    (P : ℕ) [NeZero P] (c : Controls)
    (a : (Fin P × Fin 8) → K)
    (h : (circuit K P c).Holds a) :
    OnWire P c (decodedPacket P a) := by
  intro z
  apply Fin.ext
  have hv : BitVec.ofFin (w := 8) (decodedPacket P a
      (Fin.ofNat P ((controlWords c)[z.1].1 + z.2.val))) =
      BitVec.ofFin (w := 8) ((u32Bytes (controlWords c)[z.1].2).getD z.2.val 0) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hRead := WalletBlockReader.read_packByte
      (fun t : Fin 8 => decide (a
        (Fin.ofNat P ((controlWords c)[z.1].1 + z.2.val), t) = 1))
      ⟨j, hj⟩
    simp only [decodedPacket] at *
    rw [hRead]
    have hByteVec : BitVec.ofFin (w := 8)
        ((u32Bytes (controlWords c)[z.1].2).getD z.2.val 0) =
        BitVec.ofNat 8
          ((u32Bytes (controlWords c)[z.1].2).getD z.2.val 0).val := by
      apply BitVec.eq_of_toNat_eq
      simp
    rw [hByteVec]
    have he := circuit_sound P c a h (z.1, z.2, ⟨j, hj⟩)
    rw [he]
    cases hb : (BitVec.ofNat 8
      ((u32Bytes (controlWords c)[z.1].2).getD z.2.val 0).val).getLsbD j <;>
      simp [boolVal]
  exact congrArg Fin.val (congrArg BitVec.toFin hv)

end GordieHowe.Folding.V2WalletWirePublicControls
