-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.WalletBitEquality
public import GordieHowe.SPBCS.Format.Codec

@[expose] public section

/-!
# Injective ordered packet framing for the cross-field check

The batch size and total tape capacity are public. Each private packet is
preceded by its exact eight-byte little-endian length, and the remaining
capacity is filled with zero bytes. The fingerprint covers the lengths,
order, bytes and padding. Each 32-byte word uses the low bit of the first
byte as its first binary-field coordinate.
-/

namespace GordieHowe.Folding.WalletBlockBytes

open QROM SPBCS WalletBitEquality
open scoped Classical

abbrev Packet := {bytes : List Byte // bytes.length < 2^64}

def stream : List Packet → List Byte
  | [] => []
  | p :: ps => Enc.le64 p.val.length ++ p.val ++ stream ps

theorem stream_unique (p q : List Packet) (hpq : p.length = q.length)
    (t u : List Byte) (h : stream p ++ t = stream q ++ u) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons a p ih =>
    cases q with
    | nil => simp at hpq
    | cons b q =>
      simp only [stream, List.append_assoc] at h
      obtain ⟨hhead,hrest⟩ := List.append_inj h (by simp)
      have hlen := Enc.le64_inj a.property b.property hhead
      obtain ⟨hab,htail⟩ := List.append_inj hrest hlen
      exact congrArg₂ List.cons (Subtype.ext hab) (ih q (by simpa using hpq) htail)

def bytesOf (xs : List Byte) {n : ℕ} (h : xs.length = n) (i : Fin n) : Byte :=
  xs.get (i.cast h.symm)

theorem ofFn_bytesOf (xs : List Byte) {n : ℕ} (h : xs.length = n) :
    List.ofFn (bytesOf xs h) = xs := by
  cases h
  exact List.ofFn_get xs

def padded (m : ℕ) (p : List Packet) (cap : (stream p).length ≤ m * 32) : Fin (m * 32) → Byte :=
  bytesOf (stream p ++ List.replicate (m * 32 - (stream p).length) 0) (by simp; omega)

def bitTape {m : ℕ} (v : Fin (m * 32) → Byte) : Bits m := fun j i =>
  let p := (finProdFinEquiv (m := 32) (n := 8)).symm i
  (BitVec.ofFin (w := 8) (Codec.chunks m 32 v j p.1)).getLsbD p.2.val

theorem bitTape_injective (m : ℕ) : Function.Injective (bitTape (m := m)) := by
  intro v w h
  apply (Codec.chunks m 32).injective
  funext j k
  have hb : BitVec.ofFin (w := 8) (Codec.chunks m 32 v j k) =
      BitVec.ofFin (w := 8) (Codec.chunks m 32 w j k) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have he := congrFun (congrFun h j) (finProdFinEquiv (k, (⟨i,hi⟩ : Fin 8)))
    simpa only [bitTape, Equiv.symm_apply_apply] using he
  exact congrArg BitVec.toFin hb

theorem same_packets {m : ℕ} (p q : List Packet) (hpq : p.length = q.length)
    (hp : (stream p).length ≤ m * 32) (hq : (stream q).length ≤ m * 32)
    (h : bitTape (padded m p hp) = bitTape (padded m q hq)) : p = q := by
  have he := congrArg List.ofFn (bitTape_injective m h)
  simp only [padded, ofFn_bytesOf] at he
  exact stream_unique p q hpq _ _ he

/-- Even adaptive response counts can reconcile distinct ordered packets
at at most `capacity - 1` choices of the field challenge. -/
theorem mismatch_count {m : ℕ} (size : m * 256 < pGold)
    (p q : List Packet) (hpq : p.length = q.length) (hne : p ≠ q)
    (hp : (stream p).length ≤ m * 32) (hq : (stream q).length ≤ m * 32) :
    (Finset.univ.filter fun r => ∃ s,
      Checks r (bitTape (padded m p hp)) (bitTape (padded m q hq)) s).card ≤ m - 1 :=
  WalletBitEquality.mismatch_count size _ _ (fun h => hne (same_packets p q hpq hp hq h))

end GordieHowe.Folding.WalletBlockBytes
