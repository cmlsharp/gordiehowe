-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256FlatDigest

@[expose] public section

/-! A concrete finite quadratic circuit for the wallet's 0x02 Merkle parent. -/

namespace GordieHowe.Folding.V2SHA256FlatNode

open V2WalletHash GordieHowe.QROM
open V2SHA256FlatDigest
open V2SHA256GateCore
open scoped Classical

def paddedNode (left right : Digest 32) : Array Byte :=
  (SHA256.pad (V2SHA256NodeInput.message left right)).toArray

noncomputable def circuit (K : Type) [Field K]
    (left right : Digest 32) : QuadraticSystem K (Option (Cell (paddedNode left right))) :=
  fixedDigestCircuit K (paddedNode left right)

noncomputable def honestWitness {K : Type} [Field K]
    (left right : Digest 32) : Option (Cell (paddedNode left right)) → K :=
  finiteHonest (paddedNode left right) (nativeBits (paddedNode left right))

theorem honest_holds {K : Type} [Field K] (left right : Digest 32) :
    (circuit K left right).Holds (honestWitness left right) :=
  fixedDigestCircuit_honest (paddedNode left right)

theorem source_bit_count (left right : Digest 32) :
    Fintype.card (ByteCell (paddedNode left right)) = 1024 := by
  rw [byteCell_count]
  simp [paddedNode, V2SHA256NodeInput.padded_length]

/-- Bytes 1 through 64 are the two child digests. Byte 0 is the public
role tag; bytes 65 through 127 are the public FIPS padding. -/
def childRegion {left right : Digest 32}
    (z : ByteCell (paddedNode left right)) : Prop :=
  1 ≤ z.1.val ∧ z.1.val < 65

noncomputable def publicNodeBytes (K : Type) [Field K]
    (left right : Digest 32) :
    QuadraticSystem K (LinkedCell (paddedNode left right)) where
  Eq := {z : ByteCell (paddedNode left right) // ¬ childRegion z}
  polynomial z := MvPolynomial.X (Sum.inl z.1) -
    MvPolynomial.C (boolVal (nativeBits (paddedNode left right) z.1))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- This is the shared-cell Merkle circuit: child bytes remain source cells;
the tag and exact padding are fixed by equations. -/
noncomputable def sharedCircuit (K : Type) [Field K]
    (left right : Digest 32) :
    QuadraticSystem K (LinkedCell (paddedNode left right)) :=
  (linkedCircuit K (paddedNode left right)).and
    (publicNodeBytes K left right)

theorem shared_honest {K : Type} [Field K] (left right : Digest 32) :
    (sharedCircuit K left right).Holds
      (linkedHonest (paddedNode left right) (nativeBits (paddedNode left right))) := by
  apply (QuadraticSystem.holds_and
    (linkedCircuit K (paddedNode left right))
    (publicNodeBytes K left right)
    (linkedHonest (paddedNode left right) (nativeBits (paddedNode left right)))).mpr
  constructor
  · exact linkedCircuit_honest (paddedNode left right) _
  · intro z
    simp [publicNodeBytes, linkedHonest]

theorem public_source_bit {K : Type} [Field K]
    (left right : Digest 32)
    (a : LinkedCell (paddedNode left right) → K)
    (h : (publicNodeBytes K left right).Holds a)
    (z : ByteCell (paddedNode left right)) (hz : ¬ childRegion z) :
    a (.inl z) = boolVal (nativeBits (paddedNode left right) z) := by
  have he := h ⟨z, hz⟩
  simp only [publicNodeBytes, MvPolynomial.eval_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_C] at he
  exact sub_eq_zero.mp he

/-- If the caller's two committed child digest tapes occupy the 64 source
bytes, the shared Merkle equations force the exact wallet parent digest. -/
theorem shared_sound_bit {K : Type} [Field K] {kN kS cap extra : ℕ}
    (left right : Digest 32)
    (a : LinkedCell (paddedNode left right) → K)
    (h : (sharedCircuit K left right).Holds a)
    (hchild : ∀ z : ByteCell (paddedNode left right), childRegion z →
      a (.inl z) = boolVal (nativeBits (paddedNode left right) z))
    (i : Fin 32) (j : Fin 8) :
    a (.inr (gateCell (paddedNode left right)
      (V2SHA256OutputPacking.digestGate
        (symbolicState (paddedNode left right)) i j))) =
      boolVal ((BitVec.ofNat 8
        ((V2WalletHash.oracle (kN := kN) (kS := kS) (cap := cap)
          (extra := extra) (.node left right)).digest i).val).getLsbD j.val) := by
  have hs := (QuadraticSystem.holds_and
    (linkedCircuit K (paddedNode left right))
    (publicNodeBytes K left right) a).mp h
  have hsource : ∀ z : ByteCell (paddedNode left right),
      a (.inl z) = boolVal (nativeBits (paddedNode left right) z) := by
    intro z
    by_cases hz : childRegion z
    · exact hchild z hz
    · exact public_source_bit left right a hs.2 z hz
  rw [V2SHA256NodeInput.oracle_node_digest]
  exact linkedCircuit_sound_native_digest_bit
    (V2SHA256NodeInput.message left right) a hs.1 hsource i j

/-- Every satisfying finite assignment has the native Merkle parent digest
on its output byte wires. The equations fix the tag 0x02, all 64 child
bytes, and the complete two-block FIPS padding. -/
theorem sound_bit {K : Type} [Field K] {kN kS cap extra : ℕ}
    (left right : Digest 32)
    (a : Option (Cell (paddedNode left right)) → K)
    (h : (circuit K left right).Holds a)
    (i : Fin 32) (j : Fin 8) :
    a (gateCell (paddedNode left right)
      (V2SHA256OutputPacking.digestGate
        (symbolicState (paddedNode left right)) i j)) =
      boolVal ((BitVec.ofNat 8
        ((V2WalletHash.oracle (kN := kN) (kS := kS) (cap := cap)
          (extra := extra) (.node left right)).digest i).val).getLsbD j.val) := by
  change a (gateCell (SHA256.pad (V2SHA256NodeInput.message left right)).toArray
    (V2SHA256OutputPacking.digestGate
      (symbolicState (SHA256.pad (V2SHA256NodeInput.message left right)).toArray)
      i j)) = _
  rw [V2SHA256NodeInput.oracle_node_digest]
  exact fixedDigestCircuit_sound_bit (V2SHA256NodeInput.message left right) a h i j

end GordieHowe.Folding.V2SHA256FlatNode
