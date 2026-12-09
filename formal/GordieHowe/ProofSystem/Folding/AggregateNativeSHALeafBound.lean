-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHALeafPorts
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAPacket

@[expose] public section

/-! The exact slot renaming and 256 digest rows of
`SignedWalletHLeaves::bind_leaf`. Every satisfying outer assignment hashes
its own recovered nonce and 56 field words to the public leaf digest. -/

namespace GordieHowe.Folding.AggregateNativeSHALeafBound

open AggregateNativeSHAEmitter AggregateNativeSHAGates AggregateNativeSHATrace
open AggregateNativeSHAGenericSchedule AggregateNativeSHALeaf
open AggregateNativeSHALeafPorts V2SignedPrivateOuter
open GordieHowe.QROM

/-- Zero-based nonce-cell and word-bit indices in the committed message
become one-based corner slots. Source wire zero is the public one. -/
def slot (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ) (wire : ℕ) : ℕ :=
  if wire = 0 then 0
  else if wire = 1 then 1 + zeroCell
  else if h : wire < 514 then 1 + nonceCell ⟨wire - 2, by omega⟩
  else 1 + firstWord + (wire - 514)

private theorem slot_nonce (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (j : Fin 512) :
    slot zeroCell firstWord nonceCell (2 + j.val) = 1 + nonceCell j := by
  simp [slot, show 2 + j.val ≠ 1 by omega, show 2 + j.val < 514 by omega]

private theorem slot_word (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (r : Fin 56) (b : Fin 128) :
    slot zeroCell firstWord nonceCell (514 + 128 * r.val + b.val) =
      1 + firstWord + 128 * r.val + b.val := by
  simp [slot, show 514 + 128 * r.val + b.val ≠ 1 by omega,
    show ¬ 514 + 128 * r.val + b.val < 514 by omega]
  omega

def pinRow (output : ℕ) (claimed : Bool) : List (ℕ × ℕ) :=
  (output, 0) :: (if claimed then [(0, 0)] else [])

def digestBit (d : Fin 32 → Byte) (i : Fin 256) : Bool :=
  (BitVec.ofNat 8 (d ⟨i.val / 8, by omega⟩).val).getLsbD (i.val % 8)

private theorem pinned_output (v : ℕ → GF2_256) (hone : v 0 = 1)
    (out : ℕ) (b : Bool) (h : termSum v (pinRow out b) = 0) :
    extractedBits v out = b := by
  cases b with
  | false =>
    have hzero : v out = 0 := by simpa [termSum, pinRow, termValue, hone] using h
    simp [extractedBits, hzero]
  | true =>
    have hsum : v out + 1 = 0 := by simpa [termSum, pinRow, termValue, hone] using h
    have hfield : v out = 1 := calc
      v out = (v out + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 := by rw [hsum, zero_add]
    simp [extractedBits, hfield]

theorem digestBit_ext {d e : Fin 32 → Byte}
    (h : ∀ i : Fin 256, digestBit d i = digestBit e i) : d = e := by
  funext j
  apply Fin.ext
  suffices hh : BitVec.ofNat 8 (d j).val = BitVec.ofNat 8 (e j).val by
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (d j).isLt,
      Nat.mod_eq_of_lt (e j).isLt] using congrArg BitVec.toNat hh
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  let i : Fin 256 := ⟨8 * j.val + b, by have := j.isLt; omega⟩
  have hbyte : i.val / 8 = j.val := by dsimp [i]; omega
  have hbit : i.val % 8 = b := by dsimp [i]; omega
  simpa only [digestBit, hbyte, hbit] using h i

private theorem bit_boolean (b : Bool) : bit b = 0 ∨ bit b = 1 := by
  cases b <;> simp [bit]

private theorem read_bit (x : GF2_256) (b : Bool) (h : x = bit b) :
    decide (x = 1) = b := by
  cases b <;> simp [h, bit]

/-- Acceptance of the reindexed native gates and public digest equations
identifies the whole 32-byte digest. Input ports are the actual nonce and
word bit slots allocated by the compact backend. -/
theorem bound_digest
    (trace : Trace) (outputs : Array ℕ) (htrace : trace.shapeCheck = true)
    (hshape : leafCheck trace outputs = true) (hfinal : leafFinalFeedCheck = true)
    (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v (1 + zeroCell) = 0)
    (nonce : Nonce) (words : PayloadBits) (claimed : Fin 32 → Byte)
    (hnonce : ∀ j : Fin 512, v (1 + nonceCell j) =
      bit ((BitVec.ofNat 8 (nonce ⟨j.val / 8, by omega⟩).val).getLsbD (j.val % 8)))
    (hwords : ∀ (r : Fin 56) (b : Fin 128),
      v (1 + firstWord + 128 * r.val + b.val) = bit (words r b))
    (hgates : ∀ i : Fin trace.gateCount, termSum v
      (AggregateNativeSHAPacket.rewire (slot zeroCell firstWord nonceCell) (trace.row i.val)) = 0)
    (hpins : ∀ i : Fin 256, termSum v (pinRow
      (slot zeroCell firstWord nonceCell (outputs[i.val]!)) (digestBit claimed i)) = 0) :
    claimed = V2WalletHash.SHA256.digest (message nonce (encodedRows words)) := by
  let w := v ∘ slot zeroCell firstWord nonceCell
  have wone : w 0 = 1 := by simpa [w, slot] using hone
  have wzero : w 1 = 0 := by simpa [w, slot] using hzero
  have wn (j : Fin 512) : w (2 + j.val) =
      bit ((BitVec.ofNat 8 (nonce ⟨j.val / 8, by omega⟩).val).getLsbD (j.val % 8)) := by
    simpa [w, slot_nonce] using hnonce j
  have ww (r : Fin 56) (b : Fin 128) :
      w (514 + 128 * r.val + b.val) = bit (words r b) := by
    simpa [w, slot_word] using hwords r b
  have hbase : ∀ j < trace.base, w j = 0 ∨ w j = 1 := by
    intro j hj
    rw [leafCheck_base trace outputs hshape] at hj
    by_cases h0 : j = 0
    · exact Or.inr (h0 ▸ wone)
    by_cases h1 : j = 1
    · exact Or.inl (h1 ▸ wzero)
    by_cases hn : j < 514
    · let z : Fin 512 := ⟨j - 2, by omega⟩
      have heq : j = 2 + z.val := by dsimp [z]; omega
      rw [heq, wn]
      exact bit_boolean _
    · let r : Fin 56 := ⟨(j - 514) / 128, by omega⟩
      let b : Fin 128 := ⟨(j - 514) % 128, Nat.mod_lt _ (by decide)⟩
      have heq : j = 514 + 128 * r.val + b.val := by dsimp [r, b]; omega
      rw [heq, ww]
      exact bit_boolean _
  apply digestBit_ext
  intro i
  have hout := digest_of_word_ports trace outputs htrace hshape hfinal w wone wzero hbase
    (fun j => (AggregateNativeSHAPacket.eval_rewire v _ _).symm.trans (hgates j))
    nonce words (fun j => read_bit _ _ (wn j)) (fun r b => read_bit _ _ (ww r b)) i
  exact (pinned_output v hone _ _ (hpins i)).symm.trans hout

end GordieHowe.Folding.AggregateNativeSHALeafBound
