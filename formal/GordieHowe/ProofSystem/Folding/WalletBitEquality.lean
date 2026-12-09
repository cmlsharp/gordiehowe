-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFields
public import GordieHowe.Foundations.Algebra.AffineForm
public import GordieHowe.Foundations.Probability.PackingCollision

@[expose] public section

/-!
# Equality of packet bits committed over fields of different characteristic

Fix both root commitments before drawing a binary-field element. Group the
common byte tape into 256-bit words in a public order. Its polynomial hash
at the draw is one affine opening over the binary field. In the odd field,
each of the 256 output bits is the parity of a public subset of input bits.
Disclose the 256 integer population counts. The odd commitment opens them
as linear forms and the binary commitment opens the parity digest derived
from the same integers. A bound below the odd characteristic prevents wrap.
The responses introduce no extra committed witness after the challenge.
-/

namespace GordieHowe.Folding.WalletBitEquality

open Polynomial
open scoped Classical

abbrev Bits (m : ℕ) := Fin m → Fin 256 → Bool
abbrev Cell (m : ℕ) := Fin m × Fin 256
abbrev Counts (m : ℕ) := Fin 256 → Fin (m * 256 + 1)

variable {m : ℕ}

def cells (K : Type) [Zero K] [One K] (x : Bits m) (c : Cell m) : K :=
  if x c.1 c.2 then 1 else 0

def word (x : Bits m) (j : Fin m) : GF2_256 :=
  ∑ i, if x j i then gf2_256E i else 0

def fingerprint (r : GF2_256) (x : Bits m) := RecordPacking.pack r (word x)

def weight (r : GF2_256) (j : Fin m) (i : Fin 256) : GF2_256 :=
  r ^ j.val * gf2_256E i

def count (r : GF2_256) (x : Bits m) (t : Fin 256) : ℕ :=
  ∑ j, ∑ i, if x j i ∧ gf2_256Unpack (weight r j i) t then 1 else 0

theorem count_le (r : GF2_256) (x : Bits m) (t : Fin 256) : count r x t ≤ m * 256 := by
  unfold count
  calc _ ≤ ∑ _ : Fin m, ∑ _ : Fin 256, 1 :=
         Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => by split <;> omega
       _ = _ := by simp

def honest (r : GF2_256) (x : Bits m) : Counts m :=
  fun t => ⟨count r x t, Nat.lt_succ_of_le (count_le r x t)⟩

/-- Natural-number casts in the characteristic-two field retain the parity. -/
def digest (s : Counts m) : GF2_256 := ∑ t, ((s t).val : GF2_256) * gf2_256E t

def binaryForm (r : GF2_256) : AffineForm GF2_256 (Cell m) :=
  AffineForm.sumFin fun j => AffineForm.sumFin fun i => weight r j i • AffineForm.var (j,i)

def oddForm (r : GF2_256) (t : Fin 256) : AffineForm GoldilocksExt4 (Cell m) :=
  AffineForm.sumFin fun j => AffineForm.sumFin fun i =>
    if gf2_256Unpack (weight r j i) t then AffineForm.var (j,i) else 0

theorem eval_binary (r : GF2_256) (x : Bits m) :
    (binaryForm r).eval (cells GF2_256 x) = fingerprint r x := by
  simp only [binaryForm, fingerprint, RecordPacking.pack, word, AffineForm.eval_sumFin,
    AffineForm.eval_smul, AffineForm.eval_var, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x j i <;> simp [cells, weight, h]

theorem eval_odd (r : GF2_256) (x : Bits m) (t : Fin 256) :
    (oddForm r t).eval (cells GoldilocksExt4 x) = (count r x t : GoldilocksExt4) := by
  simp only [oddForm, count, AffineForm.eval_sumFin, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x j i <;> by_cases h : gf2_256Unpack (weight r j i) t <;> simp [cells,hx,h]

theorem digest_honest (r : GF2_256) (x : Bits m) : digest (honest r x) = fingerprint r x := by
  simp only [digest, honest, count, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [fingerprint, RecordPacking.pack, word, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x j i
  · simp only [hx, true_and, ↓reduceIte]
    convert gf2_256_pack_unpack (weight r j i) using 1
    · apply Finset.sum_congr rfl
      intro t _
      split <;> simp_all
    · rfl
  · simp [hx]

theorem odd_injective {x y : ℕ} (hx : x < pGold) (hy : y < pGold)
    (h : (x : GoldilocksExt4) = (y : GoldilocksExt4)) : x = y := by
  have he : (x : ZMod pGold) = y := injective_algebraMap_goldilocksExt4 (by simpa using h)
  simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using he

/-- The two claims sent to the code switches share the same public counts. -/
def Checks (r : GF2_256) (a h : Bits m) (s : Counts m) : Prop :=
  (∀ t, (oddForm r t).eval (cells GoldilocksExt4 a) = ((s t).val : GoldilocksExt4)) ∧
    (binaryForm r).eval (cells GF2_256 h) = digest s

theorem complete (r : GF2_256) (x : Bits m) : Checks r x x (honest r x) :=
  ⟨eval_odd r x, (eval_binary r x).trans (digest_honest r x).symm⟩

theorem equal_fingerprint (size : m * 256 < pGold) {r : GF2_256} {a h : Bits m}
    {s : Counts m} (ok : Checks r a h s) : fingerprint r a = fingerprint r h := by
  have hs : honest r a = s := by
    funext t
    apply Fin.ext
    apply odd_injective ((count_le r a t).trans_lt size) (Nat.le_of_lt_succ (s t).isLt |>.trans_lt size)
    exact (eval_odd r a t).symm.trans (ok.1 t)
  exact (digest_honest r a).symm.trans ((congrArg digest hs).trans (ok.2.symm.trans (eval_binary r h)))

theorem mismatch_count (size : m * 256 < pGold) (a h : Bits m) (ne : a ≠ h) :
    (Finset.univ.filter fun r => ∃ s, Checks r a h s).card ≤ m - 1 := by
  let A := List.ofFn (word a)
  let H := List.ofFn (word h)
  have ha : A.length = m := List.length_ofFn
  have hh : H.length = m := List.length_ofFn
  have hn : A ≠ H := fun eq => ne (funext fun j =>
    gf2_256_pack_injective _ _ (congrFun (List.ofFn_injective eq) j))
  refine (Finset.card_le_card ?_).trans (card_packCollide_le ha hh hn)
  intro r hr
  obtain ⟨s,ok⟩ := (Finset.mem_filter.mp hr).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [packWith_pow_eq_pack r A ha, packWith_pow_eq_pack r H hh]
  simpa only [fingerprint, A, H, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt,
    ↓reduceDIte, Option.getD_some] using equal_fingerprint size ok

end GordieHowe.Folding.WalletBitEquality
