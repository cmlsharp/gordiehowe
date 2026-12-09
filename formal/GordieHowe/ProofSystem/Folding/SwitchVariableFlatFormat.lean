-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatReaders
public import GordieHowe.ProofSystem.Folding.SwitchFlatFormat

@[expose] public section

/-!
# Byte codecs for a publicly pinned variable-query flat switch

The rate selector changes only verifier challenge cardinalities and the
next batch width. Parent and intermediate child trees still use one
unsalted 16-field-element leaf, sumcheck pairs use the canonical pair
codec, and a terminal child uses the full field-array disclosure codec.
-/

namespace GordieHowe.Folding.SwitchVariableFlatFormat

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain stageOf slotOf stageOf_lt)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchFlatFormat
  (Frame ShapeFrame tree plain disclosure)
open scoped Classical

variable {K : Type} [Field K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)
  {fb : ℕ} (FB : Codec.FieldBytes K fb)

def plainWrite (i : (spec state d sh q).MessageIdx) (hr : i.1.val ≠ 0)
    (hs : stageOf d i.1 < d)
    (hfinal : slotOf d i.1 = 9 → stageOf d i.1 + 1 = d) :
    WriteCodec ((spec state d sh q).Type i.1) := by
  have hn : i.1 ≠ 0 := fun h => hr (congrArg Fin.val h)
  by_cases h9 : slotOf d i.1 = 9
  · have ht : (spec state d sh q).Type i.1 = SwitchLink.Message K sh.finalK 16 := by
      simp [spec, hn, hs, h9, hfinal h9]
    exact (disclosure FB sh.finalK).mapEquiv (Equiv.cast ht)
  · have hp := i.2
    have hno : ¬(slotOf d i.1 = 0 ∨ slotOf d i.1 = 2 ∨ slotOf d i.1 = 4 ∨
        slotOf d i.1 = 6 ∨ slotOf d i.1 = 8 ∨ slotOf d i.1 = 10) := by
      intro hc
      simp [spec, hn, hc] at hp
    have hb : slotOf d i.1 < 11 := Nat.mod_lt _ (by decide)
    have hpairs : slotOf d i.1 = 1 ∨ slotOf d i.1 = 3 ∨
        slotOf d i.1 = 5 ∨ slotOf d i.1 = 7 := by omega
    have ht : (spec state d sh q).Type i.1 = (K × K) := by
      rcases hpairs with h | h | h | h <;> simp [spec, hn, hs, h]
    exact (WriteCodec.pairArray FB).mapEquiv (Equiv.cast ht)

noncomputable def frame (k : ℕ) (i : (spec state d sh q).MessageIdx) :
    ShapeFrame (messageShape state d sh q i) k fb := by
  unfold messageShape
  by_cases hr : i.1.val = 0
  · simp only [hr, ↓reduceDIte]
    exact tree FB k
  have hs := stageOf_lt d i.1 hr
  simp only [hr, hs, ↓reduceDIte]
  by_cases h9 : slotOf d i.1 = 9
  · simp only [h9, ↓reduceDIte]
    split
    next hinner => exact tree FB k
    next hinner => exact plain (plainWrite state d sh q FB i hr hs
      (fun _ => not_not.mp hinner)) k fb
  · simp only [h9, ↓reduceDIte]
    exact plain (plainWrite state d sh q FB i hr hs (fun h => (h9 h).elim)) k fb

noncomputable def bound (k : ℕ) : ℕ :=
  Finset.univ.sup fun i => (frame state d sh q FB k i).write.B

/-- Every authenticated leaf in this flat format has exactly sixteen
canonical field encodings, regardless of the public query schedule. -/
theorem leaf_length (k : ℕ) (i : (spec state d sh q).MessageIdx)
    (j : Fin ((messageShape state d sh q i).nTrees))
    (v : (messageShape state d sh q i).Leaf j) :
    (((frame state d sh q FB k i).leaf j).ser v).length = 16 * fb :=
  (frame state d sh q FB k i).leafLength j v

/-- The existing physical prover write codecs are exactly the fixed-rate
specialization, including their 512-byte leaves. -/
theorem frame_fixed (k : ℕ)
    (i : (spec state d sh (fixedQueries state d sh)).MessageIdx) :
    frame state d sh (fixedQueries state d sh) FB k i =
      SwitchFlatFormat.frame state d sh FB k i := by
  rfl

end GordieHowe.Folding.SwitchVariableFlatFormat
