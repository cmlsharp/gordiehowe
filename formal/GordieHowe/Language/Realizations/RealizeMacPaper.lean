-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.ModularMacBridge
public import GordieHowe.Foundations.Probability.ChallengeEventCount
public import GordieHowe.Headline

@[expose] public section

/-!
# The MAC's soundness, in the form of the paper's lemma

The paper's lemma on the MAC of a cross-field `equal` (`lem:core-mac`): (1) the checks over two
fields whose masked MACs give the same target agree, or the key is a root of the nonzero binding
polynomial `G`; (2) a nonzero `G` has the key as a root with probability at most `nch/2^w`.

* Part (1) in the field `GF(2^w)` is `MAC.binding`; at every key form over the two sides of a
  MAC it is `MacKeyForm.binding`; at a realized program it is
  `GordieHowe.RealizedProgram.crossHolds_or_macBad`, one statement over the three tails (hosted,
  two-tail, modular): the cross-field `equal` holds or the key form's bad event holds at the
  key's coordinates (`MacBad`).
* Part (2) is `MAC.probUniform_bindingEvent_le`, and at every key form
  `MacKeyForm.probUniform_bad_le`.
-/

namespace GordieHowe

open scoped NNReal ENNReal IOP
open IOP

namespace MAC

/-- **Paper `lem:core-mac`, part (2)**: the binding event of `k` chunks has the key as a root with
probability at most `k/|K|` over a uniform key (`ChallengeEvent.probUniform_badAt_le`; `k/2^w` in
`GF(2^w)`). -/
@[headline]
theorem probUniform_bindingEvent_le {K : Type} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}
    (XH XA : Fin k → K) (PH PA : K) :
    Pr[κ ← K : (bindingEvent XH XA PH PA).BadAt κ] ≤ ((k / Fintype.card K : ℝ≥0) : ℝ≥0∞) :=
  ChallengeEvent.probUniform_badAt_le (bindingEvent XH XA PH PA)

end MAC

-- Paper `lem:core-mac`, part (1), in the field `GF(2^w)`.
attribute [headline] MAC.binding

namespace RealizedProgram

variable {ir : RealizedProgram} {I : Interp} {primeNodes : ℕ → List String} {e : ir.Env I}
  {pid : ℕ} {c : CrossPred}

variable (ir) in
/-- **What the MAC's soundness reads of the environment, by the tail.** Hosted: `y` and the blind
read bits, one tail predicate holds, and the H half holds at the key vector where there is no H
predicate (`HostedTailHolds`). Two-tail: per field, one tail predicate of its check holds, its
operand reads bits in the field, and at odd characteristic its operand and blind read bits on the
integers too (`TwoTailHolds`, `MacSideHolds`). Modular: `y` reads bits, the quotient message's
coordinates are below the quotient's modulus and the H half holds at the key vector where there is
no H predicate (`ModularTailHolds`). The field `equal`s the soundness reads (the H predicate, the
modular rows, the carries' type predicate) are `ValueFacts`. -/
def MacTailHolds (e : ir.Env I) (pid : ℕ) (c : CrossPred) : Prop :=
  match c.real.tail with
  | .hosted t => ir.HostedTailHolds e pid c t
  | .twoTail t => ir.TwoTailHolds e pid c t
  | .modular t => ir.ModularTailHolds e c t

/-- **A realized cross-field `equal` holds, or the key is bad** (paper lemma on the MAC, part 1,
at a realized program): for a cross-field `equal` realized at its tail (`MacRealizable`), where
the tail's predicates and bits hold (`MacTailHolds`), the cross-field `equal` holds or the key
form's bad event holds at the key's coordinates (`MacBad`). -/
@[headline]
theorem crossHolds_or_macBad (F : ir.MacFacts I primeNodes) (hV : ir.ValueFacts (ir.reader e))
    (hc : ir.CrossAt pid c) (hok : ir.MacRealizable pid c)
    (hT : ir.MacTailHolds e pid c) :
    ir.HoldsWith (ir.reader e) (.cross c) ∨ ir.MacBad e c (macKeyCoords e c.real) := by
  unfold MacRealizable at hok
  unfold MacTailHolds at hT
  split at hok
  · rename_i t ht
    simp only [ht] at hT
    rcases (hok.sidesCheck F hV hc hT).agree_or_bad with hag | hbad
    · have hch := hag.chunks
      rw [macSides_hosted e ht] at hch
      exact .inl (hok.toMacHosted.holds_of_chunks F hc hok.char hT.yBits (hT.macFieldOk F) hch)
    · exact .inr hbad
  · rename_i t ht
    simp only [ht] at hT
    obtain ⟨q, hqB, -⟩ := hT.y.tail
    rcases (hok.sidesCheck F hc hT).agree_or_bad with hag | hbad
    · have hch := hag.chunks
      rw [macSides_twoTail e ht] at hch
      exact .inl (hok.toMacTwoCore.holds_of_chunks F hc hT.x.bits hT.y.bits
        (macFieldOk_of_sideTail F (sideTailB_lt hqB) hqB) hch)
    · exact .inr hbad
  · rename_i t ht
    simp only [ht] at hT
    rcases (hok.sidesCheck F hV hc hT).agree_or_bad with hag | hbad
    · have hch := hag.chunks
      rw [macSides_modular e ht] at hch
      exact .inl (hok.toMacHosted.holds_of_chunks F hc hok.char_gt_two hT.yBits
        ⟨_, hok.macFieldOk F hc⟩ hch)
    · exact .inr hbad

/-! ### The hypotheses' producers -/

/-- **`MacRealizable` at the hosted tail.** -/
theorem MacRealizable.of_hosted {t : HostedTail} (ht : c.real.tail = .hosted t)
    (h : ir.MacHostedOk pid c t) : ir.MacRealizable pid c := by
  unfold MacRealizable; rw [ht]; exact h

/-- **`MacRealizable` at the two-tail.** -/
theorem MacRealizable.of_twoTail {t : TwoTail} (ht : c.real.tail = .twoTail t)
    (h : ir.MacTwoTailOk pid c t) : ir.MacRealizable pid c := by
  unfold MacRealizable; rw [ht]; exact h

/-- **`MacRealizable` at the modular tail.** -/
theorem MacRealizable.of_modular {t : ModularTail} (ht : c.real.tail = .modular t)
    (h : ir.MacModularCore pid c t) : ir.MacRealizable pid c := by
  unfold MacRealizable; rw [ht]; exact h

/-- **`MacTailHolds` at the hosted tail.** -/
theorem MacTailHolds.of_hosted {t : HostedTail} (ht : c.real.tail = .hosted t)
    (h : ir.HostedTailHolds e pid c t) : ir.MacTailHolds e pid c := by
  unfold MacTailHolds; rw [ht]; exact h

/-- **`MacTailHolds` at the two-tail.** -/
theorem MacTailHolds.of_twoTail {t : TwoTail} (ht : c.real.tail = .twoTail t)
    (h : ir.TwoTailHolds e pid c t) : ir.MacTailHolds e pid c := by
  unfold MacTailHolds; rw [ht]; exact h

/-- **`MacTailHolds` at the modular tail.** -/
theorem MacTailHolds.of_modular {t : ModularTail} (ht : c.real.tail = .modular t)
    (h : ir.ModularTailHolds e c t) : ir.MacTailHolds e pid c := by
  unfold MacTailHolds; rw [ht]; exact h

end RealizedProgram

end GordieHowe
