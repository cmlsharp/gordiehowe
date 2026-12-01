-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.EvalNums
public import GordieHoweNative.Model.IOP.PartCharges

@[expose] public section

/-!
# The evaluation test's fractions and transcript numbers, as data

The fractions of the evaluation test's proof phase on a field of `q` elements with `q₁`
first-round challenges (`roundsFracs`, `proofFracs`), the proof phase's moves (`proofRounds`) and
the test's transcript numbers (`EvalNums.openingNums`), with no Mathlib import, so that the
figures' check can compute them. The fractions' values are the proof phase's charges
(`PolyTest.Eval.map_proofFracs`), and the proof phase has `proofRounds ν` moves
(`PolyTest.Eval.proofRounds_eq`), both in `GordieHowe/ProofSystem/PolyTest/EvalCharges.lean`.
-/

namespace GordieHowe.PolyTest.Eval

open IOP IOP.PartCharges

/-- **The fractions of the sumcheck rounds** on a field of `q` elements with `q₁` first-round
challenges. -/
def roundsFracs (q q₁ : Nat) : Nat → List Frac
  | 0 => []
  | ν + 1 => ⟨2, q₁⟩ :: List.replicate ν ⟨2, q⟩

/-- **The fractions of the proof phase** on a field of `q` elements with `q₁` first-round
challenges, `ν` rounds and the column fraction `col`. -/
def proofFracs (q q₁ ν : Nat) (col : Frac) : PartCharges Frac :=
  diag (⟨2, q⟩ :: ⟨1, q⟩ :: (roundsFracs q q₁ ν ++ [col]))

/-- **The moves of the proof phase** with `ν` rounds: `2 ν + 5`. -/
def proofRounds (ν : Nat) : Nat := 2 * ν + 5

end GordieHowe.PolyTest.Eval

namespace GordieHowe

/-- **The transcript numbers of the evaluation test** at the numbers `n` with `nW` witness rows
(so `nW + 2` data rows), `nL` linear rows and field width `fb`. -/
def EvalNums.openingNums (n : EvalNums) (nW nL fb : Nat) : FieldProof.OpeningTest.Nums where
  writeBytes fb := max (1 + fb) (max (2 * (1 + fb)) (9 + n.k * fb))
  commitWriteBytes fb := 9 + (n.k + n.s) * fb
  leafBytes fb := (1 + fb) + (9 + (nW + 2) * fb)
  queries := n.t
  leaves := n.N
  testElems := nW + nL
  commitElems := (nW + 2) * (n.s + 1)
  nCommit := 2
  nProof := PolyTest.Eval.proofRounds n.nu
  commitGrant := FieldProof.OpeningTest.elemsGrant ((nW + 2) * (n.s + 1)) fb
  proofGrant := FieldProof.OpeningTest.elemsGrant (nW + nL) fb

end GordieHowe
