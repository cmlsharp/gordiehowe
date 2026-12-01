-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.QuadRule

@[expose] public section

/-!
# The single-hand round rule

The single-hand sumcheck round (`lib/sumcheck/single_hand.h`, round step 2) as a degree-two round
rule (`GordieHowe.Sumcheck.Rule`): the message `(c₀, c₁)` with incoming claim `c` is the quadratic
`c₀ + c₁ X + (c − c₀) X²`, read back as `p(0) + [X²] p` (`shRule`); its value at the challenge is
the claim update `shUpdate`.
-/
namespace GordieHowe.GKR.SingleHand

open Polynomial GordieHowe.Sumcheck

/-- **The single-hand round rule** (`lib/sumcheck/single_hand.h`, round step 2): the message
`(c₀, c₁)` with incoming claim `c` is the quadratic `c₀ + c₁ X + (c − c₀) X²`, and the claim is
read back as `p(0) + [X²] p`. -/
noncomputable def shRule (K : Type) [Field K] : Rule K (K × K) where
  resp c m := C (c - m.1) * X ^ 2 + C m.2 * X + C m.1
  read := (lcoeff K 0 + lcoeff K 2).toAddMonoidHom
  natDegree_resp _ _ := natDegree_quadratic_le
  read_resp c m := by
    change (C (c - m.1) * X ^ 2 + C m.2 * X + C m.1).coeff 0 +
      (C (c - m.1) * X ^ 2 + C m.2 * X + C m.1).coeff 2 = c
    rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C_mul_X, coeff_C, coeff_C]
    simp

/-- **The single-hand claim update** at the challenge `z`: `z² c + (1 − z²) c₀ + z c₁`
(`lib/sumcheck/single_hand.h`, round step 2). -/
def shUpdate {K : Type} [Field K] (c : K) (m : K × K) (z : K) : K :=
  z ^ 2 * c + (1 - z ^ 2) * m.1 + z * m.2

/-- The single-hand response at `z` is the claim update. -/
theorem eval_shRule_resp {K : Type} [Field K] (c : K) (m : K × K) (z : K) :
    ((shRule K).resp c m).eval z = shUpdate c m z := by
  simp only [shRule, shUpdate, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

end GordieHowe.GKR.SingleHand
