-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.PartCharges
public import GordieHoweNative.ProofSystem.RingSwitching.Frobenius.Charges
public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Response
public import GordieHowe.ProofSystem.FieldProof.Part

@[expose] public section

/-!
# The round charge of the Frobenius response

The errors of the Frobenius response (`Frobenius.error`): `1 / |K|` at the point, none at the
response. They are within the one charge `1 / |K|` (`bounds_error`, `charges`); as a fraction on a
field of `q` elements `⟨1, q⟩` (`fracs`, `map_fracs`). The response has two moves (`rounds`,
`rounds_eq`), two linear rows and no product triple (`size`). In characteristic two it is a part
of a domain's proof (`part`): the squaring relations on the committed cells, with its errors
within its charge.
-/

namespace GordieHowe.Frobenius

open IOP IOP.ProtocolSpec IOP.PartCharges
open scoped NNReal

/-- **The charge of the Frobenius response**: `1 / |K|`. -/
noncomputable def charges (K : Type) [Fintype K] : PartCharges ℝ≥0 :=
  diag [1 / Fintype.card K]

/-- **The errors of the Frobenius response are within its charge.** -/
theorem bounds_error (K : Type) [Field K] [Fintype K] (n : ℕ) :
    (charges K).Bounds (error K n) :=
  (bounds_verifier (Fin n → K) (1 / Fintype.card K)).append
    (bounds_none (fun _ : (one .P_to_V K).ChallengeIdx => (0 : ℝ≥0)))

/-- **The fraction has the charge as value.** -/
theorem map_fracs (K : Type) [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    (fracs q).map Frac.val = charges K := by
  subst hq
  simp [fracs, charges, map_diag, Frac.val]

/-- **The moves of the Frobenius response**: two. -/
def rounds : ℕ := 2

/-- The response's protocol (`frobSpec`) has `rounds` moves. -/
theorem rounds_eq : length = rounds := rfl

variable {K ι : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] {n : ℕ}
  {Pub Wit Z : Type} {cells : Wit → ι → K}

/-- **The Frobenius response as a part** in characteristic two, at the cells `C` of `n` squaring
relations: the squaring relations on the committed cells (`FrobCells.ChainsAt`), the errors
`error`, the charge `1 / |K|`. -/
noncomputable def part [CharP K 2] (C : FrobCells ι n) (view : (ι → K) → Z → K) :
    FieldProof.Part (response (Pub := Pub) (cells := cells) (Z := Z) C) view where
  sat _ w := C.ChainsAt (cells w)
  error := error K n
  sound := sound C view
  charges := charges K
  bounds := bounds_error K n

/-- **The sizes of the Frobenius response**: two moves, two linear rows, no product triple. -/
def size (C : FrobCells ι n) :
    FieldProof.Part.Size (response (Pub := Pub) (cells := cells) (Z := Z) C) where
  moves := rounds
  n_eq := rfl
  lin := 2
  card_lin := Fintype.card_fin 2
  quads := 0
  card_quads := Fintype.card_empty

end GordieHowe.Frobenius
