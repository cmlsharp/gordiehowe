-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Response
public import GordieHowe.Model.IOP.ValueFamily
public import GordieHowe.ProofSystem.FieldProof.UniformSim

@[expose] public section

/-!
# The honest Frobenius response

* `respProver`: the honest prover on the source values `x` and the mask `r`: after the point
  `δ` it sends `r + Σ_i δ_i x_i`. As a function of `r` it is a value family at every point,
  the zero vector included (`valuesBijective_respProver`): `r ↦ r + Σ_i δ_i x_i` is a
  translation of `K`.
* `sim`: the simulator, the honest prover at zero source values, on the mask as its coin (its
  response is the coin itself).
* `FrobCommits`: the cells hold the source and square values of the honest input and the mask
  pair `(r, r ^ 2)`. `exists_frobCommits`: such cells exist when the mask cells are fresh.
* `honest`: the honest prover on cells whose squaring relations hold, complete at every point
  (`outHolds_respProver`, characteristic 2) and simulated by `sim` at every point (`hvzk`).

The mask `r` is the honest prover's own pad: no other reduction's prover receives it as a pad, and
under composition (`FieldProof.MaskedReduction.Honest.append`) a later prover's transcript has its
simulator's law at every value of `r`, so `r` enters no other sent value's law.
-/

namespace GordieHowe.Frobenius

open IOP IOP.ProtocolSpec IOP.CausalTranscript

variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}

/-- **The honest Frobenius response** on the source values `x` and the mask `r`: the point, then
`r + Σ_i δ_i x_i`.

Running time: `n` multiplications and additions in `K`. This running time is argued here, not
proved in Lean. -/
def respProver (x : Fin n → K) (r : K) : CausalTranscript (frobSpec K n) :=
  (chT (Fin n → K)).append fun t => msgT (r + ∑ i, oneValue t i * x i)

/-- **The honest response is a value family in the mask** at every point: the response is the
mask translated by `Σ_i δ_i x_i`. No condition on the point. -/
theorem valuesBijective_respProver (x : Fin n → K) : ValuesBijective (respProver x) :=
  valuesBijective_oneChallenge_appendDep _ fun t =>
    valuesBijective_oneMessage_equiv (Equiv.addRight (∑ i, oneValue t i * x i))

/-- **The response of the honest prover** is the mask plus `Σ_i δ_i x_i` at the point `δ` of the
transcript. -/
theorem oneValue_right_respProver (x : Fin n → K) (r : K) (ch : (frobSpec K n).Challenges) :
    oneValue ((respProver x r).transcript ch).right =
      r + ∑ i, oneValue ((respProver x r).transcript ch).left i * x i := by
  rw [respProver, append_right, append_left]
  rfl

variable [Fintype K] [DecidableEq K]

/-- **The honest response has the simulator's law at every point**, the zero vector included:
under a uniform mask, the transcript at `ch` has the law of the transcript at zero source values. -/
theorem identDistrib_respProver (x : Fin n → K) (ch : (frobSpec K n).Challenges) :
    (fun r => (respProver x r).transcript ch) =ᵈ (fun r => (respProver 0 r).transcript ch) :=
  identDistrib_of_valuesBijective (valuesBijective_respProver x) (valuesBijective_respProver 0) ch

variable {Pub Wit Z : Type} {cells : Wit → ι → K}

/-- **The simulator of the Frobenius response**: the honest prover at zero source values, the
mask as its coin. The honest transcript has its law at every point (`honest`, `hvzk`).

Running time: constant (a copy of the point and of the coin). This running time is argued here,
not proved in Lean. -/
def sim (C : FrobCells ι n) : (response (Pub := Pub) (cells := cells) (Z := Z) C).Sim where
  SimCoins := K
  sim _ ch r := (respProver 0 r).transcript ch

/-- **The cells commit the honest input `z` and the mask `r`**: the mask cell holds `r`, the cell
`b` holds `r ^ 2`, and the source and square cells hold the values of `z`. -/
structure FrobCommits (C : FrobCells ι n) (z : ι → K) (r : K) (x : ι → K) : Prop where
  /-- The mask cell holds the mask. -/
  mask : x C.mask = r
  /-- The cell `b` holds the mask's square. -/
  maskSq : x C.maskSq = r ^ 2
  /-- The source cells hold the honest input. -/
  src : ∀ i, x (C.src i) = z (C.src i)
  /-- The square cells hold the honest input. -/
  tgt : ∀ i, x (C.tgt i) = z (C.tgt i)

/-- **Committing cells exist** when the mask cells are fresh: the honest input with the mask pair
written into the mask cells. -/
theorem exists_frobCommits [DecidableEq ι] (C : FrobCells ι n) (hC : C.Fresh) (z : ι → K)
    (r : K) : ∃ x, FrobCommits C z r x := by
  obtain ⟨hne, hi⟩ := hC
  refine ⟨Function.update (Function.update z C.mask r) C.maskSq (r ^ 2),
    ⟨?_, ?_, fun i => ?_, fun i => ?_⟩⟩
  · rw [Function.update_of_ne hne, Function.update_self]
  · rw [Function.update_self]
  · rw [Function.update_of_ne (hi i).2.1, Function.update_of_ne (hi i).1]
  · rw [Function.update_of_ne (hi i).2.2.2, Function.update_of_ne (hi i).2.2.1]

/-- **Completeness of the honest response** in characteristic 2: on an honest input whose squaring
relations hold, with cells that commit it and the mask, the two rows hold at every point. -/
theorem outHolds_respProver [CharP K 2] (C : FrobCells ι n) (view : (ι → K) → Z → K) (p : Pub)
    (z : ι → K) (hz : C.ChainsAt z) (r : K) (x : ι → K) (hx : FrobCommits C z r x)
    (ch : (frobSpec K n).Challenges) :
    (response (Pub := Pub) (cells := cells) (Z := Z) C).OutHolds view p
      ((respProver (fun i => z (C.src i)) r).transcript ch) x := by
  refine (outHolds_response_iff C view p _ x).mpr ?_
  rw [hx.mask, hx.maskSq, oneValue_right_respProver]
  have hs : (fun i => x (C.src i)) = fun i => z (C.src i) := funext hx.src
  have ht : (fun i => x (C.tgt i)) = fun i => z (C.src i) ^ 2 :=
    funext fun i => (hx.tgt i).trans (hz i)
  rw [hs, ht]
  exact frobRows_honest r _ _

/-- **The honest Frobenius response** in characteristic 2: on an honest input `z` whose squaring
relations hold, the uniform mask as its pad, simulated by `sim` at every point. -/
def honest [CharP K 2] (C : FrobCells ι n) (view : (ι → K) → Z → K) :
    (response (Pub := Pub) (cells := cells) (Z := Z) C).Honest view (ι → K)
      (fun _ z => C.ChainsAt z) (sim C) where
  Pads := K
  prover _ z r := respProver (fun i => z (C.src i)) r
  Commits _ z r w := FrobCommits C z r (cells w)
  complete p z hz r w hw ch := outHolds_respProver C view p z hz r (cells w) hw ch
  identDistrib _ z ch := identDistrib_respProver (fun i => z (C.src i)) ch

/-- The message types of the Frobenius response are finite. -/
instance response_typeFintype (C : FrobCells ι n) :
    ∀ i, Fintype ((response (Pub := Pub) (cells := cells) (Z := Z) C).spec.Type i) :=
  inferInstanceAs (∀ i, Fintype ((frobSpec K n).Type i))

/-- The message types of the Frobenius response are nonempty. -/
instance response_typeNonempty (C : FrobCells ι n) :
    ∀ i, Nonempty ((response (Pub := Pub) (cells := cells) (Z := Z) C).spec.Type i) :=
  inferInstanceAs (∀ i, Nonempty ((frobSpec K n).Type i))

/-- **The Frobenius response is honest-verifier zero knowledge with error `0`** with respect to
the uniform simulator, at every point (no exception at `δ = 0`): under uniform challenges and a
uniform mask, the honest transcript is a uniform full transcript. -/
theorem hvzk [CharP K 2] (C : FrobCells ι n) (view : (ι → K) → Z → K) :
    (honest (Pub := Pub) (cells := cells) C view).UniformHVZK :=
  FieldProof.MaskedReduction.Honest.SimBijective.uniformHVZK fun _ =>
    valuesBijective_respProver 0

end GordieHowe.Frobenius
