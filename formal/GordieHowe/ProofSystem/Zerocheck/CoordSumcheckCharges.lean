-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.PartCharges
public import GordieHoweNative.ProofSystem.Zerocheck.CoordSumcheckCharges
public import GordieHowe.ProofSystem.Zerocheck.CoordSumcheckIP
public import GordieHowe.ProofSystem.FieldProof.Part

@[expose] public section

/-!
# The round charges of the coordinate sumcheck

The coordinate sumcheck after a masked reduction (`MaskedReduction.coordSumcheck`, at a bit layout
the bit phase `MaskedReduction.bitSumcheck`) charges each of its `m` rounds `2 / |K|`
(`coordSumcheckCharges`); as fractions on a field of `q` elements, `m` copies of `2 / q`
(`coordSumcheckFracs`, `map_coordSumcheckFracs`). The errors after the rounds
(`coordSumcheckError`) are within the masked reduction's charges followed by the rounds'
(`bounds_coordSumcheckError`). A part followed by the coordinate sumcheck is a part
(`Part.coordSumcheck`) with these charges after its own.
-/

namespace GordieHowe.FieldProof.MaskedReduction

open IOP IOP.PartCharges HashCircuit.Skip
open scoped NNReal

/-- **The charges of `m` coordinate-sumcheck rounds**: `m` copies of `2 / |K|`. -/
noncomputable def coordSumcheckCharges (K : Type) [Fintype K] (m : ℕ) : PartCharges ℝ≥0 :=
  diag (List.replicate m (2 / Fintype.card K))

/-- **The charges of `m` coordinate-sumcheck rounds sum to `2m/|K|`.** -/
theorem sum_coordSumcheckCharges (K : Type) [Fintype K] (m : ℕ) :
    (coordSumcheckCharges K m).sumList.sum = ((2 * m : ℕ) : ℝ≥0) / Fintype.card K := by
  simp only [coordSumcheckCharges, diag, List.sum_replicate, nsmul_eq_mul]
  push_cast
  rw [mul_div_assoc', mul_comm]

/-- **The fractions have the charges as values.** -/
theorem map_coordSumcheckFracs (K : Type) [Fintype K] {q : ℕ} (hq : Fintype.card K = q)
    (m : ℕ) : (coordSumcheckFracs q m).map Frac.val = coordSumcheckCharges K m := by
  subst hq
  simp only [coordSumcheckFracs, coordSumcheckCharges, map_diag, List.map_replicate, Frac.val,
    Nat.cast_ofNat]

/-- **The errors after `m` coordinate-sumcheck rounds are within the charges before them followed
by the rounds'.** -/
theorem bounds_coordSumcheckError (K : Type) [Field K] [Fintype K] {n : ℕ} {P : ProtocolSpec n}
    {ε : P.ChallengeIdx → ℝ≥0} {c : PartCharges ℝ≥0} (h : c.Bounds ε) (m : ℕ) :
    (c.append (coordSumcheckCharges K m)).Bounds (coordSumcheckError (K := K) m ε) :=
  h.append (bounds_const (altIndex (Fin 2 → K) K m) (2 / Fintype.card K))

end GordieHowe.FieldProof.MaskedReduction

namespace GordieHowe.FieldProof.Part

open IOP MaskedReduction
open scoped NNReal

variable {K ι : Type} [Field K] [Fintype ι] [Fintype K] [DecidableEq K] {Pub Wit V : Type}
  {cells : Wit → ι → K} [DecidableEq V] {m nw d : ℕ} {M : MaskedReduction K ι Pub Wit cells V 1}
  {Lv : Level K ι V}

/-- **A part followed by the coordinate sumcheck** at the layout `L`
(`MaskedReduction.coordSumcheck`): the part's relation, its errors then `2 / |K|` per round
(`Sound.coordSumcheck`), its charges then `m` copies of `2 / |K|`. -/
noncomputable def coordSumcheck (P : Part M Lv.view) (L : CoordLayout K ι V m nw d) :
    Part (M.coordSumcheck L Lv) Lv.view where
  sat := P.sat
  error := coordSumcheckError (K := K) m P.error
  sound := P.sound.coordSumcheck
  charges := P.charges.append (coordSumcheckCharges K m)
  bounds := bounds_coordSumcheckError K P.bounds m

/-- **How committed cells commit the honest coordinate sumcheck after a part**
(`MaskedReduction.Honest.coordSumcheck`) at honest coordinates `vals`: the part's pad values at its
pad cells, then the round pads at the layout's pad cells; the cells read the part's honest input and
the honest coordinates. The cells' reads take no pads, so the honest coordinates must not read the
part's pads: they are `v`, the same at every pad value (`hv`). A program whose honest coordinates
read the part's pads fails at `hv`. -/
def Commits.coordSumcheck {In : Type} {dom : Pub → In → Prop} {SM : M.Sim}
    {H : M.Honest Lv.view In dom SM} {Pd : Type} {pad : Pd → ι} (C : Part.Commits H pad)
    (L : CoordLayout K ι V m nw d) (vals : Pub → In → H.Pads → Fin nw → Fin d → K)
    (v : Pub → In → Fin nw → Fin d → K) (hv : ∀ p z π, vals p z π = v p z) :
    Part.Commits (H.coordSumcheck L vals)
      (Sum.elim pad fun r : Fin m × Fin 2 => L.pad r.1 r.2) where
  padValue π := Sum.elim (C.padValue π.1) fun r => π.2 r.1 r.2
  reads p z w := C.reads p z w ∧ L.values (Lv.view (cells w)) = v p z
  commits p z π w hr hp :=
    ⟨C.commits p z π.1 w hr.1 (congrArg (· ∘ Sum.inl) hp),
      ⟨fun i j => congrFun hp (Sum.inr (i, j)), hr.2.trans (hv p z π.1).symm⟩⟩

/-- **The sizes of a part followed by the coordinate sumcheck**: its moves and `2 m` more, its
linear rows and product triples. -/
def Size.coordSumcheck (S : Part.Size M) (L : CoordLayout K ι V m nw d) :
    Part.Size (M.coordSumcheck L Lv) where
  moves := S.moves + 2 * m
  n_eq := by
    change M.n + IOP.roundLength m = _
    rw [IOP.roundLength_eq, S.n_eq]
  lin := S.lin
  card_lin := S.card_lin
  quads := S.quads
  card_quads := S.card_quads

end GordieHowe.FieldProof.Part
