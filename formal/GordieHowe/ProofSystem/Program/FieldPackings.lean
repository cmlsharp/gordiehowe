-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldPacking
public import GordieHowe.ProofSystem.GKR.ConcreteNodes
public import GordieHowe.ProofSystem.Zerocheck.ZeroOneTwoNodes
public import GordieHowe.Applications.MLDSA44.Fields.MLDSANative6Relative
public import GordieHowe.Applications.MLDSA44.Fields.MLDSANative11
public import GordieHowe.Applications.FieldInterps.Odd
public import GordieHowe.Applications.FieldInterps.Subfields
public import GordieHowe.Applications.Shared.Tableaux
public import GordieHowe.Language.RealizedProgram.Interval
public import GordieHowe.Language.RealizedProgram.WithPlan
public import GordieHowe.Foundations.Fields.GoldilocksRelative
public import GordieHowe.Foundations.Fields.GoldilocksCoords
public import GordieHowe.Applications.Configuration.AlgebraSetups
public import GordieHowe.Language.Export.Valid
public import GordieHowe.Foundations.Fields.GoldilocksQuarticRelative
public import GordieHowe.Applications.FieldInterps.Basic
public import GordieHowe.Applications.FieldInterps.GF256
public import GordieHowe.Applications.FieldInterps.Fq20
public import GordieHowe.Foundations.Algebra.RelativePackingBijective
public import GordieHowe.ProofSystem.Program.EdgeBasis
public import GordieHoweNative.Language.FieldEdges
public import GordieHowe.Applications.Shared.TableauFq20
public import GordieHowe.Applications.Falcon512.Ring.Native.System.Params

@[expose] public section

/-!
# GordieHowe: the packing facts of the field interpretations

The packing facts (`FieldInterp.Packing`) of a field interpretation whose nodes are its subfields
(`subfieldNode`), from a program's exported stage bases `B` (`EdgeBasis.EdgeBases`) read through
its key's code arithmetic and a homomorphism `h` of it into the field (`subfieldPacking`). Every
field realizes its edges the one way `EdgeBasis.edges` does: an edge `F_{p^m} <d F_{p^(m d)}`
whose bases in `B` pass their check, in the stage basis they give, with subfield masks over `S0`
in the field's basis of `K` over `S0` (the C++ `ExtensionBasis`) or squaring-chain masks over
`GF(2)`; a bit edge's basis is the field's bit basis (`FieldKey.bitBasisN`). A node's degree is the
compiler's (`Subfields.nodeDegN`). The rest are the field's own facts, given by its key
(`FieldKey.packing`): the relative basis over `S0`, the evaluation points, the skip domains, the
sumcheck nodes.

* **The binary fields** read the bits of a node in its bit basis (`binary_bits`): the designated
  subfield `GF(2^16)` in the powers of its generator (`gf128_packedBits`, `gf256_packedBits`),
  any other subfield in the basis of `SubfieldInfo` (`binaryCoord_basis`, by linearity).
* **The odd fields** read no bits and have no bit basis (`odd_bits`).
* The skip domains: `field_skip.h`'s for the binary fields (`gf128Skip`, `gf256Skip`), the
  integers below the characteristic for the odd fields (`integerSkip`).
-/

namespace GordieHowe.RealizedProgram

open Export PackingStage RelativePacking PEdge GKR.Fold EdgeBasis

/-! ## The packing facts of a field of subfield nodes -/

section Generic

/-- **The bit-basis hypothesis of a field** (`EdgeBasis.edges_coord_eq`): at every node `s` of
degree `dd` with a bit basis `b` (`FieldKey.bitBasisN`), the bits of `Σ_i b_i c_i` are `c`. -/
def BitsRead (F : FieldInterp) (k : FieldKey) (p n : ℕ) [ExpChar F.K p] : Prop :=
  ∀ dd b, k.bitBasisN dd = some b → ∀ s, Subfields.nodeDegN p n F.spec.name s = some dd →
    ∀ (c : Fin dd → fixedField F.K p 1) (j : Fin dd),
      (if F.coord s (∑ i : Fin dd, F.decode (b.getD i 0) * (c i : F.K)) j then 1 else 0 : F.K) =
        c j

/-- **The packing facts of a field whose nodes are its subfields** (`subfieldNode`, `hnode`), of
key `k`: the exported edges (`EdgeBasis.edges`, with the key's bit bases `FieldKey.bitBasisN`)
with masks over `S0 = F_{p^s0}` in the relative basis `γ`, the node degrees the compiler's
(`Subfields.nodeDegN`), the bits read in the bit bases (`hbits`), and the field's evaluation
points, skip domains and sumcheck nodes. -/
@[instance_reducible]
def subfieldPacking (F : FieldInterp) (k : FieldKey) {p n s0 r : ℕ} [ExpChar F.K p]
    [RelFrobeniusOrder F.K p s0 r] [Fintype (fixedField F.K p s0)]
    (hcard : Fintype.card F.K = p ^ n) (hs0 : s0 ∣ n) (γ : RelativeBasis F.K p s0 r)
    (hnode : F.node = subfieldNode F.K p n F.spec.name) (hbits : BitsRead F k p n)
    (hadd : F.BitsAdditive) (q : ℕ) (points : Ligero.Relative.Shape.Points F.K q)
    (points_mem : ∀ a, points.pt a ∈ fixedField F.K p s0)
    (skip : (w D : ℕ) → Option (Sumcheck.FieldSkip.SkipPoints F.K w D))
    (nodes : Option (Sumcheck.Nodes F.K)) (h : k.code.Hom F.decode) (B : EdgeBases) :
    F.Packing where
  p := p
  n := n
  card_eq := hcard
  s0 := s0
  s0_dvd := hs0
  decS0 := fun x => decidableMemFixedField x
  edge := edges h hcard γ k.bitBasisN B
  edge_residual := edges_residualFree h hcard γ _ B
  edge_subfield := edges_productFree h hcard γ _ B
  nodeDeg := Subfields.nodeDegN p n F.spec.name
  node_eq _ _ hm := by
    rw [hnode]
    exact subfieldNode_eq hm
  q := q
  points := points
  points_mem := points_mem
  coord_eq := edges_coord_eq h hcard γ _ B F.coord _ hbits
  bitsAdditive := hadd
  skip := skip
  nodes := nodes

/-- **The packing descriptor of `subfieldPacking` is its shape descriptor** when the exported
bases pass their checks (`edgeBasesB`): its edges are realized at their shape
(`EdgeBasis.edges_isSome`) with the mask cells `EdgeBasis.maskNums` (`EdgeBasis.edges_masks`). -/
theorem subfieldPacking_desc_eq {F : FieldInterp} {k : FieldKey} {p n s0 r : ℕ}
    {_ : ExpChar F.K p} {_ : RelFrobeniusOrder F.K p s0 r} {_ : Fintype (fixedField F.K p s0)}
    {hcard : Fintype.card F.K = p ^ n} {hs0 : s0 ∣ n} {γ : RelativeBasis F.K p s0 r}
    {hnode : F.node = subfieldNode F.K p n F.spec.name} {hbits : BitsRead F k p n}
    {hadd : F.BitsAdditive} {q : ℕ} {points : Ligero.Relative.Shape.Points F.K q}
    {points_mem : ∀ a, points.pt a ∈ fixedField F.K p s0}
    {skip : (w D : ℕ) → Option (Sumcheck.FieldSkip.SkipPoints F.K w D)}
    {nodes : Option (Sumcheck.Nodes F.K)} {h : k.code.Hom F.decode} {B : EdgeBases}
    (hB : edgeBasesB k.code p k.bitBasisN B = true) (D : PackingDesc) :
    (subfieldPacking F k hcard hs0 γ hnode hbits hadd q points points_mem skip nodes h B).desc D =
      (subfieldPacking F k hcard hs0 γ hnode hbits hadd q points points_mem skip nodes h B).shapeDesc
        (shapeB p n s0 B) (maskNums (r := r)) D :=
  FieldInterp.Packing.desc_eq_shapeDesc _ _ _ (edges_isSome h hcard γ _ B hB)
    (edges_masks h hcard γ _ B hB) D

/-- **A field of no bit bases reads its bits vacuously** (an odd field, `FieldKey.bitBasisN_of_ne_two`
none). -/
theorem odd_bits (F : FieldInterp) {k : FieldKey} {p n : ℕ} [ExpChar F.K p]
    (hk : k.specN.characteristic ≠ 2) : BitsRead F k p n := fun dd b hb => by
  rw [FieldKey.bitBasisN_of_ne_two hk] at hb
  cases hb

/-- **A binary field reads the bits of a node in its bit basis**: at the designated subfield
`GF(2^16)` in the powers of `g = x^((2^n − 1) / (2^16 − 1))` (`h16`, the designated reading
`packed`), at a node of any other degree in the basis of `SubfieldInfo` (`binaryCoord_basis`):
the bits are additive (`hadd`), so the bits of `Σ_i b_i c_i` are `Σ_i c_i [i = j] = c_j`. -/
theorem binary_bits (F : FieldInterp) [CharP F.K 2] (k : FieldKey)
    {n : ℕ} {packed : F.K → ℕ → Bool} (h : k.code.Hom F.decode) (hk : k.specN.characteristic = 2)
    (hn : k.specN.degree = n)
    (hc : F.coord = binaryCoord k.code n F.spec.name F.toNat packed) (hadd : F.BitsAdditive)
    (hdec : ∀ b, F.toNat (F.decode b) = b % 2 ^ n)
    (h16 : ∀ (c : Fin 16 → fixedField F.K 2 1) (j : Fin 16),
      F.ofBool (packed (∑ i : Fin 16,
        F.decode 2 ^ ((2 ^ n - 1) / (2 ^ 16 - 1) * (i : ℕ)) * (c i : F.K)) j) = c j) :
    BitsRead F k 2 n := by
  intro dd b hb s hs c j
  have hb' : Subfields.basisN k.code n dd = some b := by
    simpa [FieldKey.bitBasisN, hk, hn] using hb
  by_cases hd : dd = 16
  · subst hd
    have hb16 := Subfields.basisN_eq hb'
    subst hb16
    have hcoef : ∀ i : Fin 16, F.decode ((powers k.code (pow k.code 2
        ((2 ^ n - 1) / (2 ^ 16 - 1))) 16 1).getD i 0) =
          F.decode 2 ^ ((2 ^ n - 1) / (2 ^ 16 - 1) * (i : ℕ)) := fun i => by
      rw [powers_getD h _ 16 1 i i.2, h.one, one_mul, pow_hom h, pow_mul]
    simp only [Subfields.generatorN, hcoef]
    rw [hc, binaryCoord_of_eq_16 hs]
    exact h16 c j
  · have hl := (Subfields.basisN_spec hb').1
    let ψ : F.K →+ F.K :=
      { toFun := fun x => F.ofBool (F.coord s x j)
        map_zero' := hadd.ofBool_zero s j
        map_add' := fun x y => hadd s j x y }
    change ψ _ = _
    rw [map_sum]
    have hterm : ∀ i : Fin dd, ψ (F.decode (b.getD i 0) * (c i : F.K)) =
        if i = j then (c i : F.K) else 0 := fun i => by
      have hi : (i : ℕ) < b.length := hl ▸ i.2
      rcases mem_fixedField_two_one_iff.1 (c i).2 with h0 | h1
      · rw [h0, mul_zero, map_zero]
        split <;> rfl
      · rw [h1, mul_one]
        change F.ofBool (F.coord s (F.decode (b.getD i 0)) j) = _
        rw [List.getD_eq_getElem _ _ hi, binaryCoord_basis F hc hdec hs hd hb' i hi j]
        by_cases hij : i = j
        · simp [hij, FieldInterp.ofBool]
        · simp [hij, Fin.val_ne_of_ne hij, FieldInterp.ofBool]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq' Finset.univ j]
    simp

end Generic

/-! ## `GF(2^128)` -/

section GF128

instance : Fintype (fixedField GF2_128 2 16) :=
  @Subtype.fintype _ _ (fun x => decidableMemFixedField x) _

/-- **The skip domain of `GF(2^128)`** (`field_skip.h`, `SkipDomain`, characteristic two): at width
`w` and degree `D` with `D (w − 1) + 1 ≤ 256`, the images of `0, …, D (w − 1)` under the byte
embedding `gf2_128SkipEmbed` (`SkipPoints.ofByteEmbed`); none past `256` points
(`check(npts_ <= 256)`). -/
def gf128Skip (w D : ℕ) : Option (Sumcheck.FieldSkip.SkipPoints GF2_128 w D) :=
  if h : w + (D - 1) * (w - 1) ≤ 256 then
    some (Sumcheck.FieldSkip.SkipPoints.ofByteEmbed gf2_128SkipEmbed gf2_128SkipEmbed_injOn h)
  else none

/-- At width `16` and degree `2`, `gf128Skip` is the degree-two skip domain `gf2_128SkipDomain`. -/
theorem gf128Skip_sixteen_two : gf128Skip 16 2 = some gf2_128SkipDomain.toPoints := by
  rw [gf128Skip, dif_pos (by norm_num)]
  congr 1
  suffices h : ∀ P Q : Sumcheck.FieldSkip.SkipPoints GF2_128 16 2, P.point = Q.point → P = Q from
    h _ _ (funext fun x => by
      show gf2_128SkipEmbed (Sumcheck.FieldSkip.skipIndex x) =
        gf2_128SkipEmbed (Sumcheck.FieldSkip.skipIndex
          ((Sumcheck.UnivariateSkip.pointEquiv 16).symm (Sumcheck.UnivariateSkip.pointEquiv 16 x)))
      rw [Equiv.symm_apply_apply])
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

/-- **The evaluation points of `GF(2^128)`**: the `of_scalar` points of the packing basis. -/
def gf128Points : Ligero.Relative.Shape.Points GF2_128 (2 ^ 2 ^ 4) :=
  Ligero.Relative.Shape.scalarPoints gf2_128PackedBasis

theorem gf128_points_mem (a : ℕ) : gf128Points.pt a ∈ fixedField GF2_128 2 16 :=
  PackedClaim.ofScalar_mem gf2_128PackedBasis _

/-- **`GF(2^128)` reads the bits of `GF(2^16)` in the powers of its generator**
`g = x^((2^128 − 1) / (2^16 − 1))` (`gf2_128PackedBasis`): the designated reading of `Σ_i g^i c_i`
is `c`. -/
theorem gf128_packedBits (c : Fin 16 → fixedField GF2_128 2 1) (j : Fin 16) :
    gf2BitVal (gf128PackedBit (∑ i : Fin 16,
      gf2_128OfNat 2 ^ ((2 ^ 128 - 1) / (2 ^ 16 - 1) * (i : ℕ)) * (c i : GF2_128)) j) = c j := by
  let P := (gf2_128PackedBasis.toStageBasis : StageBasis GF2_128 2 1 (2 ^ 4))
  have hx : (∑ i : Fin 16, gf2_128OfNat 2 ^ ((2 ^ 128 - 1) / (2 ^ 16 - 1) * (i : ℕ)) *
      (c i : GF2_128)) = P.pack fun i => (c i : GF2_128) := by
    change _ = ∑ i : Fin 16, P.β i * (c i : GF2_128)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_mul]
    rfl
  have hE : P.pack (fun i => (c i : GF2_128)) ∈ gf2_128Subfield :=
    gf2_128Subfield.sum_mem fun i _ => gf2_128Subfield.mul_mem (P.β_mem i) (P.base_le (c i).2)
  have hmem : P.pack (fun i => (c i : GF2_128)) ∈ fixedField GF2_128 2 16 :=
    mem_fixedField_iff_pow.2 (mem_gf2_128Subfield.1 hE)
  rw [hx]
  have h1 : gf2BitVal (gf128PackedBit (P.pack fun i => (c i : GF2_128)) j) =
      P.coord (P.pack fun i => (c i : GF2_128)) j := by
    rw [coord_toStageBasis]
    simp only [gf128PackedBit,
      coord_zero_of_mem gf2_128RelativeBasis gf2_128RelativeBasis_zero hmem, Nat.mod_eq_of_lt j.isLt]
    exact gf2BitVal_decide_eq_one (PackedClaim.decode_bool _ hmem _)
  rw [h1, P.coord_pack fun i => (c i).2]

end GF128

/-! ## `GF(2^256)` -/

section GF256

instance : Fintype (fixedField GF2_256 2 16) :=
  @Subtype.fintype _ _ (fun x => decidableMemFixedField x) _

/-- **The skip domain of `GF(2^256)`** (`field_skip.h`, `SkipDomain`, characteristic two): at width
`w` and degree `D` with `D (w − 1) + 1 ≤ 256`, the images of `0, …, D (w − 1)` under the byte
embedding `gf2_256SkipEmbed` (`SkipPoints.ofByteEmbed`); none past `256` points
(`check(npts_ <= 256)`). -/
def gf256Skip (w D : ℕ) : Option (Sumcheck.FieldSkip.SkipPoints GF2_256 w D) :=
  if h : w + (D - 1) * (w - 1) ≤ 256 then
    some (Sumcheck.FieldSkip.SkipPoints.ofByteEmbed gf2_256SkipEmbed gf2_256SkipEmbed_injOn h)
  else none

/-- At width `16` and degree `2`, `gf256Skip` is the degree-two skip domain `gf2_256SkipDomain`. -/
theorem gf256Skip_sixteen_two : gf256Skip 16 2 = some gf2_256SkipDomain.toPoints := by
  rw [gf256Skip, dif_pos (by norm_num)]
  congr 1
  suffices h : ∀ P Q : Sumcheck.FieldSkip.SkipPoints GF2_256 16 2, P.point = Q.point → P = Q from
    h _ _ (funext fun x => by
      show gf2_256SkipEmbed (Sumcheck.FieldSkip.skipIndex x) =
        gf2_256SkipEmbed (Sumcheck.FieldSkip.skipIndex
          ((Sumcheck.UnivariateSkip.pointEquiv 16).symm (Sumcheck.UnivariateSkip.pointEquiv 16 x)))
      rw [Equiv.symm_apply_apply])
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

/-- **The evaluation points of `GF(2^256)`**: the `of_scalar` points of the packing basis. -/
def gf256Points : Ligero.Relative.Shape.Points GF2_256 (2 ^ 2 ^ 4) :=
  Ligero.Relative.Shape.scalarPoints gf2_256PackedBasis

theorem gf256_points_mem (a : ℕ) : gf256Points.pt a ∈ fixedField GF2_256 2 16 :=
  PackedClaim.ofScalar_mem gf2_256PackedBasis _

/-- **`GF(2^256)` reads the bits of `GF(2^16)` in the powers of its generator**
`g = x^((2^256 − 1) / (2^16 − 1))` (`gf2_256PackedBasis`): the designated reading of `Σ_i g^i c_i`
is `c`. -/
theorem gf256_packedBits (c : Fin 16 → fixedField GF2_256 2 1) (j : Fin 16) :
    gf256BitVal (gf256PackedBit (∑ i : Fin 16,
      gf2_256OfNat 2 ^ ((2 ^ 256 - 1) / (2 ^ 16 - 1) * (i : ℕ)) * (c i : GF2_256)) j) = c j := by
  let P := (gf2_256PackedBasis.toStageBasis : StageBasis GF2_256 2 1 (2 ^ 4))
  have hx : (∑ i : Fin 16, gf2_256OfNat 2 ^ ((2 ^ 256 - 1) / (2 ^ 16 - 1) * (i : ℕ)) *
      (c i : GF2_256)) = P.pack fun i => (c i : GF2_256) := by
    change _ = ∑ i : Fin 16, P.β i * (c i : GF2_256)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_mul]
    rfl
  have hE : P.pack (fun i => (c i : GF2_256)) ∈ gf2_256Subfield :=
    gf2_256Subfield.sum_mem fun i _ => gf2_256Subfield.mul_mem (P.β_mem i) (P.base_le (c i).2)
  have hmem : P.pack (fun i => (c i : GF2_256)) ∈ fixedField GF2_256 2 16 :=
    mem_fixedField_iff_pow.2 (mem_gf2_256Subfield.1 hE)
  rw [hx]
  have h1 : gf256BitVal (gf256PackedBit (P.pack fun i => (c i : GF2_256)) j) =
      P.coord (P.pack fun i => (c i : GF2_256)) j := by
    rw [coord_toStageBasis]
    simp only [gf256PackedBit,
      coord_zero_of_mem gf2_256RelativeBasis gf2_256RelativeBasis_zero hmem, Nat.mod_eq_of_lt j.isLt]
    exact gf256BitVal_decide_eq_one (PackedClaim.decode_bool _ hmem _)
  rw [h1, P.coord_pack fun i => (c i).2]

end GF256

/-! ## The odd fields -/

section Odd

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- **The integer skip domains** of a field of characteristic `q`. -/
def integerSkip (q : ℕ) [CharP K q] (w D : ℕ) : Option (Sumcheck.FieldSkip.SkipPoints K w D) :=
  if h : w + (D - 1) * (w - 1) ≤ q then some (Sumcheck.FieldSkip.SkipPoints.integers q h) else none

end Odd

instance : Fintype (fixedField MLDSANativeField6 8380417 1) :=
  @Subtype.fintype _ _ (fun x => decidableMemFixedField x) _

instance : Fintype (fixedField FalconNativeField9 12289 1) :=
  @Subtype.fintype _ _ (fun x => decidableMemFixedField x) _

instance : Fintype (fixedField MLDSANativeField11 8380417 1) :=
  @Subtype.fintype _ _ (fun x => decidableMemFixedField x) _

instance : Fintype (fixedField GoldilocksExt2 pGold 1) :=
  @Subtype.fintype _ _ (fun x => decidableMemFixedField x) _

instance : Fintype (fixedField GoldilocksExt4 pGold 1) :=
  @Subtype.fintype _ _ (fun x => decidableMemFixedField x) _

instance : Fintype (fixedField FalconNativeField20 12289 1) :=
  @Subtype.fintype _ _ (fun x => decidableMemFixedField x) _

/-! ## The Ligero certificates -/

/-- **The tableau `(rate, t, block_enc) = (12, 63, 3955)` at two low-degree repetitions**, the
mask test at `A = 982` with `41166706213` exceptional challenges (`Tableau.gf128K282R2MaskTest`). -/
def gf128K282R2Cert : LigeroCert where
  Sh := Tableau.gf128K282R2Shape
  agree := Tableau.gf128K282R2Agree
  exceptions := Tableau.gf128K282R2Exceptions
  line C hk := Tableau.gf128K282R2MaskTest C hk
  masking := .split

/-- **The tableau `(rate, t, block_enc) = (12, 63, 4203)` at two low-degree repetitions**, the
mask test at `A = 1044` with `50940304454` exceptional challenges (`Tableau.gf128K300R2MaskTest`). -/
def gf128K300R2Cert : LigeroCert where
  Sh := Tableau.gf128K300R2Shape
  agree := Tableau.gf128K300R2Agree
  exceptions := Tableau.gf128K300R2Exceptions
  line C hk := Tableau.gf128K300R2MaskTest C hk
  masking := .split

/-- **The tableau of `Falcon512.Native.ROMParams`'s domain `A`** at two low-degree repetitions:
`(rate, t, block_enc) = (5, 91, 2369)`, the mask test at `A = 758` with `34023420758` exceptional
challenges (`Falcon512.Ring.Native.Params.aNativeROMMaskTest`). -/
def falconNativeROMACert : LigeroCert where
  Sh := Falcon512.Ring.Native.Params.aNativeROMShape
  agree := Falcon512.Ring.Native.Params.aNativeROMAgree
  exceptions := Falcon512.Ring.Native.Params.aNativeROMExceptions
  line C hk := Falcon512.Ring.Native.Params.aNativeROMMaskTest C hk
  masking := .split

/-- **The tableau of `Falcon512.Ring.Native.ROMParams`'s domain `A`** at two low-degree repetitions:
`(rate, t, block_enc) = (5, 90, 2105)`, the mask test at `A = 673` with `51456804230` exceptional
challenges (`Falcon512.Ring.Native.Params.aRingROMMaskTest`). -/
def falconRingNativeROMACert : LigeroCert where
  Sh := Falcon512.Ring.Native.Params.aRingROMShape
  agree := Falcon512.Ring.Native.Params.aRingROMAgree
  exceptions := Falcon512.Ring.Native.Params.aRingROMExceptions
  line C hk := Falcon512.Ring.Native.Params.aRingROMMaskTest C hk
  masking := .split

/-- **The `F_q^20` tableau at the QROM parameters** `(rate, t, block_enc) = (12, 127, 3799)` of
domain `A` of `Falcon512.Native.QROMParams` and `Falcon512.Ring.Native.QROMParams`, the mask test at `A = 944` with `23020764629`
exceptional challenges (`Tableau.fq20K271MaskTest`). -/
def fq20K271Cert : LigeroCert where
  Sh := Tableau.fq20K271Shape
  agree := Tableau.fq20K271Agree
  exceptions := Tableau.fq20K271Exceptions
  line C hk := Tableau.fq20K271MaskTest C hk
  masking := .split

/-- **The Goldilocks⁴ tableau** `(6, 201, 4095)`. -/
def gold4K512Cert : LigeroCert where
  Sh := Tableau.gold4K512Shape
  agree := Tableau.gold4K512Agree
  exceptions := Tableau.gold4K512Exceptions
  line C hk := Tableau.gold4K512MaskTest C hk
  masking := .split

/-- **The Goldilocks² tableau** `(5, 97, 3583)` at two low-degree repetitions. -/
def gold2K512R2Cert : LigeroCert where
  Sh := Tableau.gold2K512R2Shape
  agree := Tableau.gold2K512R2Agree
  exceptions := Tableau.gold2K512R2Exceptions
  line C hk := Tableau.gold2K512R2MaskTest C hk
  masking := .split

/-- **The Goldilocks⁴ tableau** `(6, 175, 4095)` at two low-degree repetitions. -/
def gold4K512R2Cert : LigeroCert where
  Sh := Tableau.gold4K512R2Shape
  agree := Tableau.gold4K512R2Agree
  exceptions := Tableau.gold4K512R2Exceptions
  line C hk := Tableau.gold4K512R2MaskTest C hk
  masking := .split

/-- **The `GF(2^256)` tableau** `(12, 128, 4746)` at two low-degree repetitions. -/
def gf256K339R2Cert : LigeroCert where
  Sh := Tableau.gf256K339R2Shape
  agree := Tableau.gf256K339R2Agree
  exceptions := Tableau.gf256K339R2Exceptions
  line C hk := Tableau.gf256K339R2MaskTest C hk
  masking := .split

end GordieHowe.RealizedProgram
