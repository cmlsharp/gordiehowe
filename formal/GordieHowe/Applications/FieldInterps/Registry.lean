-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.FieldCodes
public import GordieHoweNative.Language.TableauCheck
public import GordieHoweNative.Language.FieldNums
public import GordieHowe.Applications.FieldInterps.Basic
public import GordieHowe.Applications.FieldInterps.Odd
public import GordieHowe.Applications.FieldInterps.GF256
public import GordieHowe.Applications.FieldInterps.Fq20
public import GordieHowe.Applications.FieldInterps.P256
public import GordieHowe.Applications.Falcon512.Frontend.Fields
public import GordieHowe.Applications.MDL.Frontend
public import GordieHowe.ProofSystem.Program.FieldPackings
public import GordieHowe.ProofSystem.Program.FieldFJ
public import GordieHowe.ProofSystem.Program.BCSFormat
public import GordieHowe.SPBCS.Format.FieldCodecs
public import GordieHowe.ProofSystem.Program.Transcript.FieldReaders
public import GordieHowe.ProofSystem.Program.Transcript.Format
public import GordieHowe.ProofSystem.Program.ProgramFigures
public import GordieHowe.Applications.MLDSA44.Ring.Tableaux

@[expose] public section

/-!
# The field registry

The Lean objects of each field the compiler uses, keyed by the small descriptors of a program's
field table (`GordieHowe.FieldKey`, `GordieHowe.OpaqueKey`, `GordieHowe.InterpDesc`,
`GordieHoweNative/Language/ProgramData.lean`): the field interpretation, its packing facts, its
code arithmetic, its byte codec and reader, its branch name, and the models and homomorphisms
the proofs use.

Every definition here is a shape function, by cases on a descriptor, whose values are named library
constants. `InterpDesc.interp` is `Interp.twoField`'s or the constant interpretation's spelling, the
spellings of `mldsaInterpOf` and `falconInterpOf`. A provider at every field identifier
(`InterpDesc.provide`) is defined by cases on the descriptor and the identifier, so its type
`(D.interp f).…` matches a program's types syntactically at any `f`: no construction cases on a
program's domain or circuit.

`FieldInterp` bundles its carrier's instances (`TODO(instance-hazard)` on the structure); the
registry passes the `FieldInterp` constants and never rebuilds their instance fields.
-/

namespace GordieHowe

open RealizedProgram EdgeBasis RelativePacking

/-! ## The fields -/

/-- **The Lean field of a key.** -/
@[reducible] def FieldKey.interp : FieldKey → FieldInterp
  | .gf128 => RealizedProgram.gf128
  | .gf256 => RealizedProgram.gf256
  | .fq6 => RealizedProgram.fq6
  | .fq9 => RealizedProgram.fq9
  | .fq11 => RealizedProgram.fq11
  | .fq20 => RealizedProgram.fq20
  | .gold2 => RealizedProgram.gold2
  | .gold4 => RealizedProgram.gold4
  | .p256 => RealizedProgram.p256

/-- **The opaque functions of a set.** -/
@[reducible] def OpaqueKey.fn : OpaqueKey → (String → List (ℕ → ℕ) → ℕ → ℕ)
  | .none => fun _ _ _ => 0
  | .targetBits => RealizedProgram.targetBitsFn
  | .falcon => falconOps
  | .mdoc => mdocOps

/-- **The interpretation of a descriptor**: the constant interpretation of `one`, the two-field
interpretation `Interp.twoField` of `two`. -/
@[reducible] def InterpDesc.interp : InterpDesc → Interp
  | .one k o => ⟨fun _ => k.interp, o.fn⟩
  | .two k0 k1 o => Interp.twoField k0.interp k1.interp o.fn

/-- **A provider at every field identifier**: `h k` at each key, read at the identifier's key, by
cases on the descriptor and the identifier. -/
def InterpDesc.provide {P : FieldInterp → Sort _} (h : ∀ k : FieldKey, P k.interp) :
    (D : InterpDesc) → ∀ f, P (D.interp f)
  | .one k _, _ => h k
  | .two k0 _ _, 0 => h k0
  | .two _ k1 _, _ + 1 => h k1

/-! ## Per key -/

/-- **The prime-subfield nodes of a key's field's model.** -/
def FieldKey.primes : FieldKey → List String
  | .gf128 | .gf256 => ["bit"]
  | .p256 => ["F_p256"]
  | _ => ["GF(p^1)"]

/-- **The bit nodes of a key's field's model.** -/
def FieldKey.bits : FieldKey → List String
  | .gf128 | .gf256 => ["bit"]
  | _ => []

/-- **The model of a key's field.** -/
theorem FieldKey.model : (k : FieldKey) → k.interp.Model k.primes k.bits
  | .gf128 => gf128_model
  | .gf256 => gf256_model
  | .fq6 => fq6_model
  | .fq9 => fq9_model
  | .fq11 => fq11_model
  | .fq20 => fq20_model
  | .gold2 => gold2_model
  | .gold4 => gold4_model
  | .p256 => p256_model

/-- **A key's code arithmetic is its field's.** -/
theorem FieldKey.codeHom : (k : FieldKey) → k.interp.CodeHom k.code
  | .gf128 => gf128_codeHom
  | .gf256 => gf256_codeHom
  | .fq6 => fq6_codeHom.withPrime fq6Code_primeOn
  | .fq9 => fq9_codeHom.withPrime fq9Code_primeOn
  | .fq11 => fq11_codeHom.withPrime fq11Code_primeOn
  | .fq20 => fq20_codeHom.withPrime fq20Code_primeOn
  | .gold2 => gold2_codeHom.withPrime gold2Code_primeOn
  | .gold4 => gold4_codeHom.withPrime gold4Code_primeOn
  | .p256 => p256_codeHom.withPrime p256Code_primeOn

/-! The instances of the fields of the keys, at the interpretations' field types: instance
search does not unfold `FieldInterp.K`. -/

local instance : ExpChar RealizedProgram.gf128.K 2 := inferInstanceAs (ExpChar (GF2_128) 2)
local instance : RelFrobeniusOrder RealizedProgram.gf128.K 2 16 8 :=
  inferInstanceAs (RelFrobeniusOrder (GF2_128) 2 16 8)
local instance : Fintype (fixedField RealizedProgram.gf128.K 2 16) :=
  @Subtype.fintype (GF2_128) _ (fun x => decidableMemFixedField (K := GF2_128) (p := 2) (m := 16) x) _

local instance : ExpChar RealizedProgram.gf256.K 2 := inferInstanceAs (ExpChar (GF2_256) 2)
local instance : RelFrobeniusOrder RealizedProgram.gf256.K 2 16 16 :=
  inferInstanceAs (RelFrobeniusOrder (GF2_256) 2 16 16)
local instance : Fintype (fixedField RealizedProgram.gf256.K 2 16) :=
  @Subtype.fintype (GF2_256) _ (fun x => decidableMemFixedField (K := GF2_256) (p := 2) (m := 16) x) _

local instance : ExpChar RealizedProgram.fq6.K 8380417 := inferInstanceAs (ExpChar (MLDSANativeField6) 8380417)
local instance : RelFrobeniusOrder RealizedProgram.fq6.K 8380417 1 6 :=
  inferInstanceAs (RelFrobeniusOrder (MLDSANativeField6) 8380417 1 6)
local instance : Fintype (fixedField RealizedProgram.fq6.K 8380417 1) :=
  @Subtype.fintype (MLDSANativeField6) _ (fun x => decidableMemFixedField (K := MLDSANativeField6) (p := 8380417) (m := 1) x) _

local instance : ExpChar RealizedProgram.fq9.K 12289 := inferInstanceAs (ExpChar (FalconNativeField9) 12289)
local instance : RelFrobeniusOrder RealizedProgram.fq9.K 12289 1 9 :=
  inferInstanceAs (RelFrobeniusOrder (FalconNativeField9) 12289 1 9)
local instance : Fintype (fixedField RealizedProgram.fq9.K 12289 1) :=
  @Subtype.fintype (FalconNativeField9) _ (fun x => decidableMemFixedField (K := FalconNativeField9) (p := 12289) (m := 1) x) _

local instance : ExpChar RealizedProgram.fq11.K 8380417 := inferInstanceAs (ExpChar (MLDSANativeField11) 8380417)
local instance : RelFrobeniusOrder RealizedProgram.fq11.K 8380417 1 11 :=
  inferInstanceAs (RelFrobeniusOrder (MLDSANativeField11) 8380417 1 11)
local instance : Fintype (fixedField RealizedProgram.fq11.K 8380417 1) :=
  @Subtype.fintype (MLDSANativeField11) _ (fun x => decidableMemFixedField (K := MLDSANativeField11) (p := 8380417) (m := 1) x) _

local instance : ExpChar RealizedProgram.fq20.K 12289 := inferInstanceAs (ExpChar (FalconNativeField20) 12289)
local instance : RelFrobeniusOrder RealizedProgram.fq20.K 12289 1 20 :=
  inferInstanceAs (RelFrobeniusOrder (FalconNativeField20) 12289 1 20)
local instance : Fintype (fixedField RealizedProgram.fq20.K 12289 1) :=
  @Subtype.fintype (FalconNativeField20) _ (fun x => decidableMemFixedField (K := FalconNativeField20) (p := 12289) (m := 1) x) _

local instance : ExpChar RealizedProgram.gold2.K pGold := inferInstanceAs (ExpChar (GoldilocksExt2) pGold)
local instance : RelFrobeniusOrder RealizedProgram.gold2.K pGold 1 2 :=
  inferInstanceAs (RelFrobeniusOrder (GoldilocksExt2) pGold 1 2)
local instance : Fintype (fixedField RealizedProgram.gold2.K pGold 1) :=
  @Subtype.fintype (GoldilocksExt2) _ (fun x => decidableMemFixedField (K := GoldilocksExt2) (p := pGold) (m := 1) x) _

local instance : ExpChar RealizedProgram.gold4.K pGold := inferInstanceAs (ExpChar (GoldilocksExt4) pGold)
local instance : RelFrobeniusOrder RealizedProgram.gold4.K pGold 1 4 :=
  inferInstanceAs (RelFrobeniusOrder (GoldilocksExt4) pGold 1 4)
local instance : Fintype (fixedField RealizedProgram.gold4.K pGold 1) :=
  @Subtype.fintype (GoldilocksExt4) _ (fun x => decidableMemFixedField (K := GoldilocksExt4) (p := pGold) (m := 1) x) _

local instance : ExpChar RealizedProgram.p256.K P256.p := inferInstanceAs (ExpChar (ZMod P256.p) P256.p)
local instance : RelFrobeniusOrder RealizedProgram.p256.K P256.p 1 1 :=
  inferInstanceAs (RelFrobeniusOrder (ZMod P256.p) P256.p 1 1)
local instance : Fintype (fixedField RealizedProgram.p256.K P256.p 1) :=
  @Subtype.fintype (ZMod P256.p) _ (fun x => decidableMemFixedField (K := ZMod P256.p) (p := P256.p) (m := 1) x) _

/-- **The packing facts of a key's field**, from a program's exported stage bases `B`, read in the
key's code arithmetic (`codeHom`): the one construction `subfieldPacking`, at the field's relative
basis over `S0`, its bit reading (`binary_bits` for the binary fields, `odd_bits` for the odd
fields), its evaluation points, skip domains and sumcheck nodes. -/
@[instance_reducible]
def FieldKey.packing : (k : FieldKey) → EdgeBases → k.interp.Packing
  | .gf128 => subfieldPacking RealizedProgram.gf128 .gf128 gf2_128_card (by decide) gf2_128RelativeBasis rfl
      (haveI : CharP RealizedProgram.gf128.K 2 := inferInstanceAs (CharP GF2_128 2)
       binary_bits RealizedProgram.gf128 .gf128 FieldKey.gf128.codeHom rfl rfl rfl gf128_bitsAdditive
        gf128_toNat_decode gf128_packedBits)
      gf128_bitsAdditive (2 ^ 2 ^ 4) gf128Points gf128_points_mem gf128Skip
      (some GKR.ConcreteNodes.gf2_128Nodes) FieldKey.gf128.codeHom
  | .gf256 => subfieldPacking RealizedProgram.gf256 .gf256 gf2_256_card (by decide) gf2_256RelativeBasis rfl
      (haveI : CharP RealizedProgram.gf256.K 2 := inferInstanceAs (CharP GF2_256 2)
       binary_bits RealizedProgram.gf256 .gf256 FieldKey.gf256.codeHom rfl rfl rfl gf256_bitsAdditive
        gf256_toNat_decode gf256_packedBits)
      gf256_bitsAdditive (2 ^ 2 ^ 4) gf256Points gf256_points_mem gf256Skip
      (some GKR.ConcreteNodes.gf2_256Nodes) FieldKey.gf256.codeHom
  | .fq6 => subfieldPacking RealizedProgram.fq6 .fq6 mldsaNativeField_card (one_dvd _) mldsaNativeRelativeBasis rfl
      (odd_bits RealizedProgram.fq6 (by decide)) (FieldInterp.bitsAdditive_of_noBits fun _ _ _ => rfl) 8380417
      (Ligero.Relative.Shape.natPoints MLDSANativeField6 8380417)
      (fun _ => natCast_mem (fixedField MLDSANativeField6 8380417 1) _)
      (integerSkip (K := MLDSANativeField6) 8380417)
      (some (Sumcheck.Nodes.zeroOneTwo (F := MLDSANativeField6) 8380417 (by norm_num)))
      FieldKey.fq6.codeHom
  | .fq9 => subfieldPacking RealizedProgram.fq9 .fq9 falconNativeField_card (one_dvd _) falconNativeRelativeBasis
      rfl (odd_bits RealizedProgram.fq9 (by decide)) (FieldInterp.bitsAdditive_of_noBits fun _ _ _ => rfl) 12289
      (Ligero.Relative.Shape.natPoints FalconNativeField9 12289)
      (fun _ => natCast_mem (fixedField FalconNativeField9 12289 1) _)
      (integerSkip (K := FalconNativeField9) 12289)
      (some (Sumcheck.Nodes.zeroOneTwo (F := FalconNativeField9) 12289 (by norm_num)))
      FieldKey.fq9.codeHom
  | .fq11 => subfieldPacking RealizedProgram.fq11 .fq11 mldsaNativeField11_card (one_dvd _) mldsa11RelativeBasis
      rfl (odd_bits RealizedProgram.fq11 (by decide)) (FieldInterp.bitsAdditive_of_noBits fun _ _ _ => rfl) 8380417
      (Ligero.Relative.Shape.natPoints MLDSANativeField11 8380417)
      (fun _ => natCast_mem (fixedField MLDSANativeField11 8380417 1) _)
      (integerSkip (K := MLDSANativeField11) 8380417)
      (some (Sumcheck.Nodes.zeroOneTwo (F := MLDSANativeField11) 8380417 (by norm_num)))
      FieldKey.fq11.codeHom
  | .fq20 => subfieldPacking RealizedProgram.fq20 .fq20 falconNativeField20_card (one_dvd _) falcon20RelativeBasis
      rfl (odd_bits RealizedProgram.fq20 (by decide)) (FieldInterp.bitsAdditive_of_noBits fun _ _ _ => rfl) 12289
      (Ligero.Relative.Shape.natPoints FalconNativeField20 12289)
      (fun _ => natCast_mem (fixedField FalconNativeField20 12289 1) _)
      (integerSkip (K := FalconNativeField20) 12289)
      (some (Sumcheck.Nodes.zeroOneTwo (F := FalconNativeField20) 12289 (by norm_num)))
      FieldKey.fq20.codeHom
  | .gold2 => subfieldPacking RealizedProgram.gold2 .gold2 goldilocksExt2_card (one_dvd _)
      goldilocksExt2RelativeBasis rfl (odd_bits RealizedProgram.gold2 (by decide))
      (FieldInterp.bitsAdditive_of_noBits fun _ _ _ => rfl) (2 ^ 32)
      (Ligero.Relative.Shape.goldPoints GoldilocksExt2)
      (Ligero.Relative.Shape.goldPoints_mem (F := GoldilocksExt2))
      (integerSkip (K := GoldilocksExt2) pGold)
      (some (Sumcheck.Nodes.zeroOneTwo (F := GoldilocksExt2) pGold (by norm_num [pGold])))
      FieldKey.gold2.codeHom
  | .gold4 => subfieldPacking RealizedProgram.gold4 .gold4 goldilocksExt4_card (one_dvd _)
      goldilocksExt4RelativeBasis rfl (odd_bits RealizedProgram.gold4 (by decide))
      (FieldInterp.bitsAdditive_of_noBits fun _ _ _ => rfl) (2 ^ 32)
      (Ligero.Relative.Shape.goldPoints GoldilocksExt4)
      (Ligero.Relative.Shape.goldPoints_mem (F := GoldilocksExt4))
      (integerSkip (K := GoldilocksExt4) pGold)
      (some (Sumcheck.Nodes.zeroOneTwo (F := GoldilocksExt4) pGold (by norm_num [pGold])))
      FieldKey.gold4.codeHom
  | .p256 => subfieldPacking RealizedProgram.p256 .p256 p256_card (one_dvd _) (RelativeBasis.one _ P256.p 1) rfl
      (odd_bits RealizedProgram.p256 (by decide)) (FieldInterp.bitsAdditive_of_noBits fun _ _ _ => rfl) P256.p
      (Ligero.Relative.Shape.natPoints (ZMod P256.p) P256.p)
      (fun _ => natCast_mem (fixedField (ZMod P256.p) P256.p 1) _)
      (integerSkip (K := ZMod P256.p) P256.p)
      (some (Sumcheck.Nodes.zeroOneTwo (F := ZMod P256.p) P256.p P256.two_lt_p))
      FieldKey.p256.codeHom

/-- **A key's packing facts have sumcheck nodes** (`FieldInterp.Packing.nodes`). -/
theorem FieldKey.packing_nodes (k : FieldKey) (B : EdgeBases) :
    (k.packing B).nodes.isSome = true := by
  cases k <;> rfl

/-- **The shape descriptor of a key's packing facts** at the queries of `D`, from `D`'s exported
bases (`FieldInterp.Packing.shapeDesc`): an edge's answer is its shape (`shapeB`), its mask cells
`EdgeBasis.maskNums`. It reads no basis check. -/
def FieldKey.shapeDesc (k : FieldKey) (D : PackingDesc) : PackingDesc :=
  (k.packing D.bases).shapeDesc (k.shapeB D.bases) (EdgeBasis.maskNums (r := k.relDegN)) D

/-- **A key's packing descriptor is its shape descriptor** when the exported bases pass their
checks (`edgeBasesB`). -/
theorem FieldKey.desc_eq_shapeDesc (k : FieldKey) (D : PackingDesc)
    (hB : k.edgeBasesB D.bases = true) : (k.packing D.bases).desc D = k.shapeDesc D := by
  cases k <;> (dsimp only [FieldKey.packing, FieldKey.shapeDesc]; exact subfieldPacking_desc_eq hB D)

/-- **The C++ reader of a key's field.** -/
def FieldKey.reader : (k : FieldKey) → SPBCS.CReader k.interp.K
  | .gf128 => SPBCS.CReader.gf2_128
  | .gf256 => SPBCS.CReader.gf2_256
  | .fq6 => SPBCS.CReader.mldsaNative
  | .fq9 => SPBCS.CReader.falconNative
  | .fq11 => SPBCS.CReader.mldsaNative11
  | .fq20 => SPBCS.CReader.falconNative20
  | .gold2 => SPBCS.CReader.goldilocksExt2
  | .gold4 => SPBCS.CReader.goldilocksExt4
  | .p256 => SPBCS.CReader.p256

/-- **A key's reader has the load of the numerals** (`FieldKey.loadN`). -/
theorem FieldKey.reader_load (k : FieldKey) :
    k.reader.load.draws = k.loadN.1 ∧ k.reader.load.bytes = k.loadN.2 := by
  cases k
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · change SPBCS.CReader.mldsaNative.load.draws = 6 ∧ SPBCS.CReader.mldsaNative.load.bytes = 3
    decide +kernel
  · change SPBCS.CReader.falconNative.load.draws = 9 ∧ SPBCS.CReader.falconNative.load.bytes = 2
    decide +kernel
  · change SPBCS.CReader.mldsaNative11.load.draws = 11 ∧
      SPBCS.CReader.mldsaNative11.load.bytes = 3
    decide +kernel
  · change SPBCS.CReader.falconNative20.load.draws = 20 ∧
      SPBCS.CReader.falconNative20.load.bytes = 2
    decide +kernel
  · change SPBCS.CReader.goldilocksExt2.load.draws = 2 ∧
      SPBCS.CReader.goldilocksExt2.load.bytes = 8
    decide +kernel
  · change SPBCS.CReader.goldilocksExt4.load.draws = 4 ∧
      SPBCS.CReader.goldilocksExt4.load.bytes = 8
    decide +kernel
  · change SPBCS.CReader.p256.load.draws = 1 ∧ SPBCS.CReader.p256.load.bytes = 32
    rw [SPBCS.CReader.p256_load]
    exact ⟨rfl, rfl⟩

/-- **Every key's reader serves the nonzero elements**: the load condition outside `{0}`
(`FieldProof.OutsideLoadOk`), from the reader's draws and bytes and the field's size. -/
theorem FieldKey.nonzeroOk (k : FieldKey) : FieldProof.OutsideLoadOk k.reader [0] := by
  refine FieldProof.OutsideLoadOk.of_length_le (n := 1) le_rfl ?_
  have hs : k.interp.spec = k.specN := by cases k <;> rfl
  rw [k.reader_load.1, k.reader_load.2, k.model.card, hs]
  cases k <;> decide +kernel

/-- **Every key's reader grants no stream bytes.** -/
theorem FieldKey.reader_grant : (k : FieldKey) → k.reader.grant = 0
  | .gf128 => by change SPBCS.CReader.gf2_128.grant = 0; decide +kernel
  | .gf256 => by change SPBCS.CReader.gf2_256.grant = 0; decide +kernel
  | .fq6 => by change SPBCS.CReader.mldsaNative.grant = 0; decide +kernel
  | .fq9 => by change SPBCS.CReader.falconNative.grant = 0; decide +kernel
  | .fq11 => by change SPBCS.CReader.mldsaNative11.grant = 0; decide +kernel
  | .fq20 => by change SPBCS.CReader.falconNative20.grant = 0; decide +kernel
  | .gold2 => by change SPBCS.CReader.goldilocksExt2.grant = 0; decide +kernel
  | .gold4 => by change SPBCS.CReader.goldilocksExt4.grant = 0; decide +kernel
  | .p256 => by change SPBCS.CReader.p256.grant = 0; decide +kernel

/-- **The C++ byte codec and reader of a key's field.** -/
def FieldKey.codec : (k : FieldKey) → FieldCodec k.interp
  | .gf128 =>
    ⟨16, SPBCS.Codec.FieldBytes.gf2_128, FieldKey.reader .gf128,
      FieldKey.reader_grant .gf128, FieldKey.nonzeroOk .gf128⟩
  | .gf256 =>
    ⟨32, SPBCS.Codec.FieldBytes.gf2_256, FieldKey.reader .gf256,
      FieldKey.reader_grant .gf256, FieldKey.nonzeroOk .gf256⟩
  | .fq6 => ⟨18, SPBCS.Codec.FieldBytes.mldsaNative, FieldKey.reader .fq6,
      FieldKey.reader_grant .fq6, FieldKey.nonzeroOk .fq6⟩
  | .fq9 => ⟨18, SPBCS.Codec.FieldBytes.falconNative, FieldKey.reader .fq9,
      FieldKey.reader_grant .fq9, FieldKey.nonzeroOk .fq9⟩
  | .fq11 =>
    ⟨32, SPBCS.Codec.FieldBytes.mldsaNative11, FieldKey.reader .fq11,
      FieldKey.reader_grant .fq11, FieldKey.nonzeroOk .fq11⟩
  | .fq20 =>
    ⟨35, SPBCS.Codec.FieldBytes.falconNative20, FieldKey.reader .fq20,
      FieldKey.reader_grant .fq20, FieldKey.nonzeroOk .fq20⟩
  | .gold2 =>
    ⟨16, SPBCS.Codec.FieldBytes.goldilocksExt2, FieldKey.reader .gold2,
      FieldKey.reader_grant .gold2, FieldKey.nonzeroOk .gold2⟩
  | .gold4 =>
    ⟨32, SPBCS.Codec.FieldBytes.goldilocksExt4, FieldKey.reader .gold4,
      FieldKey.reader_grant .gold4, FieldKey.nonzeroOk .gold4⟩
  | .p256 => ⟨32, SPBCS.Codec.FieldBytes.p256, FieldKey.reader .p256,
      FieldKey.reader_grant .p256, FieldKey.nonzeroOk .p256⟩

/-- **The branch name of a key's field**: the C++ field name. -/
def FieldKey.name : FieldKey → String
  | .gf128 => "GF(2^128)"
  | .gf256 => "GF(2^256)"
  | .fq6 => "F_q^6"
  | .fq9 => "F_q^9"
  | .fq11 => "F_q^11"
  | .fq20 => "F_q^20"
  | .gold2 => "Goldilocks^2"
  | .gold4 => "Goldilocks^4"
  | .p256 => "F_p256"

/-- **Every key's branch name has at most `2^10` bytes.** -/
theorem FieldKey.name_le (k : FieldKey) :
    (SPBCS.Configurations.asciiBytes k.name).length ≤ 2 ^ 10 := by
  cases k <;> decide

/-- **The tableau of a library key.** -/
def TableauKey.cert : TableauKey → LigeroCert
  | .gf128K265R2 => gf128K265R2Cert
  | .gf128K282R2 => gf128K282R2Cert
  | .gf128K300R2 => gf128K300R2Cert
  | .gf256K339R2 => gf256K339R2Cert
  | .fq20K271 => fq20K271Cert
  | .falconNativeROMA => falconNativeROMACert
  | .falconRingNativeROMA => falconRingNativeROMACert
  | .gold2K512R2 => gold2K512R2Cert
  | .gold4K512 => gold4K512Cert
  | .gold4K512R2 => gold4K512R2Cert
  | .gold4K1024 => gold4K1024Cert

/-- **A library tableau has its key's numbers.** -/
theorem TableauKey.cert_nums (k : TableauKey) : k.cert.nums = k.nums := by
  cases k <;> rfl

/-! ## Per field identifier -/

namespace InterpDesc

variable (D : InterpDesc)

/-- **The packing facts of every field**, from exported stage bases `B`. -/
@[instance_reducible]
def packing (f : ℕ) (B : EdgeBases) : (D.interp f).Packing :=
  D.provide (P := fun F => EdgeBases → F.Packing) FieldKey.packing f B

/-- **The fields' models**, at the keys' node lists. -/
theorem models : D.interp.Models (fun f => (D.key f).primes) (fun f => (D.key f).bits) := by
  intro f
  cases D with
  | one k o => exact k.model
  | two k0 k1 o => cases f with
    | zero => exact k0.model
    | succ n => exact k1.model

/-- **Every field's code arithmetic is the field's.** -/
theorem codeHom (f : ℕ) : (D.interp f).CodeHom (D.key f).code := by
  cases D with
  | one k o => exact k.codeHom
  | two k0 k1 o => cases f with
    | zero => exact k0.codeHom
    | succ n => exact k1.codeHom

/-- **Every field's packing facts have sumcheck nodes.** -/
theorem packing_nodes (f : ℕ) (B : EdgeBases) : (D.packing f B).nodes.isSome = true := by
  cases D with
  | one k o => exact k.packing_nodes B
  | two k0 k1 o => cases f with
    | zero => exact k0.packing_nodes B
    | succ n => exact k1.packing_nodes B

/-- **A field's packing descriptor is its key's shape descriptor** when the exported bases pass
their checks (`FieldKey.desc_eq_shapeDesc`). -/
theorem desc_eq_shapeDesc (f : ℕ) (P : PackingDesc) (hB : (D.key f).edgeBasesB P.bases = true) :
    (D.packing f P.bases).desc P = (D.key f).shapeDesc P := by
  cases D with
  | one k o => exact k.desc_eq_shapeDesc P hB
  | two k0 k1 o => cases f with
    | zero => exact k0.desc_eq_shapeDesc P hB
    | succ n => exact k1.desc_eq_shapeDesc P hB

/-- **The fields' sizes are their specifications'.** -/
theorem card (f : ℕ) : Fintype.card (D.interp f).K = D.interp.specCard f :=
  (D.models f).card

/-- **The byte codec and reader of every field.** -/
def codec : ∀ f, FieldCodec (D.interp f) := D.provide FieldKey.codec

/-- **The bytes of the fields' elements.** -/
def bytes : FieldBytesOf D.interp where
  fb f := (D.codec f).fb
  bytes f := (D.codec f).FB

/-- **The C++ readers of the fields' elements.** -/
def reader (f : ℕ) : SPBCS.CReader (D.interp f).K := (D.codec f).rd

/-! ## The registry's numbers -/

/-- **The bytes of an element are the numeral.** -/
theorem fb_eq (f : ℕ) : (D.codec f).fb = D.fbN f := by
  have key : ∀ k : FieldKey, k.codec.fb = k.fbN := by
    intro k; cases k <;> rfl
  cases D with
  | one k o => exact key k
  | two k0 k1 o => cases f with
    | zero => exact key k0
    | succ n => exact key k1

/-- **The challenge reader's load is the numeral.** -/
theorem load_eq (f : ℕ) :
    (D.reader f).load.draws = (D.loadN f).1 ∧ (D.reader f).load.bytes = (D.loadN f).2 := by
  have key : ∀ k : FieldKey,
      k.codec.rd.load.draws = k.loadN.1 ∧ k.codec.rd.load.bytes = k.loadN.2 := by
    intro k
    cases k <;> exact FieldKey.reader_load _
  cases D with
  | one k o => exact key k
  | two k0 k1 o => cases f with
    | zero => exact key k0
    | succ n => exact key k1

/-- **The challenge reader grants no stream.** -/
theorem grant_eq (f : ℕ) : (D.reader f).grant = D.grantN f := by
  have key : ∀ k : FieldKey, k.codec.rd.grant = k.grantN := by
    intro k
    rw [k.codec.grant_eq]
    cases k <;> rfl
  cases D with
  | one k o => exact key k
  | two k0 k1 o => cases f with
    | zero => exact key k0
    | succ n => exact key k1

/-- The interpretation selects the full numeric specification at its descriptor's field key. -/
theorem spec_eq (f : ℕ) : (D.interp f).spec = (D.key f).specN := by
  have key : ∀ k : FieldKey, k.interp.spec = k.specN := by intro k; cases k <;> rfl
  cases D with
  | one k o => exact key k
  | two k0 k1 o => cases f with
    | zero => exact key k0
    | succ n => exact key k1

/-- **The size of a field is the numeral.** -/
theorem specCard_eq (f : ℕ) : D.interp.specCard f = D.cardN f := by
  have key : ∀ k : FieldKey, k.interp.spec = k.specN := by intro k; cases k <;> rfl
  cases D with
  | one k o => simp only [Interp.specCard, InterpDesc.cardN, FieldKey.cardN, ← key]
  | two k0 k1 o => cases f with
    | zero => simp only [Interp.specCard, InterpDesc.cardN, FieldKey.cardN, ← key]
    | succ n => simp only [Interp.specCard, InterpDesc.cardN, FieldKey.cardN, ← key]

end InterpDesc

/-! ## Per field-table entry -/

namespace FieldTable

variable (t : FieldTable)

/-- **The packing facts of field `f` of a field table**: its key's, from the exported bases of
its packing descriptor. -/
@[instance_reducible]
def fieldPacking (f : ℕ) : (t.interp.interp f).Packing :=
  t.interp.packing f (t.packing.getD f default).bases

/-- **Every field-table entry's packing facts have sumcheck nodes.** -/
theorem fieldPacking_nodes (f : ℕ) : (t.fieldPacking f).nodes.isSome = true :=
  t.interp.packing_nodes f _

/-- **Every field-table entry's exported bases pass their checks**, at a table whose bases pass
(`edgeBasesB`). -/
theorem edgeBasesB_getD (h : t.edgeBasesB = true) (f : ℕ) :
    (t.interp.key f).edgeBasesB (t.packing.getD f default).bases = true := by
  by_cases hf : f < t.packing.length
  · rw [List.getD_eq_getElem _ _ hf]
    have hmem : (t.packing[f], f) ∈ t.packing.zipIdx :=
      List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hf)
    exact List.all_eq_true.1 h _ hmem
  · rw [List.getD_eq_default _ _ (by omega)]
    rfl

/-- **A field-table entry's packing descriptor is its key's shape descriptor**, at a table whose
bases pass (`edgeBasesB`). -/
theorem desc_eq_shapeDesc (h : t.edgeBasesB = true) (f : ℕ) :
    (t.fieldPacking f).desc (t.packing.getD f default) =
      (t.interp.key f).shapeDesc (t.packing.getD f default) :=
  t.interp.desc_eq_shapeDesc f _ (t.edgeBasesB_getD h f)

end FieldTable

end GordieHowe
