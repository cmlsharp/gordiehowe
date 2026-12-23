-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.EdgeBasis
public import GordieHoweNative.Language.FieldCodes
public import GordieHoweNative.Language.FieldNums
public import GordieHoweNative.Language.Subfields

/-!
# GordieHowe: the exported packing edges of a program's fields

The numbers of each key's field that its exported edges read (`FieldKey.s0N`, the masking
subfield's degree; `FieldKey.bitBasisN`, the basis it reads the bits of a subfield in), and the
check that every field-table entry's exported bases pass (`FieldTable.edgeBasesB`), which a
program's check module proves in its field's code arithmetic (`FieldKey.code`). The Mathlib side
(`GordieHowe/Applications/FieldInterps/Registry.lean`) builds each key's packing facts from the
bases (`EdgeBasis.edges`).
-/

local notation "ℕ" => Nat

@[expose] public section

namespace GordieHowe

open EdgeBasis RealizedProgram

/-- **The degree of a key's masking subfield `S0`** over its prime field
(`FieldInterp.Packing.s0`): `GF(2^16)` for the binary fields, the prime field otherwise. -/
def FieldKey.s0N : FieldKey → ℕ
  | .gf128 | .gf256 => 16
  | _ => 1

/-- **The degree of a key's field over its masking subfield `S0`**: the length of the basis of
`K` over `S0` the subfield masks are read in. -/
def FieldKey.relDegN (k : FieldKey) : ℕ := k.specN.degree / k.s0N

/-- **The basis a key's field reads the bits of `F_{2^d}` in** (`EdgeBasis.bitOkB`): for the
binary fields, at every degree `d`, the designated `16` included, the powers of
`g_d = x^((2^n − 1) / (2^d − 1))` (`Subfields.basisN`, mirroring `SubfieldInfo(d).basis`; at
`d = 16` the basis `f.beta(i)`, `gf2_128PackedBasis`, `gf2_256PackedBasis`). The other fields
read no bits. -/
def FieldKey.bitBasisN (k : FieldKey) (d : ℕ) : Option (List ℕ) :=
  if Nat.beq k.specN.characteristic 2 then Subfields.basisN k.code k.specN.degree d else none

/-- **A key of odd characteristic has no bit bases.** -/
theorem FieldKey.bitBasisN_of_ne_two {k : FieldKey} (hk : k.specN.characteristic ≠ 2) (d : ℕ) :
    k.bitBasisN d = none := by
  simp [FieldKey.bitBasisN, Nat.beq_eq_true_eq, hk]

/-- **Every exported edge of a key's field passes its check.** -/
def FieldKey.edgeBasesB (k : FieldKey) (B : EdgeBases) : Bool :=
  EdgeBasis.edgeBasesB k.code k.specN.characteristic k.bitBasisN B

/-- **The shape of an exported edge of a key's field** (`EdgeBasis.shapeB`). -/
def FieldKey.shapeB (k : FieldKey) (B : EdgeBases) (m d : ℕ) (mode : Export.PackingMode) : Bool :=
  EdgeBasis.shapeB k.specN.characteristic k.specN.degree k.s0N B m d mode

/-- **Every field's exported edges pass their checks**: at each field identifier with a packing
descriptor, the descriptor's bases in the identifier's key. -/
def FieldTable.edgeBasesB (t : FieldTable) : Bool :=
  t.packing.zipIdx.all fun x => (t.interp.key x.2).edgeBasesB x.1.bases

end GordieHowe
