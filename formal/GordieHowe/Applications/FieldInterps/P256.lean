-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldPackings
public import GordieHowe.Foundations.Fields.P256

@[expose] public section

/-!
# GordieHowe: the P-256 base field, read in Lean

The field interpretation (`FieldInterp`, `GordieHowe/Language/RealizedProgram/Semantics.lean`) of
`F_p256` (`GordieHowe.RealizedProgram.p256`), the field of domain `A` of `MDL.ECDSA.ROMParams`:
the registry entry `p256Entry`, Mathlib's `ZMod p` for the P-256 prime
(`GordieHowe/Foundations/Fields/P256.lean`); a constant is the cast of its natural (the C++
`Fp256` writes an element as its canonical value), and the integer reading is the value; the nodes
are its subfields (`subfieldNode`: a prime field has no proper subfield, so every node of a degree
is the whole field); no bit coordinates.

* Its model at the prime node `F_p256` (`p256_model`: the domain's prime-subfield node is the field
  itself, `primeNodesOf`).
* Its linear integer reading (`p256_readLinear`): the value cast back is the element.
* Its code arithmetic (`p256_codeHom`): the arithmetic modulo `p` (`GKR.Fold.primeArith`), the
  arithmetic the GKR certificates of a degree-1 field read with the fast path `.withPrime p`
  (`lib/gordiehowe/compiler/emit_export.h`, `field_arith`; `p256Code_primeOn`).
* The facts its packing facts read (`FieldKey.packing`, `subfieldPacking`): `F_p = F_{p^1}`
  (`p256_card`), masks over `F_p` in the basis `(1)` (`RelativeBasis.one`; the plan's packing tree
  of a prime field is the root alone, so a plan exports no edge).
-/

namespace GordieHowe.RealizedProgram

open Export RelativePacking P256 GKR.Fold EdgeBasis

theorem p256_card : Fintype.card (ZMod P256.p) = P256.p ^ 1 := by
  rw [pow_one]
  exact ZMod.card _

/-- **`F_p256` as a field of the program**: the registry entry `p256Entry`, `ZMod p`, constants as
casts, the integer reading the value, the nodes its subfields (`subfieldNode`), no bit
coordinates. -/
def p256 : FieldInterp where
  spec := p256Entry.spec
  K := ZMod P256.p
  decode c := (c : ZMod P256.p)
  toNat x := x.val
  node := subfieldNode (ZMod P256.p) P256.p 1 p256Entry.spec.name
  memDec := subfieldNodeDec (ZMod P256.p) P256.p 1 p256Entry.spec.name
  coord _ _ _ := false

/-- The registry's characteristic of `F_p256` is the P-256 prime. -/
theorem p256_characteristic : p256.spec.characteristic = P256.p := P256.p_eq.symm

/-- **The model of `F_p256`** at its prime node `F_p256`: the registry entry `p256Entry`
(cardinality `p`, `ZMod.card`); the value of an element is below `p` and inverts the cast
(`ZMod.val_lt`, `ZMod.val_natCast`, `ZMod.natCast_zmod_val`). -/
theorem p256_model : p256.Model ["F_p256"] [] where
  entry := ⟨p256Entry, by simp [fieldRegistry], rfl⟩
  ringChar := by
    change _root_.ringChar (ZMod P256.p) = p256.spec.characteristic
    rw [ZMod.ringChar_zmod_n, p256_characteristic]
  card := by
    change Fintype.card (ZMod P256.p) = p256.spec.characteristic ^ 1
    rw [ZMod.card, p256_characteristic, pow_one]
  toNat_lt _ x := by
    change ZMod.val (n := P256.p) x < p256.spec.characteristic
    rw [p256_characteristic]
    exact ZMod.val_lt (n := P256.p) x
  toNat_natCast k hk := by
    change (k : ZMod P256.p).val = k
    rw [p256_characteristic] at hk
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  decode_natCast _ _ := rfl
  natCast_toNat _ _ x _ := ZMod.natCast_zmod_val (n := P256.p) x
  rootNode := subfieldNode_name (name := p256Entry.spec.name) p256_card
  bitNode _ hE := absurd hE List.not_mem_nil
  bitsAdditive := FieldInterp.bitsAdditive_of_noBits fun _ _ _ => rfl

/-- **`F_p256` reads linearly** (`FieldInterp.ReadLinear`): its integer reading is the value, whose
cast back is the element itself (`ZMod.natCast_zmod_val`). -/
theorem p256_readLinear : p256.ReadLinear :=
  .of_add
    (fun (x y : ZMod P256.p) =>
      show (((x + y).val : ℕ) : ZMod P256.p) =
        ((x.val : ℕ) : ZMod P256.p) + ((y.val : ℕ) : ZMod P256.p) by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])
    (by
      change (((0 : ZMod P256.p).val : ℕ) : ZMod P256.p) = 0
      rw [ZMod.natCast_zmod_val])

/-- **The code arithmetic of `F_p256` is the arithmetic modulo `p`** (`FieldInterp.codeHom_cast`:
constants decode as casts). -/
theorem p256_codeHom :
    p256.CodeHom (GKR.Fold.primeArith
      115792089210356248762697446949407573530086143415290314195533631308867097853951) :=
  FieldInterp.codeHom_cast p256_model fun _ => rfl

/-- **`F_p256`'s arithmetic is arithmetic modulo `p`**, so its checks take the fast path
`.withPrime p` (`GKR.Fold.primeArith_primeOn`). -/
theorem p256Code_primeOn :
    (GKR.Fold.primeArith
      115792089210356248762697446949407573530086143415290314195533631308867097853951).PrimeOn
      115792089210356248762697446949407573530086143415290314195533631308867097853951 :=
  GKR.Fold.primeArith_primeOn _

instance : RelFrobeniusOrder (ZMod P256.p) P256.p 1 1 where
  pos := one_pos
  pow_eq y := by rw [mul_one, pow_one]; exact ZMod.pow_card y

instance : Fintype (fixedField (ZMod P256.p) P256.p 1) :=
  @Subtype.fintype _ _ (fun x => decidableMemFixedField x) _

end GordieHowe.RealizedProgram
