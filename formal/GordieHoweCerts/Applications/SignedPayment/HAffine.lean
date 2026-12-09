-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HBitStage

@[expose] public section

/-!
# The three signed H affine predicate families

The compiled native `Flat` rows comprise 256 `payment.id` rows, 39
`h2c.sample.mem.unit` rows, and 39 `h2c.sample.mem.origin` rows. Their
seven terms lower to a byte-bit gather, 39 gathered bits with a fixed
coefficient, and a six-bit scalar product, respectively. All coordinates
and constants below are the fixed realized Program's source definitions.
-/

namespace GordieHowe.Folding.SignedPaymentHAffine

open GordieHowe
open GordieHowe.Folding.SignedPaymentRootChild
open GordieHowe.Folding.SignedPaymentHBitStage

structure Row where
  rhs : GF2_128
  terms : List (Fin 325780 × GF2_128)

/-- `idx300`: reorder four bytes within each 32-bit digest word. -/
def paymentGather (i : Fin 256) : Fin 256 :=
  ⟨32 * (i.val / 32) + 8 * (3 - (i.val % 32) / 8) + i.val % 8, by
    have := i.isLt
    omega⟩

def statementIdBit (statement : ByteArray) (i : Fin 256) : GF2_128 :=
  if Nat.testBit (statement[1312 + i.val / 8]?.getD 0).toNat (i.val % 8)
  then 1 else 0

/-- The fixed scalar of the `h2c.sample.mem.unit` bit. -/
def unitScale : GF2_128 :=
  hElt 54969562866131847669016652494142573320

/-- `const54`, the six coefficients applied before the batched sum of
`h2c.sample.mem.origin`. -/
def originScale : Fin 6 → GF2_128 :=
  ![hElt 1,
    hElt 122753392676920971658749122761936853580,
    hElt 185726315739164108859399796142663757480,
    hElt 242075443675499227109267320400911498989,
    hElt 222542784214874944227167260511584909351,
    hElt 112425233274138136655968706803108112542]

/-- Native source order is `payment.id`, then `unit`, then `origin`.
Characteristic two turns each `e=e'` right-hand side into their sum. -/
def row (statement : ByteArray) (i : Fin 334) : Row :=
  if h : i.val < 256 then
    let t : Fin 256 := ⟨i.val, h⟩
    ⟨statementIdBit statement t,
      [(⟨617 + (paymentGather t).val, by have := (paymentGather t).isLt; omega⟩, 1)]⟩
  else if h : i.val < 295 then
    let t := i.val - 256
    ⟨1, [(⟨325688 + t, by have := i.isLt; omega⟩, 1),
         (⟨7017 + t, by have := i.isLt; omega⟩, unitScale)]⟩
  else
    let t := i.val - 295
    ⟨0, [(⟨325727 + t, by have := i.isLt; omega⟩, 1)] ++
      (List.finRange 6).map fun j =>
        (⟨77321 + 6 * t + j.val, by have := i.isLt; have := j.isLt; omega⟩,
          originScale j)⟩

def stageCoeff (statement : ByteArray) (stage : Fin 336 → GF2_128)
    (i : Fin 325780) : GF2_128 :=
  ((List.finRange 334).map fun r =>
    stage ⟨1 + r.val, by have := r.isLt; omega⟩ *
      (((row statement r).terms.filter fun (pos, _) => pos == i).map (·.2)).sum).sum

def target (statement : ByteArray) (stage : Fin 336 → GF2_128)
    (root : Fin 368 → GF2_128) : GF2_128 :=
  root ⟨15, by decide⟩ *
    (((List.finRange 334).map fun r =>
      stage ⟨1 + r.val, by have := r.isLt; omega⟩ * (row statement r).rhs).sum)

/-- The stage remainder receives nonbit coordinates; its 16 measurement
rows receive the bit coordinates through `PackingStage::add_forms`. -/
def coefficient (statement : ByteArray) (stage : Fin 336 → GF2_128)
    (root : Fin 368 → GF2_128) (i : Fin 325780) : GF2_128 :=
  let C := stageCoeff statement stage
  (if 617 ≤ i.val ∧ i.val < 77561 then 0
   else root ⟨15, by decide⟩ * C i) +
    match groupOf i with
    | some group => parentWord C root group
    | none => 0

theorem row_count : 256 + 39 + 39 = 334 := by decide

end GordieHowe.Folding.SignedPaymentHAffine
