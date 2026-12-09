-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireRoot
public import GordieHoweCerts.Applications.SignedPayment.BranchCert
public import GordieHowe.Foundations.Fields.Goldilocks
public import GordieHowe.Foundations.Fields.GF2_128

@[expose] public section

/-!
# The two signed-payment root children

These are the fixed `TreeLayout` regions and `ExtensionBasis` values of
the signed V2 compiler profile. The root child words start after the padded
prefix row, at committed indices 463 (A) and 619 (H). The dual constants
are the trace-dual basis of the native polynomial power basis; they contain
no prover or transcript values.
-/

namespace GordieHowe.Folding.SignedPaymentRootChild

open GordieHowe GordieHowe.Folding.V2WalletWireRoot

def aElt (lo hi : ℕ) : GoldilocksExt2 :=
  goldilocksExt2Coords.symm fun j =>
    if j.val = 0 then (lo : ZMod pGold) else (hi : ZMod pGold)

def aBeta : Fin 2 → GoldilocksExt2 :=
  ![aElt 1 0, aElt 0 1]

/-- Native `ExtensionBasis<Fp64G2>::dual`, in coordinate order. -/
def aDual : Fin 2 → GoldilocksExt2 :=
  ![aElt 9223372034707292161 0, aElt 0 1317624576386756023]

def hElt (n : ℕ) : GF2_128 := gf2_128OfBitVec (BitVec.ofNat 128 n)

def hBeta : Fin 8 → GF2_128 := fun j => gf2_128Root ^ j.val

/-- Native `ExtensionBasis<GF2_128>::dual`, with each 128-bit polynomial
coefficient vector read little endian from `to_bytes_field`. -/
def hDual : Fin 8 → GF2_128 :=
  ![hElt 0x0c33d9efef01f1b8ee534b708de710a2,
    hElt 0x3cf1d59bed32844364ee9a28709576d6,
    hElt 0x1c73409c1a2dd7fd851c96727f0e2f8c,
    hElt 0x79e62febe9d45a708a6ac2442a48da57,
    hElt 0x34d0b262e6e9b46ca306cbe2b3fc5a9c,
    hElt 0x924b4307e47f6e2aebb8d2fa1a238187,
    hElt 0x820a4e78dc0039e1373ab88768858db6,
    hElt 0xa69bb9ae25e4131d2dd2e5e8f530caa9]

/-- `GF2_128::subfield_generator` for GF(2^16):
`x^((2^128−1)/(2^16−1))`, in the native polynomial basis. -/
def hBitGenerator : GF2_128 := hElt 0x5c5971877501d4b8f1871e01b64fda4c

def hBitBasis (i : Fin 16) : GF2_128 := hBitGenerator ^ i.val

/-- `PackedBasis<GF2_128>::dual` for its 16 bit coordinates. These are
fixed by the native subfield generator and its GF(2) trace matrix. -/
def hBitDual : Fin 16 → GF2_128 :=
  ![hElt 0x976d65d01158ec6f80269cc2be7bd9e1,
    hElt 0xf329dbe6806687b8c771705b33c6b5f6,
    hElt 0x31a8537dadcd47a3aa3559ee05062d75,
    hElt 0xa7ad500358ce01abed64e8d7ec36debe,
    hElt 0xbbd85f97cc45a9593efc72d1347170cb,
    hElt 0x01ec771ab8257e809a04735e03130b59,
    hElt 0x608d926fcb16914c4e98dd1524b7b73d,
    hElt 0xbe4a82077d300debd39e9ab135b878f5,
    hElt 0x7cca3482712b624306ac1e8beb5c9c32,
    hElt 0x92a20982a36300387404408e7f06c84b,
    hElt 0x9607f8b23d6eb4932cd5a07eac36c6ee,
    hElt 0x839fa1244b53454a7f547378398761e6,
    hElt 0x015e8ac54357b72b61110fb61b7558d2,
    hElt 0xbf52a2c49f6eb10a4ac9b79dbc226ead,
    hElt 0x5d6647206c6dc058ab7a6af026a0c17f,
    hElt 0x48d02ccbf6c632ca6c6931c500560af1]

/-- In the basis `1,u` of `F_p[u]/(u²−7)`, the trace matrix is
`diag(2,14)`. These two modular identities certify its stated dual. -/
theorem aDual_coordinate_checks :
    2 * 9223372034707292161 % pGold = 1 ∧
    14 * 1317624576386756023 % pGold = 1 := by
  rw [pGold_eq]
  norm_num

/-- Root child over the Goldilocks prime subfield. The final group is
zero-padded: 24197 coordinates in 12099 groups of degree two. -/
def aChild : Child GoldilocksExt2 24621 12982 where
  degree := 2
  baseDegree := 1
  extensionDegree := 2
  characteristic := pGold
  groups := 12099
  coordAt g j :=
    if h : 424 + 2 * g.val + j.val < 24621 then
      some ⟨424 + 2 * g.val + j.val, h⟩ else none
  groupAt g := ⟨463 + g.val, by omega⟩
  dual := aDual
  maskAt i := if h : i < 4 then some ⟨i, by omega⟩ else none
  gamma := List.ofFn aBeta
  gammaPhi := (List.finRange 2).flatMap fun k =>
    (List.ofFn fun i : Fin 2 => (aBeta i) ^ (pGold ^ k.val))
  squaringChain := false
  sigma := id
  twist := id

/-- Root child over GF(2^16). The final group is zero-padded: 248219
coordinates in 31028 groups of degree eight. -/
def hChild : Child GF2_128 325780 32200 where
  degree := 8
  baseDegree := 16
  extensionDegree := 128
  characteristic := 2
  groups := 31028
  coordAt g j :=
    if h : 77561 + 8 * g.val + j.val < 325780 then
      some ⟨77561 + 8 * g.val + j.val, h⟩ else none
  groupAt g := ⟨619 + g.val, by omega⟩
  dual := hDual
  maskAt i := if h : i < 64 then some ⟨i, by omega⟩ else none
  gamma := List.ofFn hBeta
  gammaPhi := (List.finRange 8).flatMap fun k =>
    (List.ofFn fun i : Fin 8 => (hBeta i) ^ (2 ^ (16 * k.val)))
  squaringChain := false
  sigma := id
  twist := id

/-- `TreeLayout::committed` for A's root-owned 420 cells and four
subfield-mask prefix cells. Root-owned cells follow all packed words. -/
def aOwnAt (i : Fin 420) : Fin 12982 := ⟨12562 + i.val, by omega⟩
def aPrefixAt (i : Fin 4) : Fin 12982 := ⟨i.val, by omega⟩

/-- `TreeLayout::committed` for H's 553 root-owned cells and 64
subfield-mask prefix cells. -/
def hOwnAt (i : Fin 553) : Fin 32200 := ⟨31647 + i.val, by omega⟩
def hPrefixAt (i : Fin 64) : Fin 32200 := ⟨i.val, by omega⟩

/-- Native `root_accumulate`'s final row reads root-owned and prefix
coordinates from the combined logical coefficient vector. -/
def aLastCells (C : Fin 24621 → GoldilocksExt2) :
    List (Fin 12982 × GoldilocksExt2) :=
  (List.ofFn fun i : Fin 420 => (aOwnAt i, C ⟨i.val, by omega⟩)) ++
  (List.ofFn fun i : Fin 4 => (aPrefixAt i, C ⟨420 + i.val, by omega⟩))

def hLastCells (C : Fin 325780 → GF2_128) :
    List (Fin 32200 × GF2_128) :=
  (List.ofFn fun i : Fin 553 => (hOwnAt i, C ⟨i.val, by omega⟩)) ++
  (List.ofFn fun i : Fin 64 => (hPrefixAt i, C ⟨553 + i.val, by omega⟩))

/-- The complete root-child route, once the deterministically combined
logical row vector `C` and the three native `alphal` weights are known. -/
def aAccumulate (C : Fin 24621 → GoldilocksExt2)
    (alpha : Fin 3 → GoldilocksExt2) : Fin 12982 → GoldilocksExt2 :=
  accumulate [aChild] C (aLastCells C) (List.ofFn alpha)

/-- H's eight child measurements and final root row for the ordinary
logical coefficient vector. Native `TreeRows::defer_products` also puts
product parts on this child's region; those must be added separately. The
two subsequent Frobenius rows are added by
`V2WalletWireRootSigned.hFrobeniusRows`. -/
def hAccumulate (C : Fin 325780 → GF2_128)
    (alpha : Fin 11 → GF2_128) : Fin 32200 → GF2_128 :=
  accumulate [hChild] C (hLastCells C)
    ((List.finRange 9).map fun i => alpha ⟨i.val, by omega⟩)

/-- A characteristic-two product part in `TreeRows::Root::Products`.
The word positions and coefficients come from the compiler's public
product-claim routing; only the scales are transcript challenges. -/
structure HProductPart where
  positions : List (Fin 325780)
  alpha : List GF2_128
  terms : List (ℕ × GF2_128)

/-- `CompiledDomain::bplan_[0].word_at` for the fixed signed H batch.
`compiled_domain.h` first appends the packed-run groups and then the
batch's other tables. Every segment is consecutive; the 13 boundaries
come from the compiled source layout, independent of the proof. -/
def hProductPositionRuns : List (ℕ × ℕ) :=
  [(96654, 28800), (300638, 400), (322538, 68), (324938, 68),
   (325038, 99), (77561, 4174), (82254, 14400), (298254, 2384),
   (125454, 172800), (300638, 16), (301038, 2400),
   (300654, 384), (303438, 21600)]

theorem hProductPositionRuns_bound :
    hProductPositionRuns.all (fun (start, count) => start + count ≤ 325780) = true := by
  decide

theorem hProductPositionRuns_child :
    hProductPositionRuns.all (fun (start, _) => 77561 ≤ start) = true := by
  decide

theorem hProductRun_no_wrap (start count : ℕ)
    (hbound : start + count ≤ 325780) (i : Fin count) :
    (Fin.ofNat 325780 (start + i.val)).val = start + i.val := by
  have hi := i.isLt
  have hlt : start + i.val < 325780 := by omega
  simp [hlt]

def hProductPositions : List (Fin 325780) :=
  hProductPositionRuns.flatMap fun (start, count) =>
    (List.range count).map fun i => Fin.ofNat 325780 (start + i)

theorem hProductPositions_length : hProductPositions.length = 247593 := by
  simp [hProductPositions, hProductPositionRuns]

/-- The batch's deferred product part is accepted only with one word
coefficient for every source-determined word reference. -/
def hProductPart (alpha : List GF2_128) (terms : List (ℕ × GF2_128)) :
    Option HProductPart :=
  if alpha.length = 247593 then
    some ⟨hProductPositions, alpha, terms⟩
  else none

theorem hProductPart_length (alpha : List GF2_128)
    (terms : List (ℕ × GF2_128)) (part : HProductPart)
    (h : hProductPart alpha terms = some part) :
    part.positions.length = part.alpha.length := by
  simp [hProductPart] at h
  rcases h with ⟨hlen, rfl⟩
  simpa [hProductPositions_length] using hlen.symm

/-- `defer_products` only selects lists wholly in the root child's
logical region, with one coefficient per selected word. -/
def hDeferredOk (parts : List HProductPart) : Bool :=
  parts.all fun p =>
    p.positions.length == p.alpha.length &&
      p.positions.all (fun i => 77561 ≤ i.val)

/-- `twist_sum`: C times inverse Frobenius to the specified bit exponent. -/
def hInverseFrob (k : ℕ) (x : GF2_128) : GF2_128 :=
  x ^ (2 ^ ((128 - k % 128) % 128))

/-- `coord_eq` for `BitPhaseShape{4,16}`. Coordinate bit zero uses
the first of the four bit-phase round challenges. -/
def hBitEq (rho : Fin 4 → GF2_128) (b : Fin 16) : GF2_128 :=
  (List.finRange 4).foldl (fun acc j =>
    acc * (if Nat.testBit b.val j.val then rho j else 1 - rho j)) 1

/-- `bit_product_claim`'s `D[k]` from the 16 coordinate-equality values. -/
def hBitProductDFromEq (eq : Fin 16 → GF2_128) (k : Fin 16) : GF2_128 :=
  hInverseFrob k.val (((List.finRange 16).map fun b =>
    (hBitDual b) ^ (2 ^ k.val) * eq b).sum)

/-- The product claim from the four physical bit-phase round challenges.
The word weights are computed separately by `ViewMap::word_weights`. -/
def hBitProductD (rho : Fin 4 → GF2_128) (k : Fin 16) : GF2_128 :=
  hBitProductDFromEq (hBitEq rho) k

/-- The H bit claim passes through the bit stage's sixteen measurement
rows. `TreeRows::stage` scales row `k` by the inverse Frobenius of the
bit-claim row weight and by `D[k]`; `TreeRows::root` then scales it by the
root weight of measurement row `k`. These are exactly the 16 terms sent
to `defer_products` in source order. -/
def hBitProductTerms (bitWeight : GF2_128)
    (measurementWeight : Fin 16 → GF2_128)
    (D : Fin 16 → GF2_128) : List (ℕ × GF2_128) :=
  (List.finRange 16).map fun k =>
    (k.val, measurementWeight k * (hInverseFrob k.val bitWeight * D k))

theorem hBitProductTerms_length (bitWeight : GF2_128)
    (measurementWeight D : Fin 16 → GF2_128) :
    (hBitProductTerms bitWeight measurementWeight D).length = 16 := by
  simp [hBitProductTerms]

/-- The only deferred H claim, with its source-determined word positions,
bit-phase equality values, and stage/root scales. Its 247,593 word
coefficients remain the output of `ViewMap::word_weights`. -/
def hBitDeferredProduct (wordWeights : List GF2_128)
    (rho : Fin 4 → GF2_128) (bitWeight : GF2_128)
    (measurementWeight : Fin 16 → GF2_128) : Option HProductPart :=
  hProductPart wordWeights
    (hBitProductTerms bitWeight measurementWeight (hBitProductD rho))

/-- The product claim is the last of the 336 touching rows. The first
touching order slot is 15, where the stage inserts one remainder row then
its sixteen measurement rows at root slots 16..31. Thus both scales come
from the actual two sampled point vectors, with no free scale witness. -/
def hBitDeferredProductFromDraws (wordWeights : List GF2_128)
    (rho : Fin 4 → GF2_128) (stageWeights : Fin 336 → GF2_128)
    (rootWeights : Fin 368 → GF2_128) : Option HProductPart :=
  hBitDeferredProduct wordWeights rho
    (stageWeights ⟨335, by decide⟩)
    (fun k => rootWeights ⟨16 + k.val, by have := k.isLt; omega⟩)

theorem hBitDeferredProduct_shape (wordWeights : List GF2_128)
    (rho : Fin 4 → GF2_128) (bitWeight : GF2_128)
    (measurementWeight : Fin 16 → GF2_128) (part : HProductPart)
    (h : hBitDeferredProduct wordWeights rho bitWeight measurementWeight = some part) :
    part.positions.length = 247593 ∧ part.alpha.length = 247593 ∧
      part.terms.length = 16 := by
  by_cases hlen : wordWeights.length = 247593
  · simp [hBitDeferredProduct, hProductPart, hlen] at h
    subst part
    simp [hProductPositions_length, hlen, hBitProductTerms_length]
  · simp [hBitDeferredProduct, hProductPart, hlen] at h

/-- `product_part` adds each term's twist of its word coefficient at the
word's logical position. A mismatched position/coefficient count rejects. -/
def hProductCoeff (parts : List HProductPart)
    (i : Fin 325780) : Option GF2_128 := do
  if !hDeferredOk parts then none else
  pure ((parts.flatMap fun p =>
    ((p.positions.zip p.alpha).filter fun (pos, _) => pos = i).map fun (_, a) =>
      ((p.terms.map fun (k, c) => c * hInverseFrob k a).sum)).sum)

/-- Materialize the deferred product coefficients once. Native
`add_products` likewise visits each word reference once and adds into the
child's group vector; repeated positions add in source order. -/
def hProductVector (parts : List HProductPart) : Option (Array GF2_128) := do
  if !hDeferredOk parts then none else
  pure (parts.foldl (fun out p =>
    (p.positions.zip p.alpha).foldl (fun out (pos, a) =>
      let value := (p.terms.map fun (k, c) => c * hInverseFrob k a).sum
      out.set! pos.val ((out[pos.val]?.getD 0) + value)) out)
    (Array.replicate 325780 0))

/-- The verifier's deferred product route, after expanding the product
parts into the logical vector. Native `add_products` composes the same
Frobenius-linear maps with the child's stage maps for speed. -/
def hAccumulateWithProducts (C : Fin 325780 → GF2_128)
    (parts : List HProductPart) (alpha : Fin 11 → GF2_128) :
    Option (Fin 32200 → GF2_128) := do
  let product ← hProductVector parts
  pure (hAccumulate (fun i => C i + (product[i.val]?.getD 0)) alpha)

theorem h_product_rejects_invalid_route (parts : List HProductPart)
    (i : Fin 325780)
    (h : hDeferredOk parts = false) :
    hProductCoeff parts i = none := by
  simp [hProductCoeff, h]

example (i : Fin 325780) : hProductCoeff [] i = some 0 := by
  simp [hProductCoeff, hDeferredOk]

example : hProductVector [] = some (Array.replicate 325780 0) := by
  rfl

example (i : Fin 325780) :
    hProductCoeff [{ positions := [⟨77561, by decide⟩], alpha := [], terms := [] }] i =
      none := by
  simp [hProductCoeff, hDeferredOk]

theorem a_last_cells_count (C : Fin 24621 → GoldilocksExt2) :
    (aLastCells C).length = 424 := by
  simp only [aLastCells, List.length_append, List.length_ofFn]

theorem h_last_cells_count (C : Fin 325780 → GF2_128) :
    (hLastCells C).length = 617 := by
  simp only [hLastCells, List.length_append, List.length_ofFn]

theorem a_child_group_range (g : Fin aChild.groups) :
    463 ≤ (aChild.groupAt g).val ∧ (aChild.groupAt g).val < 12562 := by
  simp [aChild]
  omega

theorem h_child_group_range (g : Fin hChild.groups) :
    619 ≤ (hChild.groupAt g).val ∧ (hChild.groupAt g).val < 31647 := by
  simp [hChild]
  omega

/-- The GF(2^16) trace in the native polynomial embedding. -/
def hBitTrace (x : GF2_128) : GF2_128 :=
  (List.range 16).foldl (fun z k => z + x ^ (2 ^ k)) 0

private theorem hBitDual_trace_row0 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 0 * hBitDual j) = if (0 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row1 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 1 * hBitDual j) = if (1 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row2 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 2 * hBitDual j) = if (2 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row3 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 3 * hBitDual j) = if (3 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row4 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 4 * hBitDual j) = if (4 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row5 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 5 * hBitDual j) = if (5 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row6 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 6 * hBitDual j) = if (6 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row7 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 7 * hBitDual j) = if (7 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row8 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 8 * hBitDual j) = if (8 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row9 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 9 * hBitDual j) = if (9 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row10 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 10 * hBitDual j) = if (10 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row11 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 11 * hBitDual j) = if (11 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row12 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 12 * hBitDual j) = if (12 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row13 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 13 * hBitDual j) = if (13 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row14 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 14 * hBitDual j) = if (14 : Fin 16) = j then 1 else 0 := by
  decide +kernel

private theorem hBitDual_trace_row15 : ∀ j : Fin 16,
    hBitTrace (hBitBasis 15 * hBitDual j) = if (15 : Fin 16) = j then 1 else 0 := by
  decide +kernel

/-- The fixed bit-basis duals satisfy all 256 trace pairings. The
finite check is split by basis row to fit the kernel's deterministic
evaluation limit. -/
theorem hBitDual_trace (i j : Fin 16) :
    hBitTrace (hBitBasis i * hBitDual j) = if i = j then 1 else 0 := by
  fin_cases i
  · simpa using hBitDual_trace_row0 j
  · simpa using hBitDual_trace_row1 j
  · simpa using hBitDual_trace_row2 j
  · simpa using hBitDual_trace_row3 j
  · simpa using hBitDual_trace_row4 j
  · simpa using hBitDual_trace_row5 j
  · simpa using hBitDual_trace_row6 j
  · simpa using hBitDual_trace_row7 j
  · simpa using hBitDual_trace_row8 j
  · simpa using hBitDual_trace_row9 j
  · simpa using hBitDual_trace_row10 j
  · simpa using hBitDual_trace_row11 j
  · simpa using hBitDual_trace_row12 j
  · simpa using hBitDual_trace_row13 j
  · simpa using hBitDual_trace_row14 j
  · simpa using hBitDual_trace_row15 j

end GordieHowe.Folding.SignedPaymentRootChild
