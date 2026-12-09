-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.AMacAffine
public import GordieHowe.Applications.MLDSA44.Spec.ExpandA
public import GordieHowe.Applications.MLDSA44.Spec.Basic

@[expose] public section

/-!
# Signed A signature affine rows

The realized Program's `signature.relation` has 1,024 coefficient rows.
The public matrix is ML-DSA-44 `ExpandA(rho)` converted from NTT to
coefficient form, and `t1` is decoded from the same 1,312 key bytes in
the public payment statement. Both `poly_broadcast` sources gather the
even/odd bits of the 512-cell challenge, then multiply by `t1`; all three
`poly_mat_vec` sources multiply by the same public matrix.
-/

namespace GordieHowe.Folding.SignedPaymentASignatureAffine

open GordieHowe
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireRootSigned

noncomputable def key (statement : ByteArray) :
    MLDSA44.Native.Rows.PublicKey :=
  MLDSA44.pkDecode44 fun i => statement[i.val]?.getD 0

noncomputable def matrix (statement : ByteArray)
    (r c : Fin 4) (j : Fin 256) : GoldilocksExt2 :=
  (((_root_.MLDSA.Concrete.invNTT
    (((MLDSA44.expandAFull _root_.MLDSA.mldsa44 (key statement).rho).get r).get c)).get j).val : ℕ)

/-- The bounded six-squeeze native ExpandA is the matrix above whenever
the statement passes the same 336-candidate acceptance guard. -/
theorem matrix_eq_bounded (statement : ByteArray) (r c : Fin 4) (j : Fin 256)
    (h : MLDSA44.expandAWithinB _root_.MLDSA.mldsa44
      (key statement).rho = true) :
    matrix statement r c j =
      (((_root_.MLDSA.Concrete.invNTT
        (((MLDSA44.expandABounded _root_.MLDSA.mldsa44
          (key statement).rho).get r).get c)).get j).val : ℕ) := by
  have hw := (MLDSA44.expandAWithinB_iff _ _).mp h
  rw [MLDSA44.expandABounded_eq_expandAFull hw]
  rfl

noncomputable def t1 (statement : ByteArray) (r : Fin 4) (j : Fin 256) : GoldilocksExt2 :=
  ((((key statement).t1.get r).get j).val : ℕ)

/-- Coefficient of input `X^j` in output coefficient `k` of a
negacyclic product by a 256-term polynomial `a`. -/
def negacyclicCoefficient (a : Fin 256 → GoldilocksExt2)
    (k j : Fin 256) : GoldilocksExt2 :=
  if h : j.val ≤ k.val then a ⟨k.val - j.val, by have := k.isLt; omega⟩
  else -a ⟨k.val + 256 - j.val, by have := k.isLt; have := j.isLt; omega⟩

noncomputable def sourceCoefficient (statement : ByteArray) (out : Fin 1024)
    (i : Fin 24621) : GoldilocksExt2 :=
  let r : Fin 4 := ⟨out.val / 256, by have := out.isLt; omega⟩
  let k : Fin 256 := ⟨out.val % 256, Nat.mod_lt _ (by decide)⟩
  if h : 9256 ≤ i.val ∧ i.val < 10280 then
    if i.val - 9256 = out.val then 1 else 0
  else if h : 10280 ≤ i.val ∧ i.val < 11304 then
    if i.val - 10280 = out.val then 256 else 0
  else if h : 11304 ≤ i.val ∧ i.val < 12328 then
    if i.val - 11304 = out.val then 65536 else 0
  else if h : 1448 ≤ i.val ∧ i.val < 1960 then
    let j : Fin 256 := ⟨(i.val - 1448) / 2, by omega⟩
    (if (i.val - 1448) % 2 = 0 then 8192 else -16384) *
      negacyclicCoefficient (t1 statement r) k j
  else if h : 12328 ≤ i.val ∧ i.val < 13352 then
    let c : Fin 4 := ⟨(i.val - 12328) / 256, by omega⟩
    let j : Fin 256 := ⟨(i.val - 12328) % 256, Nat.mod_lt _ (by decide)⟩
    (0 : GoldilocksExt2) - negacyclicCoefficient (matrix statement r c) k j
  else if h : 13352 ≤ i.val ∧ i.val < 14376 then
    let c : Fin 4 := ⟨(i.val - 13352) / 256, by omega⟩
    let j : Fin 256 := ⟨(i.val - 13352) % 256, Nat.mod_lt _ (by decide)⟩
    (-(645 : GoldilocksExt2)) *
      negacyclicCoefficient (matrix statement r c) k j
  else if h : 20520 ≤ i.val ∧ i.val < 21544 then
    if i.val - 20520 = out.val then -(8380417 : GoldilocksExt2) else 0
  else if h : 21544 ≤ i.val ∧ i.val < 22568 then
    if i.val - 21544 = out.val then -(5405368965 : GoldilocksExt2) else 0
  else if h : 22568 ≤ i.val ∧ i.val < 23592 then
    if i.val - 22568 = out.val then -(3486462982425 : GoldilocksExt2) else 0
  else 0

/-- The matrix's third source receives the fixed `norm.z.offset = 130993`
in every input coordinate. The public shift is 1124128880912111. -/
noncomputable def publicPart (statement : ByteArray)
    (out : Fin 1024) : GoldilocksExt2 :=
  let r : Fin 4 := ⟨out.val / 256, by have := out.isLt; omega⟩
  let k : Fin 256 := ⟨out.val % 256, Nat.mod_lt _ (by decide)⟩
  (130993 : GoldilocksExt2) *
    (((List.finRange 4).map fun c =>
      ((List.finRange 256).map fun j =>
        negacyclicCoefficient (matrix statement r c) k j).sum).sum) -
    (1124128880912111 : GoldilocksExt2)

noncomputable def contribution (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) :
    Option (GoldilocksExt2 × (Fin 24621 → GoldilocksExt2)) := do
  if statement.size != 1344 then none else
  if !MLDSA44.expandAWithinB _root_.MLDSA.mldsa44 (key statement).rho then none else
  let root ← aRootWeights packet statement system
  pure (((List.finRange 1024).map fun t =>
      -(root ⟨145 + t.val, by have := t.isLt; omega⟩ *
        publicPart statement t)).sum,
    fun i => ((List.finRange 1024).map fun t =>
      root ⟨145 + t.val, by have := t.isLt; omega⟩ *
        sourceCoefficient statement t i).sum)

theorem native_signature_slots : 17 + 128 = 145 ∧ 145 + 1024 = 1169 := by decide

end GordieHowe.Folding.SignedPaymentASignatureAffine
