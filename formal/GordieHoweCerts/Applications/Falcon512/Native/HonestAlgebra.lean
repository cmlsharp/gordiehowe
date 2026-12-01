-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Honest.Select
public import GordieHowe.Applications.Falcon512.Native.Frontend.Algebra
public import GordieHowe.Applications.Falcon512.NormHonest
public import GordieHowe.Applications.Falcon512.Names.NativeFacts

@[expose] public section

/-!
# GordieHowe: the honest algebra of a native Falcon program

The honest values of domain `A` (`algVal`): the samples' bits `c_A`, and the honest naturals of the
norm and the encoding of the signature (`GordieHowe.Falcon512.Norm.NormIn` at the honest input, `hIn`: the
canonical `s1` and `s2`, the native norm's digits and carries); and domain A's predicates at the
source environment of these values: the norm's and the encoding's by the generic norm
(`norm_honest`, `GordieHowe.Falcon512.Norm.preds_honest`), the signature equations (both forms), `c_A`'s type check
and the crossing (here). Generic in the program (`FalconAHonest`: domain A's facts beyond the
frontend's and the norm's, decided per program) and the fields. Each committed value of domain `A`
is read through its witness slot (`aSlotOf?`, by name).
-/

namespace GordieHowe.Falcon512.Native

open GordieHowe.Bits
open Norm (FalconNorm FalconNormHonest NormIn NormVals)

/-! ## Domain `A`'s committed values by witness slot -/

section Slots

variable (program : RealizedProgram) [N : FalconNNames program]

/-- **Domain `A`'s committed values with their witness slots** (`Native.AlgebraSlot`), by name. -/
def aSlotRoles : List (ℕ × ℕ) :=
  [((N.crossingCA : ℕ), AlgebraSlot.cA), ((N.s2 : ℕ), AlgebraSlot.s2),
    ((N.signatureS1 : ℕ), AlgebraSlot.s1), ((N.normA : ℕ), AlgebraSlot.a),
    ((N.normSq : ℕ), AlgebraSlot.sq), ((N.normCc : ℕ), AlgebraSlot.cc),
    ((N.normNd : ℕ), AlgebraSlot.nd), ((N.normNc : ℕ), AlgebraSlot.nc),
    ((N.normD : ℕ), AlgebraSlot.D), ((N.normDc : ℕ), AlgebraSlot.Dc)]

/-- **The witness slot of a committed value of domain `A`**, if it is one. -/
def aSlotOf? (v : ℕ) : Option ℕ := List.lookup v (aSlotRoles program)

/-- **The values of `A` the norm, the signature and the encoding read** (`normValues`). -/
def NormValues : List ℕ := N.normValues.map RealizedProgram.Id.val

end Slots

/-- **The program facts of honest domain A** beyond the norm's and `FalconAAlg`'s (each program
instantiates them from its generated facts): the norm's field is `1`, each value of `A` has its
witness slot, the field-form signature equation (`signatureEquationRealized`), `c_A`'s type check
(`crossingCABoolean`) and `mac.equal` (`macEqual`), with their bodies and the values' cells. -/
class FalconAHonest (program : RealizedProgram) [N : FalconNNames program] [FalconACore program]
    [FalconNorm program] [FalconNormHonest program] extends FalconAAlg program where
  /-- Domain `A`'s field is `1`. -/
  fieldA_one : (N.fieldA : ℕ) = 1
  /-- Each value of `A` has its witness slot. -/
  aSlotOf_roles : ∀ p ∈ aSlotRoles program, aSlotOf? program p.1 = some p.2
  /-- The values of `A` are checked committed values of field `1`. -/
  a_checks : ∀ v ∈ NormValues program,
    program.privCellB v = true ∧ program.valueField v = 1 ∧ program.isConstant v = false
  /-- `c_A` has `8192` coordinates. -/
  sizes_H : (program.value N.crossingCA).size = 8192
  /-- The signature equation's zero row. -/
  signatureZeros_const : program.isConstant N.signatureZeros = true ∧
    program.valueField N.signatureZeros = 1 ∧
    program.constEntries N.signatureZeros = List.replicate 512 0
  /-- The field-form signature equation. -/
  sigE_body : ∃ t, (program.predicate N.signatureEquationRealized).body = .equal 1
    (.add (.add (.leaf N.signatureS1) (.apply (.negacyclicConv N.statementHhat (.ntt 10302))
      (.leaf N.s2))) (.scale (.const 12288) (.apply (.batched 512 (.fromDigits 16 2))
        (.leaf N.crossingCA))))
    (.leaf N.signatureZeros) t
  /-- The field-form signature equation's length. -/
  sigE_len : program.exprLen (.add (.add (.leaf N.signatureS1)
      (.apply (.negacyclicConv N.statementHhat (.ntt 10302)) (.leaf N.s2)))
      (.scale (.const 12288) (.apply (.batched 512 (.fromDigits 16 2)) (.leaf N.crossingCA)))) = 512
  /-- `c_A`'s type check. -/
  ca_body : ∃ t, (program.predicate N.crossingCABoolean).body =
    .equal 1 (.mul (.leaf N.crossingCA) (.leaf N.crossingCA)) (.leaf N.crossingCA) t
  /-- `mac.equal` crosses the selection's raw view and `c_A`. -/
  mac_body : ∃ o r, (program.predicate N.macEqual).body =
    .cross ⟨0, (.leaf N.selectRaw), 1, (.leaf N.crossingCA), o, r⟩ ∧ 1 ≤ o.width
  /-- The crossing's fields. -/
  cross_fields : program.valueField N.selectRaw = 0 ∧ program.valueField N.crossingCA = 1

open FalconAHonest

set_option linter.unusedSectionVars false

/-- Constants decode to their casts in `F_q`. -/
theorem decode_A {FA : RealizedProgram.FieldInterp} [AField FA] {c : ℕ} (hc : c < 12289) :
    FA.decode c = (c : FA.K) :=
  AField.decode_lt c hc

variable {program : RealizedProgram} [N : FalconNNames program] [FalconNNamesFacts program]
  [FalconACore program] [FalconNorm program] [FalconNormHonest program]
  [FalconAHonest program] {FH FA : RealizedProgram.FieldInterp} [HField FH] [AField FA] [FalconHBase program]

set_option hygiene false in
local notation "interp" => RealizedProgram.falconInterpOf FH FA

section Naturals

variable {L : ℕ} (y : Falcon512.PoP.HonestInput L)

/-- **The signature the norm reads** at an honest input: the key, the samples and `s2`. -/
def hIn : NormIn := ⟨y.pk.h, y.samples, y.signature⟩

/-- **The honest signature is valid**: Falcon's algebraic verifier accepts and the encoding bounds
hold. -/
theorem hIn_valid {y : Falcon512.PoP.HonestInput L} (hy : y.Valid) : (hIn y).Valid :=
  ⟨hy.algebra, hy.encoding⟩

/-- **The honest natural at witness slot `slot` and coordinate `j`** of domain `A`: the samples'
bits `c_A` (`AlgebraSlot.cA`), and the norm's and the encoding's naturals of `hIn` (`s2`,
`signature.s1`, the norm's digits and carries); `0` elsewhere. -/
-- spec-side
def slotNat {L : ℕ} (y : Falcon512.PoP.HonestInput L) (slot j : ℕ) : ℕ :=
  match slot with
  | AlgebraSlot.cA =>
    if h : j < 8192 then y.samples ⟨j / 16,
        by have : falcon512.n = 512 := rfl; omega⟩ / 2 ^ (j % 16) % 2
    else 0
  | AlgebraSlot.s2 => (hIn y).nS2 j
  | AlgebraSlot.s1 => (hIn y).nS1 j
  | AlgebraSlot.a => (hIn y).nA j
  | AlgebraSlot.sq => (hIn y).nSq j
  | AlgebraSlot.cc => (hIn y).nCc j
  | AlgebraSlot.nd => (hIn y).nNd j
  | AlgebraSlot.nc => (hIn y).nNc j
  | AlgebraSlot.D => (hIn y).nD j
  | AlgebraSlot.Dc => (hIn y).nDc j
  | _ => 0

/-- **The honest natural of value `v` at coordinate `j`** of domain `A`: its witness slot's
(`slotNat` at `aSlotOf?`); `0` elsewhere. -/
-- spec-side
def hNat (program : RealizedProgram) [FalconNNames program] {L : ℕ}
    (y : Falcon512.PoP.HonestInput L) (v j : ℕ) : ℕ :=
  match aSlotOf? program v with
  | some slot => slotNat y slot j
  | none => 0

variable {y}

/-- **A value of `A` reads its witness slot's natural.** -/
theorem hNat_of_mem {v slot : ℕ} (h : (v, slot) ∈ aSlotRoles program) (j : ℕ) :
    hNat program y v j = slotNat y slot j := by
  unfold hNat
  rw [FalconAHonest.aSlotOf_roles (program := program) _ h]

/-- **The crossing role reads the input samples as natural bits.** -/
theorem hNat_cA (j : ℕ) : hNat program y N.crossingCA j =
    (if h : j < 8192 then y.samples ⟨j / 16, by have : falcon512.n = 512 := rfl; omega⟩ /
      2 ^ (j % 16) % 2 else 0) :=
  hNat_of_mem (program := program) (v := N.crossingCA) (slot := AlgebraSlot.cA)
    (by simp [aSlotRoles]) j

theorem hNat_s2 (j : ℕ) : hNat program y N.s2 j = (hIn y).nS2 j :=
  hNat_of_mem (program := program) (v := N.s2) (slot := AlgebraSlot.s2) (by simp [aSlotRoles]) j

theorem hNat_s1 (j : ℕ) : hNat program y N.signatureS1 j = (hIn y).nS1 j :=
  hNat_of_mem (program := program) (v := N.signatureS1) (slot := AlgebraSlot.s1)
    (by simp [aSlotRoles]) j

theorem nS1_hIn {j : ℕ} (hj : j < 512) : (hIn y).nS1 j =
    Falcon512.EmulatedAlgebraCircuit.Honest.s₁Coeffs (P := falcon512) y.pk.h y.samples y.signature ⟨j, hj⟩ := by
  unfold NormIn.nS1 hIn
  rw [dif_pos hj]

theorem nS2_hIn {j : ℕ} (hj : j < 512) : (hIn y).nS2 j =
    Falcon512.EmulatedAlgebraCircuit.Honest.s₂Coeffs (P := falcon512) y.signature ⟨j, hj⟩ := by
  unfold NormIn.nS2 hIn
  rw [dif_pos hj]

theorem hNat_a (j : ℕ) : hNat program y N.normA j = (hIn y).nA j :=
  hNat_of_mem (program := program) (v := N.normA) (slot := AlgebraSlot.a) (by simp [aSlotRoles]) j

theorem hNat_sq (j : ℕ) : hNat program y N.normSq j = (hIn y).nSq j :=
  hNat_of_mem (program := program) (v := N.normSq) (slot := AlgebraSlot.sq) (by simp [aSlotRoles]) j

theorem hNat_cc (j : ℕ) : hNat program y N.normCc j = (hIn y).nCc j :=
  hNat_of_mem (program := program) (v := N.normCc) (slot := AlgebraSlot.cc) (by simp [aSlotRoles]) j

theorem hNat_nd (j : ℕ) : hNat program y N.normNd j = (hIn y).nNd j :=
  hNat_of_mem (program := program) (v := N.normNd) (slot := AlgebraSlot.nd) (by simp [aSlotRoles]) j

theorem hNat_nc (j : ℕ) : hNat program y N.normNc j = (hIn y).nNc j :=
  hNat_of_mem (program := program) (v := N.normNc) (slot := AlgebraSlot.nc) (by simp [aSlotRoles]) j

theorem hNat_D (j : ℕ) : hNat program y N.normD j = (hIn y).nD j :=
  hNat_of_mem (program := program) (v := N.normD) (slot := AlgebraSlot.D) (by simp [aSlotRoles]) j

theorem hNat_Dc (j : ℕ) : hNat program y N.normDc j = (hIn y).nDc j :=
  hNat_of_mem (program := program) (v := N.normDc) (slot := AlgebraSlot.Dc) (by simp [aSlotRoles]) j

end Naturals

/-! ## Reading the honest values -/

section Reading

variable {val x : program.Valuation interp} {c : ∀ k, (program.layout interp).Ch k}
  {π : (program.layout interp).Pads}

/-- **A checked committed value of `A` reads a natural below `q`** at the source environment:
its reading and its integer reading. -/
theorem rdA_honest {v j n : ℕ} (hv : program.privCellB v = true) (hf : program.valueField v = 1)
    (hval : val v j = RealizedProgram.castElt (a := 1) ((n : ℕ) : (interp 1).K))
    (hj : j < (program.value v).size) :
    rdA (program.srcEnv interp x val c π) v j = (n : (interp 1).K) := by
  unfold rdA
  rw [RealizedProgram.evalE_leaf, RealizedProgram.reader_srcEnv_of_privCellB x val c π hv hj, hval]
  exact RealizedProgram.castElt_castElt_of_eq hf.symm _

theorem ia_honest {v j n : ℕ} (hv : program.privCellB v = true) (hf : program.valueField v = 1)
    (hc : program.isConstant v = false)
    (hval : val v j = RealizedProgram.castElt (a := 1) ((n : ℕ) : (interp 1).K))
    (hj : j < (program.value v).size) (hn : n < 12289) :
    ia (program.srcEnv interp x val c π) v j = n := by
  rw [ia_eq_nA _ hf hc, nA, rdA_honest hv hf hval hj]
  exact congrArg Nat.cast (AField.toNat_natCast (FA := FA) hn)

end Reading

/-! ## The honest values of `A` -/

/-- **The values of `A` by name.** -/
theorem normValues_eq : NormValues program = [(N.crossingCA : ℕ), N.s2, N.signatureS1, N.normA,
    N.normSq, N.normCc, N.normNd, N.normNc, N.normD, N.normDc] := by
  unfold NormValues
  rw [FalconNNamesFacts.normValues_eq (program := program)]
  rfl

theorem cA_mem : (N.crossingCA : ℕ) ∈ NormValues program := by simp [normValues_eq]
theorem s2_mem : (N.s2 : ℕ) ∈ NormValues program := by simp [normValues_eq]
theorem s1_mem : (N.signatureS1 : ℕ) ∈ NormValues program := by simp [normValues_eq]

/-- **The honest values of the norm and the signature**: the honest naturals (`hNat`) in `F_q^9`.

Running time: computing these values takes the honest residues (one negacyclic product), then a
constant number of digit operations per coefficient and batch. This running time is argued here, not
proved in Lean. -/
-- spec-side
def algVal (program : RealizedProgram) [FalconNNames program] {L : ℕ}
    (y : Falcon512.PoP.HonestInput L) (v j : ℕ) : (interp (program.valueField v)).K :=
  if v ∈ NormValues program then RealizedProgram.castElt (a := 1) ((hNat program y v j : ℕ) : (interp 1).K) else 0

/-- **The algebraic valuation embeds the named witness's natural value.** -/
theorem algVal_of_mem {L : ℕ} (y : Falcon512.PoP.HonestInput L) {v : ℕ}
    (hv : v ∈ NormValues program) (j : ℕ) :
    algVal (FH := FH) (FA := FA) program y v j =
      RealizedProgram.castElt (a := 1) (hNat program y v j : (interp 1).K) := by
  simp only [algVal, if_pos hv]

section HonestReading

variable {L : ℕ} {y : Falcon512.PoP.HonestInput L} {val x : program.Valuation interp}
  {c : ∀ k, (program.layout interp).Ch k} {π : (program.layout interp).Pads}

theorem ia_algVal (h : ∀ v ∈ NormValues program, val v = algVal program y v) {v j : ℕ} (hv : v ∈ NormValues program)
    (hj : j < (program.value v).size) (hn : hNat program y v j < 12289) :
    ia (program.srcEnv interp x val c π) v j = hNat program y v j := by
  obtain ⟨h1, h2, h3⟩ := FalconAHonest.a_checks (program := program) v hv
  refine ia_honest h1 h2 h3 ?_ hj hn
  rw [h v hv]
  unfold algVal
  rw [if_pos hv]

theorem rdA_algVal (h : ∀ v ∈ NormValues program, val v = algVal program y v) {v j : ℕ} (hv : v ∈ NormValues program)
    (hj : j < (program.value v).size) :
    rdA (program.srcEnv interp x val c π) v j = (hNat program y v j : (interp 1).K) := by
  obtain ⟨h1, h2, -⟩ := FalconAHonest.a_checks (program := program) v hv
  refine rdA_honest h1 h2 ?_ hj
  rw [h v hv]
  unfold algVal
  rw [if_pos hv]

end HonestReading

/-! ## The norm and the encoding -/

section HonestNorm

variable {L : ℕ} {y : Falcon512.PoP.HonestInput L} {val x : program.Valuation interp}
  {c : ∀ k, (program.layout interp).Ch k} {π : (program.layout interp).Pads}

/-- **A value of `NormValues` holds its honest natural** cast from field `1`. -/
theorem val_norm (h : ∀ v ∈ NormValues program, val v = algVal program y v) {v : ℕ}
    (hv : v ∈ NormValues program) (j : ℕ) :
    val v j = RealizedProgram.castElt (a := 1) ((hNat program y v j : ℕ) : (interp 1).K) := by
  rw [h v hv]
  unfold algVal
  rw [if_pos hv]

/-- **A natural cast from field `1`** is the cast from domain `A`'s field. -/
theorem castElt_natCast_fieldA {b : ℕ} (n : ℕ) :
    RealizedProgram.castElt (a := 1) (b := b) ((n : ℕ) : (interp 1).K) =
      RealizedProgram.castElt (a := (N.fieldA : ℕ)) (b := b) ((n : ℕ) : (interp N.fieldA).K) := by
  have h := FalconAHonest.fieldA_one (program := program)
  revert h
  generalize (N.fieldA : ℕ) = f
  intro h
  subst h
  rfl

/-- **The honest values of the norm** (`Norm.NormVals` at `hIn`). -/
theorem normVals (h : ∀ v ∈ NormValues program, val v = algVal program y v) :
    NormVals val (hIn y) := by
  have hm : ∀ v ∈ [(N.s2 : ℕ), N.signatureS1, N.normA, N.normSq, N.normCc, N.normNd, N.normNc,
      N.normD, N.normDc], v ∈ NormValues program := by
    intro v hv
    rw [normValues_eq]
    exact List.mem_cons_of_mem _ hv
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, fun j => ?_⟩
  · refine (val_norm (v := N.s2) h (hm _ (by simp)) j).trans ?_
    erw [hNat_s2]; exact castElt_natCast_fieldA _
  · refine (val_norm (v := N.signatureS1) h (hm _ (by simp)) j).trans ?_
    erw [hNat_s1]; exact castElt_natCast_fieldA _
  · refine (val_norm (v := N.normA) h (hm _ (by simp)) j).trans ?_
    erw [hNat_a]; exact castElt_natCast_fieldA _
  · refine (val_norm (v := N.normSq) h (hm _ (by simp)) j).trans ?_
    erw [hNat_sq]; exact castElt_natCast_fieldA _
  · refine (val_norm (v := N.normCc) h (hm _ (by simp)) j).trans ?_
    erw [hNat_cc]; exact castElt_natCast_fieldA _
  · refine (val_norm (v := N.normNd) h (hm _ (by simp)) j).trans ?_
    erw [hNat_nd]; exact castElt_natCast_fieldA _
  · refine (val_norm (v := N.normNc) h (hm _ (by simp)) j).trans ?_
    erw [hNat_nc]; exact castElt_natCast_fieldA _
  · refine (val_norm (v := N.normD) h (hm _ (by simp)) j).trans ?_
    erw [hNat_D]; exact castElt_natCast_fieldA _
  · refine (val_norm (v := N.normDc) h (hm _ (by simp)) j).trans ?_
    erw [hNat_Dc]; exact castElt_natCast_fieldA _

/-- The norm's field reads `F_q`'s facts. -/
instance instFalconAFieldNorm :
    AField (interp (Norm.FalconNormSite.normField program : ℕ)) :=
  (show ((Norm.FalconNormSite.normField program : RealizedProgram.FieldId) : ℕ) = 1 from
    FalconAHonest.fieldA_one (program := program)).symm ▸ (inferInstance : AField (interp 1))

/-- **The norm's and the encoding's predicates hold on the honest values**
(`Norm.preds_honest` at `hIn`). -/
theorem norm_honest (hy : y.Valid) (h : ∀ v ∈ NormValues program, val v = algVal program y v) :
    ∀ q ∈ [(N.normCenter : ℕ), N.normTop, N.normColumn0, N.normColumn1, N.normColumn2,
      N.normColumn3, N.normColumn4, N.normColumn5, N.normNormalize, N.normComplement,
      N.normDcBoolean, N.encodingBBoolean, N.normARange, N.normSqRange, N.normCcRange,
      N.normNdRange, N.normNcRange, N.normDRange, N.encodingHigh, N.encodingSlack],
      program.HoldsAt (program.srcEnv interp x val c π) (program.predicate q).body :=
  Norm.preds_honest (hIn_valid hy) (normVals h)

end HonestNorm

/-! ## The signature equation -/

/-- `q − 1` is `−1` in `F_q`. -/
theorem q_neg_one : ((12288 : ℕ) : (interp 1).K) = -1 := by
  have h0 : ((12289 : ℕ) : (interp 1).K) = 0 := CharP.cast_eq_zero _ 12289
  push_cast at h0 ⊢
  linear_combination h0


section Signature


/-- The key's operator block: the negacyclic product with the inverse transform of
`statement.hhat`. -/
theorem block_negacyclic (e : program.Env interp) (z : ℕ → (interp 1).K) {i : ℕ} (hi : i < 512) :
    RealizedProgram.NamedOp.block program 1 (program.reader e) (.negacyclicConv N.statementHhat
        (.ntt 10302)) z i =
      LatticeCrypto.negacyclicConvCoeff
        (RealizedProgram.Ops.toFin 512 (RealizedProgram.Ops.inverseNtt 512 ((10302 : ℕ) : (interp 1).K)
          (fun s => (RealizedProgram.castElt (program.reader e N.statementHhat s) : (interp 1).K))))
        (RealizedProgram.Ops.toFin 512 z) ⟨i, hi⟩ := by
  have hsz : (program.value N.statementHhat).size = 512 := FalconACore.hhatSize
  simp only [RealizedProgram.NamedOp.block, RealizedProgram.NamedOp.formPoly, RealizedProgram.Ops.negacyclic]
  generalize (program.value N.statementHhat).size = n at hsz ⊢
  subst hsz
  try dsimp only
  simp (disch := norm_num) only [AField.decode_lt]
  exact RealizedProgram.Ops.ofFin_of_lt (R := (interp 1).K) _ hi

/-- The samples' operator block: each sample from its `16` bits. -/
theorem block_fromDigits (e : program.Env interp) (z : ℕ → (interp 1).K) {i : ℕ} (hi : i < 512) :
    RealizedProgram.NamedOp.block program 1 (program.reader e) (.batched 512 (.fromDigits 16 2)) z i =
      ∑ l : Fin 16, ((2 ^ (l : ℕ) : ℕ) : (interp 1).K) * z (i * 16 + l) := by
  simp only [RealizedProgram.NamedOp.block, RealizedProgram.NamedOp.rows, RealizedProgram.NamedOp.cols, RealizedProgram.Ops.fromDigits, Nat.mul_one,
    Nat.div_one, Nat.mod_one, ite_true, if_pos hi, Nat.cast_pow]
  try dsimp only
  simp (disch := norm_num) only [AField.decode_lt]

end Signature

/-- **The bits of a sample in `F_q`**: `Σ_l 2^l bit_l(c) = c mod 2^16`. -/
theorem sum_bits_zmod (n : ℕ) :
    ∑ l : Fin 16, ((2 ^ (l : ℕ) : ℕ) : ZMod 12289) * ((n / 2 ^ (l : ℕ) % 2 : ℕ) : ZMod 12289) =
      ((n % 2 ^ 16 : ℕ) : ZMod 12289) := by
  rw [← Bits.natOfBits_constBit (K := ZMod 12289) (m := 16) n]
  unfold Bits.natOfBits Bits.constBit
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (l : ℕ)) with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    simp

section HonestSignature

variable {L : ℕ} {y : Falcon512.PoP.HonestInput L} {val x : program.Valuation interp}
  {c : ∀ k, (program.layout interp).Ch k} {π : (program.layout interp).Pads}

/-- **The honest signature rows in `F_q`**: `s₁ + h s₂ = c` (`honestSignature_eq`). -/
theorem sig_zmod (hy : y.Valid) (i : Fin 512) :
    ((Falcon512.EmulatedAlgebraCircuit.Honest.s₁Coeffs (P := falcon512) y.pk.h y.samples y.signature i : ℕ) :
        ZMod 12289) +
      LatticeCrypto.negacyclicConvCoeff (Rows.keyVec (F := ZMod 12289) y.pk.h)
        (fun b => ((Falcon512.EmulatedAlgebraCircuit.Honest.s₂Coeffs (P := falcon512) y.signature b : ℕ) :
          ZMod 12289)) i =
      ∑ l : Fin 16, ((2 ^ (l : ℕ) : ℕ) : ZMod 12289) *
        ((y.samples i / 2 ^ (l : ℕ) % 2 : ℕ) : ZMod 12289) := by
  rw [sum_bits_zmod, Nat.mod_eq_of_lt (Emulated.samples_lt hy i)]
  have := Falcon512.NativeAlgebraCircuit.Honest.honestSignature_eq (F := ZMod 12289) y.pk.h y.samples
    y.signature i
  rw [this]
  exact sub_add_cancel _ _

theorem rdA_cA (h : ∀ v ∈ NormValues program, val v = algVal program y v) {j : ℕ} (hj : j < 8192) :
    rdA (program.srcEnv interp x val c π) N.crossingCA j =
      ((y.samples ⟨j / 16, by have : falcon512.n = 512 := rfl; omega⟩ / 2 ^ (j % 16) % 2 : ℕ) :
        (interp 1).K) := by
  rw [rdA_algVal h cA_mem (by
    have : (program.value N.crossingCA).size = 8192 := FalconAHonest.sizes_H (program := program)
    rw [this]; exact hj)]
  rw [hNat_cA]
  simp only [hj, ↓reduceDIte]

theorem rdA_cA_bool (h : ∀ v ∈ NormValues program,
    val v = algVal program y v) {j : ℕ} (hj : j < 8192) :
    rdA (program.srcEnv interp x val c π) N.crossingCA j = 0 ∨
      rdA (program.srcEnv interp x val c π) N.crossingCA j = 1 := by
  rw [rdA_cA h hj]
  rcases Nat.mod_two_eq_zero_or_one (y.samples ⟨j / 16, by have : falcon512.n = 512 := rfl; omega⟩ /
    2 ^ (j % 16)) with h0 | h1
  · left; rw [h0, Nat.cast_zero]
  · right; rw [h1, Nat.cast_one]

theorem rdA_s2 (h : ∀ v ∈ NormValues program, val v = algVal program y v) {t : ℕ} (ht : t < 512) :
    rdA (program.srcEnv interp x val c π) N.s2 t =
      ((Falcon512.EmulatedAlgebraCircuit.Honest.s₂Coeffs (P := falcon512) y.signature ⟨t, ht⟩ : ℕ) :
        (interp 1).K) := by
  rw [rdA_algVal h s2_mem (by rw [(FalconAAlg.sizes_sig (program := program)).1]; exact ht)]
  rw [hNat_s2, nS2_hIn ht]

/-- **`signature.equation` (`mod_q`) holds** on the honest values at the honest key: modulo `q`,
`s₁ + h s₂ = c` (`sig_zmod`), read through the constant coordinates (`applyInt_cast`,
`coord0_keyPoly`). -/
theorem sig_honest (hy : y.Valid) (hx : keyOf x = some y.pk)
    (h : ∀ v ∈ NormValues program, val v = algVal program y v) :
    program.HoldsAt (program.srcEnv interp x val c π) (program.predicate
        (N.signatureEquationSource)).body := by
  set e := program.srcEnv interp x val c π
  obtain ⟨_, hpb⟩ := FalconAAlg.sig (program := program)
  rw [hpb, RealizedProgram.HoldsAt, RealizedProgram.holdsWith_mod_iff]
  intro i hi
  rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_leaf, (FalconAAlg.sizes_sig (program := program)).2] at hi
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12289).1 ?_
  have hs2' : ∀ t < 512, φq (coord0 (rdA e N.s2 t)) = rdA e N.s2 t := fun t ht => by
    rw [rdA_s2 h ht, coord0_natCast, map_natCast]
  have hcA' : ∀ t < 8192, φq (coord0 (rdA e N.crossingCA t)) = rdA e N.crossingCA t := fun t ht =>
    φq_coord0_bool (rdA_cA_bool h ht)
  have hcN : RealizedProgram.NamedOp.cols program (.negacyclicConv N.statementHhat (.ntt 10302)) =
      512 := (FalconAAlg.ops_sig (program := program)).1
  have hrN : RealizedProgram.NamedOp.rows program (.negacyclicConv N.statementHhat (.ntt 10302)) =
      512 := (FalconAAlg.ops_sig (program := program)).2.1
  have hcB : RealizedProgram.NamedOp.cols program (.batched 512 (.fromDigits 16 2)) = 8192 := (FalconAAlg.ops_sig (program := program)).2.2.1
  have hrB : RealizedProgram.NamedOp.rows program (.batched 512 (.fromDigits 16 2)) = 512 := (FalconAAlg.ops_sig (program := program)).2.2.2
  rw [Int.cast_sub, sub_eq_zero, RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_apply,
    RealizedProgram.evalIntWith_apply, Int.cast_add, RealizedProgram.evalIntWith_leaf,
    applyInt_cast e _ (FalconAHonest.a_checks (program := program) _ s2_mem).2.1
      (FalconAHonest.a_checks (program := program) _ s2_mem).2.2
      (fun t ht => hs2' t (hcN ▸ ht)) (hrN ▸ hi),
    applyInt_cast e _ (FalconAHonest.a_checks (program := program) _ cA_mem).2.1
      (FalconAHonest.a_checks (program := program) _ cA_mem).2.2
      (fun t ht => hcA' t (hcB ▸ ht)) (hrB ▸ hi),
    block_negacyclic e _ hi, block_fromDigits e _ hi,
    coord0_negacyclicConvCoeff _ (RealizedProgram.Ops.toFin 512 fun t => rdA e N.s2 t)
      (fun t => hs2' t t.isLt), map_sum]
  change ((ia e N.signatureS1 i : ℤ) : ZMod 12289) + _ = _
  have hs1 : ia e N.signatureS1 i =
      (Falcon512.EmulatedAlgebraCircuit.Honest.s₁Coeffs (P := falcon512) y.pk.h y.samples y.signature
        ⟨i, hi⟩ : ℕ) := by
    refine ia_algVal h s1_mem
        (by rw [(FalconAAlg.sizes_sig (program := program)).2]; exact hi) ?_ |>.trans ?_
    · rw [hNat_s1, nS1_hIn hi]
      exact ZMod.val_lt _
    · rw [hNat_s1, nS1_hIn hi]
  rw [hs1, Int.cast_natCast]
  have hx' : keyOf e.stmt = some y.pk := hx
  have hkey1 : ∀ a : Fin 512, coord0 (RealizedProgram.Ops.toFin 512 (RealizedProgram.Ops.inverseNtt 512
      ((10302 : ℕ) : (interp 1).K) (fun s => (RealizedProgram.castElt
      (program.reader e N.statementHhat s) : (interp 1).K))) a) =
      Falcon512.coeff y.pk.h ⟨a, a.isLt⟩ := fun a => by
    rw [RealizedProgram.Ops.toFin_apply]
    exact coord0_keyPoly hx' a.isLt
  have hkey : (fun a : Fin 512 => coord0 (RealizedProgram.Ops.toFin 512 (RealizedProgram.Ops.inverseNtt 512
      ((10302 : ℕ) : (interp 1).K) (fun s => (RealizedProgram.castElt
      (program.reader e N.statementHhat s) : (interp 1).K))) a)) =
      Rows.keyVec (F := ZMod 12289) y.pk.h := by
    funext a
    rw [hkey1 a]
    unfold Rows.keyVec
    exact (ZMod.natCast_zmod_val _).symm
  have hs2 : (fun b : Fin 512 => coord0 (RealizedProgram.Ops.toFin 512 (fun t => rdA e N.s2 t) b)) =
      fun b => ((Falcon512.EmulatedAlgebraCircuit.Honest.s₂Coeffs (P := falcon512) y.signature b : ℕ) :
        ZMod 12289) := by
    funext b
    rw [RealizedProgram.Ops.toFin_apply, rdA_s2 h b.isLt, coord0_natCast]
    rfl
  rw [hkey, hs2]
  have hc : ∀ l : Fin 16, coord0 (((2 ^ (l : ℕ) : ℕ) : (interp 1).K) * rdA e N.crossingCA (i * 16 +
      l)) =
      ((2 ^ (l : ℕ) : ℕ) : ZMod 12289) *
        ((y.samples ⟨i, hi⟩ / 2 ^ (l : ℕ) % 2 : ℕ) : ZMod 12289) := fun l => by
    rw [rdA_cA h (by omega), ← map_natCast φq, coord0_φq_mul, coord0_natCast]
    have e2 : (i * 16 + (l : ℕ)) % 16 = l := by omega
    have e3 : (i * 16 + (l : ℕ)) / 16 = i := by omega
    simp only [e2, e3]
  simp only [hc]
  exact sig_zmod hy ⟨i, hi⟩


/-- **The key's polynomial in `F_q^9`** at the honest statement: the inverse transform of
`statement.hhat` is the key's coefficients (`KeyNTT.inverseNtt_keyHat`, `map_inverseNtt`). -/
theorem keyF_honest (hx : x = stmtOf y.pk) (a : Fin 512) :
    RealizedProgram.Ops.toFin 512 (RealizedProgram.Ops.inverseNtt 512 ((10302 : ℕ) : (interp 1).K)
      (fun s => RealizedProgram.castElt (program.reader
      (program.srcEnv interp x val c π) N.statementHhat s))) a =
      Rows.keyVec (F := (interp 1).K) y.pk.h a := by
  have hread : program.reader (program.srcEnv interp x val c π) N.statementHhat =
      x N.statementHhat :=
    RealizedProgram.reader_of_opaque_nil _ (name := "statement.hhat") (FalconAAlg.hhatKind (program := program))
  rw [RealizedProgram.Ops.toFin_apply, hread]
  rw [RealizedProgram.Ops.inverseNtt_congr (y := fun m => φq (RealizedProgram.Ops.ofFin (fun j => (KeyNTT.keyHat y.pk j :
    ZMod 12289)) m)) (fun m hm => ?_)]
  · rw [show ((10302 : ℕ) : (interp 1).K) = φq KeyNTT.psi512 by
        rw [show KeyNTT.psi512 = ((10302 : ℕ) : ZMod 12289) from (Nat.cast_ofNat).symm,
          map_natCast],
      ← RealizedProgram.Ops.map_inverseNtt, KeyNTT.inverseNtt_keyHat y.pk a.isLt]
    unfold Rows.keyVec
    exact φq_apply _
  · rw [hx, stmtOf_hhat y.pk ⟨m, hm⟩, RealizedProgram.Ops.ofFin_of_lt _ hm, map_natCast]
    exact RealizedProgram.castElt_castElt_of_eq (FalconACore.hhatField (program := program)).symm _

end HonestSignature


/-- **The bits of a sample in a field**: `Σ_l 2^l bit_l(c) = c mod 2^16`. -/
theorem sum_bits_field {K : Type*} [Field K] [DecidableEq K] (n : ℕ) :
    ∑ l : Fin 16, (2 : K) ^ (l : ℕ) * ((n / 2 ^ (l : ℕ) % 2 : ℕ) : K) = ((n % 2 ^ 16 : ℕ) : K) := by
  rw [← Bits.natOfBits_constBit (K := K) (m := 16) n]
  unfold Bits.natOfBits Bits.constBit
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (l : ℕ)) with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    simp

section HonestSignatureField

variable {L : ℕ} {y : Falcon512.PoP.HonestInput L} {val x : program.Valuation interp}
  {c : ∀ k, (program.layout interp).Ch k} {π : (program.layout interp).Pads}

/-- **`signature.equation` (field form) holds** on the honest values at the honest statement:
`s₁ + h s₂ − c = 0` in `F_q^9` (`honestSignature_eq`, `keyF_honest`). -/
theorem sigE_honest (hy : y.Valid) (hx : x = stmtOf y.pk)
    (h : ∀ v ∈ NormValues program, val v = algVal program y v) :
    program.HoldsAt (program.srcEnv interp x val c π)
        (program.predicate N.signatureEquationRealized).body := by
  set e := program.srcEnv interp x val c π
  obtain ⟨_, hpb⟩ := FalconAHonest.sigE_body (program := program)
  rw [hpb]
  refine holdsWith_equal1_of fun i hi => ?_
  have hi' : i < 512 := by
    rw [FalconAHonest.sigE_len (program := program)] at hi; exact hi
  have hrN : RealizedProgram.NamedOp.rows program (.negacyclicConv N.statementHhat (.ntt 10302)) =
      512 := (FalconAAlg.ops_sig (program := program)).2.1
  have hcN : RealizedProgram.NamedOp.cols program (.negacyclicConv N.statementHhat (.ntt 10302)) =
      512 := (FalconAAlg.ops_sig (program := program)).1
  change program.evalE _ 1 (.add (.add (.leaf N.signatureS1) (.apply
      (.negacyclicConv N.statementHhat (.ntt 10302))
      (.leaf N.s2))) (.scale (.const 12288) (.apply (.batched 512 (.fromDigits 16 2))
        (.leaf N.crossingCA)))) i = program.evalE _ 1 (.leaf N.signatureZeros) i
  rw [RealizedProgram.evalE_leaf_of_isConstant _ (FalconAHonest.signatureZeros_const
      (program := program)).1,
    RealizedProgram.constRead_of_valueField (FalconAHonest.signatureZeros_const
    (program := program)).2.1,
    show (program.constEntries N.signatureZeros).getD i 0 = 0 by
      rw [(FalconAHonest.signatureZeros_const (program := program)).2.2,
        List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl,
    RealizedProgram.evalE_add, RealizedProgram.evalE_add, RealizedProgram.evalE_scale_const,
    RealizedProgram.evalE_apply_batched_fromDigits _ _ (by norm_num), RealizedProgram.evalE_apply]
  unfold RealizedProgram.NamedOp.apply
  rw [hrN, hcN, Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi', Nat.zero_mul]
  simp only [Nat.zero_add]
  rw [block_negacyclic e _ hi']
  change rdA e N.signatureS1 i + _ + _ = (interp 1).decode 0
  have hs1 : rdA e N.signatureS1 i = ((Falcon512.EmulatedAlgebraCircuit.Honest.s₁Coeffs
      (P := falcon512) y.pk.h y.samples
      y.signature ⟨i, hi'⟩ : ℕ) : (interp 1).K) := by
    rw [rdA_algVal h s1_mem (by rw [(FalconAAlg.sizes_sig (program := program)).2]; exact hi')]
    erw [hNat_s1, nS1_hIn hi']
  have hkey : RealizedProgram.Ops.toFin 512 (RealizedProgram.Ops.inverseNtt 512 ((10302 : ℕ) : (interp 1).K)
      (fun s => (RealizedProgram.castElt (program.reader e N.statementHhat s) : (interp 1).K))) =
      Rows.keyVec (F := (interp 1).K) y.pk.h := funext (keyF_honest hx)
  have hs2 : RealizedProgram.Ops.toFin 512
      (fun t => program.evalE (program.reader e) 1 (.leaf N.s2) t) =
      fun j : Fin 512 => ((Falcon512.EmulatedAlgebraCircuit.Honest.s₂Coeffs (P := falcon512) y.signature j : ℕ) :
        (interp 1).K) := by
    funext j
    rw [RealizedProgram.Ops.toFin_apply]
    exact rdA_s2 h j.isLt
  have hbits : ∑ l : Fin 16, (interp 1).decode 2 ^ (l : ℕ) *
      program.evalE (program.reader e) 1 (.leaf N.crossingCA) (i * 16 + l) =
      ((y.samples ⟨i, hi'⟩ : ℕ) : (interp 1).K) := by
    rw [← Nat.mod_eq_of_lt (Emulated.samples_lt hy ⟨i, hi'⟩), ← sum_bits_field]
    refine Finset.sum_congr rfl fun l _ => ?_
    change (interp 1).decode 2 ^ (l : ℕ) * rdA e N.crossingCA (i * 16 + l) = _
    rw [rdA_cA h (by omega), decode_A (by norm_num)]
    have e2 : (i * 16 + (l : ℕ)) % 16 = l := by omega
    have e3 : (i * 16 + (l : ℕ)) / 16 = i := by omega
    simp only [e2, e3]
    push_cast
    rfl
  rw [hs1, hkey, hs2, hbits, decode_A (by norm_num), decode_A (by norm_num),
    q_neg_one (FH := FH) (FA := FA)]
  have hsig := Falcon512.NativeAlgebraCircuit.Honest.honestSignature_eq (F := (interp 1).K) y.pk.h y.samples
    y.signature ⟨i, hi'⟩
  rw [hsig]
  push_cast
  ring_nf
  exact neg_add_cancel _

end HonestSignatureField

/-! ## The crossing -/

section HonestCrossing

variable [FalconHHonest program] [FalconHSelHonest program] [FalconHConsts program FH]
  [FalconSelField program FH FA]

variable {L : ℕ} {y : Falcon512.PoP.HonestInput L} {val x : program.Valuation interp}
  {c : ∀ k, (program.layout interp).Ch k} {π : (program.layout interp).Pads}

/-- **The type check of `c_A` holds**: the honest sample bits are bits. -/
theorem cABool_honest (h : ∀ v ∈ NormValues program, val v = algVal program y v) :
    program.HoldsAt (program.srcEnv interp x val c π)
        (program.predicate N.crossingCABoolean).body := by
  obtain ⟨_, hcb⟩ := FalconAHonest.ca_body (program := program)
  rw [RealizedProgram.HoldsAt, hcb]
  refine holdsWith_equal1_of fun j hj => ?_
  have hsz : (program.value N.crossingCA).size = 8192 := FalconAHonest.sizes_H (program := program)
  rw [RealizedProgram.exprLen_mul, RealizedProgram.exprLen_leaf, hsz] at hj
  have key : rdA (program.srcEnv interp x val c π) N.crossingCA j * rdA
      (program.srcEnv interp x val c π) N.crossingCA j =
      rdA (program.srcEnv interp x val c π) N.crossingCA j := by
    rcases rdA_cA_bool h hj with h0 | h1
    · rw [h0, mul_zero]
    · rw [h1, mul_one]
  exact key

/-- **A constant's bit as a field element** is the cast of the bit. -/
theorem constBit_eq_cast {K : Type*} [Field K] (n b : ℕ) :
    Bits.constBit (K := K) n b = ((n / 2 ^ b % 2 : ℕ) : K) := by
  unfold Bits.constBit
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ b) with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

/-- The raw view's bit `j mod 16` of sample `j / 16` (`hNat` at `c_A`). -/
theorem raw_honest (hsel : ∀ v ∈ SelCells program,
      val v = selVal program FH FA y v) {j : ℕ} (hj : j < 8192) :
    program.evalE (program.reader (program.srcEnv interp x val c π)) 0 (.leaf N.selectRaw) j =
      ((hNat program y N.crossingCA j : ℕ) : (interp 0).K) := by
  have := congrFun (selWord_honest (x := x) (c := c) (π := π) hsel ⟨j / 16, by omega⟩)
    ⟨j % 16, by omega⟩
  simp only [selWord, RealizedProgram.SelectShape.word, RealizedProgram.wordAt] at this
  rw [show (j / 16) * 16 + j % 16 = j by omega] at this
  have hsf := selField (program := program)
  revert this
  generalize RealizedProgram.SelectShape.field program N.selShape = f at hsf ⊢
  subst hsf
  intro this
  refine this.trans ?_
  rw [constBit_eq_cast, hNat_cA]
  simp only [hj, ↓reduceDIte]
  rfl

theorem hNat_cA_lt (j : ℕ) : hNat program y N.crossingCA j < 2 := by
  rw [hNat_cA]
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · norm_num

/-- **`mac.equal` holds at the source environment** on the honest values: the raw view and `c_A`
are the same sample bits. -/
theorem cross_honest (hsel : ∀ v ∈ SelCells program,
      val v = selVal program FH FA y v)
    (h : ∀ v ∈ NormValues program, val v = algVal program y v) :
    program.HoldsAt (program.srcEnv interp x val c π) (program.predicate N.macEqual).body := by
  obtain ⟨_, _, hmb, hwid⟩ := FalconAHonest.mac_body (program := program)
  rw [RealizedProgram.HoldsAt, hmb]
  have hsz : program.exprLen (.leaf N.selectRaw) = 8192 := by
    rw [RealizedProgram.exprLen_leaf]; exact (FalconACore.raw_facts (program := program)).2.1
  have hfRaw' : program.valueField N.selectRaw = 0 := (FalconAHonest.cross_fields
      (program := program)).1
  have hfRaw : program.valueField N.selectRaw = program.domainField 0 :=
    hfRaw'.trans (FalconHBase.domainField0 (program := program)).symm
  have hfCA : program.valueField N.crossingCA = program.domainField 1 :=
    (FalconAHonest.cross_fields (program := program)).2.trans
      (FalconACore.domainField1 (program := program)).symm
  have hbit : ∀ j < 8192, (interp (program.domainField 0)).toNat
      (program.evalWith (program.reader (program.srcEnv interp x val c π)) 0
          (.leaf N.selectRaw) j) =
      hNat program y N.crossingCA j := by
    intro j hj
    have h1 : (interp (program.domainField 0)).toNat
        (program.evalWith (program.reader (program.srcEnv interp x val c π)) 0
            (.leaf N.selectRaw) j) =
        (interp (program.valueField N.selectRaw)).toNat (program.reader
            (program.srcEnv interp x val c π) N.selectRaw j) := by
      unfold RealizedProgram.evalWith
      rw [RealizedProgram.evalE_leaf]
      exact RealizedProgram.toNat_castElt_of_eq hfRaw _
    have h2 : (interp 0).toNat
        (program.evalE (program.reader (program.srcEnv interp x val c π)) 0 (.leaf N.selectRaw) j) =
        (interp (program.valueField N.selectRaw)).toNat (program.reader
            (program.srcEnv interp x val c π) N.selectRaw j) := by
      rw [RealizedProgram.evalE_leaf]
      exact RealizedProgram.toNat_castElt_of_eq hfRaw' _
    rw [h1, ← h2, raw_honest hsel hj]
    rcases (show hNat program y N.crossingCA j = 0 ∨ hNat program y N.crossingCA j = 1 by
        have := hNat_cA_lt (program := program) (y := y) j; omega)
      with h0 | h0 <;> rw [h0]
    · rw [Nat.cast_zero]
      exact HField.toNat_zero (FH := FH)
    · rw [Nat.cast_one]
      exact HField.toNat_one (FH := FH)
  have hbitA : ∀ j < 8192, (interp (program.domainField 1)).toNat
      (program.evalWith (program.reader (program.srcEnv interp x val c π)) 1
          (.leaf N.crossingCA) j) =
      hNat program y N.crossingCA j := by
    intro j hj
    have h1 : (interp (program.domainField 1)).toNat
        (program.evalWith (program.reader (program.srcEnv interp x val c π)) 1
            (.leaf N.crossingCA) j) =
        (interp 1).toNat (rdA (program.srcEnv interp x val c π) N.crossingCA j) := by
      unfold rdA RealizedProgram.evalWith
      rw [RealizedProgram.evalE_leaf, RealizedProgram.evalE_leaf,
          RealizedProgram.toNat_castElt_of_eq hfCA,
        RealizedProgram.toNat_castElt_of_eq (FalconAHonest.cross_fields (program := program)).2]
    rw [h1, rdA_algVal h cA_mem (by
      have : (program.value N.crossingCA).size = 8192 := FalconAHonest.sizes_H (program := program)
      rw [this]; exact hj)]
    exact AField.toNat_natCast
        (FA := FA) (by have := hNat_cA_lt (program := program) (y := y) j; omega)
  simp only [RealizedProgram.HoldsWith]
  rw [hsz]
  refine ⟨fun j hj => ?_, fun _ j hj => ?_⟩
  · rw [hbitA j hj]
    exact lt_of_lt_of_le (hNat_cA_lt (program := program) j)
      ((Nat.pow_le_pow_right (by norm_num) hwid).trans_eq' (by norm_num))
  · rw [hbit j hj, hbitA j hj]

end HonestCrossing

end GordieHowe.Falcon512.Native
