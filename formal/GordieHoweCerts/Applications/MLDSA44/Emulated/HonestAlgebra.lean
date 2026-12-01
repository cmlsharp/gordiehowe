-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.Frontend.Algebra
public import GordieHoweCerts.Applications.MLDSA44.Honest.A

@[expose] public section

/-!
# GordieHowe: domain `A`'s predicates of an emulated ML-DSA program, conversely

The converse of the emulated frontend's algebra (`GordieHoweCerts/Applications/MLDSA44/Emulated/Frontend/Algebra.lean`) for the honest prover:
each source predicate of domain `A` of an emulated ML-DSA program (`MldsaEAlgebra`) holds where its
readings have the properties the honest values have, stated on the readings alone: the type checks
where the values read bits (`boolA_of`), the ranges where the records read naturals below the bounds
(`signatureWRange_of`, `normZ_of`, `hintOffsetRange_of`, `hintSlackRange_of`, `hintWeight_of`),
UseHint's three rows where the
output bits are bits and UseHint holds with the wrap (`hintW1Bound_of`, `hintDecompose_of`,
`hintInterval_of`), and the signature relation where the readings are the key's and the honest
naturals' and they satisfy the congruence (`signatureRelationSource_of`).
-/

namespace GordieHowe.MLDSA44.Emulated

open Generated.MLDSA44.Emulated.ROMParams.Program
open GordieHowe.Bits

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [N : MldsaENames program] [MldsaEAlgebra program] {F0 FH :
    RealizedProgram.FieldInterp} [RealizedProgram.PrimeCastField F0 pGold]
  [HField FH]

set_option hygiene false in
local notation "nat" => MldsaEmbed.nat program

variable [MldsaHHash nat] [MldsaHSample nat] [MldsaHConsts nat FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

variable (e : program.Env interp)

/-! ## The type checks and the ranges -/

/-- **A type check of `A` holds** where its value reads bits. -/
theorem boolA_of {p v : ℕ} (hc : (program.predicate p).body.boolCheck? = some ⟨N.domainA, v⟩)
    (h : ∀ i < (program.value v).size, rdA e v i = 0 ∨ rdA e v i = 1) :
    program.HoldsWith (program.reader e) (program.predicate p).body := by
  refine RealizedProgram.holdsWith_of_boolCheck hc fun i hi => ?_
  have h0 := (lensA (program := program)).2.2.2.2.2.2.2.2
  change program.evalE _ (program.domainField N.domainA) _ i = 0 ∨
    program.evalE _ (program.domainField N.domainA) _ i = 1
  rw [h0]
  exact h i hi

/-- **A range membership of one record holds** where the record reads a natural below the
bound (the converse of `natBelow_of_mem`). -/
theorem mem_of_natBelow {rd : program.Valuation interp} {n : ℕ} {r : RealizedProgram.Expr} {real : RealizedProgram.InRealization}
    (h : ∀ i < program.exprLen r, ∃ k < n, program.evalE rd 0 r i = k) :
    program.HoldsWith rd (.mem N.domainA [r] (.range n) real) := by
  intro i hi r' hr'
  simp only [List.mem_singleton] at hr'
  subst hr'
  have h0 := MldsaEAlgebra.domainA_field (program := program)
  change ∃ k < n, program.evalE rd (program.domainField N.domainA) r' i = k
  rw [h0]
  exact h i hi

/-- **`signature.w` holds** where `w'` is a natural below `2^24`. -/
theorem signatureWRange_of (h : ∀ i < 1024, ∃ k : ℕ, k < 16777216 ∧ rdA e N.signatureW i = k) :
    program.HoldsWith (program.reader e) (program.predicate N.signatureWRange).body := by
  obtain ⟨_, hb⟩ := signatureWRange_body (program := program)
  rw [hb]
  refine mem_of_natBelow fun i hi => ?_
  rw [RealizedProgram.exprLen_leaf, (lensA (program := program)).2.2.2.1] at hi
  exact h i hi

/-- **`norm.z` holds** where `z + 130993` is a natural below `261987`. -/
theorem normZ_of (h : ∀ i < 1024, ∃ k : ℕ, k < 261987 ∧
      rdA e N.z i + ((130993 : ℕ) : (interp 0).K) = k) :
    program.HoldsWith (program.reader e) (program.predicate N.normZ).body := by
  obtain ⟨_, hb⟩ := normZ_body (program := program)
  rw [hb]
  refine mem_of_natBelow fun i hi => ?_
  rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_leaf, (lensA (program := program)).1] at hi
  obtain ⟨k, hk, hkv⟩ := h i hi
  refine ⟨k, hk, ?_⟩
  rw [RealizedProgram.evalE_add]
  change rdA e N.z i + rdA e N.normZOffset i = _
  rw [rdA_normZOffset e hi]
  exact hkv

/-- **`hint.offset` holds** where the offset is a natural below the layout's bound. -/
theorem hintOffsetRange_of
    (h : ∀ i < 1024, ∃ k : ℕ, k < (MldsaEAlgebra.layout program).offsetBound ∧ rdA e N.hintOffset i
        = k) :
    program.HoldsWith (program.reader e) (program.predicate N.hintOffsetRange).body := by
  obtain ⟨_, hb⟩ := hintOffsetRange_body (program := program)
  rw [hb]
  refine mem_of_natBelow fun i hi => ?_
  rw [RealizedProgram.exprLen_leaf, (lensA (program := program)).2.2.2.2.2.2.1] at hi
  exact h i hi

/-- **`hint.slack` holds** where the slack is a natural below the layout's bound. -/
theorem hintSlackRange_of
    (h : ∀ i < 1024, ∃ k : ℕ, k < (MldsaEAlgebra.layout program).offsetBound ∧ rdA e N.hintSlack i =
        k) :
    program.HoldsWith (program.reader e) (program.predicate N.hintSlackRange).body := by
  obtain ⟨_, hb⟩ := hintSlackRange_body (program := program)
  rw [hb]
  refine mem_of_natBelow fun i hi => ?_
  rw [RealizedProgram.exprLen_leaf, (lensA (program := program)).2.2.2.2.2.2.2.1] at hi
  exact h i hi

/-- **`hint_weight.weight` holds** where the hint's sum is a natural below `81`. -/
theorem hintWeight_of (h : ∃ k : ℕ, k < 81 ∧ ∑ t : Fin 1024, rdA e N.h t = k) :
    program.HoldsWith (program.reader e) (program.predicate N.hintWeight).body := by
  obtain ⟨_, hb⟩ := hintWeight_body (program := program)
  rw [hb]
  refine mem_of_natBelow fun i hi => ?_
  have hlen : program.exprLen (.apply (.sum 1024) (.leaf N.h)) = 1 := by
    simp only [RealizedProgram.exprLen, RealizedProgram.Expr.len, (lensA (program := program)).2.1, RealizedProgram.NamedOp.cols,
      RealizedProgram.NamedOp.rows]
  rw [hlen] at hi
  obtain rfl : i = 0 := by omega
  obtain ⟨k, hk, hkv⟩ := h
  refine ⟨k, hk, ?_⟩
  rw [RealizedProgram.evalE_apply_sum]
  simp only [Nat.zero_mul, Nat.zero_add]
  exact hkv

/-! ## UseHint, conversely -/

/-- **`hint.w1_bound` holds** where every coefficient's output bits are bits at most `M − 1`. -/
theorem hintW1Bound_of (hb : ∀ m < 1024, ∀ t < 6, rdA e N.hintW1 (6 * m + t) = 0 ∨ rdA e N.hintW1 (6
    * m + t) = 1)
    (h : ∀ m < 1024, Bits.leConst (bitsA e m) (UseHint.hiCount mldsa44.γ₂ - 1) = 1) :
    program.HoldsWith (program.reader e) (program.predicate N.hintW1Bound).body := by
  obtain ⟨_, hp0⟩ := hintW1Bound_body (program := program)
  rw [hp0]
  intro m hm
  rw [(lensU (program := program)).1] at hm
  change program.evalE (program.reader e) (program.domainField N.domainA) _ m =
    program.evalE (program.reader e) (program.domainField N.domainA) _ m
  rw [(lensA (program := program)).2.2.2.2.2.2.2.2, RealizedProgram.evalE_logic]
  change _ = rdA e N.constOnes1024 m
  rw [rdA_constOnes1024 e hm]
  simp only [RealizedProgram.LogicOp.eval, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero,
    RealizedProgram.evalE_reindex]
  rw [RealizedProgram.Ops.leqWord, RealizedProgram.Ops.ltWord, RealizedProgram.Ops.ltReduce_congr 6 0 (a' := fun t => Bits.constBit 43 t)
    (b' := fun t => rdA e N.hintW1 (6 * m + t))
    (fun t ht =>
        by
        simp only [Nat.zero_add]; rw [constBitsBroadcastIdx_entry hm ht]; exact rdA_constBits43 e
          ht)
    (fun t _ => by rw [Nat.mul_comm]; rfl), ← RealizedProgram.Ops.ltWord, ← RealizedProgram.Ops.leqWord,
    RealizedProgram.Ops.leqWord_eq_leConst (fun t ht => hb m hm t ht) (by decide)]
  have hM : UseHint.hiCount mldsa44.γ₂ - 1 = 43 := by decide
  rw [← hM]
  exact h m hm

section UseHint

variable {e} (hb : ∀ m < 1024, ∀ t < 6, rdA e N.hintW1 (6 * m + t) = 0 ∨ rdA e N.hintW1 (6 * m + t)
    = 1)
include hb

/-- **The output bits against a constant's bits** (`evalE_eqWord`), at Boolean output bits. -/
theorem evalE_eqWord_of {m : ℕ} (hm : m < 1024) {v c : ℕ} (hc : c < 64)
    (hv : ∀ t < 6, rdA e v t = Bits.constBit c t) :
    program.evalE (program.reader e) 0 (.logic .eq 6 [.leaf N.hintW1, .reindex
        N.constBitsBroadcastIdx (.leaf v)]) m =
      Bits.eqConst (bitsA e m) c := by
  rw [RealizedProgram.evalE_logic]
  simp only [RealizedProgram.LogicOp.eval, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero,
    RealizedProgram.evalE_reindex]
  rw [RealizedProgram.Ops.eqWord, RealizedProgram.Ops.eqReduce_congr 6 0 (a' := fun t => rdA e
      N.hintW1 (6 * m + t))
    (b' := fun t => Bits.constBit c t)
    (fun t _ => by rw [Nat.mul_comm]; rfl)
    (fun t ht =>
        by simp only [Nat.zero_add]; rw [constBitsBroadcastIdx_entry hm ht]; exact hv t ht), ←
        RealizedProgram.Ops.eqWord]
  exact RealizedProgram.Ops.eqWord_eq_eqConst (fun t ht => hb m hm t ht) hc

theorem evalE_useHintIsZero_of {m : ℕ} (hm : m < 1024) :
    program.evalE (program.reader e) 0 (.ref N.useHintIsZero) m = Bits.eqConst (bitsA e m) 0 := by
  rw [RealizedProgram.evalE_ref (refsOrdered (program := program)) _ _
      (refsA (program := program) _ (by simp)), (useHintIsZero_eq (program := program))]
  exact evalE_eqWord_of hb hm (by decide) fun t ht => rdA_constBits0 e ht

theorem evalE_useHintIsTop_of {m : ℕ} (hm : m < 1024) :
    program.evalE (program.reader e) 0 (.ref N.useHintIsTop) m =
      rdA e N.h m * rdA e N.hintNonpositive m * Bits.eqConst (bitsA e m) 43 := by
  rw [RealizedProgram.evalE_ref (refsOrdered (program := program)) _ _
      (refsA (program := program) _ (by simp)), (useHintIsTop_eq (program := program)),
    RealizedProgram.evalE_mul, evalE_useHintHS, evalE_eqWord_of hb hm (by decide) fun t ht =>
        rdA_constBits43 e ht]

theorem evalE_useHintEndpoint_of {m : ℕ} (hm : m < 1024) :
    program.evalE (program.reader e) 0 (.ref N.useHintEndpoint) m =
      UseHint.endpoint (rdA e N.h m) (rdA e N.hintNonpositive m)
        (UseHint.outputFromBits (UseHint.hiCount mldsa44.γ₂) (bitsA e m)) := by
  rw [RealizedProgram.evalE_ref (refsOrdered (program := program)) _ _
      (refsA (program := program) _ (by simp)), (useHintEndpoint_eq (program := program))]
  rw [RealizedProgram.evalE_add, RealizedProgram.evalE_mul, RealizedProgram.evalE_add, RealizedProgram.evalE_scale_const,
    evalE_useHintHS, evalE_useHintIsZero_of hb hm, evalE_useHintIsTop_of hb hm, decode_gold
        (by norm_num), pm1]
  have hM : UseHint.hiCount mldsa44.γ₂ - 1 = 43 := by decide
  simp only [UseHint.endpoint, UseHint.outputFromBits, hM]
  unfold rdA
  ring

theorem evalE_decomposeResidual_of {m : ℕ} (hm : m < 1024) :
    program.evalE (program.reader e) 0 (.ref N.decomposeResidual) m = rdA e N.signatureW m -
      UseHint.relationResult mldsa44.γ₂ (UseHint.hiCount mldsa44.γ₂) (rdA e N.h m) (rdA e
          N.hintNonpositive m)
        (rdA e N.hintOffset m) (UseHint.outputFromBits (UseHint.hiCount mldsa44.γ₂) (bitsA e m)) :=
            by
  rw [RealizedProgram.evalE_ref (refsOrdered (program := program)) _ _ (refsA (program := program) _
      (by simp)),
    (decomposeResidual_eq (program := program))]
  simp (disch := norm_num) only [RealizedProgram.evalE_add, ↓evalE_negA, evalE_scaleA, RealizedProgram.evalE_mul,
    RealizedProgram.evalE_reindex, evalE_outputValue, evalE_useHintHS, evalE_useHintHMinusHS,
        evalE_useHintIsZero_of hb hm,
    evalE_useHintIsTop_of hb hm, evalE_useHintEndpoint_of hb hm, constBroadcastIdx_entry hm]
  have hM' : UseHint.hiCount 95232 = 44 := by decide
  have hγ : mldsa44.γ₂ = 95232 := rfl
  have h3 : rdA e N.constOne 0 = 1 := rdA_constOne e
  simp only [UseHint.relationResult, UseHint.rawHigh, UseHint.lower, UseHint.outputFromBits,
    UseHint.endpoint, hM', hγ, Nat.cast_ofNat]
  unfold rdA at h3 ⊢
  rw [h3]
  push_cast
  ring

/-- **`hint.decompose` holds** where the residual `e = w' − result` has `e (e − q) = 0` at every
coefficient (`UseHint.WrapHolds.wrap`). -/
theorem hintDecompose_of (h : ∀ m < 1024,
      (rdA e N.signatureW m - UseHint.relationResult mldsa44.γ₂ (UseHint.hiCount mldsa44.γ₂) (rdA e
          N.h m)
        (rdA e N.hintNonpositive m) (rdA e N.hintOffset m) (UseHint.outputFromBits (UseHint.hiCount
            mldsa44.γ₂) (bitsA e m))) *
      (rdA e N.signatureW m - UseHint.relationResult mldsa44.γ₂ (UseHint.hiCount mldsa44.γ₂) (rdA e
          N.h m)
        (rdA e N.hintNonpositive m) (rdA e N.hintOffset m) (UseHint.outputFromBits (UseHint.hiCount
            mldsa44.γ₂) (bitsA e m)) -
        ((_root_.MLDSA.modulus : ℕ) : (interp 0).K)) = 0) :
    program.HoldsWith (program.reader e) (program.predicate N.hintDecompose).body := by
  obtain ⟨_, hp1⟩ := hintDecompose_body (program := program)
  rw [hp1]
  intro m hm
  rw [(lensU (program := program)).2.1] at hm
  change program.evalE (program.reader e) (program.domainField N.domainA) _ m =
    program.evalE (program.reader e) (program.domainField N.domainA) _ m
  rw [(lensA (program := program)).2.2.2.2.2.2.2.2]
  simp only [RealizedProgram.evalE_mul, RealizedProgram.evalE_add, RealizedProgram.evalE_reindex,
      constBroadcastIdx_entry hm,
    evalE_decomposeResidual_of hb hm]
  change _ = rdA e N.constZeros1024 m
  rw [rdA_constZeros1024 e m]
  have h4 := rdA_constNegQ e
  have hd := h m hm
  unfold rdA at h4 hd ⊢
  rw [h4]
  linear_combination hd

end UseHint

/-- **The endpoint's integer reading is a bit** at Boolean `h`, `s` and output bits. -/
theorem evalInt_useHintEndpoint_bool (hb : ∀ m < 1024, ∀ t < 6, rdA e N.hintW1 (6 * m + t) = 0 ∨ rdA
    e N.hintW1 (6 * m + t) = 1)
    {m : ℕ} (hm : m < 1024) (hhBool : rdA e N.h m = 0 ∨ rdA e N.h m = 1)
    (hnpBool : rdA e N.hintNonpositive m = 0 ∨ rdA e N.hintNonpositive m = 1) :
    program.evalIntWith (program.reader e) N.domainA (.ref N.useHintEndpoint) m = 0 ∨
      program.evalIntWith (program.reader e) N.domainA (.ref N.useHintEndpoint) m = 1 := by
  rw [RealizedProgram.evalIntWith_ref (k := N.useHintEndpoint) (refsOrdered (program := program)) _
      _
      (refsA (program := program) _ (by simp)),
    (useHintEndpoint_eq (program := program)), RealizedProgram.evalIntWith_add,
        RealizedProgram.evalIntWith_mul,
    RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_scale_const, RealizedProgram.evalIntWith_leaf,
    (lensA (program := program)).2.2.2.2.2.2.2.2, centered_pm1,
    RealizedProgram.evalIntWith_ref (k := N.useHintIsZero) (refsOrdered (program := program)) _ _
      (refsA (program := program) _ (by simp)),
    (useHintIsZero_eq (program := program)),
    RealizedProgram.evalIntWith_ref (k := N.useHintIsTop) (refsOrdered (program := program)) _ _
      (refsA (program := program) _ (by simp)),
    (useHintIsTop_eq (program := program)), RealizedProgram.evalIntWith_mul,
    RealizedProgram.evalIntWith_ref (k := N.useHintHS) (refsOrdered (program := program)) _ _
      (refsA (program := program) _ (by simp)),
    (useHintHS_eq (program := program)), RealizedProgram.evalIntWith_mul,
        RealizedProgram.evalIntWith_leaf,
    RealizedProgram.evalIntWith_leaf]
  have hbit : ∀ {v j : ℕ}, program.isConstant v = false → program.valueField v = 0 →
      (rdA e v j = 0 ∨ rdA e v j = 1) →
      program.intOf (program.reader e) v j = 0 ∨ program.intOf (program.reader e) v j = 1 := by
    intro v j hc hf h
    rcases h with h | h
    · left
      have := intOf_of_natCast hc hf (k := 0) (by decide) (by rw [h]; simp)
      exact_mod_cast this
    · right
      have := intOf_of_natCast hc hf (k := 1) (by decide) (by rw [h]; simp)
      exact_mod_cast this
  have i60 := hbit (valsU (program := program)).1 (valsU (program := program)).2.2.2.2.2.1 hhBool
  have i65 := hbit (valsU (program := program)).2.2.1 (valsU (program := program)).2.2.2.2.2.2.2.1
      hnpBool
  have hW : ∀ {v : ℕ}, (∀ t < 6, program.intOf (program.reader e) v t = 0 ∨
      program.intOf (program.reader e) v t = 1) →
      program.evalIntWith (program.reader e) N.domainA
        (.logic .eq 6 [.leaf N.hintW1, .reindex N.constBitsBroadcastIdx (.leaf v)]) m = 0 ∨
      program.evalIntWith (program.reader e) N.domainA
        (.logic .eq 6 [.leaf N.hintW1, .reindex N.constBitsBroadcastIdx (.leaf v)]) m = 1 := by
    intro v hv
    rw [RealizedProgram.evalIntWith_logic]
    simp only [RealizedProgram.LogicOp.eval, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero,
      RealizedProgram.evalIntWith_reindex, RealizedProgram.evalIntWith_leaf]
    refine RealizedProgram.Ops.eqReduce_bool 6 _ (fun t ht => ?_) (fun t ht => ?_)
    · rw [show m * 6 + (0 + t) = 6 * m + t by ring]
      exact hbit (valsU (program := program)).2.1 (valsU (program := program)).2.2.2.2.2.2.1
        (hb m hm t ht)
    · rw [Nat.zero_add, constBitsBroadcastIdx_entry hm ht]
      exact hv t ht
  have h2 : ∀ t < 6, program.intOf (program.reader e) N.constBits0 t = 0 ∨
      program.intOf (program.reader e) N.constBits0 t = 1 := fun t ht => by
    left
    rw [intOf_constA _ (constsU (program := program)).2.2.2.2.1
      (constsU (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by rw [(constsU (program := program)).2.2.2.2.2.1]; interval_cases t <;> decide),
      (constsU (program := program)).2.2.2.2.2.1]
    interval_cases t <;> rfl
  have h0 : ∀ t < 6, program.intOf (program.reader e) N.constBits43 t = 0 ∨
      program.intOf (program.reader e) N.constBits43 t = 1 := fun t ht => by
    rw [intOf_constA _ (constsU (program := program)).1
      (constsU (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (by rw [(constsU (program := program)).2.1]; interval_cases t <;> decide),
      (constsU (program := program)).2.1]
    interval_cases t <;> simp
  rcases hW h2 with w2 | w2 <;> rcases hW h0 with w0 | w0 <;> rw [w2, w0] <;>
    rcases i60 with a | a <;> rcases i65 with b | b <;> rw [a, b] <;> simp

section Interval

variable {e} (hb : ∀ m < 1024, ∀ t < 6, rdA e N.hintW1 (6 * m + t) = 0 ∨ rdA e N.hintW1 (6 * m + t)
    = 1)
  {m : ℕ} (hm : m < 1024) (hhBool : rdA e N.h m = 0 ∨ rdA e N.h m = 1)
  (hnpBool : rdA e N.hintNonpositive m = 0 ∨ rdA e N.hintNonpositive m = 1)

include hhBool hnpBool in
theorem cast_evalIntWith_useHintHS_of :
    ((program.evalIntWith (program.reader e) N.domainA (.ref N.useHintHS) m : ℤ) : (interp 0).K) =
      rdA e N.h m * rdA e N.hintNonpositive m := by
  rw [RealizedProgram.evalIntWith_ref (refsOrdered (program := program)) _ _
      (refsA (program := program) _ (by simp)), (useHintHS_eq (program := program)),
    RealizedProgram.evalIntWith_mul, RealizedProgram.evalIntWith_leaf, RealizedProgram.evalIntWith_leaf, Int.cast_mul,
    cast_intOf_bool (valsU (program := program)).1 (valsU (program := program)).2.2.2.2.2.1 hhBool,
    cast_intOf_bool (valsU (program := program)).2.2.1 (valsU (program := program)).2.2.2.2.2.2.2.1
      hnpBool]

include hb hm in
theorem cast_evalIntWith_eqWord_of {v c : ℕ} (hc : c < 64) (hvc : program.isConstant v = true)
    (hvf : program.valueField v = 0)
    (hv : ∀ t < 6, 2 * (program.constEntries v).getD t 0 < pGold ∧
      (((program.constEntries v).getD t 0 : ℕ) : (interp 0).K) = Bits.constBit c t) :
    ((program.evalIntWith (program.reader e) N.domainA
        (.logic .eq 6 [.leaf N.hintW1, .reindex N.constBitsBroadcastIdx (.leaf v)]) m : ℤ) : (interp
            0).K) =
      Bits.eqConst (bitsA e m) c := by
  rw [RealizedProgram.evalIntWith_logic]
  simp only [RealizedProgram.LogicOp.eval, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero,
    RealizedProgram.evalIntWith_reindex, RealizedProgram.evalIntWith_leaf]
  rw [RealizedProgram.Ops.eqWord, ← eq_intCast (Int.castRingHom (interp 0).K), RealizedProgram.Ops.eqReduce_map,
    RealizedProgram.Ops.eqReduce_congr 6 0 (a' := fun t => rdA e N.hintW1 (6 * m + t))
    (b' := fun t => Bits.constBit c t)
    (fun t ht => by
      simp only [Nat.zero_add, eq_intCast]
      rw [Nat.mul_comm]
      exact cast_intOf_bool (valsU (program := program)).2.1
        (valsU (program := program)).2.2.2.2.2.2.1 (hb m hm t ht))
    (fun t ht => by
      simp only [Nat.zero_add, eq_intCast]
      rw [constBitsBroadcastIdx_entry hm ht, intOf_constA _ hvc hvf (hv t ht).1, Int.cast_natCast]
      exact (hv t ht).2), ← RealizedProgram.Ops.eqWord]
  exact RealizedProgram.Ops.eqWord_eq_eqConst (fun t ht => hb m hm t ht) hc

include hb hm hhBool hnpBool in
theorem cast_evalIntWith_useHintEndpoint_of :
    ((program.evalIntWith (program.reader e) N.domainA (.ref N.useHintEndpoint) m : ℤ) : (interp
        0).K) =
      UseHint.endpoint (rdA e N.h m) (rdA e N.hintNonpositive m)
        (UseHint.outputFromBits (UseHint.hiCount mldsa44.γ₂) (bitsA e m)) := by
  have h2 : ∀ t < 6, 2 * (program.constEntries N.constBits0).getD t 0 < pGold ∧
      (((program.constEntries N.constBits0).getD t 0 : ℕ) : (interp 0).K) = Bits.constBit 0 t := fun
          t ht => by
    rw [(constsU (program := program)).2.2.2.2.2.1]
    interval_cases t <;> simp [Bits.constBit, pGold]
  have h0 : ∀ t < 6, 2 * (program.constEntries N.constBits43).getD t 0 < pGold ∧
      (((program.constEntries N.constBits43).getD t 0 : ℕ) : (interp 0).K) = Bits.constBit 43 t :=
          fun t ht => by
    rw [(constsU (program := program)).2.1]
    interval_cases t <;> simp [Bits.constBit, pGold]
  rw [RealizedProgram.evalIntWith_ref (k := N.useHintEndpoint) (refsOrdered (program := program)) _
      _
      (refsA (program := program) _ (by simp)), (useHintEndpoint_eq (program := program)),
    RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_mul, RealizedProgram.evalIntWith_add,
    RealizedProgram.evalIntWith_scale_const, RealizedProgram.evalIntWith_leaf,
    (lensA (program := program)).2.2.2.2.2.2.2.2, centered_pm1,
    RealizedProgram.evalIntWith_ref (k := N.useHintIsZero) (refsOrdered (program := program)) _ _
      (refsA (program := program) _ (by simp)), (useHintIsZero_eq (program := program)),
    RealizedProgram.evalIntWith_ref (k := N.useHintIsTop) (refsOrdered (program := program)) _ _
      (refsA (program := program) _ (by simp)), (useHintIsTop_eq (program := program)),
    RealizedProgram.evalIntWith_mul]
  push_cast
  rw [cast_evalIntWith_useHintHS_of hhBool hnpBool,
    cast_evalIntWith_eqWord_of hb hm (by decide) (constsU (program := program)).2.2.2.2.1
      (constsU (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2,
    cast_evalIntWith_eqWord_of hb hm (by decide) (constsU (program := program)).1
      (constsU (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0,
    cast_intOf_bool (valsU (program := program)).2.2.1 (valsU (program := program)).2.2.2.2.2.2.2.1
      hnpBool]
  have hM : UseHint.hiCount mldsa44.γ₂ - 1 = 43 := by decide
  simp only [UseHint.endpoint, UseHint.outputFromBits, hM]
  ring

end Interval

/-- **`hint.interval` holds** where, at every coefficient, `h`, `s` and the output are bits, the
offset and the slack are naturals below the layout's bound and the interval row holds in the field
(`UseHint.IntervalEq`; the integer equation follows, no side wrapping). -/
theorem hintInterval_of (hb : ∀ m < 1024, ∀ t < 6, rdA e N.hintW1 (6 * m + t) = 0 ∨ rdA e N.hintW1
    (6 * m + t) = 1)
    (hhBool : ∀ m < 1024, rdA e N.h m = 0 ∨ rdA e N.h m = 1)
    (hnpBool : ∀ m < 1024, rdA e N.hintNonpositive m = 0 ∨ rdA e N.hintNonpositive m = 1)
    (hoff : ∀ m < 1024, ∃ k : ℕ, k < (MldsaEAlgebra.layout program).offsetBound ∧ rdA e N.hintOffset
        m = k)
    (hsl : ∀ m < 1024, ∃ k : ℕ, k < (MldsaEAlgebra.layout program).offsetBound ∧ rdA e N.hintSlack m
        = k)
    (h : ∀ m < 1024, UseHint.IntervalEq mldsa44.γ₂ (rdA e N.h m) (rdA e N.hintNonpositive m) (rdA e
        N.hintOffset m)
      (rdA e N.hintSlack m) (UseHint.outputFromBits (UseHint.hiCount mldsa44.γ₂) (bitsA e m))) :
    program.HoldsWith (program.reader e) (program.predicate N.hintInterval).body := by
  obtain ⟨_, hp2, -⟩ := hintInterval_body (program := program)
  rw [hp2]
  refine (RealizedProgram.holdsWith_mod_iff (q := 0)).2 ?_
  intro m hm
  rw [(lensU (program := program)).2.2] at hm
  obtain ⟨ko, hko, hov⟩ := hoff m hm
  obtain ⟨ks, hks, hsv⟩ := hsl m hm
  have hB := MldsaEAlgebra.offsetBound_lt (program := program)
  have hE := evalInt_useHintEndpoint_bool e hb hm (hhBool m hm) (hnpBool m hm)
  have hcast := cast_evalIntWith_useHintEndpoint_of hb hm (hhBool m hm) (hnpBool m hm)
  have hiv := h m hm
  unfold UseHint.IntervalEq at hiv
  rw [← hcast, hov, hsv] at hiv
  rw [Nat.cast_zero, zero_dvd_iff, sub_eq_zero, RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_add,
    RealizedProgram.evalIntWith_leaf, RealizedProgram.evalIntWith_leaf, RealizedProgram.evalIntWith_reindex,
    RealizedProgram.evalIntWith_leaf, constBroadcastIdx_entry hm,
    intOf_constA _ (constsU (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.1
      (constsU (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (by rw [(constsU (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide),
    (constsU (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    intOf_of_natCast (valsU (program := program)).2.2.2.1
      (valsU (program := program)).2.2.2.2.2.2.2.2.1 (by unfold pGold at hB ⊢; omega) hov,
    intOf_of_natCast (valsU (program := program)).2.2.2.2.1
      (valsU (program := program)).2.2.2.2.2.2.2.2.2 (by unfold pGold at hB ⊢; omega) hsv]
  simp only [List.getD_cons_zero]
  have hγ : mldsa44.γ₂ - 1 = 95231 := rfl
  rw [hγ] at hiv
  rcases hE with hE | hE <;> rw [hE] at hiv ⊢
  · have hc : ((ko + ks : ℕ) : (interp 0).K) = ((95231 : ℕ) : (interp 0).K) := by
      push_cast at hiv ⊢
      linear_combination hiv
    rw [CharP.natCast_eq_natCast (interp 0).K pGold, Nat.ModEq,
      Nat.mod_eq_of_lt (by unfold pGold at hB ⊢; omega), Nat.mod_eq_of_lt (by unfold pGold at hB ⊢; omega)] at hc
    push_cast
    omega
  · have hc : ((ko + ks : ℕ) : (interp 0).K) = ((95232 : ℕ) : (interp 0).K) := by
      push_cast at hiv ⊢
      linear_combination hiv
    rw [CharP.natCast_eq_natCast (interp 0).K pGold, Nat.ModEq,
      Nat.mod_eq_of_lt (by unfold pGold at hB ⊢; omega), Nat.mod_eq_of_lt (by unfold pGold at hB ⊢; omega)] at hc
    push_cast
    omega

/-! ## The signature relation, conversely -/

/-- **`signature.relation` holds** (its source predicate: `q` divides the sides' integer difference
    at every coefficient) where the statement holds the key's preprocessing, `w'` and `z` read as the
naturals `wv` and the shifted naturals `zv`, and they satisfy the congruence with the challenge's
integer readings (the converse of `congruentE`). -/
theorem signatureRelationSource_of {pk : MLDSA44.PublicKey44} (hk : KeyOf pk e.stmt)
    {wv : Fin Native.Rows.nRows → Fin Native.Rows.deg → ℕ}
    {zv : Fin Native.Rows.nCols → Fin Native.Rows.deg → ℕ}
    (hw : ∀ (i : Fin Native.Rows.nRows) (k : Fin Native.Rows.deg),
      program.intOf (program.reader e) N.signatureW ((i : ℕ) * 256 + k) = wv i k)
    (hz : ∀ (j : Fin Native.Rows.nCols) (m : Fin Native.Rows.deg),
      program.intOf (program.reader e) N.z ((j : ℕ) * 256 + m) = Rows.signedZ zv j m)
    (hc : Rows.Congruent (Rows.aKeyOf pk) (Rows.tKeyOf pk)
      zv wv (fun m => program.evalIntWith (program.reader e) N.domainA (.ref N.challengeSupport) m -
        2 * program.evalIntWith (program.reader e) N.domainA (.ref N.challengeSign) m)) :
    program.HoldsWith (program.reader e) (program.predicate N.signatureRelationSource).body := by
  obtain ⟨_, hb⟩ := signatureRelationSource_body (program := program)
  rw [hb, RealizedProgram.holdsWith_mod_iff]
  intro m hm
  have hlen : program.exprLen (sigL program) = 1024 := MldsaEAlgebra.lenSigL
  change m < program.exprLen (sigL program) at hm
  rw [hlen] at hm
  set i : Fin Native.Rows.nRows := ⟨m / 256, by change m / 256 < 4; omega⟩
  set k : Fin Native.Rows.deg := ⟨m % 256, Nat.mod_lt _ (by norm_num)⟩
  have hmik : m = (i : ℕ) * 256 + k := by simp only [i, k]; omega
  change ((8380417 : ℕ) : ℤ) ∣ program.evalIntWith (program.reader e) N.domainA (sigL program) m -
    program.evalIntWith (program.reader e) N.domainA (sigR program) m
  rw [hmik]
  suffices h0 : ((program.evalIntWith (program.reader e) N.domainA (sigL program) ((i : ℕ) * 256 +
      k) -
      program.evalIntWith (program.reader e) N.domainA (sigR program) ((i : ℕ) * 256 + k) : ℤ) :
        _root_.MLDSA.Coeff) = 0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  rw [Int.cast_sub, cast_sigL hk i k, cast_sigR hk i k]
  show ((program.intOf (program.reader e) N.signatureW ((i : ℕ) * 256 + k) : ℤ) :
      _root_.MLDSA.Coeff) +
        8192 * LatticeCrypto.negacyclicConvCoeff
          (fun m : Fin Native.Rows.deg => (t1Z pk i m : _root_.MLDSA.Coeff))
          (fun m => (program.evalIntWith (program.reader e) N.domainA (.ref N.challengeSupport) m :
              _root_.MLDSA.Coeff)) k -
        16384 * LatticeCrypto.negacyclicConvCoeff
          (fun m : Fin Native.Rows.deg => (t1Z pk i m : _root_.MLDSA.Coeff))
          (fun m => (program.evalIntWith (program.reader e) N.domainA (.ref N.challengeSign) m :
              _root_.MLDSA.Coeff)) k -
      ∑ l : Fin 4, LatticeCrypto.negacyclicConvCoeff
        (fun m : Fin Native.Rows.deg => (aZ pk i l m : _root_.MLDSA.Coeff))
        (fun m => (program.intOf (program.reader e) N.z ((l : ℕ) * 256 + m) : _root_.MLDSA.Coeff)) k
            =
      0
  have h1 := hc i k
  have hW : ((wv i k : ℕ) : _root_.MLDSA.Coeff) =
      ((program.intOf (program.reader e) N.signatureW ((i : ℕ) * 256 + k) : ℤ) : _root_.MLDSA.Coeff)
          := by
    rw [hw i k, Int.cast_natCast]
  have hA : ∀ l : Fin 4, (fun m : Fin Native.Rows.deg =>
      ((Rows.aKeyOf pk i l m : ℕ) : _root_.MLDSA.Coeff)) =
        fun m : Fin Native.Rows.deg => (aZ pk i l m : _root_.MLDSA.Coeff) :=
    fun l => funext fun m => by
      simp only [aZ, dif_pos (show (m : ℕ) < 256 from m.isLt), Int.cast_natCast]
  have hZ : ∀ l : Fin 4, (fun m : Fin Native.Rows.deg =>
      ((Rows.signedZ zv l m : ℤ) : _root_.MLDSA.Coeff)) =
        fun m : Fin Native.Rows.deg =>
          (program.intOf (program.reader e) N.z ((l : ℕ) * 256 + m) : _root_.MLDSA.Coeff) :=
    fun l => funext fun m => by rw [hz l m]
  have hT : (fun m : Fin Native.Rows.deg =>
      ((Rows.tKeyOf pk i m : ℕ) : _root_.MLDSA.Coeff)) =
      fun m : Fin Native.Rows.deg => (8192 : _root_.MLDSA.Coeff) * (t1Z pk i m : _root_.MLDSA.Coeff) :=
    funext fun m => by
      rw [Emulated.tKeyOf_cast]
      simp only [Emulated.t1Key, t1Z, dif_pos (show (m : ℕ) < 256 from m.isLt),
        Int.cast_natCast, ZMod.natCast_zmod_val]
      norm_num [Native.Params.dBits]
      left
      decide
  have hcc : (fun m : Fin Native.Rows.deg => ((program.evalIntWith (program.reader e) N.domainA
      (.ref N.challengeSupport) m -
      2 * program.evalIntWith (program.reader e) N.domainA (.ref N.challengeSign) m : ℤ) :
          _root_.MLDSA.Coeff)) =
        fun m : Fin Native.Rows.deg =>
          (program.evalIntWith (program.reader e) N.domainA (.ref N.challengeSupport) m :
              _root_.MLDSA.Coeff) -
            2 * (program.evalIntWith (program.reader e) N.domainA (.ref N.challengeSign) m :
                _root_.MLDSA.Coeff) :=
    funext fun m => by push_cast; ring
  have hsum : ∑ l : Fin Native.Rows.nCols, LatticeCrypto.negacyclicConvCoeff
      (fun m : Fin Native.Rows.deg => ((Rows.aKeyOf pk i l m : ℕ) : _root_.MLDSA.Coeff))
      (fun m : Fin Native.Rows.deg =>
        ((Rows.signedZ zv l m : ℤ) : _root_.MLDSA.Coeff)) k =
      ∑ l : Fin 4, LatticeCrypto.negacyclicConvCoeff
        (fun m : Fin Native.Rows.deg => (aZ pk i l m : _root_.MLDSA.Coeff))
        (fun m : Fin Native.Rows.deg =>
          (program.intOf (program.reader e) N.z ((l : ℕ) * 256 + m) : _root_.MLDSA.Coeff)) k :=
    Finset.sum_congr rfl fun l _ => by rw [hA l, hZ l]
  change ((wv i k : ℕ) : _root_.MLDSA.Coeff) = ∑ l : Fin Native.Rows.nCols,
      LatticeCrypto.negacyclicConvCoeff
        (fun m : Fin Native.Rows.deg => ((Rows.aKeyOf pk i l m : ℕ) : _root_.MLDSA.Coeff))
        (fun m : Fin Native.Rows.deg =>
          ((Rows.signedZ zv l m : ℤ) : _root_.MLDSA.Coeff)) k -
      LatticeCrypto.negacyclicConvCoeff
        (fun m : Fin Native.Rows.deg => ((program.evalIntWith (program.reader e) N.domainA (.ref
            N.challengeSupport) m -
          2 * program.evalIntWith (program.reader e) N.domainA (.ref N.challengeSign) m : ℤ) :
              _root_.MLDSA.Coeff))
        (fun m : Fin Native.Rows.deg => ((Rows.tKeyOf pk i m : ℕ) : _root_.MLDSA.Coeff)) k
    at h1
  rw [hW, hT, hcc, DFT.negacyclicConvCoeff_ternary, hsum,
    Falcon512.negacyclicConvCoeff_comm (fun m : Fin Native.Rows.deg =>
      (program.evalIntWith (program.reader e) N.domainA (.ref N.challengeSupport) m :
          _root_.MLDSA.Coeff)),
    Falcon512.negacyclicConvCoeff_comm (fun m : Fin Native.Rows.deg =>
      (program.evalIntWith (program.reader e) N.domainA (.ref N.challengeSign) m :
          _root_.MLDSA.Coeff))] at h1
  linear_combination h1

end GordieHowe.MLDSA44.Emulated
