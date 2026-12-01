-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Native.ROMParams.Certified
public import GordieHoweCerts.Applications.MLDSA44.Frontend.Basic
public import GordieHowe.Language.Library.Eval
public import GordieHoweCerts.Generated.MLDSA44.Native.ROMParams.ShapeFacts

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Native.ROMParams`, the crossing

The crossing's obligation of the frontend (`GordieHowe.MLDSA44.CrossSound`, `crossSound`):
`mac.equal` is `cross(H, x, A, y)` of width `1` with `x` the shared expression
`mac.equal.shape.left` (H's `w1` bits at coordinates below `6144`, then H's decoded support and
sign of each coefficient alternately) and `y` the shared expression `mac.equal.shape.right` (A's
`hint.w1` bits, then A's challenge bits `challenge.c`), read at the program's names
(`MldsaNNames`). The compiler's contract (`GordieHowe.RealizedProgram.HoldsWith`) gives the
readings' equality where every reading of `x` is below `2`: the `w1` part is a bit view, the support
and sign are bits by hypothesis (SampleInBall's soundness).
-/

namespace GordieHowe.MLDSA44

open GordieHowe.Bits

/-- **The program facts of domain `H` the crossing's operands read** (`MldsaHBaseCore` and), at the
program's names: the crossing's `x` (`mac.equal.shape.left`: H's `w1`, then the decoded support
and sign, through its index map) and the decoded sign's alias, their lengths and ordering, the bit
view `w1`, and the index map's entries. Each program instantiates it from its generated facts. -/
class MldsaHCross (program : RealizedProgram) [N : MldsaNNames program] : Prop
    extends MldsaHBaseCore program where
  /-- The shared expressions read only earlier ones. -/
  refsOrdered : program.RefsOrdered
  /-- `mac.equal.shape.left` exists. -/
  macEqualLeft_lt : (N.macEqualLeft : ℕ) < program.exprs.length
  /-- The decoded sign's alias exists. -/
  decodedSignAlias_lt : (N.decodedSignAlias : ℕ) < program.exprs.length
  /-- `mac.equal.shape.left`, the crossing's `x`: H's `w1`, the decoded support and sign. -/
  macEqualLeft_eq : program.expr N.macEqualLeft =
    .reindex N.macEqualLeftIdx (RealizedProgram.concatR (.leaf N.w1) [.ref N.decodedSupport, .ref
        N.decodedSignAlias])
  /-- The decoded sign's alias reads the decoded sign. -/
  decodedSignAlias_eq : program.expr N.decodedSignAlias = .ref N.decodedSign
  /-- The length of `w1`. -/
  w1_len : program.exprLen (.leaf N.w1) = 6144
  /-- The length of the decoded support. -/
  decodedSupport_len : program.exprLen (.ref N.decodedSupport) = 256
  /-- The length of the decoded sign's alias. -/
  decodedSignAlias_len : program.exprLen (.ref N.decodedSignAlias) = 256
  /-- `w1` is a bit view. -/
  w1_bitView : program.isBitView N.w1 = true
  /-- Domain `H` is field `1`. -/
  domainH_field : program.domainField N.domainH = 1
  /-- `x`'s index map is the identity below `6144` (`w1`). -/
  macEqualLeftIdx_lo : ∀ t < 6144, N.macEqualLeftIdx.entry t = t
  /-- `x`'s index map at `6144 + 2 k` reads the support of coefficient `k`. -/
  macEqualLeftIdx_even : ∀ k < 256, N.macEqualLeftIdx.entry (6144 + 2 * k) = 6144 + k
  /-- `x`'s index map at `6144 + 2 k + 1` reads the sign of coefficient `k`. -/
  macEqualLeftIdx_odd : ∀ k < 256, N.macEqualLeftIdx.entry (6144 + (2 * k + 1)) = 6400 + k

/-! ## The native program at the ROM parameters -/

section ROM

open Generated.MLDSA44.Native.ROMParams Program
open Native.ROMParams Generated.MLDSA44.Native.ROMParams.Names

/-- The program's shared expressions read only earlier ones. -/
theorem refsOrdered : program.RefsOrdered :=
  Generated.MLDSA44.Native.ROMParams.conditions.wellFormed.refsOrdered

theorem macEqualLeftIdx_lo' : ∀ a < 96, ∀ b < 64,
    Generated.MLDSA44.Native.ROMParams.Names.names.macEqualLeftIdx.entry (64 * a + b) = 64 * a + b
        := by decide +kernel

theorem macEqualLeftIdx_lo : ∀ t < 6144,
    Generated.MLDSA44.Native.ROMParams.Names.names.macEqualLeftIdx.entry t = t :=
  fun t ht => by
    have h := macEqualLeftIdx_lo' (t / 64) (by omega) (t % 64) (by omega)
    rwa [Nat.div_add_mod] at h

theorem macEqualLeftIdx_even : ∀ k < 256,
    Generated.MLDSA44.Native.ROMParams.Names.names.macEqualLeftIdx.entry (6144 + 2 * k) = 6144 + k
        := by decide +kernel

theorem macEqualLeftIdx_odd : ∀ k < 256,
    Generated.MLDSA44.Native.ROMParams.Names.names.macEqualLeftIdx.entry (6144 + (2 * k + 1)) = 6400
        + k := by decide +kernel

theorem macEqualLeft_eq : program.expr Generated.MLDSA44.Native.ROMParams.Names.names.macEqualLeft =
    .reindex Generated.MLDSA44.Native.ROMParams.Names.names.macEqualLeftIdx (RealizedProgram.concatR
        (.leaf Generated.MLDSA44.Native.ROMParams.Names.names.w1)
      [.ref Generated.MLDSA44.Native.ROMParams.Names.names.decodedSupport, .ref
          Generated.MLDSA44.Native.ROMParams.Names.names.decodedSignAlias]) :=
  ShapeFacts.expr_mac_2eequal_2eshape_2eleft_eq

theorem decodedSignAlias_eq : program.expr
    Generated.MLDSA44.Native.ROMParams.Names.names.decodedSignAlias =
    .ref Generated.MLDSA44.Native.ROMParams.Names.names.decodedSign :=
  ShapeFacts.expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_eq

/-- The native program at the ROM parameters has the crossing's facts of domain `H`. -/
instance : MldsaHCross program where
  refsOrdered := refsOrdered
  macEqualLeft_lt := by shape_decide
  decodedSignAlias_lt := by shape_decide
  macEqualLeft_eq := macEqualLeft_eq
  decodedSignAlias_eq := decodedSignAlias_eq
  w1_len := by shape_decide
  decodedSupport_len := by
    rw [RealizedProgram.exprLen_ref refsOrdered (by shape_decide), decodedSupport_val,
      ShapeFacts.expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2efirst_eq]
    shape_decide
  decodedSignAlias_len := by
    rw [RealizedProgram.exprLen_ref refsOrdered (by shape_decide), decodedSignAlias_eq,
      RealizedProgram.exprLen_ref refsOrdered (by shape_decide), decodedSign_val,
      ShapeFacts.expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2eshared_eq]
    shape_decide
  w1_bitView := by shape_decide
  domainH_field := Generated.MLDSA44.Native.ROMParams.conditions.fieldTable.domainField_eq
      names.domainH (by decide)
  macEqualLeftIdx_lo := macEqualLeftIdx_lo
  macEqualLeftIdx_even := macEqualLeftIdx_even
  macEqualLeftIdx_odd := macEqualLeftIdx_odd

end ROM

section H

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHCross program] {F0 FH :
    RealizedProgram.FieldInterp} [HField FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

/-! ## The two operands' coordinates -/

section Operands

variable (e : program.Env interp)

/-- **`x` below `6144`** is H's `w1` bit. -/
theorem x_lo {t : ℕ} (ht : t < 6144) :
    program.evalE (program.reader e) 1 (.ref N.macEqualLeft) t =
      program.evalE (program.reader e) 1 (.leaf N.w1) t := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ MldsaHCross.macEqualLeft_lt,
    MldsaHCross.macEqualLeft_eq,
    RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 0) (k := t) (by simp)
      (by simp [MldsaHCross.w1_len, ht])
      (by simp [MldsaHCross.macEqualLeftIdx_lo t ht, RealizedProgram.partBase])]
  rfl

/-- **`x` at `6144 + 2 k`** is H's decoded support of coefficient `k`. -/
theorem x_even {k : ℕ} (hk : k < 256) :
    program.evalE (program.reader e) 1 (.ref N.macEqualLeft) (6144 + 2 * k) =
      program.evalE (program.reader e) 1 (.ref N.decodedSupport) k := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ MldsaHCross.macEqualLeft_lt,
    MldsaHCross.macEqualLeft_eq,
    RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 1) (k := k) (by simp)
      (by simp [MldsaHCross.decodedSupport_len, hk])
      (by
          simp [MldsaHCross.macEqualLeftIdx_even k hk, RealizedProgram.partBase,
            MldsaHCross.w1_len])]
  rfl

/-- **`x` at `6144 + 2 k + 1`** is H's decoded sign of coefficient `k`. -/
theorem x_odd {k : ℕ} (hk : k < 256) :
    program.evalE (program.reader e) 1 (.ref N.macEqualLeft) (6144 + (2 * k + 1)) =
      program.evalE (program.reader e) 1 (.ref N.decodedSign) k := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ MldsaHCross.macEqualLeft_lt,
    MldsaHCross.macEqualLeft_eq,
    RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 2) (k := k) (by simp)
      (by simp [MldsaHCross.decodedSignAlias_len, hk])
      (by simp [MldsaHCross.macEqualLeftIdx_odd k hk, RealizedProgram.partBase, MldsaHCross.w1_len,
        MldsaHCross.decodedSupport_len] <;> omega)]
  change program.evalE (program.reader e) 1 (.ref N.decodedSignAlias) k = _
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ MldsaHCross.decodedSignAlias_lt,
    MldsaHCross.decodedSignAlias_eq]

end Operands

/-! ## The crossing -/

/-- **H's `w1` bits are bits** (a bit view). -/
theorem w1H_bool (e : program.Env interp) (t : ℕ) :
    program.evalE (program.reader e) 1 (.leaf N.w1) t = 0 ∨
      program.evalE (program.reader e) 1 (.leaf N.w1) t = 1 :=
  RealizedProgram.evalE_leaf_bool_of_isBitView e MldsaHCross.w1_bitView 1 t

/-- An element of domain `H`'s field that is a bit is read below `2`. -/
theorem toNat_lt_two_of_gf128_bool {x : (interp 1).K} (h : x = 0 ∨ x = 1) :
    (interp 1).toNat x < 2 := by
  rcases h with rfl | rfl
  · exact (HField.toNat_zero (FH := FH)).symm ▸ Nat.two_pos
  · exact (HField.toNat_one (FH := FH)).symm ▸ Nat.one_lt_two

end H

/-- **The program facts of the crossing's A operand** (`MldsaABase`, `MldsaHCross` and), at the
program's names: `mac.equal.shape.right` (A's operand: `hint.w1`, then `challenge.c`, through its
index map, the identity), its pieces' lengths, and `mac.equal` a source predicate crossing
`mac.equal.shape.left` of domain `H` and `mac.equal.shape.right` of domain `A`. Each program
instantiates it from its generated facts. -/
class MldsaACross (program : RealizedProgram) [N : MldsaNNames program] : Prop
    extends MldsaABase program, MldsaHCross program where
  /-- `mac.equal.shape.right` exists. -/
  macEqualRight_lt : (N.macEqualRight : ℕ) < program.exprs.length
  /-- `mac.equal.shape.right`, the crossing's `y`. -/
  macEqualRight_eq : program.expr N.macEqualRight =
    .reindex N.macEqualRightIdx (RealizedProgram.concatR (.leaf N.hintW1) [.leaf N.challengeC])
  /-- `y`'s index map is the identity on its `6656` coordinates. -/
  macEqualRightIdx_entry : ∀ t < 6656, N.macEqualRightIdx.entry t = t
  /-- The length of `hint.w1`. -/
  hintW1_len : program.exprLen (.leaf N.hintW1) = 6144
  /-- The length of `challenge.c`. -/
  challengeC_len : program.exprLen (.leaf N.challengeC) = 512
  /-- The length of `mac.equal.shape.left`. -/
  macEqualLeft_len : program.exprLen (.ref N.macEqualLeft) = 6656
  /-- Domain `A` is field `0`. -/
  domainA_field : program.domainField N.domainA = 0
  /-- `mac.equal` is a source predicate. -/
  macEqual_src : (N.macEqual : ℕ) < program.predicates.length ∧
    program.inSource (program.predicate N.macEqual) = true
  /-- `mac.equal` crosses `mac.equal.shape.left` of domain `H` and `mac.equal.shape.right` of
  domain `A`. -/
  cross : ∃ c, (program.predicate N.macEqual).body =
      .cross ⟨N.domainH, (.ref N.macEqualLeft), N.domainA, (.ref N.macEqualRight), { width := 1 },
          c⟩

section ROM

open Generated.MLDSA44.Native.ROMParams Program
open Native.ROMParams Generated.MLDSA44.Native.ROMParams.Names

/-- The native program at the ROM parameters has the crossing's facts. -/
instance : MldsaACross program where
  macEqualRight_lt := by shape_decide
  macEqualRight_eq := ShapeFacts.expr_mac_2eequal_2eshape_2eright_eq
  macEqualRightIdx_entry _ ht := RealizedProgram.IndexMap.entry_ofSegs_run_id ht
  hintW1_len := by shape_decide
  challengeC_len := by shape_decide
  macEqualLeft_len := by
    rw [RealizedProgram.exprLen_ref refsOrdered (by shape_decide), macEqualLeft_eq]
    shape_decide
  domainA_field := Generated.MLDSA44.Native.ROMParams.conditions.fieldTable.domainField_eq
      names.domainA (by decide)
  macEqual_src := by shape_decide
  cross := ⟨_, ShapeFacts.predicate_mac_2eequal_body⟩

end ROM

section A

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaACross program] {F0 FH :
    RealizedProgram.FieldInterp} [QField F0]
  [HField FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

section OperandsA

variable (e : program.Env interp)

/-- **`y` below `6144`** is A's `hint.w1` bit. -/
theorem y_lo {t : ℕ} (ht : t < 6144) :
    program.evalE (program.reader e) 0 (.ref N.macEqualRight) t =
      program.evalE (program.reader e) 0 (.leaf N.hintW1) t := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ MldsaACross.macEqualRight_lt,
    MldsaACross.macEqualRight_eq,
    RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 0) (k := t) (by simp)
      (by simp [MldsaACross.hintW1_len, ht])
      (by simp [MldsaACross.macEqualRightIdx_entry t (by omega), RealizedProgram.partBase])]
  rfl

/-- **`y` at `6144 + i`** is A's challenge bit `i`. -/
theorem y_hi {i : ℕ} (hi : i < 512) :
    program.evalE (program.reader e) 0 (.ref N.macEqualRight) (6144 + i) =
      program.evalE (program.reader e) 0 (.leaf N.challengeC) i := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ MldsaACross.macEqualRight_lt,
    MldsaACross.macEqualRight_eq,
    RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 1) (k := i) (by simp)
      (by simp [MldsaACross.challengeC_len, hi])
      (by simp [MldsaACross.macEqualRightIdx_entry (6144 + i) (by omega), RealizedProgram.partBase,
        MldsaACross.hintW1_len])]
  rfl

end OperandsA

/-- **`mac.equal` gives the crossing** wherever the source program holds and H's decoded support
and sign are bits: the compiler's contract (`RealizedProgram.HoldsWith` of a cross-field `equal`) at its
premise, every reading of `x` below `2`. -/
theorem crossSound : CrossSound (program := program) (F0 := F0) (FH := FH) := by
  intro e hs hsup hsgn
  have hmac : program.HoldsAt e (program.predicate N.macEqual).body :=
    hs.preds _ (RealizedProgram.predicate_mem MldsaACross.macEqual_src.1) MldsaACross.macEqual_src.2
  obtain ⟨c, hc⟩ := MldsaACross.cross (program := program)
  rw [hc] at hmac
  obtain ⟨-, hxy⟩ := hmac
  change (∀ i < program.exprLen (.ref N.macEqualLeft),
      (interp (program.domainField N.domainH)).toNat (program.evalE (program.reader e)
        (program.domainField N.domainH) (.ref N.macEqualLeft) i) < 2) → ∀ i < program.exprLen (.ref
            N.macEqualLeft),
      (interp (program.domainField N.domainH)).toNat (program.evalE (program.reader e)
        (program.domainField N.domainH) (.ref N.macEqualLeft) i) =
      (interp (program.domainField N.domainA)).toNat (program.evalE (program.reader e)
        (program.domainField N.domainA) (.ref N.macEqualRight) i) at hxy
  rw [MldsaHCross.domainH_field, MldsaACross.domainA_field, MldsaACross.macEqualLeft_len] at hxy
  have hpre : ∀ i < 6656, (interp 1).toNat (program.evalE (program.reader e) 1 (.ref N.macEqualLeft)
      i) < 2 := by
    intro i hi
    by_cases hlo : i < 6144
    · rw [x_lo e hlo]
      exact toNat_lt_two_of_gf128_bool (w1H_bool e i)
    · obtain ⟨k, hk, rfl | rfl⟩ : ∃ k < 256, i = 6144 + 2 * k ∨ i = 6144 + (2 * k + 1) :=
        ⟨(i - 6144) / 2, by omega, by omega⟩
      · rw [x_even e hk]
        exact hsup ⟨k, hk⟩
      · rw [x_odd e hk]
        exact hsgn ⟨k, hk⟩
  have heq := hxy hpre
  refine ⟨fun t => ?_, fun k => ?_, fun k => ?_⟩
  · have h := heq t (by have := t.isLt; omega)
    rw [x_lo e t.isLt, y_lo e t.isLt] at h
    exact h.symm
  · have hk : (k : ℕ) < 256 := k.isLt
    have h := heq (6144 + 2 * k) (by omega)
    rw [x_even e hk, show 6144 + 2 * (k : ℕ) = 6144 + (2 * k + 0) from rfl,
      y_hi e (by omega)] at h
    exact h.symm
  · have hk : (k : ℕ) < 256 := k.isLt
    have h := heq (6144 + (2 * k + 1)) (by omega)
    rw [x_odd e hk, y_hi e (by omega)] at h
    exact h.symm

end A

end GordieHowe.MLDSA44
