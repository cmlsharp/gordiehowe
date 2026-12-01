-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.Frontend.Basic
public import GordieHowe.Applications.MLDSA44.Names.Emulated
public import GordieHoweCerts.Applications.MLDSA44.Frontend.Cross

@[expose] public section

/-!
# GordieHowe frontend: an emulated ML-DSA program, the crossing

The crossing's obligation (`GordieHowe.MLDSA44.Emulated.ROMParams.CrossSound`, `crossSound`):
`mac.equal`
is `cross(H, x, A, y)` of width `1` with `x` (`mac.equal.shape.left`) the native program's shared
crossing operand (its `mac.equal.shape.left`) renamed (H's `w1` bits, then H's decoded support and
sign alternately; read through
the renaming, `GordieHowe.RealizedProgram.evalE_rename`, and the native frontend's `x_lo`, `x_even`, `x_odd`) and `y`
(`mac.equal.shape.right`) A's `hint.w1` bits, then A's challenge bits `challenge.c`. The
compiler's contract (`GordieHowe.RealizedProgram.HoldsWith`) gives the readings' equality where every reading of `x`
is below `2`.
-/

namespace GordieHowe.MLDSA44.Emulated

open GordieHowe.Bits

/-- **The program facts of an emulated program's crossing** (`MldsaEMain` and), at the program's
names (`MldsaENames`): `mac.equal.shape.right` (A's operand) and its index map, the shared
expressions' order, the lengths and domains the crossing reads, and `mac.equal` a crossing of the
native crossing operand, renamed to `mac.equal.shape.left`, and `mac.equal.shape.right`. Each
emulated program instantiates it from its generated facts. -/
class MldsaECross (program : RealizedProgram) [N : MldsaENames program] extends MldsaEMain program
    where
  /-- `mac.equal.shape.right` reads `hint.w1`, then `challenge.c`, through its index map. -/
  macEqualRight_eq : program.expr N.macEqualRight =
    .reindex N.macEqualRightIdx (RealizedProgram.concatR (.leaf N.hintW1) [.leaf N.challengeC])
  /-- `mac.equal.shape.right`'s index map is the identity on its `6656` coordinates. -/
  macEqualRightIdx_entry : ∀ t < 6656, N.macEqualRightIdx.entry t = t
  /-- The program's shared expressions read only earlier ones. -/
  refsOrdered : program.RefsOrdered
  /-- The renaming puts the native crossing operand (the native `mac.equal.shape.left`) at
  `mac.equal.shape.left`. -/
  macEqualLeft_ref : (MldsaEmbed.σ program).ref (MldsaEmbed.natNames (program :=
      program)).macEqualLeft =
    N.macEqualLeft
  /-- The lengths and domains the crossing reads. -/
  crossData : program.exprLen (.ref N.macEqualLeft) = 6656 ∧ program.exprLen (.leaf N.hintW1) = 6144
      ∧
    program.exprLen (.leaf N.challengeC) = 512 ∧ program.domainField N.domainH = 1 ∧
    program.domainField N.domainA = 0 ∧ (N.macEqualRight : ℕ) < program.exprs.length ∧
    (N.macEqual : ℕ) < program.predicates.length ∧
    program.inSource (program.predicate N.macEqual) = true ∧
    ((MldsaEmbed.natNames (program := program)).macEqualLeft : ℕ) ∈ MldsaEmbed.R program
  /-- `mac.equal` crosses `mac.equal.shape.left` of domain `H` and `mac.equal.shape.right` of
  domain `A`. -/
  cross : ∃ c, (program.predicate N.macEqual).body =
      .cross ⟨N.domainH, .ref N.macEqualLeft, N.domainA, .ref N.macEqualRight, { width := 1 }, c⟩

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [N : MldsaENames program] [MldsaECross program]
  {F0 FH : RealizedProgram.FieldInterp} [RealizedProgram.PrimeCastField F0 pGold] [HField FH]

set_option hygiene false in
local notation "nat" => MldsaEmbed.nat program

set_option hygiene false in
local notation "σ" => MldsaEmbed.σ program

set_option hygiene false in
local notation "hV" => MldsaEmbed.V program

set_option hygiene false in
local notation "NN" => MldsaEmbed.natNames (program := program)

variable [MldsaHHash nat] [MldsaHSample nat] [MldsaHConsts nat FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

/-! ## The program's data -/

theorem macEqualRight_eq : program.expr N.macEqualRight =
    .reindex N.macEqualRightIdx (RealizedProgram.concatR (.leaf N.hintW1) [.leaf N.challengeC]) :=
  MldsaECross.macEqualRight_eq

/-- The program's shared expressions read only earlier ones. -/
theorem refsOrdered : program.RefsOrdered :=
  MldsaECross.refsOrdered

/-- The lengths and domains the crossing reads. -/
theorem crossData : program.exprLen (.ref N.macEqualLeft) = 6656 ∧
    program.exprLen (.leaf N.hintW1) = 6144 ∧ program.exprLen (.leaf N.challengeC) = 512 ∧
    program.domainField N.domainH = 1 ∧ program.domainField N.domainA = 0 ∧
    (N.macEqualRight : ℕ) < program.exprs.length ∧ (N.macEqual : ℕ) < program.predicates.length ∧
    program.inSource (program.predicate N.macEqual) = true ∧
    ((NN).macEqualLeft : ℕ) ∈ MldsaEmbed.R program :=
  MldsaECross.crossData

/-! ## The two operands' coordinates -/

section Operands

variable (e : program.Env interp)

/-- **`x`** is the native program's crossing operand, read through the renaming. -/
theorem x_eq (i : ℕ) : program.evalE (program.reader e) 1 (.ref N.macEqualLeft) i =
    (nat).evalE ((nat).reader (pull e)) 1 (.ref (NN).macEqualLeft) i := by
  rw [← MldsaECross.macEqualLeft_ref]
  exact congrFun (RealizedProgram.evalE_rename MldsaEmbed.embedding e (e := .ref (NN).macEqualLeft)
      rfl (by simp [RealizedProgram.Expr.directNodes])
    (by simpa [RealizedProgram.Expr.refs] using (crossData (program := program)).2.2.2.2.2.2.2.2)) i

/-- **`y` below `6144`** is A's `hint.w1` bit. -/
theorem y_lo {t : ℕ} (ht : t < 6144) :
    program.evalE (program.reader e) 0 (.ref N.macEqualRight) t =
      program.evalE (program.reader e) 0 (.leaf N.hintW1) t := by
  rw [RealizedProgram.evalE_ref (refsOrdered (program := program)) _ _
      (crossData (program := program)).2.2.2.2.2.1, (macEqualRight_eq (program := program)),
    RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 0) (k := t) (by simp)
      (by simp [(crossData (program := program)).2.1, ht])
      (by simp [MldsaECross.macEqualRightIdx_entry t (by omega), RealizedProgram.partBase])]
  rfl

/-- **`y` at `6144 + i`** is A's challenge bit `i`. -/
theorem y_hi {i : ℕ} (hi : i < 512) :
    program.evalE (program.reader e) 0 (.ref N.macEqualRight) (6144 + i) =
      program.evalE (program.reader e) 0 (.leaf N.challengeC) i := by
  rw [RealizedProgram.evalE_ref (refsOrdered (program := program)) _ _
      (crossData (program := program)).2.2.2.2.2.1, (macEqualRight_eq (program := program)),
    RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 1) (k := i) (by simp)
      (by simp [(crossData (program := program)).2.2.1, hi])
      (by simp [MldsaECross.macEqualRightIdx_entry (6144 + i) (by omega), RealizedProgram.partBase,
        (crossData (program := program)).2.1])]
  rfl

end Operands

/-! ## The crossing -/

/-- **`mac.equal` gives the crossing** wherever the source program holds and H's decoded support
and sign are bits: the compiler's contract at its premise, every reading of `x` below `2`. -/
theorem crossSound : CrossSound (program := program) (F0 := F0) (FH := FH) := by
  intro e hs hsup hsgn
  have hmac : program.HoldsAt e (program.predicate N.macEqual).body :=
    hs.preds _ (RealizedProgram.predicate_mem (crossData (program := program)).2.2.2.2.2.2.1)
      (crossData (program := program)).2.2.2.2.2.2.2.1
  obtain ⟨c, hc⟩ := MldsaECross.cross (program := program)
  rw [hc] at hmac
  obtain ⟨-, hxy⟩ := hmac
  change (∀ i < program.exprLen (.ref N.macEqualLeft),
      (interp (program.domainField N.domainH)).toNat (program.evalE (program.reader e)
        (program.domainField N.domainH) (.ref N.macEqualLeft) i) < 2) →
      ∀ i < program.exprLen (.ref N.macEqualLeft),
      (interp (program.domainField N.domainH)).toNat (program.evalE (program.reader e)
        (program.domainField N.domainH) (.ref N.macEqualLeft) i) =
      (interp (program.domainField N.domainA)).toNat (program.evalE (program.reader e)
        (program.domainField N.domainA) (.ref N.macEqualRight) i) at hxy
  rw [(crossData (program := program)).2.2.2.1, (crossData (program := program)).2.2.2.2.1, (crossData (program := program)).1] at hxy
  have hpre : ∀ i < 6656,
      (interp 1).toNat (program.evalE (program.reader e) 1 (.ref N.macEqualLeft) i) < 2 := by
    intro i hi
    rw [x_eq]
    by_cases hlo : i < 6144
    · rw [MLDSA44.x_lo (pull e) hlo]
      exact MLDSA44.toNat_lt_two_of_gf128_bool (MLDSA44.w1H_bool (pull e) i)
    · obtain ⟨k, hk, rfl | rfl⟩ : ∃ k < 256, i = 6144 + 2 * k ∨ i = 6144 + (2 * k + 1) :=
        ⟨(i - 6144) / 2, by omega, by omega⟩
      · rw [MLDSA44.x_even (pull e) hk]
        exact hsup ⟨k, hk⟩
      · rw [MLDSA44.x_odd (pull e) hk]
        exact hsgn ⟨k, hk⟩
  have heq := hxy hpre
  refine ⟨fun t => ?_, fun k => ?_, fun k => ?_⟩
  · have h := heq t (by have := t.isLt; omega)
    rw [x_eq, MLDSA44.x_lo (pull e) t.isLt, y_lo e t.isLt] at h
    exact h.symm
  · have hk : (k : ℕ) < 256 := k.isLt
    have h := heq (6144 + 2 * k) (by omega)
    rw [x_eq, MLDSA44.x_even (pull e) hk,
      show 6144 + 2 * (k : ℕ) = 6144 + (2 * k + 0) from rfl, y_hi e (by omega)] at h
    exact h.symm
  · have hk : (k : ℕ) < 256 := k.isLt
    have h := heq (6144 + (2 * k + 1)) (by omega)
    rw [x_eq, MLDSA44.x_odd (pull e) hk, y_hi e (by omega)] at h
    exact h.symm

end GordieHowe.MLDSA44.Emulated
