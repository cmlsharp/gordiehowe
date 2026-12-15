-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.SourceCoverage
public import GordieHoweCerts.Applications.MLDSA44.Emulated.Statement

public section

/-!
# GordieHowe: the honest strategy's program facts from an emulated program's checked facts

The fields of `MldsaEmulatedHonest` that follow from facts each emulated ML-DSA program supplies
from its generated facts, stated once:

* **domain `A`'s committed values are cells of field `0`** (`a_cells_of`): the fixed ones are
  private values of field `0`, the digits are cells of field `0`;
* **the realization's predicates are no source predicates** (`realPreds_of`): each is a
  realization's, or the type check of a value that is not a source value;
* **every predicate is a held one, one of the program's own or a realization's** (`coverage_of`):
  from the held pairs' native predicates and the program's predicates, each decided as a list;
* **the crossing** (`hb_of`, `crossOperands_of`): `mac.equal` crosses at its realization, and it is
  the program's only cross-field `equal` (`MldsaECross.cross`);
* **the statement and bound values are not committed** (`stmtBound_not_priv`): the statement
  values are statement leaves (`MldsaEStmt`), the bound values are bound to their digits.
-/

namespace GordieHowe.MLDSA44.Emulated

open RealizedProgram

variable {program : RealizedProgram} [N : MldsaENames program]

/-- **The realization's predicates are no source predicates**: each is a realization's, or the type
check of a value that is not a source value (`hreal`). -/
theorem realPreds_of
    (hreal : ∀ q ∈ N.realizationPreds.map RealizedProgram.Id.val,
      (∃ o, (program.predicate q).role = .realization o) ∨
        ∃ v, (program.predicate q).role = .type v ∧ (program.value v).role ≠ .source) :
    ∀ q ∈ N.realizationPreds, program.inSource (program.predicate q) = false := by
  intro q hq
  rcases hreal q (List.mem_map_of_mem hq) with ⟨o, ho⟩ | ⟨v, hv, hs⟩
  · simp only [RealizedProgram.inSource, ho]
  · simp only [RealizedProgram.inSource, hv, RealizedProgram.IsSourceValue, hs, decide_false]

/-- **The statement and bound values are not committed**: `key.a`, `key.t1` and `tr` are statement
leaves (`MldsaEStmt`), and `z`, `w'`, the offset and the slack are bound to their digits. -/
theorem stmtBound_not_priv [MldsaEStmt program] {xz xw xo xs : Expr}
    (hz : (program.value N.z).kind = .bound xz) (hw : (program.value N.signatureW).kind = .bound xw)
    (ho : (program.value N.hintOffset).kind = .bound xo)
    (hs : (program.value N.hintSlack).kind = .bound xs) :
    ∀ v ∈ [N.keyA, N.keyT1, N.tr, N.z, N.signatureW, N.hintOffset, N.hintSlack],
      (program.value v).kind ≠ .priv := by
  -- A statement leaf is a public value.
  have hleaf : ∀ v : ℕ, isStmtLeaf (program.value v).kind = true → (program.value v).kind ≠ .priv :=
    fun v h hk => by rw [hk] at h; cases h
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hleaf _ MldsaEStmt.keyA_leaf
  · exact hleaf _ MldsaEStmt.keyT1_leaf
  · exact hleaf _ MldsaEStmt.tr_leaf
  · rw [hz]; exact fun h => by cases h
  · rw [hw]; exact fun h => by cases h
  · rw [ho]; exact fun h => by cases h
  · rw [hs]; exact fun h => by cases h

variable [MldsaEAlgebra program]

set_option hygiene false in
local notation "NN" => MldsaEmbed.natNames (program := program)

set_option hygiene false in
local notation "L" => MldsaEAlgebra.layout program

/-- **Domain `A`'s committed values are cells of field `0`**: the fixed ones are private values of
field `0` (`hfixed`) of the well-formed program, the digits are cells of field `0` (`hdigits`). -/
theorem a_cells_of (hwf : program.WellFormed)
    (hfixed : ∀ v ∈ N.aFixedCells.map RealizedProgram.Id.val, v < program.values.length ∧
      (program.value v).kind = .priv ∧ program.valueField v = 0)
    (hdigits : ∀ v ∈ (L).digitValues, program.privCellB v = true ∧ program.valueField v = 0) :
    ∀ v ∈ aValues program L, program.privCellB v = true ∧ program.valueField v = 0 := by
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨hl, hk, hf⟩ := hfixed v h
    exact ⟨hwf.privCellB_of_kind_priv hl hk, hf⟩
  · exact hdigits v h

/-- **Every predicate is a held one, one of the program's own or a realization's**: each held
pair's native predicate is domain `H`'s or the second draw's (`hheld`), and each predicate is a held
pair's target or one of the program's own (`hall`). -/
theorem coverage_of
    (hheld : ∀ p ∈ MldsaEmbed.held program,
      (((NN).hPreds.lo : ℕ) ≤ p.1 ∧ p.1 ≤ (NN).hPreds.hi) ∨
        p.1 ∈ (NN).secondDrawPreds.map RealizedProgram.Id.val)
    (hall : ∀ q < program.predicates.length, q ∈ (MldsaEmbed.held program).map Prod.snd ∨
      q ∈ N.algebraPreds.map RealizedProgram.Id.val ∨ q = MldsaENames.macEqual program ∨
      q ∈ N.realizationPreds.map RealizedProgram.Id.val) :
    ∀ q < program.predicates.length,
      (∃ p ∈ MldsaEmbed.held program, p.2 = q ∧
        ((((NN).hPreds.lo : ℕ) ≤ p.1 ∧ p.1 ≤ (NN).hPreds.hi) ∨
          p.1 ∈ (NN).secondDrawPreds.map RealizedProgram.Id.val)) ∨
        q ∈ N.algebraPreds.map RealizedProgram.Id.val ∨ q = MldsaENames.macEqual program ∨
        q ∈ N.realizationPreds.map RealizedProgram.Id.val := by
  intro q hq
  rcases hall q hq with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨p, hp, rfl, hheld p hp⟩
  · exact Or.inr h

/-- **`mac.equal` crosses at a realization `mr`** that its body determines (`hmr`): the crossing of
`mac.equal.shape.left` of domain `H` and `mac.equal.shape.right` of domain `A`
(`MldsaECross.cross`). -/
theorem hb_of {mr : MacRealization}
    (hmr : ∀ c, (program.predicate (MldsaENames.macEqual program)).body =
      .cross ⟨N.domainH, .ref N.macEqualLeft, N.domainA, .ref N.macEqualRight, { width := 1 }, c⟩ →
        .mac mr = c) :
    (program.predicate (MldsaENames.macEqual program)).body =
      .cross ⟨N.domainH, .ref N.macEqualLeft, N.domainA, .ref N.macEqualRight, { width := 1 },
        .mac mr⟩ := by
  obtain ⟨c, h⟩ := MldsaECross.cross (program := program)
  rw [h, hmr c h]

/-- **Every cross-field `equal` crosses `mac.equal.shape.left` of domain `H` and
`mac.equal.shape.right` of domain `A`**: `mac.equal` is the program's only cross-field predicate
(`hcross`), with those operands (`MldsaECross.cross`). -/
theorem crossOperands_of (hcross : program.crossPredicateIds = [(N.macEqual : ℕ)]) :
    program.crossOperandsB N.domainH (.ref N.macEqualLeft) N.domainA (.ref N.macEqualRight) =
      true := by
  apply crossOperandsB_of_operands
  intro p hp dx x dy y k real hb
  obtain ⟨q, hq, hqp⟩ := exists_index_of_mem hp
  have hc : (program.predicate q).body.isCross = true := by rw [hqp, hb]; rfl
  have hm := mem_crossPredicateIds_iff.mpr ⟨hq, hc⟩
  rw [hcross, List.mem_singleton] at hm
  subst hm
  obtain ⟨r, hr⟩ := MldsaECross.cross (program := program)
  rw [hqp, hb] at hr
  cases hr
  exact ⟨rfl, rfl, rfl, rfl⟩

end GordieHowe.MLDSA44.Emulated
