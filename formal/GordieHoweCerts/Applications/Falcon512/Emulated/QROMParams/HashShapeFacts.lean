-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Honest.Hash
public import GordieHoweCerts.Generated.Falcon512.Emulated.QROMParams.Names
public import GordieHoweCerts.Generated.Falcon512.Emulated.QROMParams.ShapeFacts
public import GordieHoweCerts.Generated.Falcon512.Emulated.QROMParams.Core
public import GordieHoweCerts.Generated.Falcon512.Emulated.QROMParams.SourceRoles

public section

/-!
# The Keccak rounds of `Falcon512.Emulated.QROMParams`

The checked round families (`Shapes.family_rounds_0_rows`, the two rounds reading a shared
expression, and `Shapes.family_rounds_1_rows`, the others) read at the program's round rows
(`FalconHNames.roundRow`): each round's shapes and honest word facts, with no reading of the
program.
-/

namespace GordieHowe.Falcon512.Emulated.QROMParams.HashShapeFacts
open RealizedProgram
open _root_.GordieHowe.Generated.Falcon512.Emulated.QROMParams
open Program (program)
open Names (names)
open ShapeFacts

/-- The rows of the rounds reading a shared expression are the family `rounds_0`'s. Closed data:
one list comparison, no reading of the program. -/
private theorem refRows_eq : (names.refRows == Shapes.family_rounds_0_rows) = true := by
  decide +kernel

/-- The rows of the rounds reading a value are the family `rounds_1`'s. Closed data: one list
comparison, no reading of the program. -/
private theorem leafRows_eq : (names.leafRows == Shapes.family_rounds_1_rows) = true := by
  decide +kernel

/-- **Every round is a row of its family.** -/
theorem roundRow_mem : ∀ (p : Fin 11) (t : Fin 24),
    (names.roundSrcIsRef p t = true → names.roundRow p t ∈ Shapes.family_rounds_0_rows) ∧
      (names.roundSrcIsRef p t = false → names.roundRow p t ∈ Shapes.family_rounds_1_rows) :=
  FalconHNames.roundRow_mem_of_rows _ refRows_eq leafRows_eq

/-- **The shapes of the `264` rounds.** -/
theorem roundShapes (p : Fin 11) (t : Fin 24) :
    (program.predicate (names.roundPred p t)).body.roundShape? =
      some ⟨0, names.outVal p t, names.linRef p t, names.rcLeaf t, names.keccakOnesState,
        names.keccakZerosState, names.keccakChi1Idx, names.keccakChi2Idx⟩ ∧
    (program.expr (names.linRef p t)).linShape? =
      some ⟨names.roundSrc p t.castSucc, names.colRef p t, names.keccakLin1Idx,
        names.keccakLin2Idx, names.keccakLin3Idx, names.keccakLin4Idx, names.keccakLin5Idx⟩ ∧
    (program.expr (names.colRef p t)).colShape? =
      some (names.roundSrc p t.castSucc, names.keccakThetaColSumIdx) := by
  cases h : names.roundSrcIsRef p t
  · have hr := (roundRow_mem p t).2 h
    obtain ⟨_, hb⟩ := family_rounds_1_predicate0_body hr
    rw [FalconHNames.roundSrc_of_not_isRef _ h]
    exact ⟨PredBody.roundShape?_of_eq hb, Expr.linShape?_of_eq (family_rounds_1_expr0_eq hr),
      Expr.colShape?_of_eq (family_rounds_1_expr1_eq hr)⟩
  · have hr := (roundRow_mem p t).1 h
    obtain ⟨_, hb⟩ := family_rounds_0_predicate0_body hr
    rw [FalconHNames.roundSrc_of_isRef _ h]
    exact ⟨PredBody.roundShape?_of_eq hb, Expr.linShape?_of_eq (family_rounds_0_expr0_eq hr),
      Expr.colShape?_of_eq (family_rounds_0_expr1_eq hr)⟩

/-- A shared expression that is not the default has a valid index. -/
private theorem expr_lt {k : ℕ} {e : Expr} (h : program.expr k = e) (he : e ≠ default) :
    k < program.exprs.length :=
  expr_lt_of_ne_default (h ▸ he)

/-- The rounds are source predicates below the table's length, their shared expressions below the
expressions' length, their outputs of `1600` coordinates. -/
theorem round_facts (p : Fin 11) (t : Fin 24) :
    names.roundPred p t < program.predicates.length ∧
      program.inSource (program.predicate (names.roundPred p t)) = true ∧
      names.linRef p t < program.exprs.length ∧ names.colRef p t < program.exprs.length ∧
      1600 ≤ (program.value (names.outVal p t)).size := by
  cases h : names.roundSrcIsRef p t
  · have hr := (roundRow_mem p t).2 h
    have hrole := family_rounds_1_predicate0_role hr
    exact ⟨hrole.1, program.inSource_of_source hrole.2,
      expr_lt (family_rounds_1_expr0_eq hr) (by intro hc; cases hc),
      expr_lt (family_rounds_1_expr1_eq hr) (by intro hc; cases hc),
      Nat.le_of_eq (valueShape_size (family_rounds_1_value0_header hr).2).symm⟩
  · have hr := (roundRow_mem p t).1 h
    have hrole := family_rounds_0_predicate0_role hr
    exact ⟨hrole.1, program.inSource_of_source hrole.2,
      expr_lt (family_rounds_0_expr0_eq hr) (by intro hc; cases hc),
      expr_lt (family_rounds_0_expr1_eq hr) (by intro hc; cases hc),
      Nat.le_of_eq (valueShape_size (family_rounds_0_value0_header hr).2).symm⟩

/-- **The rounds' words and outputs**: every output is the bit view (`roundWordsViewIdx`) of its
committed words. -/
theorem word_facts (p : Fin 11) (t : Fin 24) :
    (program.value (names.outVal p t)).kind =
        .bits (names.wordsVal p t) names.roundWordsViewIdx ∧
      (program.value (names.wordsVal p t)).kind = .priv ∧
      names.wordsVal p t < program.values.length ∧ program.IsSourceValue (names.wordsVal p t) ∧
      program.valueField (names.outVal p t) = 0 ∧ program.valueField (names.wordsVal p t) = 0 ∧
      (program.value (names.outVal p t)).size = 1600 ∧
      (program.value (names.wordsVal p t)).size = 100 ∧
      (program.value (names.wordsVal p t)).type = .sub "GF(2^16)" ∧
      (program.value (names.wordsVal p t)).node.map (·.name) = some "GF(2^16)" := by
  cases h : names.roundSrcIsRef p t
  · have hr := (roundRow_mem p t).2 h
    have ho := family_rounds_1_value0_header hr
    have hw := family_rounds_1_value1_header hr
    exact ⟨family_rounds_1_value0_kind hr, family_rounds_1_value1_kind hr, hw.1,
      valueShape_role hw.2, valueShape_field ho.2, valueShape_field hw.2, valueShape_size ho.2,
      valueShape_size hw.2, (family_rounds_1_value1_type hr).2,
      congrArg (Option.map (·.name)) (valueShape_node hw.2)⟩
  · have hr := (roundRow_mem p t).1 h
    have ho := family_rounds_0_value0_header hr
    have hw := family_rounds_0_value1_header hr
    exact ⟨family_rounds_0_value0_kind hr, family_rounds_0_value1_kind hr, hw.1,
      valueShape_role hw.2, valueShape_field ho.2, valueShape_field hw.2, valueShape_size ho.2,
      valueShape_size hw.2, (family_rounds_0_value1_type hr).2,
      congrArg (Option.map (·.name)) (valueShape_node hw.2)⟩

/-- **The honest word checks of a round.** -/
theorem words_checks (p : Fin 11) (t : Fin 24) :
    program.isBitsB (names.outVal p t) (names.wordsVal p t) names.roundWordsViewIdx = true ∧
      program.privCellB (names.wordsVal p t) = true ∧ program.valueField (names.outVal p t) = 0 ∧
      program.valueField (names.wordsVal p t) = 0 ∧
      (program.value (names.outVal p t)).size = 1600 ∧
      (program.value (names.wordsVal p t)).size = 100 ∧
      (program.value (names.wordsVal p t)).type.nodeName = some "GF(2^16)" := by
  obtain ⟨hk, hw, hlt, _, hf, hfw, hs, hsw, ht, _⟩ := word_facts p t
  exact ⟨isBitsB_of_kind hk, checked.wellFormed.privCellB_of_kind_priv hlt hw, hf, hfw, hs, hsw,
    valueType_nodeName ht⟩

/-- **Every source role reads a round's words or a named value.** Closed data. -/
theorem role_value_cases : ∀ r ∈ SourceRoles.roles,
    (names.wordsOwner? r.value).isSome = true ∨ r.value ∈ ([names.nonce, names.message, names.messageInMessage, names.shakeStateWords,
      names.selectRawWords, names.selectCount, names.selectFull, names.statementHhat,
      names.keyCoefficients, names.crossingCA, names.s2, names.signatureS1, names.magnitudesMag1,
      names.magnitudesMag2, names.encodingLow2, names.normSquares] :
      List RealizedProgram.ValueId).map Id.val := by
  decide +kernel

end GordieHowe.Falcon512.Emulated.QROMParams.HashShapeFacts
