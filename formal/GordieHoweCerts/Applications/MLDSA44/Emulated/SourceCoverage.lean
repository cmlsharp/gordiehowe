-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.HonestValues
public import GordieHowe.Language.Honest.SourceCells

public section

/-!
# GordieHowe: the committed source cells of an emulated ML-DSA program

The classes of the committed source cells the emulated honest strategy reads
(`MldsaEmulatedHonest.cell_classes`), from checked source-role coverage
(`RealizedProgram.SourceRolesOk`): every committed source cell of the emulated program has a
source-role row (`RealizedProgram.SourceRolesOk.row_of_privCell`), and every row is of a class
(`cellRowClass`), decided per program over its finite row list (`cell_classes_of`). The native
hash-field cells it transfers (`MldsaEmulatedHonest.hCells`) are
`RealizedProgram.SourceRolesOk.privCells_embedded`'s.
-/

namespace GordieHowe.MLDSA44.Emulated

open RealizedProgram

section Classes

variable (program : RealizedProgram) [N : MldsaENames program] [MldsaEAlgebra program]

set_option hygiene false in
local notation "NN" => MldsaEmbed.natNames (program := program)

set_option hygiene false in
local notation "L" => MldsaEAlgebra.layout program

/-- **The semantic field and packing classes of a source-role row**: a statement or bound value; a
hash word of the native program's (`GF(2^16)`), renamed; a bit the native hash or
selection reads, renamed; or a committed value of domain `A` (`aValues`). -/
@[expose] def cellRowClass (r : SourceRoleEntry) : Prop :=
  r.value ∈ [N.keyA, N.keyT1, N.tr, N.z, N.signatureW, N.hintOffset, N.hintSlack].map
      RealizedProgram.Id.val ∨
  (((r.field = 1 ∧ r.node.map (·.name) = some "GF(2^16)") ∧
    (eOf program r.value).any (fun u => ((NN).wordsOwner? u).isSome ||
      ([(NN).w1Words, (NN).muOutWords, (NN).selectThresholdWords, (NN).memReadValue,
          (NN).memCEnc, (NN).memFinalOrigin, (NN).memUnit, (NN).memOrigin].map
        RealizedProgram.Id.val).contains u) = true) ∨
   ((r.field = 1 ∧ r.node.map (·.name) = some "bit") ∧
    (eOf program r.value).any (fun u =>
        ([(NN).msg, (NN).msgInMessage, (NN).selectJ, (NN).memReadOrigin].map
          RealizedProgram.Id.val).contains u) = true)) ∨
  ((r.field = 0 ∧ r.node.map (·.name) = some "GF(p^1)") ∧ r.value ∈ aValues program L)

instance (r : SourceRoleEntry) : Decidable (cellRowClass program r) := by
  unfold cellRowClass
  repeat first | apply instDecidableOr | apply instDecidableAnd

variable {program}

/-- **The committed source cells' classes from checked source-role coverage**: every committed
source cell has a row (`SourceRolesOk.row_of_privCell`), every row is of a class (`hrows`), and the
statement and bound values are not committed (`hkinds`). -/
theorem cell_classes_of {roles : List SourceRoleEntry} (hok : SourceRolesOk program roles)
    (hrows : roles.all (fun r => decide (cellRowClass program r)) = true)
    (hkinds : ∀ v ∈ [N.keyA, N.keyT1, N.tr, N.z, N.signatureW, N.hintOffset, N.hintSlack],
      (program.value v).kind ≠ .priv) :
    (List.range program.values.length).all (fun v =>
      !program.privCellB v || !decide (program.IsSourceValue v) ||
        (program.valueField v == 1 && (program.value v).node.map (·.name) == some "GF(2^16)" &&
          (eOf program v).any fun u => ((NN).wordsOwner? u).isSome ||
            ([(NN).w1Words, (NN).muOutWords, (NN).selectThresholdWords, (NN).memReadValue,
              (NN).memCEnc, (NN).memFinalOrigin, (NN).memUnit, (NN).memOrigin].map
                RealizedProgram.Id.val).contains u) ||
        (program.valueField v == 1 && (program.value v).node.map (·.name) == some "bit" &&
          (eOf program v).any fun u => ([(NN).msg, (NN).msgInMessage, (NN).selectJ,
              (NN).memReadOrigin].map
            RealizedProgram.Id.val).contains u) ||
        (program.valueField v == 0 && (program.value v).node.map (·.name) == some "GF(p^1)" &&
          (aValues program L).contains v)) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  by_cases hp : program.privCellB v = true
  · by_cases hs : program.IsSourceValue v
    · obtain ⟨r, hc, hrval, hf, hnode⟩ := hok.row_of_privCell (P := cellRowClass program)
        (fun r hm => of_decide_eq_true (List.all_eq_true.mp hrows r hm)) (List.mem_range.mp hv) hp
        hs
      have hk := kind_of_privCellB hp
      rw [← hrval] at hp hs hk hf hnode ⊢
      rcases hc with hx | hx | hx
      · obtain ⟨u, hu, hux⟩ := List.mem_map.1 hx
        exact absurd (hux ▸ hk) (hkinds u hu)
      · simp only [hp, hs, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, hf, hnode]
        rcases hx with ⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩
        · exact Or.inl (Or.inl ⟨⟨a, b⟩, c⟩)
        · exact Or.inl (Or.inr ⟨⟨a, b⟩, c⟩)
      · simp only [hp, hs, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, hf, hnode]
        exact Or.inr hx
    · simp only [hp, hs, decide_false, Bool.not_false, Bool.or_true, Bool.true_or]
  · have hp' : program.privCellB v = false := Bool.eq_false_iff.mpr hp
    simp only [hp', Bool.not_false, Bool.true_or]

end Classes

end GordieHowe.MLDSA44.Emulated
