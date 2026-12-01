-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Honest.Source
public import GordieHowe.Language.Honest.SourceRoles
public import GordieHowe.Language.RealizedProgram.Embed

public section

/-!
# GordieHowe: the committed source cells of a program with checked source roles

Checked source-role coverage (`RealizedProgram.SourceRolesOk`) gives every committed source cell a
row, so every property of all rows holds at each committed source cell:

* **a row of every checked class** (`SourceRolesOk.row_of_privCell`): a committed source cell has a
  row with the cell's field and packing node, of every class all rows are of;
* **the cells of a field** (`SourceRolesOk.mem_of_privCell_field`): where every committed cell of a
  field is a source value, and every row of that field names a value of `V`, each committed cell of
  the field is in `V`;
* **through an embedding** (`SourceRolesOk.privCells_embedded`): an embedding of domain `V` carries
  each such cell to a committed cell of the target program.
-/

namespace GordieHowe.RealizedProgram

variable {ir : RealizedProgram} {roles : List SourceRoleEntry}

/-- **A committed source cell has a row of every checked class**: the cell needs a source role
(`Value.needsSourceRole`), so it has a row (`SourceRolesOk.covered`) with its field and packing
node, of every class `P` all rows are of. -/
theorem SourceRolesOk.row_of_privCell (hok : SourceRolesOk ir roles) {P : SourceRoleEntry → Prop}
    (hrows : ∀ r ∈ roles, P r) {v : ℕ} (hv : v < ir.values.length) (hp : ir.privCellB v = true)
    (hs : ir.IsSourceValue v) :
    ∃ r, P r ∧ r.value = v ∧ ir.valueField v = r.field ∧ (ir.value v).node = r.node := by
  have hn : (ir.value v).needsSourceRole = true := by
    simp only [Value.needsSourceRole, show (ir.value v).role = .source from hs, decide_true,
      kind_of_privCellB hp, Bool.true_and]
  obtain ⟨r, hr⟩ := hok.covered v hv hn
  obtain ⟨hm, hrv⟩ := sourceRoleTable_mem hr
  have hl := hok.lookup hr
  exact ⟨r, hrows r hm, hrv, hl.2.2.1, hl.2.2.2⟩

/-- **The committed cells of a field are in `V`** when each is a source value (`hsrc`) and every
row of the field names a value of `V` (`hrows`) (`SourceRolesOk.row_of_privCell`). -/
theorem SourceRolesOk.mem_of_privCell_field (hok : SourceRolesOk ir roles) {f : ℕ} {V : List ℕ}
    (hsrc : ∀ v < ir.values.length, ir.privCellB v = true → ir.valueField v = f →
      ir.IsSourceValue v)
    (hrows : roles.all (fun r => decide (r.field ≠ f ∨ r.value ∈ V)) = true) {v : ℕ}
    (hv : v < ir.values.length) (hp : ir.privCellB v = true) (hf : ir.valueField v = f) :
    v ∈ V := by
  obtain ⟨r, hr, hrv, hfr, -⟩ := hok.row_of_privCell
    (fun r hm => of_decide_eq_true (List.all_eq_true.mp hrows r hm)) hv hp (hsrc v hv hp hf)
  rw [← hrv]
  exact hr.resolve_left (fun h => h (hfr.symm.trans hf))

/-- **An embedding carries every committed cell of a field, renamed**, to a committed cell of the
target program, where each such cell is in the embedding's domain `V`
(`SourceRolesOk.mem_of_privCell_field`). -/
theorem SourceRolesOk.privCells_embedded (hok : SourceRolesOk ir roles) {f : ℕ} {V : List ℕ}
    (hsrc : ∀ v < ir.values.length, ir.privCellB v = true → ir.valueField v = f →
      ir.IsSourceValue v)
    (hrows : roles.all (fun r => decide (r.field ≠ f ∨ r.value ∈ V)) = true)
    (target : RealizedProgram) {σ : Renaming} {R : List ℕ}
    (hE : ir.Embedding target σ V R) (hwf : target.WellFormed) :
    ∀ v < ir.values.length, ir.privCellB v = true → ir.valueField v = f →
      v ∈ V ∧ target.privCellB (σ.val v) = true := by
  intro v hv hp hf
  have hm := hok.mem_of_privCell_field hsrc hrows hv hp hf
  refine ⟨hm, ?_⟩
  obtain ⟨_, hv', _, _, _, _, hk, _⟩ := hE.vals v hm
  rw [kind_of_privCellB hp] at hk
  exact hwf.privCellB_of_kind_priv hv' (σ.kindCorr_priv hk)

end GordieHowe.RealizedProgram
