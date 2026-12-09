-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatView

@[expose] public section

/-!
# Concrete byte setting for the public variable-query flat switch

The setting has the same role-separated transcript label, one Merkle tree
per parent table, canonical 16-field leaves, scalar and pair codecs, and
the bounded source-derived byte readers. The query size is fixed in the
public `ProtocolSpec` before the initial root is received.
-/

namespace GordieHowe.Folding.SwitchVariableFlatSetting

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.QROM
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open scoped Classical

variable {K : Type} [Field K] [Fintype K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)
  {fb : ℕ} (FB : Codec.FieldBytes K fb)

noncomputable def maxInput (k : ℕ) (context : Digest 32) : ℕ :=
  max (16 * fb) ((SwitchFlatFormat.label (SwitchFlatFormat.role K) context).length + 1 +
    (∑ _ : SwitchFlatSchedule.term.Leaf, (11*d + 1)) *
      max (SwitchVariableFlatFormat.bound state d sh q FB k) (9 + k))

private theorem observerLength (o : (Merges.none SwitchFlatSchedule.term).Obs) :
    (MergeBytes.label SwitchFlatFormat.layout o).length = 1 := by
  cases o with
  | leaf p => cases p; rfl
  | sink s => exact s.elim

noncomputable def setting
    (check : FullTr (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term → Bool)
    (field : CReader K)
    (hq : ∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (context : Digest 32) (k e : ℕ) :
    Setting (SwitchVariableFlatView.modelOfCheck state d sh q check)
      (Merges.none SwitchFlatSchedule.term) k where
  k := k
  kN := 0
  kS := 0
  L := maxInput state d sh q FB k context
  e := e
  kMin_le_k := le_rfl
  label := SwitchFlatFormat.label (SwitchFlatFormat.role K) context
  stmt := SwitchFlatFormat.emptyStatement
  layout := SwitchFlatFormat.layout
  write _ i := (SwitchVariableFlatFormat.frame state d sh q FB k i).write
  leaf _ i := (SwitchVariableFlatFormat.frame state d sh q FB k i).leaf
  leaf_fit _ i j v :=
    (le_of_eq ((SwitchVariableFlatFormat.frame state d sh q FB k i).leafLength j v)).trans
      (le_max_left _ _)
  nd := 1
  one_le_nd := le_rfl
  nTrees_le _ i := (SwitchVariableFlatFormat.frame state d sh q FB k i).trees
  B := SwitchVariableFlatFormat.bound state d sh q FB k
  write_B_le _ i := Finset.le_sup
    (f := fun j => (SwitchVariableFlatFormat.frame state d sh q FB k j).write.B)
    (Finset.mem_univ i)
  fits x o := by
    rw [observerLength, Merges.nJ_none, Nat.zero_mul, Nat.add_zero]
    simp only [TranscriptEncoding.saltedCodec, TranscriptEncoding.saltBytes, ↓reduceIte,
      SwitchFlatFormat.emptyStatement, List.append_nil]
    exact Nat.le_max_right (16 * fb) _
  sampler _ i := SwitchVariableFlatReaders.sampler state d sh q field hq k e i

noncomputable def preimages
    (check : FullTr (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term → Bool)
    (field : CReader K)
    (hq : ∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (context : Digest 32) (k e : ℕ) :
    (setting state d sh q FB check field hq context k e).model.Preimages :=
  fun c => SwitchVariableFlatReaders.preimage state d sh q field hq k e c.idx

/-- The complete 32-byte (or any field-byte-width) physical format is the
published fixed format when the query schedule is specialized to 178. -/
theorem setting_fixed
    (check : FullTr (fun _ : PUnit => spec state d sh
      (fixedQueries state d sh)) SwitchFlatSchedule.term → Bool)
    (field : CReader K) (context : Digest 32) (k e : ℕ) :
    setting state d sh (fixedQueries state d sh) FB check field
        (SwitchVariableFlatReaders.fixed_le state d sh) context k e =
      SwitchFlatFormat.setting state d sh FB check field context k e := by
  rfl

end GordieHowe.Folding.SwitchVariableFlatSetting
