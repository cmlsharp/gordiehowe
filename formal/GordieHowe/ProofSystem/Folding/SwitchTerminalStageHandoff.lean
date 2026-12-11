-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchTerminalWireCodec
public import GordieHowe.ProofSystem.Folding.AggregationWireSwitchStage

@[expose] public section

/-!
# Short terminal opening at an aggregate switch stage

The target is evaluated from the disclosed final child message on the parent
Reed-Solomon grid. The Merkle root write and the identification of decoded
columns with the typed parent table are separate spBCS bindings.
-/

namespace GordieHowe.Folding.SwitchTerminalStageHandoff

open GordieHowe GordieHowe.IOP GordieHowe.SPBCS GordieHowe.QROM
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain)
open GordieHowe.Folding.SwitchVariableFlatSemantics (parentOracle parentOracle_n parentTable)
open GordieHowe.Folding.AggregationWireSwitchStage
open GordieHowe.Folding.AggregationWireSwitchOpening
open GordieHowe.Folding.SwitchTerminalWireCodec
open scoped Classical

variable {K : Type} [Field K] [DecidableEq K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

/-- The final disclosed child, placed and interpolated over this stage's
parent nodes. -/
noncomputable def disclosedPolynomial (f : Full state d sh q) (s : Fin d)
    (hlast : s.val + 1 = d) : Polynomial K :=
  SwitchLink.reassemble (sh.childShape s).place
    (fun j => (parentOracle state d sh q f s).nodes
      (Fin.cast (SwitchFlatSemantics.parentTemplate_k state d sh s).symm j))
    (fun coord row =>
      (SwitchVariableFlatRead.finalMessage state d sh q
        (f (.here PUnit.unit)) s hlast)
        (Fin.cast (ShapeChain.last_child_k sh s hlast) coord) row)

/-- The disclosed child is queried at the *parent* RS coordinate associated
with each sorted native query position. -/
noncomputable def childTarget (f : Full state d sh q) (s : Fin d)
    (hlast : s.val + 1 = d)
    (p : Fin (queryPositions state d sh q f s).length) : K :=
  (disclosedPolynomial state d sh q f s hlast).eval
    ((parentOracle state d sh q f s).code.D
      (Fin.cast (parentOracle_n state d sh q f s).symm
        (queryIndex state d sh q f s p)))

/-- The byte reader's terminal point, target vector and tree size are all
fixed by the selected stage and its already disclosed final message. -/
def readShort (FB : Codec.FieldBytes K 32) (f : Full state d sh q)
    (s : Fin d) (raw : List Byte) :=
  parseShortNative FB (sh.nodeN state.O.n s.castSucc)
    (queryPositions state d sh q f s) raw

/-- At this actual terminal stage, a reconstructed short opening checks
exactly when a complete native opening with the same fifteen transmitted
rows authenticates and folds to the disclosed child at every query. -/
theorem check_iff_full (FB : Codec.FieldBytes K 32)
    (f : Full state d sh q) (s : Fin d) (hlast : s.val + 1 = d)
    (ys : Fin ((queryPositions state d sh q f s).length * 15) → K)
    (ds : Fin (Multiproof.sibNodes (sh.nodeN state.O.n s.castSucc)
      (queryPositions state d sh q f s)).length → Digest 32)
    (root : Digest 32) :
    (Multiproof.format : MerkleFormat 32 0 0 512 0).Check
      V2WalletHash.oracle (sh.nodeN state.O.n s.castSucc) root
      (queryPositions state d sh q f s)
      (leaves FB (expand (point state d sh q f s)
        (childTarget state d sh q f s hlast) ys)) (path ds) ↔
    ∃ xs : Fin ((queryPositions state d sh q f s).length * 16) → K,
      eraseFull (point state d sh q f s) xs = ys ∧
      (∀ p, PolyTest.Fold.mle (column xs p)
        (point state d sh q f s) =
          childTarget state d sh q f s hlast p) ∧
      (Multiproof.format : MerkleFormat 32 0 0 512 0).Check
        V2WalletHash.oracle (sh.nodeN state.O.n s.castSucc) root
        (queryPositions state d sh q f s) (leaves FB xs) (path ds) := by
  exact SwitchTerminalWireCodec.check_iff_exists_full FB
    (point state d sh q f s)
    (childTarget state d sh q f s hlast) ys ds root

/-- Any accepted short byte sequence reconstructs an ordinary native
opening whose four-round fold equals the disclosed child's value at every
selected parent-grid point. The SHA path check and typed-column binding are
left as explicit premises because the sparse Merkle interface does not
identify parsed field cells with an IOP table. -/
theorem accepted_short (FB : Codec.FieldBytes K 32)
    (f : Full state d sh q) (s : Fin d) (hlast : s.val + 1 = d)
    (rootWrite : Digest 32) {raw tail : List Byte} {v}
    (ok : readShort state d sh q FB f s raw = some (v, tail))
    (hrootWrite : rootWrite = typedRoot state d sh q FB f s)
    (hrootCheck : (Multiproof.treeProg (kS := 0) (e := 0)
        (sh.nodeN state.O.n s.castSucc)
        (queryPositions state d sh q f s)
        (leaves FB (expand (point state d sh q f s)
          (childTarget state d sh q f s hlast) v.1))
        (path v.2)).run
          (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 512) (extra := 0)) =
            some rootWrite)
    (hcols : ∀ p, column
        (expand (point state d sh q f s)
          (childTarget state d sh q f s hlast) v.1) p =
      SwitchVariableFlatRead.parentColumns state d sh q
        (f (.here PUnit.unit)) s (queryIndex state d sh q f s p)) :
    raw = (shortReader FB (sh.nodeN state.O.n s.castSucc)
      (queryPositions state d sh q f s)).ser v ++ tail ∧
    (Multiproof.format : MerkleFormat 32 0 0 512 0).Check
      V2WalletHash.oracle (sh.nodeN state.O.n s.castSucc)
      (typedRoot state d sh q FB f s)
      (queryPositions state d sh q f s)
      (leaves FB (expand (point state d sh q f s)
        (childTarget state d sh q f s hlast) v.1)) (path v.2) ∧
    (∀ p, SwitchTerminalOmission.nativeFold 4
      (column (expand (point state d sh q f s)
        (childTarget state d sh q f s hlast) v.1) p)
      (point state d sh q f s) =
        childTarget state d sh q f s hlast p) ∧
    ∀ p, ConstrainedSwitch.received (parentTable state d sh q f s)
      (point state d sh q f s) (queryIndex state d sh q f s p) =
        childTarget state d sh q f s hlast p := by
  have hv := parseShortNative_valid FB ok
  have hcheck := (check_iff_root FB hv.1
    (typedRoot state d sh q FB f s)
    (expand (point state d sh q f s)
      (childTarget state d sh q f s hlast) v.1) v.2).mpr (by
        rw [← hrootWrite]
        exact hrootCheck)
  refine ⟨(shortReader FB _ _).ser_parse hv.2, hcheck, ?_, ?_⟩
  · intro p
    rw [SwitchTerminalOmission.nativeFold_eq_mle,
      SwitchTerminalWireCodec.column_expand,
      SwitchTerminalOmission.restore_mle]
  · intro p
    change PolyTest.Fold.mle
      (SwitchVariableFlatRead.parentColumns state d sh q
        (f (.here PUnit.unit)) s (queryIndex state d sh q f s p))
      (point state d sh q f s) = _
    rw [← hcols p, SwitchTerminalWireCodec.column_expand,
      SwitchTerminalOmission.restore_mle]

end GordieHowe.Folding.SwitchTerminalStageHandoff
