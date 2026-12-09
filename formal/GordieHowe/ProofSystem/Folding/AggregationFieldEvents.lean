-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationFieldProtocol
public import GordieHowe.ProofSystem.Folding.WalletPairGame

@[expose] public section

/-!
# Acceptance of one physical field branch

The straight-line extractor decodes the root supplied by the joint header.
Failure to satisfy the source circuit or any supplementary opening implies
a GKR state flip on this decode or a bad event in the physical switch.
-/

namespace GordieHowe.Folding.AggregationFieldEvents

open GKR GKRClaims SwitchChain AggregationFieldProtocol SwitchFlatSchedule
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p a d : ℕ}
  (O : Oracle K) (S : LayeredCircuit K p) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Unit p)
  (pad : S.PadIdx → Coordinate O.code.k)
  (extra : Fin a → SwitchLink.Claim K O.code.k 16)
  (sh : ShapeChain K O.code.k d) (root : Fin O.n → Fin 16 → K)
  (tr : BranchTape (a := a) O S nodes sh)

def gkrBad : Prop := ∃ M, (withColumns O root).decodeMessage = some M ∧
  ¬NoChallengeFlip (sourceSound S nodes I pad).reduction ((),M) (gkr O S nodes sh tr)

theorem checked_or_error (hpos : 0 < d)
    (hcheck : check O S nodes I pad extra sh hpos root tr = true) :
    (∃ M, (withColumns O root).decodeMessage = some M ∧
      S.Satisfied (I.input () (assignment M)) ∧ ∀ j, (extra j).Holds M) ∨
      gkrBad O S nodes I pad sh root tr ∨ bad O S nodes I pad extra sh hpos root tr := by
  rcases valid_or_bad O S nodes I pad extra sh hpos root tr hcheck with valid | err
  · let U := withColumns O root
    let base := UnmaskedGKR.initial U S nodes I pad () (gkr O S nodes sh tr) (factors O S nodes sh tr)
    obtain ⟨fs,near,hbase,hopen⟩ := SwitchExtraClaims.appended base extra valid
    obtain ⟨gs,near',out⟩ := UnmaskedGKR.valid_output U S nodes I pad () _ _ ⟨fs,near,hbase⟩
    have same : gs = fs := RSCode.nearby_unique near' near
    subst gs
    let R := (sourceSound S nodes I pad).reduction
    by_cases ok : NoChallengeFlip R ((),U.message fs) (gkr O S nodes sh tr)
    · exact Or.inl ⟨U.message fs,U.decodeMessage_of_nearby near,
        ((sourceSound S nodes I pad).claim_iff () _).mp
          (claim_of_output_noFlip R _ _ out ok),hopen⟩
    · exact Or.inr (Or.inl ⟨_,U.decodeMessage_of_nearby near,ok⟩)
  · exact Or.inr (Or.inr err)

variable {b : ℕ}

/-- The proof uses a fixed quadratic GKR layer. Projected map claims and
the cross-field count openings live at the root of the switch. -/
noncomputable def fieldSource (C : ProjectedQuadratics.Batch K (Coordinate O.code.k) b) :=
  QuadraticLayer.source C.localEquations

noncomputable def inputs (O : Oracle K) :=
  QuadraticSwitch.forms (fun (_ : Unit) (i : Coordinate O.code.k) => AffineForm.var (F := K) i)

/-- A public one-layer presentation can number equations, inputs and corners in
the implementation's order. Its correctness concerns every assignment. -/
structure Rows (K : Type) [Field K] (k : ℕ) where
  outDim : ℕ
  terms : ℕ
  layer : GKR.Layer K (2^outDim) (2^QuadraticLayer.width (Option (Coordinate k))) terms
  inputs : SourceInput.InputForms K (Coordinate k) Unit (QuadraticLayer.width (Option (Coordinate k)))

def Rows.source {k : ℕ} (v : Rows K k) : LayeredCircuit K (QuadraticLayer.width (Option (Coordinate k))) where
  outDim := v.outDim
  inDim := QuadraticLayer.width (Option (Coordinate k))
  terms := v.terms
  layer := v.layer
  tail := .input _
  inputDim := rfl

structure Presentation {k : ℕ} (C : ProjectedQuadratics.Batch K (Coordinate k) b) extends Rows K k where
  correct : ∀ w, toRows.source.Satisfied (inputs.input () w) ↔ C.localEquations.Holds w

noncomputable def canonical (C : ProjectedQuadratics.Batch K (Coordinate O.code.k) b) :
    Presentation C where
  outDim := QuadraticLayer.width C.localEquations.Eq
  terms := Fintype.card (QuadraticLayer.Term C.localEquations)
  layer := QuadraticLayer.layer C.localEquations
  inputs := inputs O
  correct w := by
    change (fieldSource O C).Satisfied ((inputs O).input () w) ↔ _
    rw [inputs,QuadraticSwitch.input_eq,fieldSource,QuadraticLayer.satisfied_iff]
    simp only [AffineForm.eval_var]

theorem projected_or_error (C : ProjectedQuadratics.Batch K (Coordinate O.code.k) b)
    (v : Presentation C) (r : Fin b → K) (P : v.source.PadIdx → Coordinate O.code.k)
    (hpos : 0 < d)
    (t : BranchTape O v.source nodes sh (a := Fintype.card (ProjectedRootClaims.Index C) + a))
    (ok : check O v.source nodes v.inputs P (ProjectedRootClaims.combined C r extra)
      sh hpos root t = true) :
    WalletPairGame.branchGood (withColumns O root) (C.system r) extra ∨
      gkrBad O v.source nodes v.inputs P sh root t ∨
      bad O v.source nodes v.inputs P (ProjectedRootClaims.combined C r extra)
        sh hpos root t := by
  apply (checked_or_error O _ nodes v.inputs P _ sh root t hpos ok).imp_left
  rintro ⟨M,dec,hgkr,hroot⟩
  exact ⟨M,dec,(ProjectedRootClaims.checked_iff C r extra M).mp
    ⟨(v.correct _).mp hgkr,hroot⟩⟩

end GordieHowe.Folding.AggregationFieldEvents
