-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariableFieldEvents
public import GordieHowe.ProofSystem.Folding.AggregationProtocol

@[expose] public section

/-! One ordered two-field transcript with public per-stage query counts.
The first prover message still commits both roots before the common draw.
Each branch uses the physical variable-query switch verifier, with its first
root write restored from that same header. -/

namespace GordieHowe.Folding.AggregationVariablePairProtocol

open IOP WalletPairGame WalletBitEquality GKRClaims ProjectedQuadratics
  SwitchChain SwitchFlatSchedule
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b m : ℕ}

structure Schedule (O : Oracle K)
    (C : Batch K (Coordinate O.code.k) b)
    extends AggregationProtocol.FieldSchedule O C where
  q : Fin depth → ℕ
  qBound : ∀ s, q s ≤ shapes.nodeN O.n ⟨s.val, by omega⟩

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (P : Pair A H b m)

noncomputable abbrev Odd := AggregationProtocol.Odd P
noncomputable abbrev Binary := AggregationProtocol.Binary P

variable (L : Schedule A (Odd P)) (R : Schedule H (Binary P))

noncomputable def oddSpec :=
  AggregationVariableFieldProtocol.branchSpec A L.presentation.source
    L.nodes L.shapes L.q
    (a := Fintype.card (ProjectedRootClaims.Index (Odd P)) + 256)

noncomputable def binarySpec :=
  AggregationVariableFieldProtocol.branchSpec H R.presentation.source
    R.nodes R.shapes R.q
    (a := Fintype.card (ProjectedRootClaims.Index (Binary P)) + 1)

noncomputable def spec :=
  AggregationProtocol.header A H b m ++ (oddSpec P L ++ binarySpec P R)

abbrev Transcript := (spec P L R).Transcript (Fin.last _)

variable (tr : Transcript P L R)

noncomputable def roots : AggregationProtocol.Roots A H :=
  IOP.oneValue tr.left.left

noncomputable def draw : Coins b := IOP.oneValue tr.left.right.left

noncomputable def counts : Counts m := IOP.oneValue tr.left.right.right

noncomputable def oddCheck : Bool :=
  AggregationVariableFieldProtocol.check A L.presentation.source L.nodes
    L.presentation.inputs L.pad
    (ProjectedRootClaims.combined (Odd P) (draw P L R tr).2.1
      (WalletBitClaims.odd (draw P L R tr).1 (counts P L R tr) P.aLoc))
    L.shapes L.q L.positive (roots P L R tr).1 tr.right.left

noncomputable def binaryCheck : Bool :=
  AggregationVariableFieldProtocol.check H R.presentation.source R.nodes
    R.presentation.inputs R.pad
    (ProjectedRootClaims.combined (Binary P) (draw P L R tr).2.2
      (WalletBitClaims.binary (draw P L R tr).1 (counts P L R tr) P.hLoc))
    R.shapes R.q R.positive (roots P L R tr).2 tr.right.right

noncomputable def check : Bool := oddCheck P L R tr && binaryCheck P L R tr

theorem check_parts (h : check P L R tr = true) :
    oddCheck P L R tr = true ∧ binaryCheck P L R tr = true :=
  Bool.and_eq_true_iff.mp h

noncomputable def fieldError {O : Oracle K}
    (C : Batch K (Coordinate O.code.k) b) (V : Schedule O C)
    {n : ℕ} (r : Fin b → K)
    (openings : Fin n → SwitchLink.Claim K O.code.k 16)
    (root : Fin O.n → Fin 16 → K)
    (t : AggregationVariableFieldProtocol.BranchTape O
      V.presentation.source V.nodes V.shapes V.q
      (a := Fintype.card (ProjectedRootClaims.Index C) + n)) : Prop :=
  AggregationVariableFieldEvents.gkrBad O V.presentation.source V.nodes
    V.presentation.inputs V.pad V.shapes V.q root t ∨
  AggregationVariableFieldProtocol.bad O V.presentation.source V.nodes
    V.presentation.inputs V.pad (ProjectedRootClaims.combined C r openings)
    V.shapes V.q V.positive root t

noncomputable def oddError : Prop :=
  fieldError (Odd P) L (draw P L R tr).2.1
    (WalletBitClaims.odd (draw P L R tr).1 (counts P L R tr) P.aLoc)
    (roots P L R tr).1 tr.right.left

noncomputable def binaryError : Prop :=
  fieldError (Binary P) R (draw P L R tr).2.2
    (WalletBitClaims.binary (draw P L R tr).1 (counts P L R tr) P.hLoc)
    (roots P L R tr).2 tr.right.right

/-- The two physical public-q branch checks identify the same three kinds
of event as the fixed-query protocol, now at their actual public schedules.
The roots and common draw are extracted from one ordered header. -/
theorem failure_event (ok : check P L R tr = true)
    (failed : ¬(AggregationProtocol.rebase P (roots P L R tr)).Literal) :
    ((¬(AggregationProtocol.rebase P (roots P L R tr)).Literal) ∧
      ∃ s, (AggregationProtocol.rebase P (roots P L R tr)).Good
        (draw P L R tr) s) ∨
      oddError P L R tr ∨ binaryError P L R tr := by
  obtain ⟨ca, ch⟩ := check_parts P L R tr ok
  rcases AggregationVariableFieldEvents.projected_or_error A L.nodes _
      L.shapes L.q _ (Odd P) L.presentation _ L.pad L.positive _ ca with ha | ea
  · rcases AggregationVariableFieldEvents.projected_or_error H R.nodes _
      R.shapes R.q _ (Binary P) R.presentation _ R.pad R.positive _ ch
      with hh | eh
    · exact Or.inl ⟨failed, _, ha, hh⟩
    · exact Or.inr (Or.inr eh)
  · exact Or.inr (Or.inl ea)

end GordieHowe.Folding.AggregationVariablePairProtocol
