-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationDraws
public import GordieHowe.ProofSystem.Folding.AggregationFieldEvents

@[expose] public section

/-!
# The single typed protocol for an issued-proof aggregate

The first prover move commits both codewords. One verifier draw selects
the reconciliation point and both lane projections. The prover then sends
the common count vector, followed by the odd and binary field branches.
Both physical sparse verifiers restore their root from the same first move.
-/

namespace GordieHowe.Folding.AggregationProtocol

open IOP GKRClaims WalletPairGame WalletBitEquality AggregationFieldProtocol
  AggregationFieldEvents ProjectedQuadratics SwitchChain SwitchFlatSchedule
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b m : ℕ}

structure FieldSchedule (O : Oracle K) (C : Batch K (Coordinate O.code.k) b) where
  presentation : Presentation C := canonical O C
  nodes : Sumcheck.Nodes K
  pad : presentation.source.PadIdx → Coordinate O.code.k
  depth : ℕ
  positive : 0 < depth
  shapes : ShapeChain K O.code.k depth

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)

noncomputable abbrev Odd := tagged P.odd P.aLoc
noncomputable abbrev Binary := tagged P.bin P.hLoc
abbrev Roots (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) :=
  (Fin A.n → Fin 16 → GoldilocksExt4) × (Fin H.n → Fin 16 → GF2_256)

def header (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) (b m : ℕ) :=
  one .P_to_V (Roots A H) ++ (one .V_to_P (Coins b) ++ one .P_to_V (Counts m))

def rebase (roots : Roots A H) : Pair (withColumns A roots.1) (withColumns H roots.2) b m :=
  ⟨P.odd,P.bin,P.aLoc,P.hLoc⟩

variable (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))

noncomputable def oddSpec := branchSpec A L.presentation.source L.nodes L.shapes
  (a := Fintype.card (ProjectedRootClaims.Index (Odd P)) + 256)

noncomputable def binarySpec := branchSpec H R.presentation.source R.nodes R.shapes
  (a := Fintype.card (ProjectedRootClaims.Index (Binary P)) + 1)

noncomputable def spec :=
  header A H b m ++ (oddSpec P L ++ binarySpec P R)

abbrev Transcript := (spec P L R).Transcript (Fin.last _)

variable (tr : Transcript P L R)

noncomputable def roots : Roots A H := oneValue tr.left.left
noncomputable def draw : Coins b := oneValue tr.left.right.left
noncomputable def counts : Counts m := oneValue tr.left.right.right

noncomputable def check : Bool :=
  checkFieldA && checkFieldH
where
  checkFieldA := AggregationFieldProtocol.check A L.presentation.source L.nodes L.presentation.inputs L.pad
    (ProjectedRootClaims.combined (Odd P) (draw P L R tr).2.1
      (WalletBitClaims.odd (draw P L R tr).1 (counts P L R tr) P.aLoc))
    L.shapes L.positive (roots P L R tr).1 tr.right.left
  checkFieldH := AggregationFieldProtocol.check H R.presentation.source R.nodes R.presentation.inputs R.pad
    (ProjectedRootClaims.combined (Binary P) (draw P L R tr).2.2
      (WalletBitClaims.binary (draw P L R tr).1 (counts P L R tr) P.hLoc))
    R.shapes R.positive (roots P L R tr).2 tr.right.right

noncomputable def fieldError {O : Oracle K} (C : Batch K (Coordinate O.code.k) b)
    (V : FieldSchedule O C) {n : ℕ} (r : Fin b → K) (openings : Fin n → SwitchLink.Claim K O.code.k 16)
    (root : Fin O.n → Fin 16 → K) (t : BranchTape O V.presentation.source V.nodes V.shapes
      (a := Fintype.card (ProjectedRootClaims.Index C) + n)) : Prop :=
  gkrBad O V.presentation.source V.nodes V.presentation.inputs V.pad V.shapes root t ∨
    bad O V.presentation.source V.nodes V.presentation.inputs V.pad (ProjectedRootClaims.combined C r openings) V.shapes V.positive root t

noncomputable def oddError : Prop := fieldError (Odd P) L (draw P L R tr).2.1
  (WalletBitClaims.odd (draw P L R tr).1 (counts P L R tr) P.aLoc) (roots P L R tr).1 tr.right.left

noncomputable def binaryError : Prop := fieldError (Binary P) R (draw P L R tr).2.2
  (WalletBitClaims.binary (draw P L R tr).1 (counts P L R tr) P.hLoc) (roots P L R tr).2 tr.right.right

/-- For a failed decode every accepting physical transcript identifies
one of three events. At the header challenge the event already quantifies
over all responses a prover could choose after seeing the draw. -/
theorem failure_event (ok : check P L R tr = true)
    (failed : ¬(rebase P (roots P L R tr)).Literal) :
    ((¬(rebase P (roots P L R tr)).Literal) ∧
      ∃ s, (rebase P (roots P L R tr)).Good (draw P L R tr) s) ∨
      oddError P L R tr ∨ binaryError P L R tr := by
  obtain ⟨ca,ch⟩ := Bool.and_eq_true_iff.mp ok
  rcases projected_or_error A L.nodes _ L.shapes _ (Odd P) L.presentation _ L.pad L.positive _ ca with ha | ea
  · rcases projected_or_error H R.nodes _ R.shapes _ (Binary P) R.presentation _ R.pad R.positive _ ch with hh | eh
    · exact Or.inl ⟨failed,_,ha,hh⟩
    · exact Or.inr (Or.inr eh)
  · exact Or.inr (Or.inl ea)

end GordieHowe.Folding.AggregationProtocol
