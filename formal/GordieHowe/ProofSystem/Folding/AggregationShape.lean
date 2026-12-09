-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationProtocol
public import GordieHowe.Model.IOP.AppendView

@[expose] public section

/-!
# Merkle trees of the full aggregation transcript

The header has two trees with different leaf fields. Plain GKR, factor,
and count messages have zero trees. Each internal switch adds one tree
at the original child round, and the last switch discloses its child.
-/

namespace GordieHowe.Folding.AggregationShape

open IOP SPBCS SwitchChain WalletPairGame AggregationProtocol
  AggregationFieldProtocol AggregationFieldEvents ProjectedQuadratics GKRClaims SwitchFlatSchedule
open scoped Classical

abbrev Shapes {n : ℕ} (P : ProtocolSpec n) := ∀ i : P.MessageIdx, MessageShape (P.Type i.1)

def plain {n : ℕ} (P : ProtocolSpec n) : Shapes P := fun _ => MessageShape.plain _

def along {M N : Type} (s : MessageShape N) (e : M ≃ N) : MessageShape M where
  NonOracle := s.NonOracle
  nTrees := s.nTrees
  nLeaves := s.nLeaves
  Leaf := s.Leaf
  leafDefault := s.leafDefault
  parts := e.trans s.parts

def append {n m : ℕ} {P : ProtocolSpec n} {Q : ProtocolSpec m}
    (left : Shapes P) (right : Shapes Q) : Shapes (P ++ Q) := by
  intro i
  refine Fin.addCases (motive := fun j => ∀ h : (P ++ Q).dir j = .P_to_V,
    MessageShape ((P ++ Q).Type j)) ?_ ?_ i.1 i.2
  · intro j h
    rw [ProtocolSpec.append_dir_castAdd] at h
    exact along (left ⟨j,h⟩) (Equiv.cast (ProtocolSpec.append_Type_castAdd j))
  · intro j h
    rw [ProtocolSpec.append_dir_natAdd] at h
    exact along (right ⟨j,h⟩) (Equiv.cast (ProtocolSpec.append_Type_natAdd j))

def leafField : Fin 2 → Type := Fin.cases GoldilocksExt4 (fun _ => GF2_256)

def leafCount (a h : ℕ) : Fin 2 → ℕ := Fin.cases a (fun _ => h)

def rootTable (a h : ℕ) (i : Fin 2) := Fin (leafCount a h i) → Fin 16 → leafField i

def rootEquiv (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) :
    Roots A H ≃ ((i : Fin 2) → rootTable A.n H.n i) where
  toFun rs := Fin.cases (motive := rootTable A.n H.n) rs.1 (fun _ => rs.2)
  invFun v := (v 0,v 1)
  left_inv _ := rfl
  right_inv v := by funext t; fin_cases t <;> rfl

def rootsShape (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) : MessageShape (Roots A H) :=
  MessageShape.trees 2 (leafCount A.n H.n) (fun t => Fin 16 → leafField t)
    (Fin.cases (fun _ => (0 : GoldilocksExt4)) (fun _ _ => (0 : GF2_256))) (rootEquiv A H)

theorem root_leaf_count (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) :
    (rootsShape A H).nTrees = 2 ∧ (rootsShape A H).nLeaves (0 : Fin 2) = A.n ∧
      (rootsShape A H).nLeaves (1 : Fin 2) = H.n := ⟨rfl,rfl,rfl⟩

def headShapes (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) (b m : ℕ) :
    Shapes (header A H b m) :=
  append (P := one .P_to_V _) (Q := one .V_to_P _ ++ one .P_to_V _)
    (fun _ => rootsShape A H) (plain _)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b m : ℕ}
  {O : Oracle K} (C : Batch K (Coordinate O.code.k) b) (V : FieldSchedule O C)

noncomputable def fieldShapes (a : ℕ) : Shapes (branchSpec O V.presentation.source V.nodes V.shapes (a := a)) :=
  append (P := (_ ++ one .P_to_V _)) (plain _) (fun i =>
    messageShape (geometry O V.presentation.source a) V.depth V.shapes (ProtocolSpec.dropMsgIdx i))

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))

noncomputable def shapes : Shapes (AggregationProtocol.spec P L R) :=
  append (headShapes A H b m) (append (fieldShapes (Odd P) L _) (fieldShapes (Binary P) R _))

noncomputable def component : CompIOP (AggregationProtocol.spec P L R) := CompIOP.ofShape (shapes P L R)

end GordieHowe.Folding.AggregationShape
