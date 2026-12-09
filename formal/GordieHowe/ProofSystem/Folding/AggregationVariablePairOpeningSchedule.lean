-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariablePairShape
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatPositions
public import GordieHowe.ProofSystem.Folding.AggregationDropPositions
public import GordieHowe.Model.IOP.CompletenessAppend

@[expose] public section

/-!
# The public Merkle opening schedule of the variable-query two-field aggregate

At each field's first stage the verifier opens its tree in the joint
header. At subsequent stages it opens the child committed in the preceding
stage of that field. Every sampled position depends only on the challenges.
-/

namespace GordieHowe.Folding.AggregationVariablePairOpeningSchedule

open IOP SPBCS ProtocolSpec WalletPairGame SwitchChain SwitchFlatSchedule
  AggregationVariablePairProtocol AggregationVariableFieldProtocol AggregationPositions
  ProjectedQuadratics GKRClaims
open AggregationShape (Shapes plain headShapes rootsShape)
open AggregationProtocol (Roots)
open AggregationVariablePairShape (fieldShapes shapes)
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {m b a : ℕ}
  {O : Oracle K} (C : Batch K (Coordinate O.code.k) b) (V : Schedule O C)

noncomputable abbrev state (a : ℕ) := geometry O V.presentation.source a
abbrev FieldAddress := SwitchVariableFlatPositions.Address (state C V a) V.depth V.shapes

noncomputable def columns0 (x : FieldAddress (a := a) C V) (zero : x.1.val = 0) : Fin O.n :=
  ⟨x.2.val,by
    have h := x.2.isLt
    have eqi : (⟨x.1.val,by omega⟩ : Fin (V.depth+1)) = 0 := Fin.ext zero
    change x.2.val < V.shapes.nodeN O.n ⟨x.1.val,by omega⟩ at h
    simpa only [eqi,ShapeChain.nodeN_zero] using h⟩

omit [Fintype K] [DecidableEq K] in
theorem later (x : FieldAddress (a := a) C V) (hz : x.1.val ≠ 0) :
    (SwitchVariableFlatPositions.parentMessage (state C V a) V.depth V.shapes V.q x.1).1 ≠ 0 := by
  intro he
  have h := congrArg Fin.val he
  simp only [SwitchVariableFlatPositions.parentMessage,parentRound,hz,ite_false,Fin.val_mk,Fin.val_zero] at h
  omega

noncomputable def place (x : FieldAddress (a := a) C V) : Fin O.n ⊕ Pos (fieldShapes C V a) :=
  if hz : x.1.val = 0 then .inl (columns0 C V x hz)
  else
    let s := SwitchVariableFlatSchedule.messageShape (state C V a) V.depth V.shapes V.q
    let p := (SwitchVariableFlatPositions.pos (state C V a) V.depth V.shapes V.q x).pos
    let t := AggregationDropPositions.remove s 0 p (later C V x hz)
    .inr (AggregationPositions.right (plain _) (AggregationDropPositions.kept s 0) t)

noncomputable def flatCoins (t : (branchSpec O V.presentation.source V.nodes V.shapes V.q (a := a)).Challenges) :
    Chs (fun _ : PUnit => SwitchVariableFlatSchedule.spec (state C V a) V.depth V.shapes V.q) SwitchFlatSchedule.term :=
  fun i => ProtocolSpec.dropChEquiv (s := 0) rfl t.right i.2

noncomputable def set (t : (branchSpec O V.presentation.source V.nodes V.shapes V.q (a := a)).Challenges) :=
  SwitchVariableFlatPositions.querySet (state C V a) V.depth V.shapes V.q (flatCoins C V t)

theorem set_size (t : (branchSpec O V.presentation.source V.nodes V.shapes V.q (a := a)).Challenges) :
    (set C V t).card = ∑ j : Fin V.depth, V.q j :=
  SwitchVariableFlatPositions.querySet_card _ _ _ _ _

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (P : Pair A H b m) (L : Schedule A (Odd P)) (R : Schedule H (Binary P))

def rootShapePhase (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) :
    Shapes (one .P_to_V (Roots A H)) := fun _ => rootsShape A H

def oddHead (j : Fin A.n) : Pos (headShapes A H b m) :=
  AggregationPositions.left (rootShapePhase A H) (plain _) ⟨⟨0,rfl⟩,(0 : Fin 2),j⟩

def binaryHead (j : Fin H.n) : Pos (headShapes A H b m) :=
  AggregationPositions.left (rootShapePhase A H) (plain _) ⟨⟨0,rfl⟩,(1 : Fin 2),j⟩

noncomputable abbrev aShapes := fieldShapes (Odd P) L (Fintype.card (ProjectedRootClaims.Index (Odd P))+256)
noncomputable abbrev hShapes := fieldShapes (Binary P) R (Fintype.card (ProjectedRootClaims.Index (Binary P))+1)
noncomputable abbrev bodyShapes := AggregationShape.append (aShapes P L) (hShapes P R)

noncomputable def oddPos (a : FieldAddress (a := Fintype.card (ProjectedRootClaims.Index (Odd P))+256) (Odd P) L) :
    Pos (shapes P L R) :=
  match place (Odd P) L a with
  | .inl j => AggregationPositions.left (headShapes A H b m) (bodyShapes P L R) (oddHead j)
  | .inr p => AggregationPositions.right (headShapes A H b m) (bodyShapes P L R)
      (AggregationPositions.left (aShapes P L) (hShapes P R) p)

noncomputable def binaryPos (a : FieldAddress (a := Fintype.card (ProjectedRootClaims.Index (Binary P))+1) (Binary P) R) :
    Pos (shapes P L R) :=
  match place (Binary P) R a with
  | .inl j => AggregationPositions.left (headShapes A H b m) (bodyShapes P L R) (binaryHead j)
  | .inr p => AggregationPositions.right (headShapes A H b m) (bodyShapes P L R)
      (AggregationPositions.right (aShapes P L) (hShapes P R) p)

noncomputable def requests (t : (AggregationVariablePairProtocol.spec P L R).Challenges) : List (Pos (shapes P L R)) :=
  (((set (Odd P) L t.right.left).toList.map (oddPos P L R)) ++
    ((set (Binary P) R t.right.right).toList.map (binaryPos P L R))).dedup

theorem requests_nodup (t : (AggregationVariablePairProtocol.spec P L R).Challenges) :
    (requests P L R t).Nodup := List.nodup_dedup _

theorem requests_length_le (t : (AggregationVariablePairProtocol.spec P L R).Challenges) :
    (requests P L R t).length ≤
      (∑ s : Fin L.depth, L.q s) + (∑ s : Fin R.depth, R.q s) := by
  unfold requests
  calc
    _ ≤ (((set (Odd P) L t.right.left).toList.map (oddPos P L R)) ++
      ((set (Binary P) R t.right.right).toList.map (binaryPos P L R))).length :=
        List.Sublist.length_le (List.dedup_sublist _)
    _ = _ := by
      simp only [List.length_append, List.length_map, Finset.length_toList]
      exact congrArg₂ (· + ·)
        (set_size (Odd P) L t.right.left)
        (set_size (Binary P) R t.right.right)

theorem odd_mem (t : (AggregationVariablePairProtocol.spec P L R).Challenges) {a} (h : a ∈ set (Odd P) L t.right.left) :
    oddPos P L R a ∈ requests P L R t :=
  List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr h,rfl⟩))

theorem binary_mem (t : (AggregationVariablePairProtocol.spec P L R).Challenges) {a} (h : a ∈ set (Binary P) R t.right.right) :
    binaryPos P L R a ∈ requests P L R t :=
  List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr h,rfl⟩))

end GordieHowe.Folding.AggregationVariablePairOpeningSchedule
