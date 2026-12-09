-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0
module

public import GordieHowe.ProofSystem.Folding.SwitchTerminal
public import GordieHowe.Foundations.Fields.GoldilocksRoots
public import GordieHowe.Foundations.Fields.GoldilocksQuartic
public import GordieHowe.Foundations.Fields.GF2_256
public import GordieHowe.ProofSystem.GKR.SourceCircuit

@[expose] public section

/-!
# Concrete evaluation grids of the native two-field aggregate

Both domains use the first k evaluation points as interpolation nodes.
The binary grid enumerates polynomial-basis patterns. The odd grid takes
the first n powers of the primitive n-th root derived from the stored
Goldilocks root. At every switch the flattened parent position becomes
the quotient and remainder on division by sixteen in the child.
-/
namespace GordieHowe.Folding.AggregateNativeGrids

open SwitchChain SwitchLink SwitchTerminal

def binaryGrid {n : ℕ} (fits : n ≤ 2^256) : Fin n ↪ GF2_256 :=
  (Fin.castLEEmb fits).trans (BitVec.equivFin (m := 256)).symm.toEquiv.toEmbedding

def oddPoint (w : Fin 33) (i : Fin (2^w.val)) : GoldilocksExt4 :=
  algebraMap (ZMod pGold) GoldilocksExt4 ((goldRootStored ^ (2^(32-w.val))) ^ i.val)

theorem splitOrder (w : Fin 33) : 2^(32-w.val) * 2^w.val = (2:ℕ)^32 := by
  rw [← pow_add, Nat.sub_add_cancel (by omega : w.val ≤ 32)]

theorem oddPoint_injective (w : Fin 33) : Function.Injective (oddPoint w) := by
  intro i j h
  have exponent (u : Fin (2^w.val)) : 2^(32-w.val)*u.val < (2:ℕ)^32 := by
    rw [← splitOrder w]
    exact Nat.mul_lt_mul_of_pos_left u.isLt (by positivity)
  have he := injective_algebraMap_goldilocksExt4 h
  simp only [← pow_mul] at he
  have same := isPrimitiveRoot_goldRootStored.pow_inj (exponent i) (exponent j) he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^(32-w.val)) same)

def oddGrid (w : Fin 33) : Fin (2^w.val) ↪ GoldilocksExt4 :=
  ⟨oddPoint w,oddPoint_injective w⟩

theorem rootExponent (w : Fin 33) : (2:ℕ)^32 / 2^w.val = 2^(32-w.val) := by
  conv_lhs => rw [← splitOrder w]
  exact Nat.mul_div_cancel _ (by positivity)

def placement {parent child : ℕ} (fits : parent ≤ 16 * child) : Placement parent child 16 where
  toFun i := (⟨i.val / 16,by omega⟩,⟨i.val % 16,by omega⟩)
  inj' i j h := by
    have hi : i.val / 16 = j.val / 16 := congrArg (fun x => x.1.val) h
    have hj : i.val % 16 = j.val % 16 := congrArg (fun x => x.2.val) h
    exact Fin.ext (by omega)

variable {K : Type} [Field K] {k n : ℕ} (D : Fin n ↪ K) (positive : 0 < k)
  (rate : 2 * (2 * n / 5 + 1) + k ≤ n)

def code : RSCode K n := ⟨D,D.injective,k,2*n/5,positive,by omega⟩

def nodes := (Fin.castLEEmb (by omega : k ≤ n)).trans D

def oracle (columns : Fin n → Fin 16 → K) : Oracle K where
  n := n
  code := code D positive rate
  nodes := nodes D rate
  distinct := (nodes D rate).injective
  table row j := columns j row

def shape {parent : ℕ} (fits : parent ≤ 16*k) : Shape K parent where
  n := n
  code := code D positive rate
  nodes := nodes D rate
  distinct := (nodes D rate).injective
  place := placement fits

end GordieHowe.Folding.AggregateNativeGrids
