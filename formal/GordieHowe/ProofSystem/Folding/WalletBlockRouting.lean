-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.PacketReplayCircuit

@[expose] public section

/-!
# Routing a block with a public packet length schedule

Each location in the ordered block names a constant header or padding byte
or a particular byte of a particular wallet. All addresses depend only on
the lengths. The affine equations therefore work in either challenge field.
-/

namespace GordieHowe.Folding.WalletBlockRouting

open QROM SPBCS WalletBlockBytes WalletBlockReader WalletBitEquality
open scoped Classical

variable {B m : ℕ} (len : Fin B → Fin (2^64))

abbrev Slot := (j : Fin B) × Fin (len j).val
abbrev Ref := Byte ⊕ Slot len

def packet (v : Slot len → Byte) (j : Fin B) : Packet :=
  ⟨List.ofFn (fun i => v ⟨j,i⟩),by simp⟩

def layout : List (Ref len) :=
  (List.ofFn fun j => (Enc.le64 (len j).val).map Sum.inl ++
    List.ofFn (fun i : Fin (len j).val => Sum.inr (⟨j,i⟩ : Slot len))).flatten

def readRef (v : Slot len → Byte) : Ref len → Byte := Sum.elim id v

theorem stream_flat (ps : List Packet) :
    stream ps = (ps.map (fun p => Enc.le64 p.val.length ++ p.val)).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [stream,ih,List.append_assoc]

theorem realization (v : Slot len → Byte) :
    (layout len).map (readRef len v) = stream (List.ofFn (packet len v)) := by
  rw [stream_flat]
  simp [layout,packet,readRef,List.map_flatten,Function.comp_def]

theorem size (v : Slot len → Byte) : (stream (List.ofFn (packet len v))).length = (layout len).length := by
  rw [← realization len v,List.length_map]

variable (fits : (layout len).length ≤ m*32)

def locations : Fin (m*32) → Ref len :=
  let padded := layout len ++ List.replicate (m*32-(layout len).length) (.inl 0)
  fun i => padded.get (i.cast (by dsimp [padded]; simp; omega))

theorem reindex_get {T : Type} {n : ℕ} (xs : List T) (h : xs.length = n) :
    List.ofFn (fun i : Fin n => xs.get (i.cast h.symm)) = xs := by
  cases h
  exact List.ofFn_get xs

theorem realized_locations (v : Slot len → Byte) :
    (fun i => readRef len v (locations len fits i)) =
      padded m (List.ofFn (packet len v)) ((size len v).le.trans fits) := by
  apply List.ofFn_injective
  let raw := layout len ++ List.replicate (m*32-(layout len).length) (.inl 0)
  have hraw : List.ofFn (locations len fits) = raw := by
    have hlen : raw.length = m*32 := by simp [raw]; omega
    exact reindex_get raw hlen
  change List.ofFn (readRef len v ∘ locations len fits) = _
  rw [← List.map_ofFn,hraw,padded,ofFn_bytesOf]
  simp only [raw,List.map_append,List.map_replicate,readRef,Sum.elim_inl,id_eq,size]
  exact congrArg (fun xs => xs ++ List.replicate (m*32-(layout len).length) 0) (realization len v)

def bit (w : Byte) (j : Fin 8) : Bool := (BitVec.ofFin (w := 8) w).getLsbD j.val

variable {K Var : Type} [Field K] (block : Fin (m*32) → Fin 8 → Var)
  (slots : Slot len → Fin 8 → Var)

noncomputable def form (p : Fin (m*32)) (j : Fin 8) : AffineForm K Var :=
  AffineForm.var (block p j) - match locations len fits p with
    | .inl w => AffineForm.ofConst (if bit w j then (1 : K) else 0)
    | .inr n => AffineForm.var (slots n j)

noncomputable def equations : QuadraticSystem K Var where
  Eq := Fin (m*32) × Fin 8
  polynomial pos := (form len fits block slots pos.1 pos.2).toMvPolynomial
  degree pos := (AffineForm.totalDegree_toMvPolynomial_le _).trans (by decide)

theorem honest (a : Var → K) (v : Slot len → Byte)
    (source : ∀ n j, a (slots n j) = if bit (v n) j then 1 else 0)
    (ordered : ∀ n j, a (block n j) = if bit (readRef len v (locations len fits n)) j then 1 else 0) :
    (equations len fits block slots).Holds a := by
  rintro ⟨p,j⟩
  change MvPolynomial.eval a (form len fits block slots p j).toMvPolynomial = 0
  rw [AffineForm.eval_toMvPolynomial,form,AffineForm.eval_sub,AffineForm.eval_var,sub_eq_zero,ordered]
  cases h : locations len fits p with
  | inl w => cases vj : bit w j <;> simp [readRef,AffineForm.eval_ofConst,vj]
  | inr n => cases vj : bit (v n) j <;> simp [readRef,AffineForm.eval_var,source,vj]

theorem byte_binding [DecidableEq K] (a : Var → K) (v : Slot len → Byte)
    (localBits : ∀ p j, a (slots p j) = if bit (v p) j then 1 else 0)
    (satisfied : (equations len fits block slots).Holds a) (p : Fin (m*32)) (j : Fin 8) :
    decide (a (block p j) = 1) = bit (readRef len v (locations len fits p)) j := by
  have e := satisfied (p,j)
  change MvPolynomial.eval a (form len fits block slots p j).toMvPolynomial = 0 at e
  rw [AffineForm.eval_toMvPolynomial,form,AffineForm.eval_sub,AffineForm.eval_var,sub_eq_zero] at e
  cases h : locations len fits p with
  | inl w =>
    simp only [h,AffineForm.eval_ofConst] at e
    change decide (a (block p j) = 1) = bit w j
    cases he : bit w j <;> simp [e,he]
  | inr n =>
    simp only [h,AffineForm.eval_var,localBits] at e
    change decide (a (block p j) = 1) = bit (v n) j
    cases he : bit (v n) j <;> simp [e,he]

def tape [DecidableEq K] (a : Var → K) : Bits m := fun j i =>
  let pos := (finProdFinEquiv (m := 32) (n := 8)).symm i
  decide (a (block (finProdFinEquiv (j,pos.1)) pos.2) = 1)

theorem tape_eq [DecidableEq K] (a : Var → K) (v : Slot len → Byte)
    (localBits : ∀ n j, a (slots n j) = if bit (v n) j then 1 else 0)
    (sat : (equations len fits block slots).Holds a) :
    tape block a = bitTape (padded m (List.ofFn (packet len v)) ((size len v).le.trans fits)) := by
  rw [← realized_locations len fits v]
  funext j i
  obtain ⟨⟨k,t⟩,rfl⟩ := (finProdFinEquiv (m := 32) (n := 8)).surjective i
  simp only [tape,bitTape,Equiv.symm_apply_apply]
  exact byte_binding len fits block slots a v localBits sat (finProdFinEquiv (j,k)) t

theorem extract_packets [DecidableEq K] (a : Var → K) (v : Slot len → Byte)
    (localBits : ∀ n j, a (slots n j) = if bit (v n) j then 1 else 0)
    (sat : (equations len fits block slots).Holds a) :
    WalletBlockReader.extract B (tape block a) = some (List.ofFn (packet len v)) := by
  rw [tape_eq len fits block slots a v localBits sat]
  simpa only [List.length_ofFn] using
    WalletBlockReader.extract_honest (List.ofFn (packet len v)) ((size len v).le.trans fits)

end GordieHowe.Folding.WalletBlockRouting
