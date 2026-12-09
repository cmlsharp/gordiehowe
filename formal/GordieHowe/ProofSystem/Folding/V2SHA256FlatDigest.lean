-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256FlatCompress
public import GordieHowe.ProofSystem.Folding.V2SHA256OutputPacking

@[expose] public section

/-!
# One quadratic system for a padded SHA-256 byte tape

The system uses the actual Boolean byte cells as its primary inputs. Its
word inputs are pure big-endian wire permutations. Each compression is the
full 64-round symbolic DAG; the final 256 output bits are all roots of one
finite quadratic system. The length is fixed by the byte tape's array size.
-/

namespace GordieHowe.Folding.V2SHA256FlatDigest

open V2WalletHash GordieHowe.QROM
open V2SHA256GateCore V2SHA256WordGates V2SHA256RoundGates
open V2SHA256AdvanceGates V2SHA256FlatCompress V2SHA256BytePacking
open V2SHA256CompressTrace
open scoped Classical

abbrev ByteCell (p : Array Byte) := Fin p.size × Fin 8

def byteWires (p : Array Byte) (b : Fin (p.size / 64))
    (i : Fin 16) : ByteWires (ByteCell p) := fun q j =>
  .input (⟨64 * b.val + 4 * i.val + q.val,
    by have hb := b.isLt; have hi := i.isLt; have hq := q.isLt; omega⟩, j)

def blockWords (p : Array Byte) (b : Fin (p.size / 64)) :
    Window (ByteCell p) := fun i => packedWord (byteWires p b i)

/-- Canonical low-bit-first bits of the committed padded byte tape. -/
def nativeBits (p : Array Byte) (z : ByteCell p) : Bool :=
  (BitVec.ofNat 8 p[z.1.val].val).getLsbD z.2.val

theorem evalBV_blockWords_native (p : Array Byte)
    (b : Fin (p.size / 64)) (i : Fin 16) :
    evalBV (nativeBits p) (blockWords p b i) = (SHA256.wordAt p b i).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let q : Fin 32 := ⟨j, hj⟩
  change (evalBV (nativeBits p) (blockWords p b i)).getLsbD q.val =
    (SHA256.wordAt p b i).toBitVec.getLsbD q.val
  rw [evalBV_bit, wordAt_append]
  simp only [BitVec.getLsbD_append]
  dsimp only [q, Fin.val_mk]
  interval_cases j <;> simp [blockWords, packedWord, byteWires,
    nativeBits, byteAt, Gate.eval]

theorem evalWindow_blockWords_native (p : Array Byte)
    (b : Fin (p.size / 64)) :
    evalWindow (nativeBits p) (blockWords p b) = SHA256.wordAt p b := by
  funext i
  apply UInt32.toBitVec_inj.mp
  exact evalBV_blockWords_native p b i

def constWord {ι : Type} (x : UInt32) : Word ι := fun j =>
  if x.toBitVec.getLsbD j.val then .one else .zero

theorem evalBV_constWord {ι : Type} (bits : ι → Bool) (x : UInt32) :
    evalBV bits (constWord x) = x.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 32 := ⟨i, hi⟩
  change (evalBV bits (constWord x)).getLsbD j.val = x.toBitVec.getLsbD j.val
  rw [evalBV_bit]
  change Gate.eval bits (if x.toBitVec.getLsbD j.val then .one else .zero) =
    x.toBitVec.getLsbD j.val
  cases h : x.toBitVec.getLsbD j.val <;> simp [Gate.eval]

def initialWords (p : Array Byte) : Words (ByteCell p) :=
  ⟨constWord SHA256.iv.a, constWord SHA256.iv.b, constWord SHA256.iv.c,
   constWord SHA256.iv.d, constWord SHA256.iv.e, constWord SHA256.iv.f,
   constWord SHA256.iv.g, constWord SHA256.iv.h⟩

theorem evalState_initialWords (p : Array Byte)
    (bits : ByteCell p → Bool) :
    evalState bits (initialWords p) = SHA256.iv := by
  simp [initialWords, evalState, evalBV_constWord]

def symbolicState (p : Array Byte) : Words (ByteCell p) :=
  (List.finRange (p.size / 64)).foldl
    (fun state b => compressWords state (blockWords p b)) (initialWords p)

theorem evalState_fold (p : Array Byte) (bits : ByteCell p → Bool)
    (l : List (Fin (p.size / 64))) (s : Words (ByteCell p)) :
    evalState bits (l.foldl (fun state b => compressWords state (blockWords p b)) s) =
      l.foldl (fun state b => SHA256.compress state (evalWindow bits (blockWords p b)))
        (evalState bits s) := by
  induction l generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [ih, evalState_compressWords]

theorem evalState_symbolicState (p : Array Byte) (bits : ByteCell p → Bool) :
    evalState bits (symbolicState p) =
      (List.finRange (p.size / 64)).foldl
        (fun state b => SHA256.compress state (evalWindow bits (blockWords p b)))
        SHA256.iv := by
  rw [symbolicState, evalState_fold, evalState_initialWords]

theorem evalState_symbolicState_native (p : Array Byte) :
    evalState (nativeBits p) (symbolicState p) =
      (List.finRange (p.size / 64)).foldl
        (fun state b => SHA256.compress state (SHA256.wordAt p b)) SHA256.iv := by
  rw [evalState_symbolicState]
  simp only [evalWindow_blockWords_native]

/-- The byte-input DAG evaluates to the wallet's exact padded SHA-256 digest
for every message length. -/
theorem native_digest (msg : List Byte) :
    SHA256.digest msg =
      V2SHA256TwoBlock.stateDigest
        (evalState (nativeBits (SHA256.pad msg).toArray)
          (symbolicState (SHA256.pad msg).toArray)) := by
  unfold SHA256.digest
  dsimp only
  change V2SHA256TwoBlock.stateDigest
    ((List.finRange ((SHA256.pad msg).toArray.size / 64)).foldl
      (fun state b => SHA256.compress state
        (SHA256.wordAt (SHA256.pad msg).toArray b)) SHA256.iv) = _
  rw [evalState_symbolicState_native]

noncomputable irreducible_def roots (p : Array Byte) : Finset (Gate (ByteCell p)) :=
  Finset.univ.image (fun z : Fin 8 × Fin 32 => outWord (symbolicState p) z.1 z.2)

/-- SHA output gate equations, with common subexpressions represented once. -/
noncomputable irreducible_def equationCells (p : Array Byte) :
    Finset (Gate (ByteCell p)) :=
  (roots p).biUnion Gate.subterms

/-- Every committed source byte bit gets a cell, including bits that happen
not to influence a particular digest output. -/
noncomputable irreducible_def inputCells (p : Array Byte) :
    Finset (Gate (ByteCell p)) :=
  Finset.univ.image Gate.input

/-- Exactly the finite cells allocated by this SHA circuit. -/
noncomputable irreducible_def allocatedCells (p : Array Byte) :
    Finset (Gate (ByteCell p)) :=
  equationCells p ∪ inputCells p

abbrev Cell (p : Array Byte) := {g : Gate (ByteCell p) // g ∈ allocatedCells p}

noncomputable instance (p : Array Byte) : Fintype (Cell p) := inferInstance

theorem byteCell_count (p : Array Byte) : Fintype.card (ByteCell p) = 8 * p.size := by
  simp [ByteCell, Nat.mul_comm]

theorem mem_biUnion_subterms {ι : Type} [DecidableEq ι]
    (s : Finset (Gate ι)) (g : Gate ι) (hg : g ∈ s) :
    g ∈ s.biUnion Gate.subterms :=
  Finset.mem_biUnion.mpr ⟨g, hg, Gate.mem_subterms_self g⟩

theorem root_allocated (p : Array Byte) (g : Gate (ByteCell p))
    (hg : g ∈ roots p) : g ∈ allocatedCells p := by
  rw [allocatedCells]
  apply Finset.mem_union_left
  rw [equationCells]
  exact mem_biUnion_subterms (roots p) g hg

theorem input_allocated (p : Array Byte) (z : ByteCell p) :
    Gate.input z ∈ allocatedCells p := by
  rw [allocatedCells]
  apply Finset.mem_union_right
  rw [inputCells]
  exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩

theorem equation_subterm_allocated (p : Array Byte)
    (g : Gate (ByteCell p)) (hg : g ∈ equationCells p)
    (e : Gate (ByteCell p)) (he : e ∈ g.subterms) :
    e ∈ allocatedCells p := by
  rw [allocatedCells]
  apply Finset.mem_union_left
  rw [equationCells] at hg ⊢
  obtain ⟨r, hr, hgr⟩ := Finset.mem_biUnion.mp hg
  exact Finset.mem_biUnion.mpr
    ⟨r, hr, Gate.mem_subterms_trans r g e hgr he⟩

noncomputable def circuit (K : Type) [Field K] (p : Array Byte) :
    QuadraticSystem K (Gate (ByteCell p)) := systemMany (roots p)

theorem equation_count (K : Type) [Field K] (p : Array Byte) :
    Fintype.card (circuit K p).Eq = (equationCells p).card := by
  rw [equationCells]
  exact Fintype.card_coe ((roots p).biUnion Gate.subterms)

/-- A concrete finite variable universe: allocated SHA gate cells plus one
unused fallback for expressions outside the allocated DAG. -/
noncomputable def gateCell (p : Array Byte) (g : Gate (ByteCell p)) :
    Option (Cell p) := by
  classical
  exact dite (g ∈ allocatedCells p) (fun h => some ⟨g, h⟩) (fun _ => none)

noncomputable def finiteHonest {K : Type} [Field K] (p : Array Byte)
    (bits : ByteCell p → Bool) : Option (Cell p) → K
  | none => 0
  | some g => honest bits g.1

theorem finiteHonest_gate {K : Type} [Field K] (p : Array Byte)
    (bits : ByteCell p → Bool) (g : Gate (ByteCell p))
    (hg : g ∈ allocatedCells p) :
    finiteHonest (K := K) p bits (gateCell p g) = honest bits g := by
  simp [gateCell, finiteHonest, hg]

noncomputable def finiteCircuit (K : Type) [Field K] (p : Array Byte) :
    QuadraticSystem K (Option (Cell p)) :=
  (circuit K p).rename (gateCell p)

/-- Linear public-byte constraints on the same finite SHA gate cells. For
private message bytes the caller instead identifies the corresponding input
cells with its source tape. -/
noncomputable def fixedByteCircuit (K : Type) [Field K] (p : Array Byte) :
    QuadraticSystem K (Option (Cell p)) where
  Eq := ByteCell p
  polynomial z := MvPolynomial.X (gateCell p (.input z)) -
    MvPolynomial.C (boolVal (nativeBits p z))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def fixedDigestCircuit (K : Type) [Field K] (p : Array Byte) :
    QuadraticSystem K (Option (Cell p)) :=
  (finiteCircuit K p).and (fixedByteCircuit K p)

/-- External committed byte-bit cells and the finite SHA gate cells live in
one variable universe. The link equations let a larger verifier reuse its
source cells without copying unconstrained SHA inputs. -/
abbrev LinkedCell (p : Array Byte) := ByteCell p ⊕ Option (Cell p)

noncomputable def inputLinkCircuit (K : Type) [Field K] (p : Array Byte) :
    QuadraticSystem K (LinkedCell p) where
  Eq := ByteCell p
  polynomial z := MvPolynomial.X (Sum.inr (gateCell p (.input z))) -
    MvPolynomial.X (Sum.inl z)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def linkedCircuit (K : Type) [Field K] (p : Array Byte) :
    QuadraticSystem K (LinkedCell p) :=
  ((finiteCircuit K p).rename Sum.inr).and (inputLinkCircuit K p)

noncomputable def linkedHonest {K : Type} [Field K] (p : Array Byte)
    (bits : ByteCell p → Bool) : LinkedCell p → K
  | .inl z => boolVal (bits z)
  | .inr g => finiteHonest p bits g

theorem fixedByteCircuit_inputBits {K : Type} [Field K] (p : Array Byte)
    (a : Option (Cell p) → K) (h : (fixedByteCircuit K p).Holds a) :
    inputBits (a ∘ gateCell p) = nativeBits p := by
  funext z
  have hz := h z
  simp only [fixedByteCircuit, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C] at hz
  have hv : a (gateCell p (.input z)) = boolVal (nativeBits p z) :=
    sub_eq_zero.mp hz
  cases hb : nativeBits p z <;>
    simp [inputBits, boolVal, hb, hv]

theorem finiteHonest_holds {K : Type} [Field K] (p : Array Byte)
    (bits : ByteCell p → Bool) :
    (finiteCircuit K p).Holds (finiteHonest p bits) := by
  apply (QuadraticSystem.holds_rename (circuit K p) (gateCell p)
    (finiteHonest p bits)).mpr
  intro ⟨g, hg⟩
  have hge : g ∈ equationCells p := by
    rw [equationCells]
    exact hg
  change MvPolynomial.eval (finiteHonest p bits ∘ gateCell p)
    (g.equation (K := K)) = 0
  rw [Gate.equation_eval_congr g
    (finiteHonest p bits ∘ gateCell p) (honest bits) (by
      intro e he
      exact finiteHonest_gate p bits e
        (equation_subterm_allocated p g hge e he))]
  exact V2SHA256GateCore.honest_holds_many (K := K) (roots p) bits ⟨g, hg⟩

theorem fixedByteCircuit_honest {K : Type} [Field K] (p : Array Byte) :
    (fixedByteCircuit K p).Holds (finiteHonest p (nativeBits p)) := by
  intro z
  simp only [fixedByteCircuit, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  rw [finiteHonest_gate p (nativeBits p) (.input z) (input_allocated p z)]
  simp [honest, Gate.eval]

theorem fixedDigestCircuit_honest {K : Type} [Field K] (p : Array Byte) :
    (fixedDigestCircuit K p).Holds (finiteHonest p (nativeBits p)) := by
  exact (QuadraticSystem.holds_and (finiteCircuit K p) (fixedByteCircuit K p)
    (finiteHonest p (nativeBits p))).mpr
      ⟨finiteHonest_holds p (nativeBits p), fixedByteCircuit_honest p⟩

theorem linkedCircuit_honest {K : Type} [Field K] (p : Array Byte)
    (bits : ByteCell p → Bool) :
    (linkedCircuit K p).Holds (linkedHonest p bits) := by
  apply (QuadraticSystem.holds_and
    ((finiteCircuit K p).rename Sum.inr) (inputLinkCircuit K p)
    (linkedHonest p bits)).mpr
  constructor
  · apply (QuadraticSystem.holds_rename (finiteCircuit K p) Sum.inr
      (linkedHonest p bits)).mpr
    exact finiteHonest_holds p bits
  · intro z
    simp only [inputLinkCircuit, MvPolynomial.eval_sub, MvPolynomial.eval_X,
      linkedHonest]
    rw [finiteHonest_gate p bits (.input z) (input_allocated p z)]
    simp [honest, Gate.eval]

theorem linkedCircuit_input_eq {K : Type} [Field K] (p : Array Byte)
    (a : LinkedCell p → K) (h : (linkedCircuit K p).Holds a)
    (z : ByteCell p) :
    a (.inr (gateCell p (.input z))) = a (.inl z) := by
  have hl := (QuadraticSystem.holds_and
    ((finiteCircuit K p).rename Sum.inr) (inputLinkCircuit K p) a).mp h
  have hz := hl.2 z
  simp only [inputLinkCircuit, MvPolynomial.eval_sub, MvPolynomial.eval_X] at hz
  exact sub_eq_zero.mp hz

theorem finite_cell_count (p : Array Byte) :
    Fintype.card (Option (Cell p)) = (allocatedCells p).card + 1 := by
  simp [Cell]

theorem finite_equation_count (K : Type) [Field K] (p : Array Byte) :
    Fintype.card (finiteCircuit K p).Eq = (equationCells p).card := by
  exact equation_count K p

theorem honest_holds {K : Type} [Field K] (p : Array Byte)
    (bits : ByteCell p → Bool) :
    (circuit K p).Holds (honest bits) := honest_holds_many (roots p) bits

theorem sound {K : Type} [Field K] (p : Array Byte)
    (a : Gate (ByteCell p) → K) (h : (circuit K p).Holds a)
    (i : Fin 8) (j : Fin 32) :
    a (outWord (symbolicState p) i j) =
      boolVal ((stateWord
        ((List.finRange (p.size / 64)).foldl
          (fun state b => SHA256.compress state
            (evalWindow (inputBits a) (blockWords p b))) SHA256.iv) i).toBitVec.getLsbD j.val) := by
  have hr : outWord (symbolicState p) i j ∈ roots p :=
    by rw [roots]; exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hs := sound_many (roots := roots p) a h (outWord (symbolicState p) i j) hr
  rw [← evalBV_bit (inputBits a) (outWord (symbolicState p) i) j] at hs
  rw [← evalState_outWord (inputBits a) (symbolicState p) i] at hs
  rw [evalState_symbolicState] at hs
  exact hs

/-- Once the committed input bits are tied to the public padded byte tape,
the same quadratic system forces every bit of the exact native digest. -/
theorem sound_native_digest_bit {K : Type} [Field K] (msg : List Byte)
    (a : Gate (ByteCell (SHA256.pad msg).toArray) → K)
    (h : (circuit K (SHA256.pad msg).toArray).Holds a)
    (hbytes : inputBits a = nativeBits (SHA256.pad msg).toArray)
    (i : Fin 32) (j : Fin 8) :
    a (V2SHA256OutputPacking.digestGate
        (symbolicState (SHA256.pad msg).toArray) i j) =
      boolVal ((BitVec.ofNat 8 (SHA256.digest msg i).val).getLsbD j.val) := by
  let p := (SHA256.pad msg).toArray
  let wi : Fin 8 := ⟨i.val / 4, by have := i.isLt; omega⟩
  let bj : Fin 32 := ⟨8 * (3 - i.val % 4) + j.val,
    by have := i.isLt; have := j.isLt; omega⟩
  have hs := sound p a h wi bj
  rw [hbytes] at hs
  dsimp only [p] at hs
  simp only [evalWindow_blockWords_native] at hs
  rw [← evalState_symbolicState_native] at hs
  have hd := V2SHA256OutputPacking.stateDigest_bit
    (evalState (nativeBits p) (symbolicState p)) i j
  rw [← native_digest msg] at hd
  change a (outWord (symbolicState p) wi bj) = _
  exact hs.trans (congrArg boolVal hd.symm)

/-- Soundness on the finite allocated-cell variable type used by circuit
lowering. A fallback cell is present in the type but never changes the
renamed polynomial equations. -/
theorem finite_sound {K : Type} [Field K] (p : Array Byte)
    (a : Option (Cell p) → K) (h : (finiteCircuit K p).Holds a)
    (i : Fin 8) (j : Fin 32) :
    a (gateCell p (outWord (symbolicState p) i j)) =
      boolVal ((stateWord
        ((List.finRange (p.size / 64)).foldl
          (fun state b => SHA256.compress state
            (evalWindow (inputBits (a ∘ gateCell p)) (blockWords p b)))
          SHA256.iv) i).toBitVec.getLsbD j.val) := by
  have h' : (circuit K p).Holds (a ∘ gateCell p) := by
    exact (QuadraticSystem.holds_rename (circuit K p) (gateCell p) a).mp h
  exact sound p (a ∘ gateCell p) h' i j

theorem finite_sound_native_digest_bit {K : Type} [Field K] (msg : List Byte)
    (a : Option (Cell (SHA256.pad msg).toArray) → K)
    (h : (finiteCircuit K (SHA256.pad msg).toArray).Holds a)
    (hbytes : inputBits (a ∘ gateCell (SHA256.pad msg).toArray) =
      nativeBits (SHA256.pad msg).toArray)
    (i : Fin 32) (j : Fin 8) :
    a (gateCell (SHA256.pad msg).toArray
      (V2SHA256OutputPacking.digestGate
        (symbolicState (SHA256.pad msg).toArray) i j)) =
      boolVal ((BitVec.ofNat 8 (SHA256.digest msg i).val).getLsbD j.val) := by
  have h' : (circuit K (SHA256.pad msg).toArray).Holds
      (a ∘ gateCell (SHA256.pad msg).toArray) := by
    exact (QuadraticSystem.holds_rename
      (circuit K (SHA256.pad msg).toArray)
      (gateCell (SHA256.pad msg).toArray) a).mp h
  exact sound_native_digest_bit msg (a ∘ gateCell (SHA256.pad msg).toArray)
    h' hbytes i j

theorem linkedCircuit_sound_native_digest_bit {K : Type} [Field K]
    (msg : List Byte)
    (a : LinkedCell (SHA256.pad msg).toArray → K)
    (h : (linkedCircuit K (SHA256.pad msg).toArray).Holds a)
    (hsource : ∀ z : ByteCell (SHA256.pad msg).toArray,
      a (.inl z) = boolVal (nativeBits (SHA256.pad msg).toArray z))
    (i : Fin 32) (j : Fin 8) :
    a (.inr (gateCell (SHA256.pad msg).toArray
      (V2SHA256OutputPacking.digestGate
        (symbolicState (SHA256.pad msg).toArray) i j))) =
      boolVal ((BitVec.ofNat 8 (SHA256.digest msg i).val).getLsbD j.val) := by
  let p := (SHA256.pad msg).toArray
  have hc := (QuadraticSystem.holds_and
    ((finiteCircuit K p).rename Sum.inr) (inputLinkCircuit K p) a).mp h
  have hf : (finiteCircuit K p).Holds (a ∘ Sum.inr) :=
    (QuadraticSystem.holds_rename (finiteCircuit K p) Sum.inr a).mp hc.1
  have hb : inputBits ((a ∘ Sum.inr) ∘ gateCell p) = nativeBits p := by
    funext z
    have hz := linkedCircuit_input_eq p a h z
    have hs := hsource z
    change a (.inr (gateCell p (.input z))) = a (.inl z) at hz
    change a (.inl z) = boolVal (nativeBits p z) at hs
    simp only [inputBits, Function.comp_apply, hz, hs]
    cases nativeBits p z <;> simp [boolVal]
  exact finite_sound_native_digest_bit msg (a ∘ Sum.inr) hf hb i j

/-- A satisfying assignment to the finite system with public byte
constraints has the exact wallet SHA digest. In particular, the 0x80 byte,
zero bytes, and length bytes of FIPS padding are enforced as equations. -/
theorem fixedDigestCircuit_sound_bit {K : Type} [Field K] (msg : List Byte)
    (a : Option (Cell (SHA256.pad msg).toArray) → K)
    (h : (fixedDigestCircuit K (SHA256.pad msg).toArray).Holds a)
    (i : Fin 32) (j : Fin 8) :
    a (gateCell (SHA256.pad msg).toArray
      (V2SHA256OutputPacking.digestGate
        (symbolicState (SHA256.pad msg).toArray) i j)) =
      boolVal ((BitVec.ofNat 8 (SHA256.digest msg i).val).getLsbD j.val) := by
  have hc := (QuadraticSystem.holds_and
    (finiteCircuit K (SHA256.pad msg).toArray)
    (fixedByteCircuit K (SHA256.pad msg).toArray) a).mp h
  exact finite_sound_native_digest_bit msg a hc.1
    (fixedByteCircuit_inputBits (SHA256.pad msg).toArray a hc.2) i j

end GordieHowe.Folding.V2SHA256FlatDigest
