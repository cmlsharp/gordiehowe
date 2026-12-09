-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchTerminalOmission
public import GordieHowe.ProofSystem.Folding.AggregationWireSwitchOpening

@[expose] public section

/-!
# Fifteen-element terminal opening transport

The short wire carries fifteen canonical 32-byte field values per selected
column and the unchanged native compressed-Merkle sibling sequence. Restoring
the omitted value creates the ordinary native sixteen-element opening before
the existing SHA-256 multiproof checker is called. The signed envelope and
its version byte are outside this local opening transport.
-/

namespace GordieHowe.Folding.SwitchTerminalWireCodec

set_option linter.unusedSectionVars false

open GordieHowe GordieHowe.SPBCS GordieHowe.QROM
open GordieHowe.Folding.SwitchTerminalOmission
open GordieHowe.Folding.AggregationWireSwitchOpening
open GordieHowe.PolyTest

variable {K : Type} [Field K] [DecidableEq K]

/-- One contiguous native-order array of fifteen fields per query. -/
def shortColumn {js : List ℕ} (ys : Fin (js.length * 15) → K)
    (p : Fin js.length) : Fin 15 → K :=
  fun i => ys (finProdFinEquiv (p, i))

/-- The column child value and four fold challenges fix the missing row. -/
noncomputable def expand {js : List ℕ} (r : Fin 4 → K)
    (target : Fin js.length → K) (ys : Fin (js.length * 15) → K) :
    Fin (js.length * 16) → K :=
  fun z =>
    let pair := finProdFinEquiv.symm z
    restore r (shortColumn ys pair.1) (target pair.1) pair.2

/-- Omit the pivot from each ordinary native column without changing order. -/
noncomputable def eraseFull {js : List ℕ} (r : Fin 4 → K)
    (xs : Fin (js.length * 16) → K) : Fin (js.length * 15) → K :=
  fun z =>
    let pair := finProdFinEquiv.symm z
    erase r (column xs pair.1) pair.2

theorem shortColumn_eraseFull {js : List ℕ} (r : Fin 4 → K)
    (xs : Fin (js.length * 16) → K) (p : Fin js.length) :
    shortColumn (eraseFull r xs) p = erase r (column xs p) := by
  funext i
  simp [shortColumn, eraseFull]

theorem column_expand {js : List ℕ} (r : Fin 4 → K)
    (target : Fin js.length → K) (ys : Fin (js.length * 15) → K)
    (p : Fin js.length) :
    column (expand r target ys) p =
      restore r (shortColumn ys p) (target p) := by
  funext i
  simp [column, expand]

theorem eraseFull_expand {js : List ℕ} (r : Fin 4 → K)
    (target : Fin js.length → K) (ys : Fin (js.length * 15) → K) :
    eraseFull r (expand r target ys) = ys := by
  funext z
  obtain ⟨⟨p, i⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp [eraseFull, column_expand, restore, erase_insert, shortColumn]

theorem expand_eraseFull {js : List ℕ} (r : Fin 4 → K)
    (target : Fin js.length → K) (xs : Fin (js.length * 16) → K)
    (hcheck : ∀ p : Fin js.length, Fold.mle (column xs p) r = target p) :
    expand r target (eraseFull r xs) = xs := by
  funext z
  generalize hpair : finProdFinEquiv.symm z = pair
  obtain ⟨p, i⟩ := pair
  have hz : finProdFinEquiv (p, i) = z :=
    by simpa only [hpair] using (finProdFinEquiv.apply_symm_apply z)
  calc
    expand r target (eraseFull r xs) z =
        restore r (shortColumn (eraseFull r xs) p) (target p) i := by
      rw [← hz]
      exact congrFun (column_expand r target (eraseFull r xs) p) i
    _ = column xs p i := by
      rw [shortColumn_eraseFull, honest_restore r (column xs p) (target p) (hcheck p)]
    _ = xs z := by rw [← hz]; rfl

/-- Exact short-stage parser: no count word or sibling reordering. -/
def shortReader (FB : Codec.FieldBytes K 32) (n : ℕ) (js : List ℕ) :
    Codec ((Fin (js.length * 15) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)) :=
  (V2ResponseReplay.rawFieldArray FB (js.length * 15)).prod (siblingBytes n js)

/-- Apply the same public size, sorting, and range guard as the native reader. -/
def parseShortNative (FB : Codec.FieldBytes K 32) (n : ℕ)
    (js : List ℕ) (raw : List Byte) :
    Option (((Fin (js.length * 15) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)) × List Byte) :=
  if validCheck n js then (shortReader FB n js).parse raw else none

theorem parseShortNative_valid (FB : Codec.FieldBytes K 32)
    {n : ℕ} {js : List ℕ} {raw tail : List Byte}
    {v : (Fin (js.length * 15) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)}
    (ok : parseShortNative FB n js raw = some (v, tail)) :
    Valid n js ∧ (shortReader FB n js).parse raw = some (v, tail) := by
  unfold parseShortNative at ok
  split_ifs at ok with hv
  · exact ⟨(validCheck_iff n js).mp hv, ok⟩

noncomputable def expandOpening {n : ℕ} {js : List ℕ} (r : Fin 4 → K)
    (target : Fin js.length → K)
    (v : (Fin (js.length * 15) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)) :
    (Fin (js.length * 16) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32) :=
  (expand r target v.1, v.2)

theorem expandOpening_path {n : ℕ} {js : List ℕ} (r : Fin 4 → K)
    (target : Fin js.length → K)
    (v : (Fin (js.length * 15) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)) :
    (expandOpening r target v).2 = v.2 := rfl

/-- A valid short parse expands to bytes accepted by the existing native
opening reader, with precisely the original digest array and untouched tail. -/
theorem read_expand (FB : Codec.FieldBytes K 32) (n : ℕ) (js : List ℕ)
    (r : Fin 4 → K) (target : Fin js.length → K)
    (v : (Fin (js.length * 15) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32))
    (raw tail : List Byte)
    (hread : (shortReader FB n js).parse raw = some (v, tail)) :
    raw = (shortReader FB n js).ser v ++ tail ∧
      (reader FB n js).parse
        ((reader FB n js).ser (expandOpening r target v) ++ tail) =
        some (expandOpening r target v, tail) := by
  exact ⟨(shortReader FB n js).ser_parse hread,
    (reader FB n js).parse_ser _ tail⟩

theorem parseShortNative_expand (FB : Codec.FieldBytes K 32)
    (n : ℕ) (js : List ℕ) (r : Fin 4 → K)
    (target : Fin js.length → K)
    (v : (Fin (js.length * 15) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32))
    (raw tail : List Byte)
    (hread : parseShortNative FB n js raw = some (v, tail)) :
    Valid n js ∧
      parseNative FB n js
        ((reader FB n js).ser (expandOpening r target v) ++ tail) =
        some (expandOpening r target v, tail) := by
  obtain ⟨hv, _⟩ := parseShortNative_valid FB hread
  refine ⟨hv, ?_⟩
  simp [parseNative, (validCheck_iff n js).mpr hv,
    (reader FB n js).parse_ser]

theorem short_bytes_length (FB : Codec.FieldBytes K 32) (n : ℕ)
    (js : List ℕ)
    (v : (Fin (js.length * 15) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)) :
    ((shortReader FB n js).ser v).length =
      js.length * 15 * 32 + (Multiproof.sibNodes n js).length * 32 := by
  simp [shortReader, siblingBytes, Codec.prod, Codec.mapEquiv,
    Codec.mapPartial, Codec.framed, SwitchFlatFormat.rawFields_length]

/-- Relative to the ordinary opening, exactly one 32-byte field element is
saved per query. The compressed sibling byte charge is unchanged. -/
theorem bytes_saved (FB : Codec.FieldBytes K 32) (n : ℕ) (js : List ℕ)
    (r : Fin 4 → K) (target : Fin js.length → K)
    (v : (Fin (js.length * 15) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)) :
    ((reader FB n js).ser (expandOpening r target v)).length =
      ((shortReader FB n js).ser v).length + 32 * js.length := by
  rw [AggregationWireSwitchOpening.bytes_length, short_bytes_length]
  omega

theorem honest_native_bytes {n : ℕ} {js : List ℕ}
    (FB : Codec.FieldBytes K 32) (r : Fin 4 → K)
    (target : Fin js.length → K) (xs : Fin (js.length * 16) → K)
    (ds : Fin (Multiproof.sibNodes n js).length → Digest 32)
    (hcheck : ∀ p : Fin js.length, Fold.mle (column xs p) r = target p) :
    (reader FB n js).ser
      (expandOpening r target (eraseFull r xs, ds)) =
      (reader FB n js).ser (xs, ds) := by
  rw [show expandOpening r target (eraseFull r xs, ds) = (xs, ds) by
    simp [expandOpening, expand_eraseFull r target xs hcheck]]

/-- Honest short columns recover the identical native SHA-256 multiproof
inputs: the canonical sixteen-field leaf bytes and the sibling bytes. -/
theorem check_iff_honest {n : ℕ} {js : List ℕ}
    (FB : Codec.FieldBytes K 32) (r : Fin 4 → K)
    (target : Fin js.length → K) (xs : Fin (js.length * 16) → K)
    (ds : Fin (Multiproof.sibNodes n js).length → Digest 32)
    (root : Digest 32)
    (hcheck : ∀ p : Fin js.length, Fold.mle (column xs p) r = target p) :
    (Multiproof.format : MerkleFormat 32 0 0 (16 * 32) 0).Check
      V2WalletHash.oracle n root js
        (leaves FB (expand r target (eraseFull r xs))) (path ds) ↔
    (Multiproof.format : MerkleFormat 32 0 0 (16 * 32) 0).Check
      V2WalletHash.oracle n root js (leaves FB xs) (path ds) := by
  rw [expand_eraseFull r target xs hcheck]

/-- For any short input, the reconstructed SHA opening checks exactly when
some ordinary opening authenticates and satisfies all the terminal equations. -/
theorem check_iff_exists_full {n : ℕ} {js : List ℕ}
    (FB : Codec.FieldBytes K 32) (r : Fin 4 → K) (target : Fin js.length → K)
    (ys : Fin (js.length * 15) → K)
    (ds : Fin (Multiproof.sibNodes n js).length → Digest 32) (root : Digest 32) :
    (Multiproof.format : MerkleFormat 32 0 0 (16 * 32) 0).Check
      V2WalletHash.oracle n root js (leaves FB (expand r target ys)) (path ds) ↔
    ∃ xs : Fin (js.length * 16) → K, eraseFull r xs = ys ∧
      (∀ p : Fin js.length, Fold.mle (column xs p) r = target p) ∧
      (Multiproof.format : MerkleFormat 32 0 0 (16 * 32) 0).Check
        V2WalletHash.oracle n root js (leaves FB xs) (path ds) := by
  constructor
  · intro h
    exact ⟨_, eraseFull_expand r target ys, fun p => by rw [column_expand, restore_mle], h⟩
  · rintro ⟨xs, hwire, heq, hcheck⟩
    rw [← hwire, expand_eraseFull r target xs heq]
    exact hcheck

/-- The short-format flag occupies bit 6. Clearing only that bit yields the
canonical version used by the existing transcript and envelope reader. -/
def logicalVersion (v : UInt8) : UInt8 := v &&& 0xbf

set_option maxRecDepth 4096 in
theorem logicalVersion_short (v : UInt8) :
    logicalVersion (v ||| 0x40) = logicalVersion v := by
  simp only [logicalVersion]
  decide +revert

theorem logicalVersion_tags :
    (logicalVersion 0x42 = 0x02) ∧
    (logicalVersion 0x59 = 0x19) ∧
    (logicalVersion 0x5a = 0x1a) ∧
    (logicalVersion 0x5b = 0x1b) ∧
    (logicalVersion 0x5c = 0x1c) ∧
    (logicalVersion 0x5d = 0x1d) := by
  decide

end GordieHowe.Folding.SwitchTerminalWireCodec
