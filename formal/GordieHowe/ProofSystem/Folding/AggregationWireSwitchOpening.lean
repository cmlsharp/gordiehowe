-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationWireHead
public import GordieHowe.ProofSystem.Folding.V2WalletHash
public import GordieHowe.SPBCS.Merkle.Multiproof

@[expose] public section

/-!
# Native recursive-switch opening bytes

`recursive_switch.h::switch_open` reads one sixteen-element column for each
sorted sampled position, then reads one 32-byte hash for each missing sibling.
The sibling order is the heap order of `Multiproof.sibNodes`: parents run from
`n-1` down to `1`, with their one missing child supplied when present. This is
also the order of `BasicMerkleTree::generate_compressed_proof`. The reader has
no serialized path count; the positions determine it.

The opening is checked with the existing `Multiproof.format`, whose oracle is
the native SHA-256 role-byte oracle. The caller supplies the sampled positions
and the expected root from the already parsed public transcript.
-/

namespace GordieHowe.Folding.AggregationWireSwitchOpening

open GordieHowe GordieHowe.SPBCS GordieHowe.QROM

/-- The native preconditions checked before any column read. -/
structure Valid (n : ℕ) (js : List ℕ) : Prop where
  power : ∃ d, n = 2 ^ d
  nonempty : js ≠ []
  sorted : js.Pairwise (· < ·)
  inRange : ∀ j ∈ js, j < n

theorem Valid.nodup {n : ℕ} {js : List ℕ} (v : Valid n js) : js.Nodup :=
  v.sorted.nodup

theorem Valid.positive {n : ℕ} {js : List ℕ} (v : Valid n js) : 0 < n := by
  obtain ⟨d, rfl⟩ := v.power
  exact pow_pos (by decide : 0 < (2 : ℕ)) _

/-- Executable public-position guard. The `clog` check recognizes the
power-of-two public tree size in logarithmic time. -/
def validCheck (n : ℕ) (js : List ℕ) : Bool :=
  decide (0 < n) && decide (2 ^ Nat.clog 2 n = n) &&
    decide (js ≠ []) &&
    decide (js.Pairwise (· < ·)) &&
    decide (∀ j ∈ js, j < n)

theorem validCheck_iff (n : ℕ) (js : List ℕ) :
    validCheck n js = true ↔ Valid n js := by
  simp only [validCheck, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hn, hpow⟩, hne⟩, hs⟩, hr⟩
    exact ⟨⟨Nat.clog 2 n, hpow.symm⟩, hne, hs, hr⟩
  · intro v
    obtain ⟨d, hd⟩ := v.power
    refine ⟨⟨⟨⟨v.positive, ?_⟩, v.nonempty⟩, v.sorted⟩, v.inRange⟩
    rw [hd, Nat.clog_pow 2 d (by decide)]

/-- The sorted native input layer has exactly the selected leaf heap nodes. -/
theorem leaf_active_iff {n : ℕ} {js : List ℕ} (v : Valid n js)
    {j : ℕ} :
    Multiproof.inTree n js (n + j) ↔ j ∈ js := by
  rw [Multiproof.inTree_leaf_iff v.inRange (by omega)]
  constructor
  · rintro ⟨a, ha, heq⟩
    simpa [Nat.add_left_cancel_iff] using (show a = j by omega) ▸ ha
  · intro h
    exact ⟨j, h, rfl⟩

/-- Upward propagation of the C++ active layer is the existing multiproof
tree recurrence. -/
theorem parent_active_iff {n : ℕ} {js : List ℕ} {i : ℕ}
    (hi : 1 ≤ i) (hin : i < n) :
    Multiproof.inTree n js i ↔
      Multiproof.inTree n js (2 * i) ∨
        Multiproof.inTree n js (2 * i + 1) :=
  Multiproof.inTree_node_iff hi hin

/-- The C++ `i = n; i-- > 1` loop expressed recursively: visit a parent,
emit its one missing child when present, then visit the next lower parent. -/
def heapScan (n : ℕ) (js : List ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
    (if Multiproof.inTree n js (m + 1) then
      (Multiproof.sibling n js (m + 1)).toList else []) ++ heapScan n js m

theorem heapScan_eq_filter (n : ℕ) (js : List ℕ) (m : ℕ) :
    heapScan n js m =
      (((List.range (m + 1)).reverse.filter
        fun i => decide (Multiproof.inTree n js i)).filterMap
          (Multiproof.sibling n js)) := by
  induction m with
  | zero => simp [heapScan, Multiproof.inTree]
  | succ m ih =>
      rw [heapScan, List.range_succ, List.reverse_concat]
      by_cases h : Multiproof.inTree n js (m + 1)
      · simp only [h, List.filter_cons, decide_true, ↓reduceIte,
          List.filterMap_cons]
        rw [ih]
        cases Multiproof.sibling n js (m + 1) <;> simp
      · simp only [h, List.filter_cons, decide_false, ↓reduceIte]
        exact ih

/-- The native descending-parent scan emits exactly the positions consumed by
the existing spBCS compressed multiproof, with no permutation. -/
theorem heapScan_eq_sibNodes {n : ℕ} (hn : 0 < n) (js : List ℕ) :
    heapScan n js (n - 1) = Multiproof.sibNodes n js := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [Multiproof.sibNodes] using heapScan_eq_filter (m + 1) js m

/-- The four native active-child cases at one parent. In particular, when
both children are active, `switch_open` consumes neither sibling hash. -/
def pairSibling (n : ℕ) (js : List ℕ) (i : ℕ) : Option ℕ :=
  if Multiproof.inTree n js (2 * i) then
    if Multiproof.inTree n js (2 * i + 1) then none else some (2 * i + 1)
  else if Multiproof.inTree n js (2 * i + 1) then some (2 * i) else none

theorem pairSibling_eq (n : ℕ) (js : List ℕ) {i : ℕ}
    (hi : 1 ≤ i) (hin : i < n) :
    pairSibling n js i =
      if Multiproof.inTree n js i then Multiproof.sibling n js i else none := by
  have hp := Multiproof.inTree_node_iff (n := n) (js := js) hi hin
  by_cases hl : Multiproof.inTree n js (2 * i) <;>
    by_cases hr : Multiproof.inTree n js (2 * i + 1) <;>
    simp [pairSibling, Multiproof.sibling, hl, hr, hp]

/-- One recursive layer-pair emission per parent in descending heap order. -/
def pairScan (n : ℕ) (js : List ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => (pairSibling n js (m + 1)).toList ++ pairScan n js m

theorem pairScan_eq_heapScan (n : ℕ) (js : List ℕ) {m : ℕ} (hm : m < n) :
    pairScan n js m = heapScan n js m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [pairScan, heapScan, pairSibling_eq n js (by omega) hm]
      rw [ih (by omega)]
      split_ifs <;> rfl

/-- The per-parent active-child rule of `switch_open` yields precisely the
typed compressed-multiproof positions at every power-of-two tree size. -/
theorem pairScan_eq_sibNodes {n : ℕ} (hn : 0 < n) (js : List ℕ) :
    pairScan n js (n - 1) = Multiproof.sibNodes n js := by
  rw [pairScan_eq_heapScan n js (by omega), heapScan_eq_sibNodes hn]

/-- The active children of parent `p` in descending heap order, exactly the
order traversed by the native reverse scan of its current layer. -/
def childBlock (n : ℕ) (js : List ℕ) (p : ℕ) : List ℕ :=
  (if Multiproof.inTree n js (2 * p + 1) then [2 * p + 1] else []) ++
  (if Multiproof.inTree n js (2 * p) then [2 * p] else [])

/-- All active child nodes of parents `m, ..., 1`, in descending heap order.
The power-of-two layer intervals are consecutive in this order. -/
def activeDesc (n : ℕ) (js : List ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => childBlock n js (m + 1) ++ activeDesc n js m

/-- The constructed loop input is exactly all active non-root heap nodes up
through the children of parent `m`, listed by descending heap index. -/
theorem activeDesc_eq_filter (n : ℕ) (js : List ℕ) (m : ℕ) :
    activeDesc n js m =
      ((List.range (2 * m + 2)).reverse.filter
        fun i => decide (2 ≤ i ∧ Multiproof.inTree n js i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hr : List.range (2 * (m + 1) + 2) =
          List.range (2 * m + 2) ++ [2 * m + 2, 2 * m + 3] := by
        rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega,
          List.range_succ, List.range_succ]
        simp [List.append_assoc]
      rw [activeDesc, hr, List.reverse_append, List.filter_append]
      simp only [List.reverse_cons, List.reverse_nil]
      rw [← ih]
      have h0 : 2 * (m + 1) = 2 * m + 2 := by omega
      simp only [childBlock, h0]
      rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega]
      by_cases hr : Multiproof.inTree n js (2 * m + 3) <;>
        by_cases hl : Multiproof.inTree n js (2 * m + 2) <;>
        simp [hr, hl]

/-- The native `node ^ 1` sibling computation, expressed by parity. -/
def other (x : ℕ) : ℕ := if x % 2 = 1 then x - 1 else x + 1

theorem other_eq_xor (x : ℕ) : other x = x ^^^ 1 := by
  by_cases h : x % 2 = 1
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr h)]
    simp [other, h]
  · have hz : x % 2 = 0 := by omega
    rw [Nat.xor_one_of_even (Nat.even_iff.mpr hz)]
    simp [other, h]

/-- The adjacent-node pairing rule in `switch_open`: an odd node followed
immediately by its left sibling consumes both without a proof digest;
otherwise the node's XOR-1 sibling is transmitted. -/
def consume : List ℕ → List ℕ
  | [] => []
  | [x] => [other x]
  | x :: y :: xs =>
    if x % 2 = 1 ∧ y + 1 = x then consume xs
    else other x :: consume (y :: xs)
termination_by xs => xs.length

theorem activeDesc_bound (n : ℕ) (js : List ℕ) :
    ∀ m x, x ∈ activeDesc n js m → x ≤ 2 * m + 1 := by
  intro m
  induction m with
  | zero => simp [activeDesc]
  | succ m ih =>
      intro x hx
      simp only [activeDesc, List.mem_append] at hx
      rcases hx with hx | hx
      · by_cases hr : Multiproof.inTree n js (2 * (m + 1) + 1) <;>
          by_cases hl : Multiproof.inTree n js (2 * (m + 1)) <;>
          simp [childBlock, hr, hl] at hx <;> omega
      · have := ih x hx
        omega

private theorem consume_right (p : ℕ) (tail : List ℕ)
    (hb : ∀ x ∈ tail, x < 2 * p) :
    consume ((2 * p + 1) :: tail) = 2 * p :: consume tail := by
  cases tail with
  | nil => simp [consume, other]
  | cons y ys =>
      have hy := hb y (by simp)
      have hno : ¬((2 * p + 1) % 2 = 1 ∧ y + 1 = 2 * p + 1) := by omega
      simp only [consume, hno, ↓reduceIte]
      congr 1
      simp [other]

private theorem consume_left (p : ℕ) (tail : List ℕ) :
    consume ((2 * p) :: tail) = (2 * p + 1) :: consume tail := by
  cases tail with
  | nil => simp [consume, other]
  | cons y ys =>
      have hno : ¬((2 * p) % 2 = 1 ∧ y + 1 = 2 * p) := by omega
      simp [consume, other]

private theorem consume_both (p : ℕ) (tail : List ℕ) :
    consume ((2 * p + 1) :: (2 * p) :: tail) = consume tail := by
  simp [consume, show (2 * p + 1) % 2 = 1 by omega]

/-- One contiguous pair of children consumes the same hash as the C++
per-parent four-case rule. The bound rules out a false pair across parents. -/
theorem consume_block (n : ℕ) (js : List ℕ) (p : ℕ) (tail : List ℕ)
    (hb : ∀ x ∈ tail, x < 2 * p) :
    consume (childBlock n js p ++ tail) =
      (pairSibling n js p).toList ++ consume tail := by
  by_cases hl : Multiproof.inTree n js (2 * p) <;>
    by_cases hr : Multiproof.inTree n js (2 * p + 1)
  · simp [childBlock, pairSibling, hl, hr, consume_both]
  · simp [childBlock, pairSibling, hl, hr, consume_left]
  · simp [childBlock, pairSibling, hl, hr, consume_right p tail hb]
  · simp [childBlock, pairSibling, hl, hr]

/-- The actual adjacent-node pairing loop and the parent scan emit the same
ordered list of missing sibling positions. -/
theorem consume_activeDesc (n : ℕ) (js : List ℕ) (m : ℕ) :
    consume (activeDesc n js m) = pairScan n js m := by
  induction m with
  | zero => simp [activeDesc, consume, pairScan]
  | succ m ih =>
      rw [activeDesc, consume_block, pairScan, ih]
      intro x hx
      have := activeDesc_bound n js m x hx
      omega

/-- For any positive tree size, including the native power-of-two case,
adjacent-node pairing in descending active heap order transmits exactly the
compressed multiproof siblings in the checker's order. -/
theorem consume_eq_sibNodes {n : ℕ} (hn : 0 < n) (js : List ℕ) :
    consume (activeDesc n js (n - 1)) = Multiproof.sibNodes n js := by
  rw [consume_activeDesc, pairScan_eq_sibNodes hn]

theorem consume_valid {n : ℕ} {js : List ℕ} (v : Valid n js) :
    consume (activeDesc n js (n - 1)) = Multiproof.sibNodes n js :=
  consume_eq_sibNodes v.positive js

/-- Direct statement of the native wire order: scan every active non-root
heap node below `2n` in descending order, apply the adjacent-sibling rule,
and obtain exactly the path-position list used by `Multiproof.format`. -/
theorem native_order {n : ℕ} (hn : 0 < n) (js : List ℕ) :
    consume (((List.range (2 * n)).reverse.filter
      fun i => decide (2 ≤ i ∧ Multiproof.inTree n js i))) =
        Multiproof.sibNodes n js := by
  have hsize : 2 * (n - 1) + 2 = 2 * n := by omega
  simpa only [activeDesc_eq_filter, hsize] using consume_eq_sibNodes hn js

/-- Raw 32-byte digests, with no count or tag, in the exact proof order. -/
def siblingBytes (n : ℕ) (js : List ℕ) :
    Codec (Fin (Multiproof.sibNodes n js).length → Digest 32) :=
  (Codec.framed [] ((Multiproof.sibNodes n js).length * 32)).mapEquiv
    (Codec.chunks (Multiproof.sibNodes n js).length 32).symm

/-- The native opening writes sixteen field elements per sampled position,
then the missing SHA-256 sibling hashes in compressed heap order. -/
def reader {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (n : ℕ) (js : List ℕ) :
    Codec ((Fin (js.length * 16) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)) :=
  (V2ResponseReplay.rawFieldArray FB (js.length * 16)).prod (siblingBytes n js)

/-- Strict native opening entry point: reject an invalid public size or
position list before consuming any column or sibling bytes. -/
def parseNative {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (n : ℕ) (js : List ℕ) (raw : List Byte) :
    Option (((Fin (js.length * 16) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)) × List Byte) :=
  if validCheck n js then (reader FB n js).parse raw else none

theorem parseNative_valid {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    {n : ℕ} {js : List ℕ} {raw tail : List Byte}
    {v : (Fin (js.length * 16) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)}
    (ok : parseNative FB n js raw = some (v, tail)) :
    Valid n js ∧ (reader FB n js).parse raw = some (v, tail) := by
  unfold parseNative at ok
  split_ifs at ok with hv
  · exact ⟨(validCheck_iff n js).mp hv, ok⟩

theorem parseNative_invalid {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    {n : ℕ} {js : List ℕ} (hv : ¬ Valid n js) (raw : List Byte) :
    parseNative FB n js raw = none := by
  simp [parseNative, (validCheck_iff n js).not.mpr hv]

/-- The column at a sampled position, in the native inner row order. -/
def column {K : Type} {js : List ℕ} (xs : Fin (js.length * 16) → K)
    (p : Fin js.length) : Fin 16 → K :=
  fun r => xs (finProdFinEquiv (p, r))

/-- The typed spBCS leaf corresponding to the native unsalted switch column. -/
def leaf {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    {js : List ℕ} (xs : Fin (js.length * 16) → K) (p : Fin js.length) :
    MerkleLeaf 0 (16 * fb) where
  salt := Fin.elim0
  column := Bytes.ofList ((V2ResponseReplay.rawFieldArray FB 16).ser (column xs p))

/-- The received sibling list occupies exactly the proof positions of the
existing compressed Merkle checker, in order. -/
def path {n : ℕ} {js : List ℕ}
    (ds : Fin (Multiproof.sibNodes n js).length → Digest 32) : List (Digest 32) :=
  List.ofFn ds

def leaves {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    {js : List ℕ} (xs : Fin (js.length * 16) → K) :
    List (MerkleLeaf 0 (16 * fb)) :=
  List.ofFn (leaf FB xs)

theorem leaves_length {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    {js : List ℕ} (xs : Fin (js.length * 16) → K) :
    (leaves FB xs).length = js.length := by simp [leaves]

theorem path_length {n : ℕ} {js : List ℕ}
    (ds : Fin (Multiproof.sibNodes n js).length → Digest 32) :
    (path ds).length = (Multiproof.sibNodes n js).length := by simp [path]

/-- Successful parsing identifies the exact consumed byte prefix. In
particular, the path hashes cannot be permuted or padded. -/
theorem read_prefix {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    {n : ℕ} {js : List ℕ} {raw tail : List Byte}
    {v : (Fin (js.length * 16) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)}
    (ok : (reader FB n js).parse raw = some (v, tail)) :
    raw = (V2ResponseReplay.rawFieldArray FB (js.length * 16)).ser v.1 ++
      List.ofFn ((Codec.chunks (Multiproof.sibNodes n js).length 32).symm v.2) ++ tail := by
  have h := (reader FB n js).ser_parse ok
  simpa [reader, siblingBytes, Codec.prod, Codec.mapEquiv, Codec.mapPartial,
    Codec.framed] using h

/-- The parser is complete on honest columns and sibling digests. -/
theorem read_honest {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (n : ℕ) (js : List ℕ)
    (v : (Fin (js.length * 16) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)) (tail : List Byte) :
    (reader FB n js).parse ((reader FB n js).ser v ++ tail) = some (v, tail) :=
  (reader FB n js).parse_ser v tail

/-- The exact native byte charge of one opening, with no hidden path-count
field or per-column framing. -/
theorem bytes_length {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (n : ℕ) (js : List ℕ)
    (v : (Fin (js.length * 16) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)) :
    ((reader FB n js).ser v).length =
      js.length * 16 * fb + (Multiproof.sibNodes n js).length * 32 := by
  simp [reader, siblingBytes, Codec.prod, Codec.mapEquiv, Codec.mapPartial,
    Codec.framed, SwitchFlatFormat.rawFields_length]

/-- The path has exactly one digest per native scanned sibling position. -/
theorem path_scanned_length {n : ℕ} (hn : 0 < n) (js : List ℕ)
    (ds : Fin (Multiproof.sibNodes n js).length → Digest 32) :
    (path ds).length = (heapScan n js (n - 1)).length := by
  rw [path_length, heapScan_eq_sibNodes hn]

theorem path_native_length {n : ℕ} {js : List ℕ} (v : Valid n js)
    (ds : Fin (Multiproof.sibNodes n js).length → Digest 32) :
    (path ds).length = (consume (activeDesc n js (n - 1))).length := by
  rw [path_length, consume_valid v]

/-- The role byte and bytes hashed for every native column are exactly the
spBCS leaf query under the SHA-256 oracle. -/
theorem leaf_hash {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    {js : List ℕ} (xs : Fin (js.length * 16) → K) (p : Fin js.length) :
    (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 16 * fb) (extra := 0)
      (.leaf (Fin.elim0) (leaf FB xs p).column)).digest =
      V2WalletHash.SHA256.digest
        (1 :: (V2ResponseReplay.rawFieldArray FB 16).ser (column xs p)) := by
  have hlen : ((V2ResponseReplay.rawFieldArray FB 16).ser (column xs p)).length ≤
      16 * fb := by
    simp [SwitchFlatFormat.rawFields_length]
  have hbytes : (leaf FB xs p).column.toList =
      (V2ResponseReplay.rawFieldArray FB 16).ser (column xs p) := by
    exact Bytes.toList_ofList hlen
  simp [V2WalletHash.oracle, hbytes]

theorem node_hash (cap : ℕ) (a b : Digest 32) :
    (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := cap) (extra := 0)
      (.node a b)).digest =
      V2WalletHash.SHA256.digest (2 :: List.ofFn a ++ List.ofFn b) := rfl

/-- For a native-valid position list, the existing compressed checker adds
only the root equation: all index, leaf and path lengths follow from the
strict reader's types. -/
theorem check_iff_root {K : Type} {fb n : ℕ} (FB : Codec.FieldBytes K fb)
    {js : List ℕ} (hv : Valid n js) (rt : Digest 32)
    (xs : Fin (js.length * 16) → K)
    (ds : Fin (Multiproof.sibNodes n js).length → Digest 32) :
    (Multiproof.format : MerkleFormat 32 0 0 (16 * fb) 0).Check
      V2WalletHash.oracle n rt js (leaves FB xs) (path ds) ↔
      (Multiproof.treeProg (kS := 0) (e := 0) n js (leaves FB xs) (path ds)).run
        (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 16 * fb) (extra := 0)) = some rt := by
  constructor
  · exact MerkleFormat.Check.root_eq
  · intro hroot
    exact ⟨hv.nodup, hv.inRange, leaves_length FB xs, path_length ds, hroot⟩

/-- A successful native byte read plus the actual SHA Merkle-root equation
produces the typed compressed opening used by the spBCS verifier. -/
theorem accepted_of_read {K : Type} {fb n : ℕ} (FB : Codec.FieldBytes K fb)
    {js : List ℕ} (hv : Valid n js) (rt : Digest 32)
    {raw tail : List Byte}
    {v : (Fin (js.length * 16) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)}
    (ok : (reader FB n js).parse raw = some (v, tail))
    (hroot : (Multiproof.treeProg (kS := 0) (e := 0) n js
        (leaves FB v.1) (path v.2)).run
          (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 16 * fb) (extra := 0)) =
          some rt) :
    raw = (reader FB n js).ser v ++ tail ∧
      (Multiproof.format : MerkleFormat 32 0 0 (16 * fb) 0).Check
        V2WalletHash.oracle n rt js (leaves FB v.1) (path v.2) := by
  exact ⟨(reader FB n js).ser_parse ok,
    (check_iff_root FB hv rt v.1 v.2).mpr hroot⟩

/-- The strict public guard and parsed bytes yield a typed spBCS opening.
This is the direct handoff for the outer native wire decoder. -/
theorem accepted_of_parseNative {K : Type} {fb n : ℕ}
    (FB : Codec.FieldBytes K fb) {js : List ℕ} (rt : Digest 32)
    {raw tail : List Byte}
    {v : (Fin (js.length * 16) → K) ×
      (Fin (Multiproof.sibNodes n js).length → Digest 32)}
    (ok : parseNative FB n js raw = some (v, tail))
    (hroot : (Multiproof.treeProg (kS := 0) (e := 0) n js
        (leaves FB v.1) (path v.2)).run
          (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 16 * fb) (extra := 0)) =
          some rt) :
    Valid n js ∧ raw = (reader FB n js).ser v ++ tail ∧
      (Multiproof.format : MerkleFormat 32 0 0 (16 * fb) 0).Check
        V2WalletHash.oracle n rt js (leaves FB v.1) (path v.2) := by
  obtain ⟨hv, hread⟩ := parseNative_valid FB ok
  obtain ⟨hprefix, hcheck⟩ := accepted_of_read FB hv rt hread hroot
  exact ⟨hv, hprefix, hcheck⟩

/-- Small kernel-evaluated order and malformed-position examples. -/
example : validCheck 8 [0, 3, 5] = true := by decide +kernel
example : Multiproof.sibNodes 8 [0, 3, 5] = [12, 10, 9, 7] := by decide +kernel
example : validCheck 8 [3, 3] = false := by decide +kernel

end GordieHowe.Folding.AggregationWireSwitchOpening
