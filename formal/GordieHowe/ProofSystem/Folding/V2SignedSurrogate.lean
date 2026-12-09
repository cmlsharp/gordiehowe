-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedOpeningDisclosure

@[expose] public section

/-! The public H-column omission plan of `issued_signed_wallet_aggregate.h`. -/

namespace GordieHowe.Folding.V2SignedSurrogate

open GordieHowe.Folding.V2WalletWirePublicLayout
open GordieHowe.Folding.V2WalletWirePublicControls

abbrev Byte := GordieHowe.QROM.Byte

/-- Each run has a four-byte count followed by full 16-byte words or short
two-byte words. The ordinal counts field elements, in native row-major order. -/
def runHiddenBytes (hidden : ℕ) :
    ℕ → Bool → ℕ → List (Fin (2^32)) → List ℕ
  | _, _, _, [] => []
  | base, short, ordinal, r :: rs =>
      ((List.range r.val).flatMap fun j =>
        if (ordinal + j) % 34 < hidden then
          (List.range (if short then 2 else 16)).map fun b =>
            base + 4 + (if short then 2 else 16) * j + b
        else []) ++
      runHiddenBytes hidden
        (base + 4 + (if short then 2 else 16) * r.val)
        (!short) (ordinal + r.val) rs

/-- The first byte of each omitted full element encodes X=2 in the native
little-endian GF(2^128) basis. Every remaining omitted byte is zero. -/
def runFullStarts (hidden : ℕ) :
    ℕ → Bool → ℕ → List (Fin (2^32)) → List ℕ
  | _, _, _, [] => []
  | base, short, ordinal, r :: rs =>
      ((List.range r.val).flatMap fun j =>
        if (ordinal + j) % 34 < hidden && !short then
          [base + 4 + 16 * j]
        else []) ++
      runFullStarts hidden
        (base + 4 + (if short then 2 else 16) * r.val)
        (!short) (ordinal + r.val) rs

def hiddenSlots (c : Controls) (hidden : ℕ) : List ℕ :=
  (List.range (64 * hidden)).map (fun i => c.hStart + 28496 + i) ++
    runHiddenBytes hidden (hRunStart c) false 0 c.hRuns

def fullStarts (c : Controls) (hidden : ℕ) : List ℕ :=
  runFullStarts hidden (hRunStart c) false 0 c.hRuns

/-- Exact same-length placeholder packet used for the public native replay.
This is the unmerged version of the C++ gap list; merging adjacent gaps
does not change the selected byte addresses or their placeholder values. -/
def bytes (c : Controls) (hidden : ℕ) (original : List Byte) : List Byte :=
  List.ofFn fun i : Fin original.length =>
    if i.val ∈ hiddenSlots c hidden then
      if i.val ∈ fullStarts c hidden then 2 else 0
    else original[i.val]

theorem bytes_length (c : Controls) (hidden : ℕ) (original : List Byte) :
    (bytes c hidden original).length = original.length := by
  simp [bytes]

theorem bytes_get_outside (c : Controls) (hidden : ℕ)
    (original : List Byte) (i : Fin original.length)
    (hout : i.val ∉ hiddenSlots c hidden) :
    (bytes c hidden original)[i.val]'(by rw [bytes_length]; exact i.isLt) =
      original[i.val] := by
  simp [bytes, hout]

theorem bytes_get_inside (c : Controls) (hidden : ℕ)
    (original : List Byte) (i : Fin original.length)
    (hin : i.val ∈ hiddenSlots c hidden) :
    (bytes c hidden original)[i.val]'(by rw [bytes_length]; exact i.isLt) =
      if i.val ∈ fullStarts c hidden then 2 else 0 := by
  simp [bytes, hin]

theorem runHiddenBytes_ge (hidden : ℕ) (runs : List (Fin (2^32))) :
    ∀ (base : ℕ) (short : Bool) (ordinal i : ℕ),
      i ∈ runHiddenBytes hidden base short ordinal runs → base ≤ i := by
  induction runs with
  | nil =>
      intro base short ordinal i hi
      simp [runHiddenBytes] at hi
  | cons r rs ih =>
      intro base short ordinal i hi
      simp only [runHiddenBytes, List.mem_append] at hi
      rcases hi with hcurrent | htail
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hcurrent
        by_cases hselected : (ordinal + j) % 34 < hidden
        · simp only [if_pos hselected] at hj
          obtain ⟨b, _, hbeq⟩ := List.mem_map.mp hj
          omega
        · simp [hselected] at hj
      · have hge := ih
          (base + 4 + (if short then 2 else 16) * r.val)
          (!short) (ordinal + r.val) i htail
        omega

theorem hiddenSlots_ge (c : Controls) (hidden i : ℕ)
    (hi : i ∈ hiddenSlots c hidden) :
    c.hStart + 28496 ≤ i := by
  rcases List.mem_append.mp hi with hn | hr
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hn
    omega
  · have hge := runHiddenBytes_ge hidden c.hRuns
      (hRunStart c) false 0 i hr
    simp [hRunStart] at hge
    omega

/-- All source bytes before the H nonce remain unchanged; in particular
the A section and every transcript field read are literally copied. -/
theorem bytes_prefix (c : Controls) (hidden : ℕ)
    (original : List Byte) :
    (bytes c hidden original).take (c.hStart + 28496) =
      original.take (c.hStart + 28496) := by
  apply List.ext_getElem
  · simp [bytes_length]
  · intro i hi hj
    have hi : i < c.hStart + 28496 := by
      simp only [List.length_take, bytes_length] at hi
      omega
    have hiOrig : i < original.length := by
      simp only [List.length_take] at hj
      omega
    have hout : i ∉ hiddenSlots c hidden := by
      intro hmem
      have hge := hiddenSlots_ge c hidden i hmem
      omega
    simpa only [List.getElem_take] using
      bytes_get_outside c hidden original ⟨i, hiOrig⟩ hout

theorem runFullStarts_ge (hidden : ℕ) (runs : List (Fin (2^32))) :
    ∀ (base : ℕ) (short : Bool) (ordinal i : ℕ),
      i ∈ runFullStarts hidden base short ordinal runs → base ≤ i := by
  induction runs with
  | nil =>
      intro base short ordinal i hi
      simp [runFullStarts] at hi
  | cons r rs ih =>
      intro base short ordinal i hi
      simp only [runFullStarts, List.mem_append] at hi
      rcases hi with hcurrent | htail
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hcurrent
        by_cases hs : (ordinal + j) % 34 < hidden && !short
        · simp [hs] at hj
          omega
        · simp [hs] at hj
      · have hge := ih
          (base + 4 + (if short then 2 else 16) * r.val)
          (!short) (ordinal + r.val) i htail
        omega

/-- Within one run, exactly the leading byte of a selected full field word
belongs to the X=2 marker set. Later runs start beyond this word. -/
theorem fullStart_current_iff (hidden base ordinal : ℕ)
    (short : Bool) (r : Fin (2^32)) (rs : List (Fin (2^32)))
    (j b : ℕ) (hj : j < r.val)
    (hb : b < (if short then 2 else 16))
    (hselected : (ordinal + j) % 34 < hidden) :
    base + 4 + (if short then 2 else 16) * j + b ∈
      runFullStarts hidden base short ordinal (r :: rs) ↔
      short = false ∧ b = 0 := by
  let w := if short then 2 else 16
  constructor
  · intro hmem
    rcases List.mem_append.mp hmem with hcurrent | htail
    · obtain ⟨j', hj', hentry⟩ := List.mem_flatMap.mp hcurrent
      by_cases hs : (ordinal + j') % 34 < hidden && !short
      · simp [hs] at hentry
        have hshort : short = false := by
          cases short <;> simp at hs ⊢
        subst short
        have hblt : b < 16 := by simpa using hb
        have hbeq : base + 4 + 16 * j' = base + 4 + 16 * j + b := by
          simpa using hentry.symm
        exact ⟨rfl, by omega⟩
      · simp [hs] at hentry
    · have hge := runFullStarts_ge hidden rs
        (base + 4 + w * r.val) (!short) (ordinal + r.val)
        (base + 4 + w * j + b) (by simpa only [w] using htail)
      cases short <;> simp [w] at hb hge <;> omega
  · rintro ⟨hshort, hbzero⟩
    subst short
    subst b
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    simp [hselected]

theorem runFullStarts_head_lt (hidden base ordinal : ℕ)
    (short : Bool) (r : Fin (2^32)) (i : ℕ)
    (hi : i ∈ (List.range r.val).flatMap (fun j =>
      if (ordinal + j) % 34 < hidden && !short then
        [base + 4 + 16 * j]
      else [])) :
    i < base + 4 + (if short then 2 else 16) * r.val := by
  obtain ⟨j, hj, hentry⟩ := List.mem_flatMap.mp hi
  have hjlt : j < r.val := List.mem_range.mp hj
  by_cases hs : (ordinal + j) % 34 < hidden && !short
  · simp [hs] at hentry
    have hshort : short = false := by cases short <;> simp at hs ⊢
    subst short
    simp at *
    omega
  · simp [hs] at hentry

/-- For every unselected query, all 64 nonce bytes are copied from the
original packet. This holds for any validated public run list. -/
theorem unselected_nonce (c : Controls) (hidden : ℕ)
    (original : List Byte) (j : Fin 34) (k : Fin 64)
    (hj : hidden ≤ j.val)
    (hpos : c.hStart + 28496 + 64 * j.val + k.val < original.length) :
    (bytes c hidden original)[c.hStart + 28496 + 64 * j.val + k.val]'(by
      rw [bytes_length]; exact hpos) =
      original[c.hStart + 28496 + 64 * j.val + k.val] := by
  have hout : c.hStart + 28496 + 64 * j.val + k.val ∉
      hiddenSlots c hidden := by
    intro hmem
    rcases List.mem_append.mp hmem with hn | hr
    · obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hn
      simp only [List.mem_range] at hb
      omega
    · have hge := runHiddenBytes_ge hidden c.hRuns
        (hRunStart c) false 0 _ hr
      simp [hRunStart] at hge
      have := j.isLt
      have := k.isLt
      omega
  exact bytes_get_outside c hidden original ⟨_, hpos⟩ hout

/-- Selected nonces receive the same canonical zero placeholder as the
native C++ omitted-path reader. -/
theorem selected_nonce_zero (c : Controls) (hidden : ℕ)
    (original : List Byte) (j : Fin 34) (k : Fin 64)
    (hj : j.val < hidden)
    (hpos : c.hStart + 28496 + 64 * j.val + k.val < original.length) :
    (bytes c hidden original)[c.hStart + 28496 + 64 * j.val + k.val]'(by
      rw [bytes_length]; exact hpos) = 0 := by
  have hin : c.hStart + 28496 + 64 * j.val + k.val ∈
      hiddenSlots c hidden := by
    apply List.mem_append.mpr
    left
    apply List.mem_map.mpr
    refine ⟨64 * j.val + k.val, ?_, by omega⟩
    simp only [List.mem_range]
    have := k.isLt
    omega
  have hout : c.hStart + 28496 + 64 * j.val + k.val ∉
      fullStarts c hidden := by
    intro hmem
    have hge := runFullStarts_ge hidden c.hRuns
      (hRunStart c) false 0 _ hmem
    simp [fullStarts, hRunStart] at hge
    have := j.isLt
    have := k.isLt
    omega
  rw [bytes_get_inside c hidden original ⟨_, hpos⟩ hin]
  simp [hout]

/-- At a run head, a byte of an unselected column cannot be hidden by an
earlier element in that run or by any subsequent run. This follows from the
native fixed-width layout and the monotonically increasing run addresses. -/
theorem runHiddenBytes_not_mem_current (hidden base ordinal : ℕ)
    (short : Bool) (r : Fin (2^32)) (rs : List (Fin (2^32)))
    (j b : ℕ)
    (hj : j < r.val)
    (hb : b < (if short then 2 else 16))
    (hselected : hidden ≤ (ordinal + j) % 34) :
    base + 4 + (if short then 2 else 16) * j + b ∉
      runHiddenBytes hidden base short ordinal (r :: rs) := by
  let w := if short then 2 else 16
  intro hmem
  rcases List.mem_append.mp hmem with hcurrent | htail
  · obtain ⟨j', hj', hentry⟩ := List.mem_flatMap.mp hcurrent
    by_cases hs : (ordinal + j') % 34 < hidden
    · simp only [if_pos hs] at hentry
      obtain ⟨b', hb', heq⟩ := List.mem_map.mp hentry
      have hb' : b' < w := List.mem_range.mp hb'
      have heq' : base + 4 + w * j' + b' = base + 4 + w * j + b := by
        simpa only [w] using heq
      have hidx : j' = j := by
        cases short <;> simp [w] at hb hb' heq' <;> omega
      subst j'
      omega
    · simp [hs] at hentry
  · have hge := runHiddenBytes_ge hidden rs
      (base + 4 + w * r.val) (!short) (ordinal + r.val)
      (base + 4 + w * j + b) (by simpa only [w] using htail)
    cases short <;> simp [w] at hb hge <;> omega

theorem runHiddenBytes_head_lt (hidden base ordinal : ℕ)
    (short : Bool) (r : Fin (2^32))
    (i : ℕ)
    (hi : i ∈ (List.range r.val).flatMap (fun j =>
      if (ordinal + j) % 34 < hidden then
        (List.range (if short then 2 else 16)).map (fun b =>
          base + 4 + (if short then 2 else 16) * j + b)
      else [])) :
    i < base + 4 + (if short then 2 else 16) * r.val := by
  obtain ⟨j, hj, hentry⟩ := List.mem_flatMap.mp hi
  have hjlt : j < r.val := List.mem_range.mp hj
  by_cases hs : (ordinal + j) % 34 < hidden
  · simp only [if_pos hs] at hentry
    obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hentry
    have hblt : b < (if short then 2 else 16) := List.mem_range.mp hb
    cases short <;> simp at hbeq hblt ⊢ <;> omega
  · simp [hs] at hentry

/-- A byte of an unselected query within the public alternating run list.
The recursive tail constructor follows the same run start and ordinal
updates as `SignedWalletLayout::column_runs()`. -/
inductive UnselectedRowByte (hidden : ℕ) :
    ℕ → Bool → ℕ → List (Fin (2^32)) → ℕ → Prop where
  | head (base ordinal : ℕ) (short : Bool)
      (r : Fin (2^32)) (rs : List (Fin (2^32)))
      (j b : ℕ) (hj : j < r.val)
      (hb : b < (if short then 2 else 16))
      (hquery : hidden ≤ (ordinal + j) % 34) :
      UnselectedRowByte hidden base short ordinal (r :: rs)
        (base + 4 + (if short then 2 else 16) * j + b)
  | tail (base ordinal : ℕ) (short : Bool)
      (r : Fin (2^32)) (rs : List (Fin (2^32))) (i : ℕ)
      (h : UnselectedRowByte hidden
        (base + 4 + (if short then 2 else 16) * r.val)
        (!short) (ordinal + r.val) rs i) :
      UnselectedRowByte hidden base short ordinal (r :: rs) i

theorem UnselectedRowByte.ge {hidden base ordinal i : ℕ}
    {short : Bool} {runs : List (Fin (2^32))}
    (h : UnselectedRowByte hidden base short ordinal runs i) : base ≤ i := by
  induction h with
  | head base ordinal short r rs j b hj hb hquery => omega
  | tail base ordinal short r rs i h ih => omega

theorem UnselectedRowByte.not_hidden {hidden base ordinal i : ℕ}
    {short : Bool} {runs : List (Fin (2^32))}
    (h : UnselectedRowByte hidden base short ordinal runs i) :
    i ∉ runHiddenBytes hidden base short ordinal runs := by
  induction h with
  | head base ordinal short r rs j b hj hb hquery =>
      exact runHiddenBytes_not_mem_current hidden base ordinal short r rs
        j b hj hb hquery
  | tail base ordinal short r rs i h ih =>
      intro hmem
      rcases List.mem_append.mp hmem with hcurrent | htail
      · have hlt := runHiddenBytes_head_lt hidden base ordinal short r i hcurrent
        have hge := h.ge
        omega
      · exact ih htail

/-- The corresponding selected physical byte relation. -/
inductive SelectedRowByte (hidden : ℕ) :
    ℕ → Bool → ℕ → List (Fin (2^32)) → ℕ → Prop where
  | head (base ordinal : ℕ) (short : Bool)
      (r : Fin (2^32)) (rs : List (Fin (2^32)))
      (j b : ℕ) (hj : j < r.val)
      (hb : b < (if short then 2 else 16))
      (hquery : (ordinal + j) % 34 < hidden) :
      SelectedRowByte hidden base short ordinal (r :: rs)
        (base + 4 + (if short then 2 else 16) * j + b)
  | tail (base ordinal : ℕ) (short : Bool)
      (r : Fin (2^32)) (rs : List (Fin (2^32))) (i : ℕ)
      (h : SelectedRowByte hidden
        (base + 4 + (if short then 2 else 16) * r.val)
        (!short) (ordinal + r.val) rs i) :
      SelectedRowByte hidden base short ordinal (r :: rs) i

theorem SelectedRowByte.in_hidden {hidden base ordinal i : ℕ}
    {short : Bool} {runs : List (Fin (2^32))}
    (h : SelectedRowByte hidden base short ordinal runs i) :
    i ∈ runHiddenBytes hidden base short ordinal runs := by
  induction h with
  | head base ordinal short r rs j b hj hb hquery =>
      apply List.mem_append.mpr
      left
      apply List.mem_flatMap.mpr
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      simp only [if_pos hquery]
      apply List.mem_map.mpr
      exact ⟨b, List.mem_range.mpr hb, rfl⟩
  | tail base ordinal short r rs i h ih =>
      apply List.mem_append.mpr
      exact Or.inr ih

/-- Selected byte source with its native full/short lane and byte position
retained through every preceding public run. -/
inductive SelectedAt (hidden : ℕ) :
    ℕ → Bool → ℕ → List (Fin (2^32)) → ℕ → Bool → ℕ → Prop where
  | head (base ordinal : ℕ) (short : Bool)
      (r : Fin (2^32)) (rs : List (Fin (2^32)))
      (j b : ℕ) (hj : j < r.val)
      (hb : b < (if short then 2 else 16))
      (hquery : (ordinal + j) % 34 < hidden) :
      SelectedAt hidden base short ordinal (r :: rs)
        (base + 4 + (if short then 2 else 16) * j + b) short b
  | tail (base ordinal : ℕ) (short : Bool)
      (r : Fin (2^32)) (rs : List (Fin (2^32)))
      (i : ℕ) (sourceShort : Bool) (b : ℕ)
      (h : SelectedAt hidden
        (base + 4 + (if short then 2 else 16) * r.val)
        (!short) (ordinal + r.val) rs i sourceShort b) :
      SelectedAt hidden base short ordinal (r :: rs) i sourceShort b

theorem SelectedAt.ge {hidden base ordinal i b : ℕ}
    {short sourceShort : Bool} {runs : List (Fin (2^32))}
    (h : SelectedAt hidden base short ordinal runs i sourceShort b) :
    base ≤ i := by
  induction h with
  | head base ordinal short r rs j b hj hb hquery => omega
  | tail base ordinal short r rs i sourceShort b h ih => omega

theorem SelectedAt.in_hidden {hidden base ordinal i b : ℕ}
    {short sourceShort : Bool} {runs : List (Fin (2^32))}
    (h : SelectedAt hidden base short ordinal runs i sourceShort b) :
    i ∈ runHiddenBytes hidden base short ordinal runs := by
  induction h with
  | head base ordinal short r rs j b hj hb hquery =>
      apply List.mem_append.mpr
      left
      apply List.mem_flatMap.mpr
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      simp only [if_pos hquery]
      exact List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩
  | tail base ordinal short r rs i sourceShort b h ih =>
      exact List.mem_append.mpr (Or.inr ih)

theorem SelectedAt.full_start_iff {hidden base ordinal i b : ℕ}
    {short sourceShort : Bool} {runs : List (Fin (2^32))}
    (h : SelectedAt hidden base short ordinal runs i sourceShort b) :
    i ∈ runFullStarts hidden base short ordinal runs ↔
      sourceShort = false ∧ b = 0 := by
  induction h with
  | head base ordinal short r rs j b hj hb hquery =>
      exact fullStart_current_iff hidden base ordinal short r rs j b hj hb hquery
  | tail base ordinal short r rs i sourceShort b h ih =>
      constructor
      · intro hmem
        rcases List.mem_append.mp hmem with hcurrent | htail
        · have hlt := runFullStarts_head_lt hidden base ordinal short r i hcurrent
          have hge := h.ge
          omega
        · exact ih.mp htail
      · intro hsource
        exact List.mem_append.mpr (Or.inr (ih.mpr hsource))

/-- The exact canonical placeholder for every selected H run byte: a short
word is all zero; a full word has first byte 2 and fifteen zero bytes. -/
theorem selected_row_byte_canonical (c : Controls) (hidden : ℕ)
    (original : List Byte) (i b : ℕ) (sourceShort : Bool)
    (hrow : SelectedAt hidden (hRunStart c) false 0 c.hRuns i sourceShort b)
    (hi : i < original.length) :
    (bytes c hidden original)[i]'(by rw [bytes_length]; exact hi) =
      if sourceShort = false ∧ b = 0 then 2 else 0 := by
  have hin : i ∈ hiddenSlots c hidden :=
    List.mem_append.mpr (Or.inr hrow.in_hidden)
  rw [bytes_get_inside c hidden original ⟨i, hi⟩ hin]
  exact if_congr hrow.full_start_iff rfl rfl

/-- Every selected byte is replaced by the canonical public placeholder.
`fullStarts` singles out the leading byte of full-width X words. -/
theorem selected_row_byte (c : Controls) (hidden : ℕ)
    (original : List Byte) (i : ℕ)
    (hrow : SelectedRowByte hidden (hRunStart c) false 0 c.hRuns i)
    (hi : i < original.length) :
    (bytes c hidden original)[i]'(by rw [bytes_length]; exact hi) =
      if i ∈ fullStarts c hidden then 2 else 0 := by
  apply bytes_get_inside c hidden original ⟨i, hi⟩
  apply List.mem_append.mpr
  exact Or.inr hrow.in_hidden

/-- Every unselected native row byte is copied from the physical packet,
including across arbitrary public run boundaries. -/
theorem unselected_row_byte (c : Controls) (hidden : ℕ)
    (original : List Byte) (i : ℕ)
    (hhidden : hidden ≤ 34)
    (hrow : UnselectedRowByte hidden (hRunStart c) false 0 c.hRuns i)
    (hi : i < original.length) :
    (bytes c hidden original)[i]'(by rw [bytes_length]; exact hi) =
      original[i] := by
  have hout : i ∉ hiddenSlots c hidden := by
    intro hmem
    rcases List.mem_append.mp hmem with hn | hr
    · obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hn
      have hge := hrow.ge
      simp [hRunStart] at hge
      simp only [List.mem_range] at hb
      omega
    · exact hrow.not_hidden hr
  exact bytes_get_outside c hidden original ⟨i, hi⟩ hout

/-- Four physical roots/H-response reads used by the native main transcript
are the same in the original and surrogate packet. The A response begins at
1328+6512; the H offsets are relative to the public section start. -/
theorem physical_front_reads (c : Controls) (hidden : ℕ)
    (original : List Byte) :
    V2WalletWireNativeTranscript.checkedSlice original 1792 32 =
      V2WalletWireNativeTranscript.checkedSlice (bytes c hidden original) 1792 32 ∧
    V2WalletWireNativeTranscript.checkedSlice original 7840 8464 =
      V2WalletWireNativeTranscript.checkedSlice (bytes c hidden original) 7840 8464 ∧
    V2WalletWireNativeTranscript.checkedSlice original (c.hStart + 1008) 32 =
      V2WalletWireNativeTranscript.checkedSlice
        (bytes c hidden original) (c.hStart + 1008) 32 ∧
    V2WalletWireNativeTranscript.checkedSlice original (c.hStart + 6800) 10912 =
      V2WalletWireNativeTranscript.checkedSlice
        (bytes c hidden original) (c.hStart + 6800) 10912 := by
  have hlen := (bytes_length c hidden original).symm
  have hpre := (bytes_prefix c hidden original).symm
  constructor
  · exact V2SignedOpeningDisclosure.checkedSlice_eq_of_prefix
      original (bytes c hidden original) (c.hStart + 28496) 1792 32
      (by omega) hlen hpre
  constructor
  · exact V2SignedOpeningDisclosure.checkedSlice_eq_of_prefix
      original (bytes c hidden original) (c.hStart + 28496) 7840 8464
      (by omega) hlen hpre
  constructor
  · exact V2SignedOpeningDisclosure.checkedSlice_eq_of_prefix
      original (bytes c hidden original) (c.hStart + 28496)
      (c.hStart + 1008) 32 (by omega) hlen hpre
  · exact V2SignedOpeningDisclosure.checkedSlice_eq_of_prefix
      original (bytes c hidden original) (c.hStart + 28496)
      (c.hStart + 6800) 10912 (by omega) hlen hpre

/-- The native full/short column reader is injective on a row's exact byte
encoding. This lets physical copied bytes identify the parsed field value. -/
theorem column_value_eq_of_bytes_eq {K : Type}
    {fb sb : ℕ} (FB : GordieHowe.SPBCS.Codec.FieldBytes K fb)
    (SB : V2WalletWire.SubfieldReader K sb) {short : Bool}
    (r r' : V2WalletWireColumnRS.ColumnRow FB SB short)
    (hbytes : r.bytes = r'.bytes) : r.value = r'.value := by
  cases r with
  | full b x dx ox =>
    cases r' with
    | full b' y dy oy =>
      have hb : b = b' := List.ofFn_inj.mp hbytes
      subst b'
      exact Option.some.inj (dx.symm.trans dy)
  | short b x dx =>
    cases r' with
    | short b' y dy =>
      have hb : b = b' := List.ofFn_inj.mp hbytes
      subst b'
      exact Option.some.inj (dx.symm.trans dy)

end GordieHowe.Folding.V2SignedSurrogate
