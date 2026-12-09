-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireSignedRows
public import GordieHowe.ProofSystem.Folding.V2SignedPrivateNonce

@[expose] public section

/-! Construct a fresh, strictly parseable signed packet by replacing private
H nonce and column slots in a certified public packet. -/

namespace GordieHowe.Folding.V2SignedFreshCompletion

open GordieHowe.Folding.V2WalletWireColumnRS
open GordieHowe.Folding.V2WalletWireOuterRows
open GordieHowe.Folding.V2WalletWireSignedRows
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWire
open GordieHowe.Folding.V2WalletWireFields
open GordieHowe.Folding.V2SignedPrivateNonce
open GordieHowe.SPBCS

abbrev Byte := GordieHowe.QROM.Byte

/-- Replace rows at their global ordinal, retaining the original run headers
and every native full/short decoder guard. The replacement function receives
the original typed row, so leaving an unselected row alone is definitional. -/
def patchRows {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (offset : ℕ)
    (replace : (flag : Bool) → ℕ → ColumnRow FB SB flag → ColumnRow FB SB flag) :
    List (ColumnRow FB SB flag) → List (ColumnRow FB SB flag)
  | [] => []
  | row :: rows =>
      replace flag offset row :: patchRows (offset + 1) replace rows

@[simp] theorem patchRows_length {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (rows : List (ColumnRow FB SB flag)) : ∀ offset : ℕ,
      (replace : (flag : Bool) → ℕ → ColumnRow FB SB flag → ColumnRow FB SB flag) →
      (patchRows offset replace rows).length = rows.length := by
  induction rows with
  | nil => intro offset replace; rfl
  | cons row rows ih =>
      intro offset replace
      simp [patchRows, ih (offset + 1) replace]

/-- The row at a physical ordinal is exactly the supplied replacement at
that ordinal. This is the parser-to-private-word port, before the row-major
`sentRows` reshape. -/
theorem patchRows_getElem? {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (rows : List (ColumnRow FB SB flag)) :
    ∀ (offset i : ℕ)
      (replace : (flag : Bool) → ℕ → ColumnRow FB SB flag → ColumnRow FB SB flag),
      (patchRows offset replace rows)[i]? =
        (rows[i]?).map (replace flag (offset + i)) := by
  induction rows with
  | nil =>
      intro offset i replace
      simp [patchRows]
  | cons row rows ih =>
      intro offset i replace
      cases i with
      | zero => simp [patchRows]
      | succ i =>
          simpa [patchRows, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using ih (offset + 1) i replace

theorem patchRows_values_getElem? {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (rows : List (ColumnRow FB SB flag))
    (offset i : ℕ)
    (replace : (flag : Bool) → ℕ → ColumnRow FB SB flag → ColumnRow FB SB flag) :
    (rowsValues (patchRows offset replace rows))[i]? =
      (rows[i]?).map (fun row => (replace flag (offset + i) row).value) := by
  simp [rowsValues, List.getElem?_map, patchRows_getElem?, Option.map_map,
    Function.comp_def]

theorem patchRows_values_keep {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (rows : List (ColumnRow FB SB flag))
    (offset i : ℕ)
    (replace : (flag : Bool) → ℕ → ColumnRow FB SB flag → ColumnRow FB SB flag)
    (selected : ℕ → Prop)
    (hkeep : ∀ (flag : Bool) (n : ℕ) (row : ColumnRow FB SB flag),
      ¬ selected n → replace flag n row = row)
    (hnot : ¬ selected (offset + i)) :
    (rowsValues (patchRows offset replace rows))[i]? = (rowsValues rows)[i]? := by
  rw [patchRows_values_getElem?]
  simp [rowsValues, List.getElem?_map, hkeep flag (offset + i) _ hnot]

/-- A run-by-run splice. The run lengths, alternating widths, maximum-run
bound and zero-run rule remain the same physical controls. -/
def patchRuns {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs)
    (offset : ℕ)
    (replace : (flag : Bool) → ℕ → ColumnRow FB SB flag → ColumnRow FB SB flag) :
    RunRows FB SB maxRun fuel remaining flag first prev rs :=
  match R with
  | .done fuel flag first prev => .done fuel flag first prev
  | .step r rows hlen hmax hrem hzero next =>
      .step r (patchRows offset replace rows)
        (by simpa using hlen) hmax hrem hzero
        (patchRuns next (offset + r.val) replace)

/-- Every unselected row keeps its decoded field value at the same global
ordinal across all alternating runs. This is the main source of the public
column equality used by the hybrid verifier. -/
theorem patchRuns_values_keep {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs) :
    ∀ (offset i : ℕ)
      (replace : (flag : Bool) → ℕ → ColumnRow FB SB flag → ColumnRow FB SB flag)
      (selected : ℕ → Prop),
      (∀ (b : Bool) (n : ℕ) (row : ColumnRow FB SB b),
        ¬ selected n → replace b n row = row) →
      ¬ selected (offset + i) →
      (patchRuns R offset replace).values[i]? = R.values[i]? := by
  induction R with
  | done =>
      intro offset i replace selected hkeep hnot
      rfl
  | @step fuel remaining flag first prev r rs rows hlen hmax hrem hzero next ih =>
      intro offset i replace selected hkeep hnot
      change (rowsValues (patchRows offset replace rows) ++
        (patchRuns next (offset + r.val) replace).values)[i]? =
        (rowsValues rows ++ next.values)[i]?
      by_cases hi : i < rows.length
      · have hi' : i < (rowsValues (patchRows offset replace rows)).length := by
          simpa [rowsValues] using hi
        have hi'' : i < (rowsValues rows).length := by
          simpa [rowsValues] using hi
        rw [List.getElem?_append_left hi', List.getElem?_append_left hi'']
        exact patchRows_values_keep rows offset i replace selected hkeep hnot
      · have hi' : (rowsValues (patchRows offset replace rows)).length ≤ i := by
          simpa [rowsValues] using Nat.le_of_not_gt hi
        have hi'' : (rowsValues rows).length ≤ i := by
          simpa [rowsValues] using Nat.le_of_not_gt hi
        rw [List.getElem?_append_right hi', List.getElem?_append_right hi'']
        have hordinal : offset + r.val + (i - rows.length) = offset + i := by
          omega
        simpa [rowsValues, patchRows_length, hlen, hordinal] using
          ih (offset + r.val) (i - rows.length) replace selected hkeep
            (by simpa [hordinal] using hnot)

/-- The concrete C++ selected-column rule: column ordinal modulo the 34
Merkle requests is below the private-leaf count. -/
def hiddenRow (hidden ordinal : ℕ) : Prop := ordinal % 34 < hidden

set_option maxRecDepth 8192 in
theorem dummyFullOutside : nativeBinaryReader.contains gf2_128Root = false := by
  have hne : gf2_128Root ^ (2 ^ 16) ≠ gf2_128Root :=
    fun h => gf2_128_root_not_mem_subfield ((mem_gf2_128Subfield).mpr h)
  change decide (gf2_128Root ^ (2 ^ 16) = gf2_128Root) = false
  exact decide_eq_false_iff_not.mpr hne

/-- Native canonical placeholders for inactive type branches. They are never
emitted at a selected row whose public flag has the opposite width. -/
def dummyRow : (flag : Bool) →
    ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag
  | false => .full (Codec.FieldBytes.gf2_128.toBytes gf2_128Root)
      gf2_128Root (Codec.FieldBytes.gf2_128.ofBytes_toBytes gf2_128Root)
      dummyFullOutside
  | true => .short (fun _ : Fin 2 => 0)
      (binaryEmbed nativeBeta128 (fun _ : Fin 2 => 0)) rfl

def replaceSelected {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    (hidden : ℕ)
    (privateRow : (flag : Bool) → ℕ → ColumnRow FB SB flag) :
    (flag : Bool) → ℕ → ColumnRow FB SB flag → ColumnRow FB SB flag :=
  fun flag ordinal old =>
    if ordinal % 34 < hidden then privateRow flag ordinal else old

theorem replaceSelected_keep {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    (hidden : ℕ)
    (privateRow : (flag : Bool) → ℕ → ColumnRow FB SB flag)
    (flag : Bool) (ordinal : ℕ) (row : ColumnRow FB SB flag)
    (hnot : ¬ hiddenRow hidden ordinal) :
    replaceSelected hidden privateRow flag ordinal row = row := by
  have h : ¬ ordinal % 34 < hidden := hnot
  simp [replaceSelected, h]

theorem replaceSelected_private {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    (hidden : ℕ)
    (privateRow : (flag : Bool) → ℕ → ColumnRow FB SB flag)
    (flag : Bool) (ordinal : ℕ) (row : ColumnRow FB SB flag)
    (hselected : hiddenRow hidden ordinal) :
    replaceSelected hidden privateRow flag ordinal row =
      privateRow flag ordinal := by
  have h : ordinal % 34 < hidden := hselected
  simp [replaceSelected, h]

theorem patchRows_selected_value {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (rows : List (ColumnRow FB SB flag))
    (offset i hidden : ℕ)
    (privateRow : (flag : Bool) → ℕ → ColumnRow FB SB flag)
    (hi : i < rows.length)
    (hselected : hiddenRow hidden (offset + i)) :
    (rowsValues (patchRows offset (replaceSelected hidden privateRow) rows))[i]? =
      some ((privateRow flag (offset + i)).value) := by
  rw [patchRows_values_getElem?]
  rw [List.getElem?_eq_getElem hi]
  have h : (offset + i) % 34 < hidden := hselected
  simp [replaceSelected, h]

theorem patchRuns_unselected {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs)
    (hidden offset i : ℕ)
    (privateRow : (flag : Bool) → ℕ → ColumnRow FB SB flag)
    (hnot : ¬ hiddenRow hidden (offset + i)) :
    (patchRuns R offset (replaceSelected hidden privateRow)).values[i]? =
      R.values[i]? := by
  exact patchRuns_values_keep R offset i _ (hiddenRow hidden)
    (replaceSelected_keep hidden privateRow) hnot

/-- Width (full or short) at a global native column ordinal. -/
def flagAt {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs)
    (i : ℕ) : Option Bool :=
  match R with
  | .done .. => none
  | .step r _ _ _ _ _ next =>
      if i < r.val then some flag else flagAt next (i - r.val)

theorem flagAt_some {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs) :
    ∀ i : ℕ, i < remaining → ∃ b, flagAt R i = some b := by
  induction R with
  | done =>
      intro i hi
      omega
  | @step fuel rem flag first prev r rs rows hlen hmax hrem hzero next ih =>
      intro i hi
      by_cases hir : i < r.val
      · exact ⟨flag, by simp [flagAt, hir]⟩
      · obtain ⟨b, hb⟩ := ih (i - r.val) (by omega)
        exact ⟨b, by simp [flagAt, hir, hb]⟩

theorem flagAt_bound {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs) :
    ∀ (i : ℕ) (b : Bool), flagAt R i = some b → i < remaining := by
  induction R with
  | done =>
      intro i b hb
      simp [flagAt] at hb
  | @step fuel rem flag first prev r rs rows hlen hmax hrem hzero next ih =>
      intro i b hb
      by_cases hir : i < r.val
      · omega
      · have ht : flagAt next (i - r.val) = some b := by
          simpa [flagAt, hir] using hb
        have hn := ih (i - r.val) b ht
        omega

/-- Selected native column values are exactly the private typed row values.
The flag is determined by the unchanged public run list, including all
alternating full/short widths. -/
theorem patchRuns_selected_value {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs) :
    ∀ (offset i hidden : ℕ)
      (privateRow : (flag : Bool) → ℕ → ColumnRow FB SB flag),
      hiddenRow hidden (offset + i) →
      (patchRuns R offset (replaceSelected hidden privateRow)).values[i]? =
        (flagAt R i).map
          (fun b => (privateRow b (offset + i)).value) := by
  induction R with
  | done =>
      intro offset i hidden privateRow hselected
      rfl
  | @step fuel remaining flag first prev r rs rows hlen hmax hrem hzero next ih =>
      intro offset i hidden privateRow hselected
      change (rowsValues (patchRows offset (replaceSelected hidden privateRow) rows) ++
        (patchRuns next (offset + r.val) (replaceSelected hidden privateRow)).values)[i]? =
        (flagAt (RunRows.step r rows hlen hmax hrem hzero next) i).map
          (fun b => (privateRow b (offset + i)).value)
      by_cases hi : i < r.val
      · have hr : i < rows.length := by simpa [hlen] using hi
        have hi' : i < (rowsValues (patchRows offset (replaceSelected hidden privateRow) rows)).length := by
          simpa [rowsValues] using hr
        rw [List.getElem?_append_left hi']
        rw [patchRows_selected_value rows offset i hidden privateRow hr hselected]
        simp [flagAt, hi]
      · have hr : rows.length ≤ i := by omega
        have hi' : (rowsValues (patchRows offset (replaceSelected hidden privateRow) rows)).length ≤ i := by
          simpa [rowsValues] using hr
        rw [List.getElem?_append_right hi']
        have hordinal : offset + r.val + (i - r.val) = offset + i := by omega
        have hselected' : hiddenRow hidden (offset + r.val + (i - r.val)) := by
          simpa only [hordinal] using hselected
        rw [show flagAt (RunRows.step r rows hlen hmax hrem hzero next) i =
          flagAt next (i - r.val) by simp [flagAt, hi]]
        simpa [rowsValues, patchRows_length, hlen, hordinal] using
          ih (offset + r.val) (i - r.val) hidden privateRow hselected'

/-- Fresh H certificate with the same public fields, response words, Merkle
path, and physical run controls. Its hidden nonce bytes and column bytes come
from independent recovered private ports. -/
def completeH (base : HCert)
    (nonce : Fin (hLayout.nreq * hLayout.saltBytes) → Byte)
    (replace : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag) : HCert :=
  { base with
    nonces := nonce
    rows := patchRuns base.rows 0 replace }

/-- Actual compact completion: hidden nonces come from their 512 Boolean
cells per query, and every selected full/short row comes from a canonical
typed field encoding. The public surrogate supplies all other fields. -/
def completeSelectedH (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag) : HCert :=
  completeH base
    (nonceVector hidden hhidden base.nonces nonceBits)
    (replaceSelected hidden privateRow)

theorem completeSelectedH_unselected_row (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag)
    (i : ℕ) (hnot : ¬ hiddenRow hidden i) :
    (completeSelectedH base hidden hhidden nonceBits privateRow).rows.values[i]? =
      base.rows.values[i]? := by
  exact patchRuns_unselected base.rows hidden 0 i privateRow (by simpa using hnot)

/-- At every selected row-major H cell the freshly parsed field value is
the recovered private word. The only input certificate is canonical typed
serialization of that word at its public full/short run flag. -/
theorem completeSelectedH_selected_row (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag)
    (word : ℕ → GF2_128)
    (hword : ∀ flag ordinal, flagAt base.rows ordinal = some flag →
      hiddenRow hidden ordinal →
      (privateRow flag ordinal).value = word ordinal)
    (i : Fin (54 * 34)) (hselected : hiddenRow hidden i.val) :
    (completeSelectedH base hidden hhidden nonceBits privateRow).rows.values[i.val]? =
      some (word i.val) := by
  have hi : i.val < (LayoutOf 16 hOuter hLayout).nreq *
      (LayoutOf 16 hOuter hLayout).sentRows := by
    simpa [LayoutOf, V2WalletWireOuter.componentLayout, hOuter, hLayout]
      using i.isLt
  obtain ⟨flag, hflag⟩ := flagAt_some base.rows i.val hi
  have h := patchRuns_selected_value base.rows 0 i.val hidden privateRow
    (by simpa using hselected)
  simpa [completeSelectedH, completeH, hflag,
    hword flag i.val hflag hselected] using h

theorem completeSelectedH_unselected_nonce (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag)
    (j : Fin 34) (k : Fin 64) (hnot : hidden ≤ j.val) :
    (completeSelectedH base hidden hhidden nonceBits privateRow).nonces
      ⟨64 * j.val + k.val, by
        have := j.isLt; have := k.isLt
        simp only [LayoutOf, V2WalletWireOuter.componentLayout,
          hOuter, hLayout] at *
        omega⟩ =
      base.nonces ⟨64 * j.val + k.val, by
        have := j.isLt; have := k.isLt
        simp only [LayoutOf, V2WalletWireOuter.componentLayout,
          hOuter, hLayout] at *
        omega⟩ := by
  exact nonceVector_unselected hidden hhidden base.nonces nonceBits j hnot k

theorem completeSelectedH_selected_nonce_bit (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag)
    (j : Fin 34) (k : Fin 64) (b : Fin 8) (hj : j.val < hidden) :
    (BitVec.ofFin (w := 8)
      ((completeSelectedH base hidden hhidden nonceBits privateRow).nonces
        ⟨64 * j.val + k.val, by
          have := j.isLt; have := k.isLt
          simp only [LayoutOf, V2WalletWireOuter.componentLayout,
            hOuter, hLayout] at *
          omega⟩)).getLsbD b.val =
      nonceBits ⟨512 * j.val + 8 * k.val + b.val, by omega⟩ := by
  exact nonceVector_selected_bit hidden hhidden base.nonces nonceBits j hj k b

/-- The constructed packet passes the actual strict signed-V2 parser. This
produces the original packet from typed private bytes; it does not assume an
accepted original packet existed before extraction. -/
theorem complete_readNativeSignedProof
    (seed : Fin 32 → Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : ACert) (base : HCert) (sealBytes : Fin 32 → Byte)
    (nonce : Fin (hLayout.nreq * hLayout.saltBytes) → Byte)
    (replace : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag) :
    readNativeSignedProof (V2WalletWireParseRows.proofOfList
      (signedBytes seed phase a (completeH base nonce replace) sealBytes)) =
      some (signedPacket seed phase a (completeH base nonce replace) sealBytes) :=
  readNativeSignedProof_of_certs seed phase a _ sealBytes

/-- The selected-bit splice itself yields a strict native signed packet. -/
theorem completeSelected_readNativeSignedProof
    (seed : Fin 32 → Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : ACert) (base : HCert) (sealBytes : Fin 32 → Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag) :
    readNativeSignedProof (V2WalletWireParseRows.proofOfList
      (signedBytes seed phase a
        (completeSelectedH base hidden hhidden nonceBits privateRow)
        sealBytes)) =
      some (signedPacket seed phase a
        (completeSelectedH base hidden hhidden nonceBits privateRow)
        sealBytes) :=
  readNativeSignedProof_of_certs seed phase a _ sealBytes

/-- The 1,836 freshly decoded H cells have exactly the row-major shape
`54 × 34` expected by native `sentRows`. -/
theorem completeSelected_sentRows
    (base : HCert) (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag) :
    ∃ actual : V2OpeningEquations.Entries GF2_128 53 34,
      V2AuthenticatedOpening.sentRows 53
        (completeSelectedH base hidden hhidden nonceBits privateRow).rows.values =
          some actual := by
  have hlen := RunRows.values_length
    (completeSelectedH base hidden hhidden nonceBits privateRow).rows
  have hshape :
      (completeSelectedH base hidden hhidden nonceBits privateRow).rows.values.length =
        (53 + 1) * 34 := by
    simpa [LayoutOf, V2WalletWireOuter.componentLayout, hOuter, hLayout]
      using hlen
  unfold V2AuthenticatedOpening.sentRows
  simp [hshape]

/-- `sentRows` reads the physical row-major cell at `row*34+query`. -/
theorem sentRows_word_at (xs : List GF2_128)
    (actual : V2OpeningEquations.Entries GF2_128 53 34)
    (hshape : xs.length = 54 * 34)
    (hparse : V2AuthenticatedOpening.sentRows 53 xs = some actual)
    (i : Fin 54) (j : Fin 34) :
    V2OpeningPrivateLeaf.wordsOf actual j i =
      xs.get (Fin.cast hshape.symm (finProdFinEquiv (i, j))) := by
  unfold V2AuthenticatedOpening.sentRows at hparse
  simp only [hshape, dite_true] at hparse
  have ha := Option.some.inj hparse.symm
  cases i using Fin.cases with
  | zero =>
      have hr := congrArg
        (fun s : V2OpeningEquations.Entries GF2_128 53 34 => s.rPrime j) ha
      simpa [V2OpeningPrivateLeaf.wordsOf] using hr
  | succ i =>
      have hr := congrArg
        (fun s : V2OpeningEquations.Entries GF2_128 53 34 => s.witness i j) ha
      simpa [V2OpeningPrivateLeaf.wordsOf] using hr

/-- The native row-major ordinal decodes as `(row, query)` with 34 queries.
Out-of-range ordinals are irrelevant to the finite packet geometry. -/
def wordFromPayload (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits)
    (ordinal : ℕ) : GF2_128 :=
  if h : ordinal < 54 * 34 then
    V2SignedPrivateOuter.privateWords
      (payload ⟨ordinal % 34, by omega⟩)
      ⟨ordinal / 34, by omega⟩
  else 0

theorem wordFromPayload_at
    (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits)
    (i : Fin 54) (j : Fin 34) :
    wordFromPayload payload (finProdFinEquiv (i, j)).val =
      V2SignedPrivateOuter.privateWords (payload j) i := by
  have hix : (finProdFinEquiv (i, j)).val = j.val + 34 * i.val := rfl
  have hlt : (finProdFinEquiv (i, j)).val < 54 * 34 :=
    (finProdFinEquiv (i, j)).isLt
  have hmod : (finProdFinEquiv (i, j)).val % 34 = j.val := by
    omega
  have hdiv : (finProdFinEquiv (i, j)).val / 34 = i.val := by
    omega
  unfold wordFromPayload
  simp only [dif_pos hlt]
  have hj : (⟨(finProdFinEquiv (i, j)).val % 34, by omega⟩ : Fin 34) = j :=
    Fin.ext hmod
  have hi : (⟨(finProdFinEquiv (i, j)).val / 34, by omega⟩ : Fin 54) = i :=
    Fin.ext hdiv
  rw [hj, hi]

/-- The two exact local byte obligations for a recovered private row. A full
word must pass the native Frobenius nonmembership guard; a short word supplies
its two native `beta_` bytes. These are smaller than a free packet decoder
equality and can be discharged from the outer canonical gates and byte cells. -/
structure CanonicalPort (base : HCert) (hidden : ℕ)
    (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits) where
  shortBytes : ℕ → Fin 2 → Byte
  fullOutside : ∀ ordinal, hiddenRow hidden ordinal →
    flagAt base.rows ordinal = some false →
    nativeBinaryReader.contains (wordFromPayload payload ordinal) = false
  shortDecode : ∀ ordinal, hiddenRow hidden ordinal →
    flagAt base.rows ordinal = some true →
    nativeBinaryReader.decode (shortBytes ordinal) =
      some (wordFromPayload payload ordinal)

/-- A canonical selected row made from the 128 bound private bits and the
native full/short tag, with safe fixed placeholders for inactive branches. -/
def CanonicalPort.row {base : HCert} {hidden : ℕ}
    {payload : Fin 34 → V2SignedPrivateOuter.PayloadBits}
    (P : CanonicalPort base hidden payload) (flag : Bool) (ordinal : ℕ) :
    ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag :=
  if hs : ordinal % 34 < hidden then
    if hf : flagAt base.rows ordinal = some flag then
      match flag with
      | false => .full (Codec.FieldBytes.gf2_128.toBytes
          (wordFromPayload payload ordinal))
          (wordFromPayload payload ordinal)
          (Codec.FieldBytes.gf2_128.ofBytes_toBytes _)
          (P.fullOutside ordinal hs hf)
      | true => .short (P.shortBytes ordinal)
          (wordFromPayload payload ordinal)
          (P.shortDecode ordinal hs hf)
    else dummyRow flag
  else dummyRow flag

theorem CanonicalPort.row_value {base : HCert} {hidden : ℕ}
    {payload : Fin 34 → V2SignedPrivateOuter.PayloadBits}
    (P : CanonicalPort base hidden payload) (flag : Bool) (ordinal : ℕ)
    (hf : flagAt base.rows ordinal = some flag)
    (hs : hiddenRow hidden ordinal) :
    (P.row flag ordinal).value = wordFromPayload payload ordinal := by
  have h : ordinal % 34 < hidden := hs
  cases flag <;> simp [CanonicalPort.row, h, hf, ColumnRow.value]

/-- The outer 128-bit Boolean word gates at all selected H queries, with the
source run flag fixed by the public alternating u32 run headers. The short
two-byte decoder equality is checked against the same payload bits. -/
structure GatedPort (base : HCert) (hidden : ℕ)
    (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits) where
  cells : Fin 34 → V2SignedPrivateOuter.PayloadCells
  inverse : Fin 34 → Fin 54 → V2SignedPrivateOuter.Outer
  short : Fin 34 → Fin 54 → Bool
  bind : ∀ j, V2SignedPrivateOuter.WordBinds (payload j) (cells j)
  canonical : ∀ j, V2SignedPrivateOuter.CanonicalGates
    (short j) (payload j) (cells j) (inverse j)
  sourceFlag : ∀ (i : Fin 54) (j : Fin 34), j.val < hidden →
    flagAt base.rows (finProdFinEquiv (i, j)).val = some (short j i)

/-- The native Boolean/Frobenius gates determine the full/short membership
for every selected physical row-major ordinal. -/
theorem GatedPort.contains_eq {base : HCert} {hidden : ℕ}
    {payload : Fin 34 → V2SignedPrivateOuter.PayloadBits}
    (G : GatedPort base hidden payload) (ordinal : ℕ)
    (hs : hiddenRow hidden ordinal) (flag : Bool)
    (hf : flagAt base.rows ordinal = some flag) :
    nativeBinaryReader.contains (wordFromPayload payload ordinal) = flag := by
  have hbound : ordinal < 54 * 34 := by
    have hb := flagAt_bound base.rows ordinal flag hf
    simpa [LayoutOf, V2WalletWireOuter.componentLayout, hOuter, hLayout]
      using hb
  let i : Fin 54 := ⟨ordinal / 34, by omega⟩
  let j : Fin 34 := ⟨ordinal % 34, by omega⟩
  have hix : (finProdFinEquiv (i, j)).val = ordinal := by
    dsimp [i, j, finProdFinEquiv]
    omega
  have hj : j.val < hidden := by simpa [j, hiddenRow] using hs
  have hflag := G.sourceFlag i j hj
  rw [hix] at hflag
  have hshort : G.short j i = flag :=
    Option.some.inj (hflag.symm.trans hf)
  have hword : wordFromPayload payload ordinal =
      V2SignedPrivateOuter.privateWords (payload j) i := by
    rw [← hix]
    exact wordFromPayload_at payload i j
  rw [hword]
  exact (V2SignedPrivateOuter.canonicalGates_sound
    (G.short j) (payload j) (G.cells j) (G.inverse j)
    (G.bind j) (G.canonical j) i).trans hshort

theorem GatedPort.short_exists {base : HCert} {hidden : ℕ}
    {payload : Fin 34 → V2SignedPrivateOuter.PayloadBits}
    (G : GatedPort base hidden payload) (ordinal : ℕ)
    (hs : hiddenRow hidden ordinal)
    (hf : flagAt base.rows ordinal = some true) :
    ∃ bytes : Fin 2 → Byte,
      nativeBinaryReader.decode bytes =
        some (wordFromPayload payload ordinal) := by
  have hmem := G.contains_eq ordinal hs true hf
  have hfixed : (wordFromPayload payload ordinal) ^ (2 ^ 16) =
      wordFromPayload payload ordinal := by
    exact of_decide_eq_true hmem
  obtain ⟨bytes, hbytes⟩ :=
    (V2WalletGrids.scalar_image (wordFromPayload payload ordinal)).mp hfixed
  refine ⟨bytes, ?_⟩
  change some (binaryEmbed nativeBeta128 bytes) =
    some (wordFromPayload payload ordinal)
  rw [hbytes]

/-- The unique native two-byte short representation is selected from the
proved subfield image theorem. No extra private short-wire premise remains. -/
noncomputable def GatedPort.shortBytes {base : HCert} {hidden : ℕ}
    {payload : Fin 34 → V2SignedPrivateOuter.PayloadBits}
    (G : GatedPort base hidden payload) (ordinal : ℕ) : Fin 2 → Byte :=
  if h : ∃ bytes : Fin 2 → Byte,
      nativeBinaryReader.decode bytes =
        some (wordFromPayload payload ordinal) then
    Classical.choose h
  else fun _ => 0

theorem GatedPort.shortBytes_decode {base : HCert} {hidden : ℕ}
    {payload : Fin 34 → V2SignedPrivateOuter.PayloadBits}
    (G : GatedPort base hidden payload) (ordinal : ℕ)
    (hs : hiddenRow hidden ordinal)
    (hf : flagAt base.rows ordinal = some true) :
    nativeBinaryReader.decode (G.shortBytes ordinal) =
      some (wordFromPayload payload ordinal) := by
  have h := G.short_exists ordinal hs hf
  simpa [GatedPort.shortBytes, h] using Classical.choose_spec h

theorem GatedPort.shortBytes_unique {base : HCert} {hidden : ℕ}
    {payload : Fin 34 → V2SignedPrivateOuter.PayloadBits}
    (G : GatedPort base hidden payload) (ordinal : ℕ)
    (hs : hiddenRow hidden ordinal)
    (hf : flagAt base.rows ordinal = some true)
    (bytes : Fin 2 → Byte)
    (hdecode : nativeBinaryReader.decode bytes =
      some (wordFromPayload payload ordinal)) :
    G.shortBytes ordinal = bytes := by
  have hchoice := G.shortBytes_decode ordinal hs hf
  change some (binaryEmbed nativeBeta128 (G.shortBytes ordinal)) =
    some (wordFromPayload payload ordinal) at hchoice
  change some (binaryEmbed nativeBeta128 bytes) =
    some (wordFromPayload payload ordinal) at hdecode
  exact V2WalletGrids.byte_scalar_injective
    ((Option.some.inj hchoice).trans (Option.some.inj hdecode).symm)

/-- Native canonical gates imply both full-row Frobenius exclusion and the
unique short-row two-byte decoder equation. -/
noncomputable def GatedPort.canonicalPort {base : HCert} {hidden : ℕ}
    {payload : Fin 34 → V2SignedPrivateOuter.PayloadBits}
    (G : GatedPort base hidden payload) : CanonicalPort base hidden payload where
  shortBytes := G.shortBytes
  shortDecode := G.shortBytes_decode
  fullOutside := by
    intro ordinal hs hf
    exact G.contains_eq ordinal hs false hf

/-- The strict row-major parser of the freshly completed packet exposes the
54 recovered private words at every selected H query. This replaces the
former free `PacketWordBits` premise with a typed canonical-row source. -/
theorem completeSelected_sourceWords (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag)
    (word : ℕ → GF2_128)
    (hword : ∀ flag ordinal, flagAt base.rows ordinal = some flag →
      hiddenRow hidden ordinal →
      (privateRow flag ordinal).value = word ordinal)
    (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits)
    (hpayload : ∀ (i : Fin 54) (j : Fin 34), j.val < hidden →
      word (finProdFinEquiv (i, j)).val =
        V2SignedPrivateOuter.privateWords (payload j) i)
    (actual : V2OpeningEquations.Entries GF2_128 53 34)
    (hparse : V2AuthenticatedOpening.sentRows 53
      (completeSelectedH base hidden hhidden nonceBits privateRow).rows.values =
        some actual)
    (j : Fin 34) (hj : j.val < hidden) :
    V2SignedPrivateLeaf.sourceWords actual j =
      V2SignedPrivateOuter.privateWords (payload j) := by
  funext i
  let xs := (completeSelectedH base hidden hhidden nonceBits privateRow).rows.values
  have hshape : xs.length = 54 * 34 := by
    simpa [xs, LayoutOf, V2WalletWireOuter.componentLayout, hOuter, hLayout]
      using RunRows.values_length
        (completeSelectedH base hidden hhidden nonceBits privateRow).rows
  let ix : Fin (54 * 34) := finProdFinEquiv (i, j)
  have hselected : hiddenRow hidden ix.val := by
    change ix.val % 34 < hidden
    have hix : ix.val = j.val + 34 * i.val := rfl
    omega
  have hcell := completeSelectedH_selected_row base hidden hhidden nonceBits
    privateRow word hword ix hselected
  have hixbound : ix.val < xs.length := by simpa [hshape] using ix.isLt
  have hget : xs[ix.val]? = some
      (xs.get (Fin.cast hshape.symm ix)) := by
    exact List.getElem?_eq_getElem hixbound
  rw [hget] at hcell
  have hvalue : xs.get (Fin.cast hshape.symm ix) = word ix.val :=
    Option.some.inj hcell
  calc
    V2SignedPrivateLeaf.sourceWords actual j i =
        xs.get (Fin.cast hshape.symm ix) := by
          simpa [V2SignedPrivateLeaf.sourceWords, ix, xs] using
            sentRows_word_at xs actual hshape hparse i j
    _ = word ix.val := hvalue
    _ = V2SignedPrivateOuter.privateWords (payload j) i := hpayload i j hj

/-- The practical selected-word port. The sole canonicality premise says
that the byte serialization selected by the public run flag decodes to the
field value bound by the 128 private payload bits. Every `PacketWordBits`
conclusion is then extracted from the fresh strict parser. -/
theorem completeSelected_sourceWords_bits (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag)
    (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits)
    (hcanonical : ∀ flag ordinal,
      flagAt base.rows ordinal = some flag → hiddenRow hidden ordinal →
      (privateRow flag ordinal).value = wordFromPayload payload ordinal)
    (actual : V2OpeningEquations.Entries GF2_128 53 34)
    (hparse : V2AuthenticatedOpening.sentRows 53
      (completeSelectedH base hidden hhidden nonceBits privateRow).rows.values =
        some actual)
    (j : Fin 34) (hj : j.val < hidden) :
    V2SignedPrivateLeaf.sourceWords actual j =
      V2SignedPrivateOuter.privateWords (payload j) := by
  exact completeSelected_sourceWords base hidden hhidden nonceBits privateRow
    (wordFromPayload payload) hcanonical payload
    (by intro i j _; exact wordFromPayload_at payload i j)
    actual hparse j hj

/-- Fresh existential wallet completion used by extraction. The verifier
provides one certified public surrogate and recovered private canonical
columns/nonce bits; this theorem constructs the actual original packet,
proves strict native parsing, and obtains both selected and unselected port
equalities from that construction. -/
theorem exists_completed_packet
    (seed : Fin 32 → Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : ACert) (base : HCert) (sealBytes : Fin 32 → Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits)
    (privateRow : (flag : Bool) → ℕ →
      ColumnRow Codec.FieldBytes.gf2_128 nativeBinaryReader flag)
    (hcanonical : ∀ flag ordinal,
      flagAt base.rows ordinal = some flag → hiddenRow hidden ordinal →
      (privateRow flag ordinal).value = wordFromPayload payload ordinal) :
    ∃ h : HCert, ∃ actual : V2OpeningEquations.Entries GF2_128 53 34,
      readNativeSignedProof (V2WalletWireParseRows.proofOfList
        (signedBytes seed phase a h sealBytes)) =
          some (signedPacket seed phase a h sealBytes) ∧
      V2AuthenticatedOpening.sentRows 53 h.rows.values = some actual ∧
      (∀ j : Fin 34, j.val < hidden →
        V2SignedPrivateLeaf.sourceWords actual j =
          V2SignedPrivateOuter.privateWords (payload j)) ∧
      (∀ i : ℕ, ¬ hiddenRow hidden i →
        h.rows.values[i]? = base.rows.values[i]?) ∧
      (∀ (j : Fin 34) (k : Fin 64), hidden ≤ j.val →
        h.nonces ⟨64 * j.val + k.val, by
          have := j.isLt; have := k.isLt
          simp only [LayoutOf, V2WalletWireOuter.componentLayout,
            hOuter, hLayout] at *
          omega⟩ =
        base.nonces ⟨64 * j.val + k.val, by
          have := j.isLt; have := k.isLt
          simp only [LayoutOf, V2WalletWireOuter.componentLayout,
            hOuter, hLayout] at *
          omega⟩) ∧
      (∀ (j : Fin 34) (k : Fin 64) (b : Fin 8)
        (hj : j.val < hidden),
        (BitVec.ofFin (w := 8)
          (h.nonces ⟨64 * j.val + k.val, by
            have := j.isLt; have := k.isLt
            simp only [LayoutOf, V2WalletWireOuter.componentLayout,
              hOuter, hLayout] at *
            omega⟩)).getLsbD b.val =
          nonceBits ⟨512 * j.val + 8 * k.val + b.val, by
            have := hj; have := k.isLt; have := b.isLt
            omega⟩) := by
  let h := completeSelectedH base hidden hhidden nonceBits privateRow
  obtain ⟨actual, hparse⟩ := completeSelected_sentRows base hidden hhidden
    nonceBits privateRow
  refine ⟨h, actual, ?_, hparse, ?_, ?_, ?_, ?_⟩
  · exact completeSelected_readNativeSignedProof seed phase a base sealBytes
      hidden hhidden nonceBits privateRow
  · intro j hj
    exact completeSelected_sourceWords_bits base hidden hhidden nonceBits
      privateRow payload hcanonical actual hparse j hj
  · intro i hi
    exact completeSelectedH_unselected_row base hidden hhidden nonceBits
      privateRow i hi
  · intro j k hj
    exact completeSelectedH_unselected_nonce base hidden hhidden nonceBits
      privateRow j k hj
  · intro j k b hj
    change (BitVec.ofFin (w := 8)
      ((completeSelectedH base hidden hhidden nonceBits privateRow).nonces
        ⟨64 * j.val + k.val, by
          have := j.isLt; have := k.isLt
          simp only [LayoutOf, V2WalletWireOuter.componentLayout,
            hOuter, hLayout] at *
          omega⟩)).getLsbD b.val =
      nonceBits ⟨512 * j.val + 8 * k.val + b.val, by
        have := hj; have := k.isLt; have := b.isLt
        omega⟩
    exact completeSelectedH_selected_nonce_bit base hidden hhidden nonceBits
      privateRow j k b hj

/-- Final gate-facing completion. The canonical full-word condition follows
from the outer Boolean/Frobenius gates in `GatedPort`; the only additional
private serialization check is the exact two-byte short decoder equality.
The result contains a newly synthesized strict packet and parser-produced
row-major entries, with no prior accepted original-wallet input. -/
theorem exists_completed_packet_gated
    (seed : Fin 32 → Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : ACert) (base : HCert) (sealBytes : Fin 32 → Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits)
    (G : GatedPort base hidden payload) :
    ∃ h : HCert, ∃ actual : V2OpeningEquations.Entries GF2_128 53 34,
      h = completeSelectedH base hidden hhidden nonceBits G.canonicalPort.row ∧
      readNativeSignedProof (V2WalletWireParseRows.proofOfList
        (signedBytes seed phase a h sealBytes)) =
          some (signedPacket seed phase a h sealBytes) ∧
      V2AuthenticatedOpening.sentRows 53 h.rows.values = some actual ∧
      (∀ j : Fin 34, j.val < hidden →
        V2SignedPrivateLeaf.sourceWords actual j =
          V2SignedPrivateOuter.privateWords (payload j)) ∧
      (∀ i : ℕ, ¬ hiddenRow hidden i →
        h.rows.values[i]? = base.rows.values[i]?) := by
  let P := G.canonicalPort
  let h := completeSelectedH base hidden hhidden nonceBits P.row
  obtain ⟨actual, hparse⟩ := completeSelected_sentRows base hidden hhidden
    nonceBits P.row
  refine ⟨h, actual, rfl, ?_, hparse, ?_, ?_⟩
  · exact completeSelected_readNativeSignedProof seed phase a base sealBytes
      hidden hhidden nonceBits P.row
  · intro j hj
    exact completeSelected_sourceWords_bits base hidden hhidden nonceBits
      P.row payload P.row_value actual hparse j hj
  · intro i hi
    exact completeSelectedH_unselected_row base hidden hhidden nonceBits
      P.row i hi

end GordieHowe.Folding.V2SignedFreshCompletion
