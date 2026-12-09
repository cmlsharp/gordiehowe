-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireCanonicalRS

@[expose] public section

/-! Every accepted signed-V2 column is tied to a public run slot and its
native full-width or subfield decoder. -/

namespace GordieHowe.Folding.V2WalletWireColumnRS

open GordieHowe.Folding.V2WalletWire
open GordieHowe.Folding.V2WalletWirePublicLayout
open GordieHowe.Folding.V2WalletWirePublicControls
open GordieHowe.Folding.V2WalletWirePublicRunReader
open GordieHowe.SPBCS

abbrev Byte := GordieHowe.QROM.Byte

/-- A typed certificate for one physical column encoding. Its fields are
the native fixed-width bytes, a decoded value, and precisely the full/short
guard used by `readElements`; it does not assume parser success. -/
inductive ColumnRow {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb) : Bool → Type where
  | full (bytes : Fin fb → Byte) (value : K)
      (decode : FB.ofBytes bytes = some value)
      (outside : SB.contains value = false) : ColumnRow FB SB false
  | short (bytes : Fin sb → Byte) (value : K)
      (decode : SB.decode bytes = some value) : ColumnRow FB SB true

def ColumnRow.bytes {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (r : ColumnRow FB SB flag) : List Byte :=
  match r with
  | .full b _ _ _ => List.ofFn b
  | .short b _ _ => List.ofFn b

def ColumnRow.value {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (r : ColumnRow FB SB flag) : K :=
  match r with
  | .full _ x _ _ => x
  | .short _ x _ => x

def rowsBytes {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (rows : List (ColumnRow FB SB flag)) : List Byte :=
  (rows.map ColumnRow.bytes).flatten

def rowsValues {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (rows : List (ColumnRow FB SB flag)) : List K :=
  rows.map ColumnRow.value

theorem ColumnRow.bytes_length {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (r : ColumnRow FB SB flag) :
    r.bytes.length = if flag then sb else fb := by
  cases r <;> simp [ColumnRow.bytes]

theorem rowsBytes_length {K : Type} {fb sb : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag : Bool} (rows : List (ColumnRow FB SB flag)) :
    (rowsBytes rows).length = (if flag then sb else fb) * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      change (row.bytes ++ rowsBytes rows).length =
        (if flag then sb else fb) * (rows.length + 1)
      rw [List.length_append, row.bytes_length, ih]
      ring

/-- Element parsing succeeds from independent per-row byte and field
certificates. The result consumes exactly those bytes and nothing else. -/
theorem readElements_of_rows {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (flag : Bool) (rows : List (ColumnRow FB SB flag))
    (tail : List Byte) :
    readElements FB SB flag rows.length (rowsBytes rows ++ tail) =
      some (rowsValues rows, tail) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      cases row with
      | full b x hb hn =>
          change readElements FB SB false (rows.length + 1)
            ((List.ofFn b ++ rowsBytes rows) ++ tail) =
              some (x :: rowsValues rows, tail)
          rw [List.append_assoc]
          simp [readElements, Enc.takeFin_append, hb, hn, ih]
      | short b x hb =>
          change readElements FB SB true (rows.length + 1)
            ((List.ofFn b ++ rowsBytes rows) ++ tail) =
              some (x :: rowsValues rows, tail)
          rw [List.append_assoc]
          simp [readElements, Enc.takeFin_append, hb, ih]

/-- A constructive alternating-run certificate. The guards are the native
u32 row bounds and the native zero-run rule. Its bytes are assembled from
actual row encodings and canonical little-endian u32 headers. -/
inductive RunRows {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (maxRun : ℕ) :
    ℕ → ℕ → Bool → Bool → ℕ → List (Fin (2^32)) → Type where
  | done (fuel : ℕ) (flag first : Bool) (prev : ℕ) :
      RunRows FB SB maxRun fuel 0 flag first prev []
  | step {fuel remaining : ℕ} {flag first : Bool} {prev : ℕ}
      (r : Fin (2^32)) {rs : List (Fin (2^32))}
      (rows : List (ColumnRow FB SB flag))
      (hlen : rows.length = r.val)
      (hmax : r.val ≤ maxRun)
      (hrem : r.val ≤ remaining + 1)
      (hzero : r.val = 0 → first = true ∨ prev = maxRun)
      (next : RunRows FB SB maxRun fuel (remaining + 1 - r.val)
        (!flag) false r.val rs) :
      RunRows FB SB maxRun (fuel + 1) (remaining + 1)
        flag first prev (r :: rs)

def RunRows.bytes {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs) : List Byte :=
  match R with
  | .done .. => []
  | .step r rows _ _ _ _ next =>
      u32Bytes r ++ rowsBytes rows ++ next.bytes

def RunRows.values {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs) : List K :=
  match R with
  | .done .. => []
  | .step _ rows _ _ _ _ next => rowsValues rows ++ next.values

theorem RunRows.bytes_length {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs) :
    R.bytes.length = 4 * rs.length +
      V2WalletWirePublicLayout.runPayloadBytes fb sb flag (rs.map Fin.val) := by
  induction R with
  | done => simp [RunRows.bytes, V2WalletWirePublicLayout.runPayloadBytes]
  | @step fuel remaining flag first prev r rs rows hlen hmax hrem hzero next ih =>
      change (u32Bytes r ++ rowsBytes rows ++ next.bytes).length =
        4 * (r :: rs).length +
          V2WalletWirePublicLayout.runPayloadBytes fb sb flag
            ((r :: rs).map Fin.val)
      rw [List.length_append, List.length_append, u32Bytes_length,
        rowsBytes_length, ih]
      cases flag <;>
        simp [V2WalletWirePublicLayout.runPayloadBytes, hlen,
          Nat.mul_add] <;> ring

theorem RunRows.values_length {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs) :
    R.values.length = remaining := by
  induction R with
  | done => rfl
  | @step fuel remaining flag first prev r rs rows hlen hmax hrem hzero next ih =>
      change (rowsValues rows ++ next.values).length = remaining + 1
      have hv : (rowsValues rows).length = rows.length := by
        simp [rowsValues]
      rw [List.length_append, hv, hlen, ih]
      omega

/-- Native `readRuns` accepts a complete certified run list and leaves its
caller-supplied tail unchanged. -/
theorem readRuns_of_rows {K : Type} {fb sb maxRun fuel remaining prev : ℕ}
    {FB : Codec.FieldBytes K fb} {SB : SubfieldReader K sb}
    {flag first : Bool} {rs : List (Fin (2^32))}
    (R : RunRows FB SB maxRun fuel remaining flag first prev rs)
    (tail : List Byte) :
    readRuns FB SB maxRun fuel remaining flag first prev
      (R.bytes ++ tail) = some (R.values, tail) := by
  induction R with
  | done => simp [RunRows.bytes, RunRows.values, readRuns]
  | @step fuel remaining flag first prev r rs rows hlen hmax hrem hzero next ih =>
      change readRuns FB SB maxRun (fuel + 1) (remaining + 1)
        flag first prev
        ((u32Bytes r ++ rowsBytes rows ++ next.bytes) ++ tail) =
        some (rowsValues rows ++ next.values, tail)
      rw [List.append_assoc, List.append_assoc]
      simp [readRuns, u32Bytes_read]
      constructor
      · constructor
        · constructor <;> omega
        · intro hz hf
          rcases hzero (by simpa using hz) with hfirst | hp
          · simp [hfirst] at hf
          · exact hp
      · have helem : readElements FB SB flag r.val
            (rowsBytes rows ++ (next.bytes ++ tail)) =
            some (rowsValues rows, next.bytes ++ tail) := by
          simpa only [hlen] using
            readElements_of_rows FB SB flag rows (next.bytes ++ tail)
        rw [helem]
        simp [ih]

/-- The finite public run list determines the representation of each parsed
column. `flag=false` is a full-field row, `true` a short subfield row. -/
inductive ColumnPlan {K : Type} (contains : K → Bool) :
    Bool → List (Fin (2^32)) → List K → Prop where
  | done (flag : Bool) : ColumnPlan contains flag [] []
  | step {flag : Bool} {r : Fin (2^32)} {rs : List (Fin (2^32))}
      {ys zs : List K}
      (hlen : ys.length = r.val)
      (hcontains : ∀ x ∈ ys, contains x = flag)
      (next : ColumnPlan contains (!flag) rs zs) :
      ColumnPlan contains flag (r :: rs) (ys ++ zs)

theorem ColumnPlan.length {K : Type} {contains : K → Bool}
    {flag : Bool} {runs : List (Fin (2^32))} {xs : List K}
    (h : ColumnPlan contains flag runs xs) :
    xs.length = (runs.map Fin.val).sum := by
  induction h with
  | done => simp
  | step hlen _ _ ih => simp [hlen, ih]

theorem runPlan_sum {remaining : ℕ} {runs : List (Fin (2^32))}
    (h : RunPlan remaining runs) : (runs.map Fin.val).sum = remaining := by
  induction h with
  | done => simp
  | step rem r rs _ hle _ ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

theorem a_full_inverse (x : GoldilocksExt2) :
    V2WalletWireFields.goldilocks2.contains x = false ↔
      ∃ t : ZMod pGold, goldilocksExt2Coords x 1 * t = 1 := by
  change decide (goldilocksExt2Coords x 1 = 0) = false ↔ _
  simp only [decide_eq_false_iff_not]
  constructor
  · intro hn
    exact ⟨(goldilocksExt2Coords x 1)⁻¹, mul_inv_cancel₀ hn⟩
  · rintro ⟨t, ht⟩ hzero
    simp [hzero] at ht

theorem a_short_coordinate (x : GoldilocksExt2) :
    V2WalletWireFields.goldilocks2.contains x = true ↔
      goldilocksExt2Coords x 1 = 0 := by
  change decide (goldilocksExt2Coords x 1 = 0) = true ↔ _
  simp only [decide_eq_true_eq]

theorem h_full_inverse (x : GF2_128) :
    V2WalletWireSigned.nativeBinaryReader.contains x = false ↔
      ∃ t : GF2_128, (x ^ (2^16) - x) * t = 1 := by
  change decide (x ^ (2^16) = x) = false ↔ _
  simp only [decide_eq_false_iff_not]
  constructor
  · intro hn
    have hd : x ^ (2^16) - x ≠ 0 := sub_ne_zero.mpr hn
    exact ⟨(x ^ (2^16) - x)⁻¹, mul_inv_cancel₀ hd⟩
  · rintro ⟨t, ht⟩ heq
    rw [heq, sub_self, zero_mul] at ht
    exact zero_ne_one ht

theorem h_short_fixed (x : GF2_128) :
    V2WalletWireSigned.nativeBinaryReader.contains x = true ↔
      x ^ (2^16) = x := by
  change decide (x ^ (2^16) = x) = true ↔ _
  simp only [decide_eq_true_eq]

def hRawDelta (x : GF2_128) : GF2_128 :=
  ∑ byte : Fin 16, ∑ bit : Fin 8,
    (V2ResponseCells.gf128Basis byte bit ^ (2^16) -
      V2ResponseCells.gf128Basis byte bit) *
      (if (SPBCS.Codec.FieldBytes.gf2_128.toBytes x byte).val.testBit bit.val
        then 1 else 0)

/-- The Frobenius exclusion gate is a linear combination of the exact native
raw response-byte bits with precomputable field coefficients. -/
theorem hRawDelta_eq (x : GF2_128) : hRawDelta x = x ^ (2^16) - x := by
  let bitval (byte : Fin 16) (bit : Fin 8) : GF2_128 :=
    if (SPBCS.Codec.FieldBytes.gf2_128.toBytes x byte).val.testBit bit.val
      then 1 else 0
  have hpow (byte : Fin 16) (bit : Fin 8) :
      (V2ResponseCells.gf128Basis byte bit * bitval byte bit) ^ (2^16) =
        V2ResponseCells.gf128Basis byte bit ^ (2^16) * bitval byte bit := by
    unfold bitval
    split_ifs <;> simp
  have hdec : (∑ byte : Fin 16, ∑ bit : Fin 8,
      V2ResponseCells.gf128Basis byte bit * bitval byte bit) = x :=
    V2ResponseCells.gf128_decode x
  calc
    hRawDelta x =
        (∑ byte : Fin 16, ∑ bit : Fin 8,
          (V2ResponseCells.gf128Basis byte bit * bitval byte bit) ^ (2^16)) -
        (∑ byte : Fin 16, ∑ bit : Fin 8,
          V2ResponseCells.gf128Basis byte bit * bitval byte bit) := by
      simp_rw [hpow]
      simp only [hRawDelta, bitval, sub_mul, Finset.sum_sub_distrib]
    _ = (∑ byte : Fin 16, ∑ bit : Fin 8,
          V2ResponseCells.gf128Basis byte bit * bitval byte bit) ^ (2^16) -
        (∑ byte : Fin 16, ∑ bit : Fin 8,
          V2ResponseCells.gf128Basis byte bit * bitval byte bit) := by
      rw [sum_pow_char_pow]
      congr 1
      apply Finset.sum_congr rfl
      intro byte _
      rw [sum_pow_char_pow]
    _ = x ^ (2^16) - x := by rw [hdec]

theorem h_full_raw_inverse (x : GF2_128) :
    V2WalletWireSigned.nativeBinaryReader.contains x = false ↔
      ∃ t : GF2_128, hRawDelta x * t = 1 := by
  rw [hRawDelta_eq]
  exact h_full_inverse x

/-- The second public run is short. Its decoded values are exactly the
native row interval after the first full run. -/
theorem ColumnPlan.second_short {K : Type} {contains : K → Bool}
    {r₀ r₁ : Fin (2^32)} {rs : List (Fin (2^32))} {xs : List K}
    (h : ColumnPlan contains false (r₀ :: r₁ :: rs) xs) :
    ∀ x ∈ (xs.drop r₀.val).take r₁.val, contains x = true := by
  cases h with
  | step hlen₀ _ next =>
      cases next with
      | step hlen₁ hcontains₁ _ =>
          simpa [hlen₀, hlen₁] using hcontains₁

theorem a_column_count {c : Controls} {xs : List GoldilocksExt2}
    (hplan : RunPlan 1470 c.aRuns)
    (hcols : ColumnPlan V2WalletWireFields.goldilocks2.contains false
      c.aRuns xs) : xs.length = 1470 := by
  rw [hcols.length, runPlan_sum hplan]

theorem h_column_count {c : Controls} {xs : List GF2_128}
    (hplan : RunPlan 1836 c.hRuns)
    (hcols : ColumnPlan V2WalletWireSigned.nativeBinaryReader.contains false
      c.hRuns xs) : xs.length = 1836 := by
  rw [hcols.length, runPlan_sum hplan]

/-- The signed seed-41 A profile's first witness row occupies the 49 short
positions immediately after its 49 full R′ entries. -/
theorem seed41_a_first_witness_short {xs : List GoldilocksExt2}
    (h : ColumnPlan V2WalletWireFields.goldilocks2.contains false
      seed41Controls.aRuns xs) :
    ∀ x ∈ (xs.drop 49).take 49,
      goldilocksExt2Coords x 1 = 0 := by
  have h' : ColumnPlan V2WalletWireFields.goldilocks2.contains false
      (49 :: 49 :: [1372]) xs := h
  intro x hx
  exact (a_short_coordinate x).mp (ColumnPlan.second_short h' x hx)

/-- The H profile's first witness row likewise occupies exactly 34 short
positions after its 34 full R′ entries. -/
theorem seed41_h_first_witness_short {xs : List GF2_128}
    (h : ColumnPlan V2WalletWireSigned.nativeBinaryReader.contains false
      seed41Controls.hRuns xs) :
    ∀ x ∈ (xs.drop 34).take 34, x ^ (2^16) = x := by
  have h' : ColumnPlan V2WalletWireSigned.nativeBinaryReader.contains false
      (34 :: 34 :: [1768]) xs := h
  intro x hx
  exact (h_short_fixed x).mp (ColumnPlan.second_short h' x hx)

theorem readElements_sound {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (flag : Bool) (n : ℕ) (bytes tail : List Byte) (xs : List K)
    (h : readElements FB SB flag n bytes = some (xs, tail)) :
    xs.length = n ∧ ∀ x ∈ xs, SB.contains x = flag := by
  induction n generalizing flag bytes xs tail with
  | zero =>
      simp [readElements] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ n ih =>
      cases flag with
      | false =>
          simp [readElements, Option.bind_eq_some_iff] at h
          rcases h with ⟨b, rest, htake, x, hx, hnot, ys, hrec, hxs⟩
          subst xs
          obtain ⟨hl, hc⟩ := ih false rest tail ys hrec
          constructor
          · simp [hl]
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hnot
            · exact hc v hv
      | true =>
          simp [readElements, Option.bind_eq_some_iff] at h
          rcases h with ⟨b, rest, htake, x, hx, ys, hrec, hxs⟩
          subst xs
          obtain ⟨hl, hc⟩ := ih true rest tail ys hrec
          constructor
          · simp [hl]
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact SB.decode_contains b _ hx
            · exact hc v hv

/-- Successful native parsing gives one representation-checked segment per
published run, in the same order as the original packet byte stream. -/
theorem readRuns_plan_columns {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (maxRun fuel remaining base : ℕ) (flag first : Bool) (prev : ℕ)
    (runs : List (Fin (2^32))) (packet : List Byte)
    (xs : List K) (tail : List Byte)
    (hplan : RunPlan remaining runs)
    (hreads : ∀ q ∈ runHeaders fb sb base flag runs,
      readU32 (packet.drop q.1) = some (q.2.val, packet.drop (q.1 + 4)))
    (hparse : readRuns FB SB maxRun fuel remaining flag first prev
      (packet.drop base) = some (xs, tail)) :
    ColumnPlan SB.contains flag runs xs := by
  induction hplan generalizing fuel base flag first prev xs tail with
  | done =>
      simp [readRuns] at hparse
      obtain ⟨rfl, _⟩ := hparse
      exact ColumnPlan.done flag
  | step rem r rs hpositive hle next ih =>
      have hhead : readU32 (packet.drop base) =
          some (r.val, packet.drop (base + 4)) := by
        apply hreads (base, r)
        cases flag <;> simp [runHeaders]
      cases fuel with
      | zero =>
          cases rem with
          | zero => omega
          | succ rem' => simp [readRuns] at hparse
      | succ fuel =>
          cases rem with
          | zero => omega
          | succ rem' =>
              simp [readRuns, hhead, Option.bind_eq_some_iff] at hparse
              rcases hparse with ⟨_, a, b, hElems, ys, hRec, hxs⟩
              subst xs
              let nextBase := base + 4 + (if flag then sb else fb) * r.val
              have hdrop := readElements_drop FB SB flag r.val
                (packet.drop (base + 4)) b a hElems
              have haddr : b = packet.drop nextBase := by
                rw [hdrop, List.drop_drop]
              have hheader : runHeaders fb sb base flag (r :: rs) =
                  (base, r) :: runHeaders fb sb nextBase (!flag) rs := by
                cases flag <;> rfl
              have htailReads : ∀ q ∈ runHeaders fb sb nextBase (!flag) rs,
                  readU32 (packet.drop q.1) =
                    some (q.2.val, packet.drop (q.1 + 4)) := by
                intro q hq
                apply hreads q
                rw [hheader]
                exact List.mem_cons_of_mem _ hq
              obtain ⟨hlen, hcontains⟩ :=
                readElements_sound FB SB flag r.val
                  (packet.drop (base + 4)) b a hElems
              exact ColumnPlan.step hlen hcontains
                (ih fuel nextBase (!flag) false r.val ys tail
                  htailReads (haddr ▸ hRec))

set_option maxRecDepth 4096 in
/-- Each A column of the actual component parser belongs to its checked
public run: full Goldilocks² values have nonzero imaginary coordinate, and
short values are canonical prime-field residues. -/
theorem a_columns_from_parser {F : Type} [Field F]
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → F)
    (hcircuit : (circuit F P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packet z)
    (hplan : RunPlan 1470 c.aRuns)
    (p : Parsed GoldilocksExt2
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.aOuter
        V2WalletWireSigned.aLayout))
    (hparse : V2WalletWire.parse Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.aOuter
        V2WalletWireSigned.aLayout) false
      (localProof packet c.aStart) = some p) :
    ColumnPlan V2WalletWireFields.goldilocks2.contains false
      c.aRuns p.columns := by
  let L := V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.aOuter
    V2WalletWireSigned.aLayout
  rcases parse_components_remainder Codec.FieldBytes.goldilocksExt2
    V2WalletWireFields.goldilocks2 L (localProof packet c.aStart) p hparse with
    ⟨runInput, afterRuns, _, hinput, hrun, _, _, _⟩
  have hrunInput : runInput = (List.ofFn packet).drop (aRunStart c) := by
    rw [localProof_bytes, List.drop_drop] at hinput
    have hOff : L.before + 16 * (L.block + L.polyS +
        (1 + 2 * L.nk + L.block)) + L.quad0 * 16 +
        L.quad2 * 16 + L.nreq * L.saltBytes = 26608 := by
      decide +kernel
    rw [hOff] at hinput
    have hbase : c.aStart + 26608 = aRunStart c := by
      norm_num [aRunStart, Controls.aStart]
    rw [hbase] at hinput
    exact hinput
  rw [hrunInput] at hrun
  apply readRuns_plan_columns Codec.FieldBytes.goldilocksExt2
    V2WalletWireFields.goldilocks2 (2^25 - 1) 1471 1470
    (aRunStart c) false true 0 c.aRuns (List.ofFn packet)
    p.columns afterRuns hplan
  · intro q hq
    apply circuit_native_read_mem P c packet hbound a hcircuit hpacket q
    simp [controlWords, hq]
  · exact hrun

set_option maxRecDepth 4096 in
/-- The H parser's full entries are outside GF(2¹⁶) by the native
Frobenius test; short entries use the fixed initialized beta basis. -/
theorem h_columns_from_parser {F : Type} [Field F]
    (P : ℕ) [NeZero P] (c : Controls) (packet : Fin P → Byte)
    (hbound : ∀ q ∈ controlWords c, q.1 + 4 ≤ P)
    (a : (Fin P × Fin 8) → F)
    (hcircuit : (circuit F P c).Holds a)
    (hpacket : ∀ z, a z = packetBits P packet z)
    (hplan : RunPlan 1836 c.hRuns)
    (p : Parsed GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout))
    (hparse : V2WalletWire.parse Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) false
      (localProof packet c.hStart) = some p) :
    ColumnPlan V2WalletWireSigned.nativeBinaryReader.contains false
      c.hRuns p.columns := by
  let L := V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
    V2WalletWireSigned.hLayout
  rcases parse_components_remainder Codec.FieldBytes.gf2_128
    V2WalletWireSigned.nativeBinaryReader L (localProof packet c.hStart) p hparse with
    ⟨runInput, afterRuns, _, hinput, hrun, _, _, _⟩
  have hrunInput : runInput = (List.ofFn packet).drop (hRunStart c) := by
    rw [localProof_bytes, List.drop_drop] at hinput
    have hOff : L.before + 16 * (L.block + L.polyS +
        (1 + 2 * L.nk + L.block)) + L.quad0 * 16 +
        L.quad2 * 16 + L.nreq * L.saltBytes = 30672 := by
      decide +kernel
    rw [hOff] at hinput
    have hbase : c.hStart + 30672 = hRunStart c := by
      norm_num [hRunStart]
    rw [hbase] at hinput
    exact hinput
  rw [hrunInput] at hrun
  apply readRuns_plan_columns Codec.FieldBytes.gf2_128
    V2WalletWireSigned.nativeBinaryReader (2^25 - 1) 1837 1836
    (hRunStart c) false true 0 c.hRuns (List.ofFn packet)
    p.columns afterRuns hplan
  · intro q hq
    apply circuit_native_read_mem P c packet hbound a hcircuit hpacket q
    simp [controlWords, hq]
  · exact hrun

end GordieHowe.Folding.V2WalletWireColumnRS
