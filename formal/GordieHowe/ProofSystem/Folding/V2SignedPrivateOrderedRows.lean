-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivatePinDecode
public import Mathlib.Data.List.ChainOfFn

@[expose] public section

/-!
# One-pass rows for a certified private source section

`rawSourceRow` scans all source corners for every selected row. Here a single
right fold puts each decoded raw corner into its equation's array bucket.
Prepending during the right fold preserves the physical order, including
duplicate corners. Empty buckets represent missing equations.
-/

namespace GordieHowe.Folding.V2SignedPrivateOrderedRows

open GordieHowe.Folding.V2SignedPrivateRawBridge
open GordieHowe.Folding.V2SignedPrivatePinDecode
open GordieHowe.Folding.V2SignedPrivateSourceEmbed
open GordieHowe.Folding.V2SignedPrivateCorners
open GordieHowe.Folding.AggregateNativeRows

/-- One pass over the physical corner list, with constant-time array bucket
updates. Certification ensures that every equation index is in range. -/
def buckets (e : ℕ) (corners : List RawCorner) : Array (List RawCorner) :=
  corners.foldr (fun c rows => rows.modify c.equation (c :: ·))
    (Array.replicate e [])

theorem buckets_size (e : ℕ) (corners : List RawCorner) :
    (buckets e corners).size = e := by
  induction corners with
  | nil => simp [buckets]
  | cons c cs ih =>
      simpa only [buckets, List.foldr_cons, Array.size_modify] using ih

/-- Each bucket is exactly the full ordered filter, even with missing rows,
repeated row indices, and repeated identical corners. -/
theorem buckets_get? (e : ℕ) (corners : List RawCorner) (n : ℕ) :
    (buckets e corners)[n]? =
      if n < e then some (corners.filter (fun c => c.equation == n)) else none := by
  induction corners with
  | nil =>
      by_cases hn : n < e <;> simp [buckets, hn]
  | cons c cs ih =>
      change ((buckets e cs).modify c.equation (c :: ·))[n]? = _
      rw [Array.getElem?_modify, ih]
      by_cases hc : c.equation = n
      · subst n
        by_cases hb : c.equation < e <;> simp [hb, List.filter]
      · have hbe : (c.equation == n) = false := by
          cases h : (c.equation == n) with
          | false => rfl
          | true => exact False.elim (hc (beq_iff_eq.mp h))
        by_cases hb : n < e <;> simp [hbe, hb, List.filter, hc]

theorem buckets_row (e : ℕ) (corners : List RawCorner) (n : Fin e) :
    (buckets e corners)[n.val]'(by simpa [buckets_size] using n.isLt) =
      corners.filter (fun c => c.equation == n.val) := by
  have h := buckets_get? e corners n.val
  simpa [Array.getElem?_eq_getElem, buckets_size, n.isLt] using h

/-- The certified section supplies bounded equation indices directly from
the bytes, before any row lookup. -/
theorem certified_bounded {k e t bits : ℕ}
    (p : CertifiedSection k e t bits) :
    ∀ c ∈ List.ofFn p.raw, c.equation < e := by
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  exact p.sourceEquation i

/-- Its decoded physical order is nondecreasing, so the same buckets can
also be stored as consecutive runs when desired. -/
theorem certified_ordered {k e t bits : ℕ}
    (p : CertifiedSection k e t bits) :
    (List.ofFn p.raw).Pairwise (fun a b => a.equation ≤ b.equation) := by
  have hchain : (List.ofFn p.raw).IsChain
      (fun a b => a.equation ≤ b.equation) := by
    rw [List.isChain_ofFn]
    intro i hi
    exact p.ordered ⟨i, by omega⟩ hi
  exact (List.isChain_iff_pairwise).mp hchain

/-- The array is built once from exactly the validated physical section;
each indexed row is the full raw corner filter. -/
def certifiedRows {k e t bits : ℕ}
    (p : CertifiedSection k e t bits) : Array (List RawCorner) :=
  buckets e (List.ofFn p.raw)

theorem certifiedRows_size {k e t bits : ℕ}
    (p : CertifiedSection k e t bits) : (certifiedRows p).size = e :=
  buckets_size e _

theorem certifiedRows_row {k e t bits : ℕ}
    (p : CertifiedSection k e t bits) (n : Fin e) :
    (certifiedRows p)[n.val]'(by simpa [certifiedRows_size] using n.isLt) =
      (List.ofFn p.raw).filter (fun c => c.equation == n.val) :=
  buckets_row e _ n

/-- The expected base row in the program reconstructed from the same bytes.
Its equation tags and typed corners are kept together until selection. -/
def typedBaseRow {k e t bits : ℕ} (p : CertifiedSection k e t bits)
    (n : Fin e) : List Corner :=
  (((List.ofFn fun i : Fin t =>
      (((p.program).base i).equation.val,
        sourceCorner ((p.program).base i))).filter
      (fun z => z.1 == n.val)).map Prod.snd)

private theorem typed_filter (cs : List RawCorner) (n : ℕ) :
    typedRow (cs.filter (fun c => c.equation == n)) =
      ((cs.map fun c => (c.equation, c.typed)).filter
        (fun z => z.1 == n)).map Prod.snd := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : c.equation == n
      · simp [typedRow, h, List.filter, List.map] at ih ⊢
        exact ih
      · simp [typedRow, h, List.filter, List.map] at ih ⊢
        exact ih

/-- The array bucket has the exact typed corner list of the decoded base
program. This transports the one-pass raw classification through
`CertifiedSection.base_from_bytes` without assuming a row match. -/
theorem certifiedRows_typed_base {k e t bits : ℕ}
    (p : CertifiedSection k e t bits) (n : Fin e) :
    typedRow ((certifiedRows p)[n.val]'(by
      simpa [certifiedRows_size] using n.isLt)) = typedBaseRow p n := by
  rw [certifiedRows_row, typed_filter]
  unfold typedBaseRow
  have hmap :
      (List.ofFn fun i : Fin t =>
        (((p.program).base i).equation.val,
          sourceCorner ((p.program).base i))) =
        (List.ofFn p.raw).map (fun c => (c.equation, c.typed)) := by
    simp only [List.map_ofFn]
    congr 1
    funext i
    have he : ((p.program).base i).equation.val = (p.raw i).equation := rfl
    rw [he, p.base_from_bytes]
    rfl
  rw [hmap]

private theorem select_nonzero {k E : ℕ}
    (cs : List (SourceCorner GF2_256 k E)) (n : Fin E) :
    nonzeroRow (cs.map fun c =>
      if c.equation = n then sourceCorner c else ⟨0,0,0⟩) =
      cs.filterMap (fun c => if c.equation = n then some (sourceCorner c) else none) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : c.equation = n
      · simpa [nonzeroRow, h, sourceCorner, c.coefficient_ne] using
          congrArg (List.cons (sourceCorner c)) ih
      · simpa [nonzeroRow, h] using ih

private theorem filter_pairs (cs : List (ℕ × Corner)) (n : ℕ) :
    cs.filterMap (fun z => if z.1 = n then some z.2 else none) =
      (cs.filter (fun z => z.1 == n)).map Prod.snd := by
  induction cs with
  | nil => rfl
  | cons z zs ih =>
      by_cases h : z.1 = n <;> simp [h, ih]

private theorem filterMap_ofFn {α β : Type} {q : ℕ}
    (f : Fin q → α) (g : α → Option β) :
    (List.ofFn f).filterMap g =
      (List.ofFn fun i => g (f i)).filterMap id := by
  calc
    (List.ofFn f).filterMap g = ((List.ofFn f).map g).filterMap id := by
      simp [List.filterMap_map]
    _ = (List.ofFn fun i => g (f i)).filterMap id := by
      rw [List.map_ofFn]
      rfl

private theorem sourceRow_base {k e t bits : ℕ}
    (P : Program GF2_256 k e t bits) (n : Fin e) :
    nonzeroRow (sourceRow P (P.sourceEquation n)) =
      ((List.ofFn fun i : Fin t =>
        ((P.base i).equation.val, sourceCorner (P.base i))).filter
          (fun z => z.1 == n.val)).map Prod.snd := by
  have hsplit : (List.ofFn P.entry) =
      (List.ofFn fun i : Fin t => P.entry (P.sourceIndex i)) ++
      (List.ofFn fun i : Fin (1 + 2 * bits) =>
        P.entry ⟨t + i.val, by simp only [Program.terms]; omega⟩) := by
    let f : Fin (t + (1 + 2 * bits)) → SourceCorner GF2_256 k P.equations :=
      fun i => P.entry ⟨i.val, by simp only [Program.terms]; omega⟩
    have hadd := List.ofFn_add (f := f)
    have hf : List.ofFn P.entry = List.ofFn f := by
      apply List.ext_getElem
      · change (List.ofFn (fun i : Fin P.terms => P.entry i)).length =
          (List.ofFn f).length
        simp [Program.terms, Nat.add_assoc]
      · intro i hi hj
        simp [f]
    rw [hf]
    simpa [f, Program.sourceIndex] using hadd
  let sel : SourceCorner GF2_256 k P.equations → Option Corner :=
    fun c => if c.equation = P.sourceEquation n then some (sourceCorner c) else none
  have hsource : nonzeroRow (sourceRow P (P.sourceEquation n)) =
      (List.ofFn P.entry).filterMap sel := by
    have h := select_nonzero (List.ofFn P.entry) (P.sourceEquation n)
    simpa [sourceRow, List.map_ofFn, Function.comp_def, sel] using h
  rw [hsource, hsplit, List.filterMap_append]
  have hfirst :
      (List.ofFn fun i : Fin t => P.entry (P.sourceIndex i)).filterMap sel =
      ((List.ofFn fun i : Fin t =>
        ((P.base i).equation.val, sourceCorner (P.base i))).filter
          (fun z => z.1 == n.val)).map Prod.snd := by
    have hpoint (i : Fin t) : sel (P.entry (P.sourceIndex i)) =
        if (P.base i).equation.val = n.val then
          some (sourceCorner (P.base i)) else none := by
      have hs := P.source_entry i
      have he : ((P.entry (P.sourceIndex i)).equation = P.sourceEquation n) ↔
          (P.base i).equation.val = n.val := by
        simp [Fin.ext_iff, Program.sourceEquation, hs.2.2.2]
      have hc : sourceCorner (P.entry (P.sourceIndex i)) =
          sourceCorner (P.base i) := by
        simp [sourceCorner, hs.1, hs.2.1, hs.2.2.1]
      simp [sel, he, hc]
    rw [← filter_pairs (List.ofFn fun i : Fin t =>
      ((P.base i).equation.val, sourceCorner (P.base i))) n.val]
    calc
      (List.ofFn fun i : Fin t => P.entry (P.sourceIndex i)).filterMap sel =
          (List.ofFn fun i : Fin t => sel (P.entry (P.sourceIndex i))).filterMap id :=
        filterMap_ofFn _ _
      _ = (List.ofFn fun i : Fin t =>
          if (P.base i).equation.val = n.val then
            some (sourceCorner (P.base i)) else none).filterMap id := by
        exact congrArg (List.filterMap id) (congrArg List.ofFn (funext hpoint))
      _ = (List.ofFn fun i : Fin t =>
          ((P.base i).equation.val, sourceCorner (P.base i))).filterMap
            (fun z => if z.1 = n.val then some z.2 else none) := by
        exact (filterMap_ofFn
          (fun i : Fin t => ((P.base i).equation.val, sourceCorner (P.base i)))
          (fun z => if z.1 = n.val then some z.2 else none)).symm
  have hextra :
      (List.ofFn fun i : Fin (1 + 2 * bits) =>
        P.entry ⟨t + i.val, by simp only [Program.terms]; omega⟩).filterMap sel = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro c hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    let idx : Fin P.terms := ⟨t + j.val, by simp only [Program.terms]; omega⟩
    have hb : ¬ idx.val < t := by dsimp [idx]; omega
    by_cases hz : idx.val = t
    · have he : (P.entry idx).equation.val = e := by
        simp [Program.entry, hz]
      have hne : (P.entry idx).equation ≠ P.sourceEquation n := by
        intro h
        have hv := congrArg Fin.val h
        simp only [he, Program.sourceEquation] at hv
        omega
      change sel (P.entry idx) = none
      simp [sel, hne]
    · have he : (P.entry idx).equation.val =
          e + 1 + (idx.val - t - 1) / 2 := by
        simp [Program.entry, hb, hz]
      have hne : (P.entry idx).equation ≠ P.sourceEquation n := by
        intro h
        have hv := congrArg Fin.val h
        simp only [he, Program.sourceEquation] at hv
        omega
      change sel (P.entry idx) = none
      simp [sel, hne]
  simp [hfirst, hextra]

/-- The one-pass row is the full nonzero typed source row used by the SHA
fragment relation. -/
theorem certifiedRows_typed_source {k e t bits : ℕ}
    (p : CertifiedSection k e t bits) (n : Fin e) :
    nonzeroRow (sourceRow p.program (p.program.sourceEquation n)) =
      typedRow ((certifiedRows p)[n.val]'(by
        simpa [certifiedRows_size] using n.isLt)) := by
  rw [sourceRow_base]
  exact (certifiedRows_typed_base p n).symm

/-- Exact raw-byte comparison with an expected typed row can be performed on
the one-pass bucket. No coefficient is normalized or discarded. -/
theorem certifiedRows_match_iff {k e t bits : ℕ}
    (p : CertifiedSection k e t bits) (n : Fin e) (expected : List Corner) :
    (certifiedRows p)[n.val]'(by
      simpa [certifiedRows_size] using n.isLt) =
        expected.map (RawCorner.ofTyped n.val) ↔
      typedBaseRow p n = expected := by
  let row := (certifiedRows p)[n.val]'(by
    simpa [certifiedRows_size] using n.isLt)
  have htag : ∀ c ∈ row, c.equation = n.val := by
    intro c hc
    rw [show row = (List.ofFn p.raw).filter
      (fun c => c.equation == n.val) from certifiedRows_row p n] at hc
    exact beq_iff_eq.mp (List.mem_filter.mp hc).2
  have hround : (typedRow row).map (RawCorner.ofTyped n.val) = row := by
    simp only [typedRow, List.map_map]
    calc
      row.map (RawCorner.ofTyped n.val ∘ RawCorner.typed) = row.map id := by
        apply List.map_congr_left
        intro c hc
        simp only [Function.comp_apply, id_eq]
        rw [← htag c hc]
        exact RawCorner.ofTyped_typed c
      _ = row := by simp
  constructor
  · intro h
    have ht := certifiedRows_typed_base p n
    change typedRow row = typedBaseRow p n at ht
    change row = expected.map (RawCorner.ofTyped n.val) at h
    rw [h, typedRow_ofTyped] at ht
    exact ht.symm
  · intro h
    calc
      row = (typedRow row).map (RawCorner.ofTyped n.val) := hround.symm
      _ = (typedBaseRow p n).map (RawCorner.ofTyped n.val) := by
        rw [certifiedRows_typed_base p n]
      _ = expected.map (RawCorner.ofTyped n.val) := by rw [h]

/-- The SHA checker reads the same ordered 32-byte corners from the bucket as from `rawSourceRow`, including duplicates. -/
theorem certifiedRows_raw_source {k e t bits : ℕ}
    (p : CertifiedSection k e t bits) (n : Fin e) :
    rawSourceRow p.program n =
      (certifiedRows p)[n.val]'(by
        simpa [certifiedRows_size] using n.isLt) := by
  have hbase : nonzeroRow (sourceRow p.program (p.program.sourceEquation n)) =
      typedBaseRow p n := sourceRow_base p.program n
  have hraw := (certifiedRows_match_iff p n (typedBaseRow p n)).mpr rfl
  unfold rawSourceRow
  rw [hbase]
  exact hraw.symm

/-- Build the buckets once and check any finite family of requested source
rows, including repeated requests for one equation. -/
def checkRows {k e t bits q : ℕ} (p : CertifiedSection k e t bits)
    (requested : Fin q → Fin e × List Corner) : Bool :=
  let rows := certifiedRows p
  have hsize : rows.size = e := certifiedRows_size p
  decide (∀ i : Fin q,
    rows[(requested i).1.val]'(by rw [hsize]; exact (requested i).1.isLt) =
      (requested i).2.map (RawCorner.ofTyped (requested i).1.val))

theorem checkRows_iff {k e t bits q : ℕ} (p : CertifiedSection k e t bits)
    (requested : Fin q → Fin e × List Corner) :
    checkRows p requested = true ↔
      ∀ i : Fin q, typedBaseRow p (requested i).1 = (requested i).2 := by
  simp only [checkRows, decide_eq_true_eq]
  exact forall_congr' fun i => certifiedRows_match_iff p (requested i).1 (requested i).2

end GordieHowe.Folding.V2SignedPrivateOrderedRows
