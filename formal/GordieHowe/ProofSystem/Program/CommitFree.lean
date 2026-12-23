-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldReadyGeneric
public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Kit
public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Layout

@[expose] public section

/-!
# What the product-free commitment needs of a domain

A domain proved under the product-free commitment (`StageCommitment.productFree`) commits no
product cell. Its squaring-chain stage, if any, is checked by the Frobenius response after the
tree's run (`RingSwitching.Tree.closedFrob`). The domain's check (`RealizedProgram.commitFreeB`,
a conjunct of `fieldOkB`) decides what the construction covers, on the program and the
parameters' packing edges of the domain, at the declared characteristic of the domain's field:

* the domain has no quadratic predicate (`isQuad`);
* outside characteristic `2` no packing edge has squaring-chain masks (`chainEdges`); in
  characteristic `2` exactly one does, and its child has degree `1` (a squaring chain over
  `GF(2)`).

So a domain has the Frobenius response (`frobB`: product-free in characteristic `2`) exactly
when it has its one squaring-chain stage, and its cells (`FrobPads`) and charges
(`frobChargesAt`) are keyed on that. A product-free domain in characteristic `2` without a
squaring-chain stage is refused. Its Prop form is `CommitFreeOk`, with `commitFreeB_iff`.

At a squaring-chain edge of child degree `1` in characteristic `2` the product-free domain uses
the squaring chain without product rows (`REdge.free`, `MaskKit.chainFree`).
-/

namespace GordieHowe.RealizedProgram

open Export PEdge IOP

/-! ### The free kit at the squaring-chain edge -/

/-- **The realized edge under the product-free commitment**: at a squaring-chain edge with child
degree `1` in characteristic `2`, the edge's kit with the squaring chain without product rows
(`MaskKit.chainFree`); every other edge unchanged. The plan edge, the stage basis, the order
and the top are the edge's. A squaring-chain edge the check refuses (characteristic other than `2`
or child degree above `1`) is left unchanged; under `CommitFreeOk` no such edge exists. -/
def REdge.free {F : FieldInterp} {Pk : F.Packing} (r : REdge F Pk) : REdge F Pk :=
  if h : Pk.p = 2 ∧ r.plan.childDegree = 1 ∧ r.plan.mode = .squaringChain then
    ⟨r.plan, { r.kit with masks := MaskKit.chainFree h.1 }⟩
  else r

/-- **The substitution keeps the plan edge.** -/
@[simp] theorem REdge.plan_free {F : FieldInterp} {Pk : F.Packing} (r : REdge F Pk) :
    r.free.plan = r.plan := by
  unfold REdge.free
  split <;> rfl

/-- **The substitution keeps the plan edges of a list**, so the tree's shape, routing and nodes,
read from the plan edges, are unchanged. -/
@[simp] theorem map_plan_free {F : FieldInterp} {Pk : F.Packing} (rs : List (REdge F Pk)) :
    (rs.map REdge.free).map REdge.plan = rs.map REdge.plan := by
  simp [List.map_map, Function.comp_def]

/-- **Outside a squaring-chain edge of child degree `1` in characteristic `2` the substitution is
the identity.** -/
theorem REdge.free_of_not {F : FieldInterp} {Pk : F.Packing} (r : REdge F Pk)
    (h : ¬ (Pk.p = 2 ∧ r.plan.childDegree = 1 ∧ r.plan.mode = .squaringChain)) : r.free = r := by
  simp only [REdge.free, h, dite_false]

/-- **The substitution adds no prefix cells**: the free squaring chain has none
(`MaskKit.chainFree`). -/
theorem REdge.nPre_free_le {F : FieldInterp} {Pk : F.Packing} (r : REdge F Pk) :
    r.free.kit.masks.nPre ≤ r.kit.masks.nPre := by
  by_cases hc : Pk.p = 2 ∧ r.plan.childDegree = 1 ∧ r.plan.mode = .squaringChain
  · have e : r.free = ⟨r.plan, { r.kit with masks := MaskKit.chainFree hc.1 }⟩ := by
      simp only [REdge.free, hc, and_self, dite_true]
    rw [e]
    exact Nat.zero_le _
  · rw [r.free_of_not hc]

/-- **The free edges have at most the edges' prefix cells** (`REdge.nPre_free_le`). -/
theorem npOf_map_free_le {F : FieldInterp} {Pk : F.Packing} (rs : List (REdge F Pk)) :
    npOf Pk (rs.map REdge.free) ≤ npOf Pk rs := by
  rw [npOf, npOf, preOff, preOff, List.take_length, List.take_length, List.map_map]
  exact List.sum_le_sum fun r _ => REdge.nPre_free_le r

/-- **The substitution keeps the field's kits except for their masks** (`RealizedOk`). -/
theorem realizedOk_map_free {ir : RealizedProgram} {I : Interp} {d : ℕ}
    {Pk : (I (ir.domainField d)).Packing} {rs : List (REdge (I (ir.domainField d)) Pk)}
    (h : ir.RealizedOk d rs) : ir.RealizedOk d (rs.map REdge.free) := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  obtain ⟨E, hE, hk⟩ := h r hr
  by_cases hc : Pk.p = 2 ∧ r.plan.childDegree = 1 ∧ r.plan.mode = .squaringChain
  · have e : r.free = ⟨r.plan, { r.kit with masks := MaskKit.chainFree hc.1 }⟩ :=
      by simp only [REdge.free, hc, and_self, dite_true]
    rw [e]
    refine ⟨E, hE, ?_⟩
    change { r.kit with masks := MaskKit.chainFree hc.1 } =
      { E with masks := MaskKit.chainFree hc.1 }
    rw [hk]
  · rw [r.free_of_not hc]
    exact ⟨E, hE, hk⟩

/-- **An edge equal to one whose kit has the trivial residual condition has the trivial residual
condition.** -/
theorem REdge.residual_of_eq {F : FieldInterp} {Pk : F.Packing} {r r' : REdge F Pk} (h : r = r')
    (hR : r'.kit.ResidualFree) {ι : Type} (cp : Fin r.kit.masks.nPre → ι)
    (co : Fin r.kit.masks.nOwn → ι) (x : ι → F.K) : r.kit.masks.Residual cp co x := by
  subst h
  exact hR cp co x

/-- **At a squaring-chain edge of child degree `1` in characteristic `2`, the free kit's residual
condition is the chain's squaring triples** (`MaskKit.chainFree`), read through the count `hn`
of its own cells, at any edge `r'` equal to the free edge. -/
theorem REdge.residual_free {F : FieldInterp} {Pk : F.Packing} (r : REdge F Pk)
    (hs : Pk.p = 2 ∧ r.plan.childDegree = 1 ∧ r.plan.mode = .squaringChain) {r' : REdge F Pk}
    (hr' : r' = r.free) {ι : Type} (cp : Fin r'.kit.masks.nPre → ι)
    (co : Fin r'.kit.masks.nOwn → ι) (x : ι → F.K)
    (hn : r'.plan.degree + ∑ k : Fin r'.plan.degree, r'.plan.childDegree * (k : ℕ) =
      r'.kit.masks.nOwn)
    (hc : Ligero.Routing.SourceProducts
      (MaskKit.chainCells (b := r'.plan.childDegree)
        fun o => co ⟨o.1, lt_of_lt_of_eq o.2 hn⟩).products x) :
    r'.kit.masks.Residual cp co x := by
  have e : r.free = ⟨r.plan, { r.kit with masks := MaskKit.chainFree hs.1 }⟩ := by
    simp only [REdge.free, hs, and_self, dite_true]
  subst hr'
  revert cp co hn hc
  rw [e]
  intro cp co hn hc
  exact hc

/-- **At a squaring-chain edge of child degree `1` in characteristic `2`, the free kit's mask
condition is the chain's squaring triples** (`MaskScheme.squaringChainFree`), read through the
count `hn` of its own cells, at any edge `r'` equal to the free edge. -/
theorem REdge.chains_of_valid_free {F : FieldInterp} {Pk : F.Packing} (r : REdge F Pk)
    (hs : Pk.p = 2 ∧ r.plan.childDegree = 1 ∧ r.plan.mode = .squaringChain) {r' : REdge F Pk}
    (hr' : r' = r.free) {ι : Type} (cp : Fin r'.kit.masks.nPre → ι)
    (co : Fin r'.kit.masks.nOwn → ι) (x : ι → F.K)
    (hn : r'.plan.degree + ∑ k : Fin r'.plan.degree, r'.plan.childDegree * (k : ℕ) =
      r'.kit.masks.nOwn)
    (hv : (r'.kit.masks.scheme cp co).Valid x) :
    Ligero.Routing.SourceProducts (MaskKit.chainCells (b := r'.plan.childDegree)
      fun o => co ⟨o.1, lt_of_lt_of_eq o.2 hn⟩).products x := by
  have e : r.free = ⟨r.plan, { r.kit with masks := MaskKit.chainFree hs.1 }⟩ := by
    simp only [REdge.free, hs, and_self, dite_true]
  subst hr'
  revert cp co hn hv
  rw [e]
  intro cp co hn hv
  exact hv

/-- **Two positions of a list satisfying a predicate that holds at exactly one element are one.** -/
theorem eq_of_countP_eq_one {α : Type*} {l : List α} {p : α → Bool} (h : l.countP p = 1) {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (hpa : p l[a] = true) (hpb : p l[b] = true) :
    a = b := by
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb ha hpb hpa (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
  have h1 : 0 < (l.take (a + 1)).countP p :=
    List.countP_pos_iff.2 ⟨l[a], List.mem_iff_getElem.2 ⟨a, by simp; omega, by simp⟩, hpa⟩
  have h2 : 0 < (l.drop (a + 1)).countP p :=
    List.countP_pos_iff.2 ⟨l[b], List.mem_iff_getElem.2 ⟨b - (a + 1), by simp; omega,
      by simp only [List.getElem_drop]; congr 1; omega⟩, hpb⟩
  have := List.countP_append (l₁ := l.take (a + 1)) (l₂ := l.drop (a + 1)) (p := p)
  rw [List.take_append_drop] at this
  omega

/-! ### The product-free domain -/

section Free

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The realized edges of the product-free domain**: the ready data's, with the free squaring
chain at the squaring-chain edge (`REdge.free`). -/
abbrev FieldReady.rsFree : List (REdge (I (ir.domainField d)) R.Pk) := R.rs.map REdge.free

/-- **The claim checks hold at the free edges**: the plan edges are the same (`map_plan_free`) and
the kits are the field's except for their masks (`realizedOk_map_free`). -/
theorem FieldReady.claimOk_free : ir.ClaimOk R.rsFree :=
  have h := R.claimOk
  ⟨by rw [map_plan_free]; exact h.tree, by rw [map_plan_free]; exact h.place,
    realizedOk_map_free h.realized, by rw [map_plan_free]; exact h.views, h.inputs, h.batches,
    h.quads, h.wf⟩

/-- **The domain has the Frobenius response and passes the product-free check**: product-free in
characteristic `2` with its squaring-chain stage (`frobB`), with no quadratic predicate and that
stage's one edge over `GF(2)` (`CommitFreeOk`). -/
structure FieldReady.FrobOk : Prop where
  /-- The product-free commitment in characteristic `2`, with the squaring-chain stage. -/
  frob : frobB R.forms.commitment R.Pk.p R.forms.chain = true
  /-- The product-free check. -/
  check : ir.CommitFreeOk d (P.packingOf d) R.Pk.p

variable {R} in
/-- The characteristic of a domain with the Frobenius response is `2`. -/
theorem FieldReady.FrobOk.p_eq (h : R.FrobOk) : R.Pk.p = 2 :=
  (frobB_eq_true.1 h.frob).2.1

/-- **The position of the squaring-chain edge** among the realized edges. -/
def FieldReady.chainIdx : ℕ := R.rs.findIdx fun r => r.plan.mode == .squaringChain

variable {R} in
/-- **The one squaring-chain edge** of a domain with the Frobenius response, over `GF(2)`. -/
theorem FieldReady.FrobOk.exists_chain (h : R.FrobOk) :
    ∃ e, chainEdges (P.packingOf d) = [e] ∧ e.childDegree = 1 := by
  have hc := h.check.chains
  have hn : chainEdges (P.packingOf d) ≠ [] := by
    have h2 := (frobB_eq_true.1 h.frob).2.2
    rw [FieldReady.forms_chain] at h2
    simpa using h2
  generalize chainEdges (P.packingOf d) = l at hc hn ⊢
  cases hc with
  | nil => exact absurd rfl hn
  | single _ he => exact ⟨_, rfl, he⟩

variable {R} in
/-- The squaring-chain edge is a realized edge. -/
theorem FieldReady.FrobOk.chainIdx_lt (h : R.FrobOk) : R.chainIdx < R.rs.length := by
  obtain ⟨e, he, -⟩ := h.exists_chain
  have hm : e ∈ chainEdges (P.packingOf d) := he ▸ List.mem_singleton_self e
  simp only [chainEdges, List.mem_filter, beq_iff_eq] at hm
  rw [← R.rs_plan] at hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm.1
  exact List.findIdx_lt_length_of_exists ⟨r, hr, by simpa using hm.2⟩

variable {R} in
/-- **The squaring-chain edge is the free kit's edge**: characteristic `2`, child degree `1`,
squaring-chain mode. -/
theorem FieldReady.FrobOk.chain_spec (h : R.FrobOk) :
    R.Pk.p = 2 ∧ (R.rs[R.chainIdx]'h.chainIdx_lt).plan.childDegree = 1 ∧
      (R.rs[R.chainIdx]'h.chainIdx_lt).plan.mode = .squaringChain := by
  have hmode : (R.rs[R.chainIdx]'h.chainIdx_lt).plan.mode = .squaringChain := by
    exact beq_iff_eq.1 (List.findIdx_getElem (xs := R.rs)
      (p := fun r : REdge _ R.Pk => r.plan.mode == PackingMode.squaringChain) (w := h.chainIdx_lt))
  obtain ⟨e, he, hd⟩ := h.exists_chain
  have hmem : (R.rs[R.chainIdx]'h.chainIdx_lt).plan ∈ chainEdges (P.packingOf d) := by
    simp only [chainEdges, List.mem_filter, beq_iff_eq, hmode, and_true]
    rw [← R.rs_plan]
    exact List.mem_map_of_mem (List.getElem_mem _)
  rw [he, List.mem_singleton] at hmem
  exact ⟨h.p_eq, hmem ▸ hd, hmode⟩

variable {R} in
/-- The squaring-chain edge is a free edge. -/
theorem FieldReady.FrobOk.chainIdx_lt_free (h : R.FrobOk) : R.chainIdx < R.rsFree.length := by
  rw [List.length_map]
  exact h.chainIdx_lt

variable {R} in
/-- **The relative degree of the squaring-chain edge.** -/
abbrev FieldReady.FrobOk.deg (h : R.FrobOk) : ℕ :=
  (R.rsFree[R.chainIdx]'h.chainIdx_lt_free).plan.degree

variable {R} in
/-- **The child degree of the squaring-chain edge.** -/
abbrev FieldReady.FrobOk.child (h : R.FrobOk) : ℕ :=
  (R.rsFree[R.chainIdx]'h.chainIdx_lt_free).plan.childDegree

variable {R} in
/-- The squaring-chain edge of a domain with the Frobenius response is over `GF(2)`. -/
theorem FieldReady.FrobOk.child_eq (h : R.FrobOk) : h.child = 1 := by
  rw [FieldReady.FrobOk.child, List.getElem_map, REdge.plan_free]
  exact h.chain_spec.2.1

variable {R} in
/-- **The free squaring-chain edge has the chain's own cells**: `D` masks and `m D (D − 1) / 2`
chain cells (`MaskKit.chainFree`). -/
theorem FieldReady.FrobOk.nOwn_eq (h : R.FrobOk) :
    h.deg + ∑ k : Fin h.deg, h.child * (k : ℕ) =
      (R.rsFree[R.chainIdx]'h.chainIdx_lt_free).kit.masks.nOwn := by
  have hs := h.chain_spec
  have e : (R.rsFree[R.chainIdx]'h.chainIdx_lt_free) =
      ⟨(R.rs[R.chainIdx]'h.chainIdx_lt).plan, { (R.rs[R.chainIdx]'h.chainIdx_lt).kit with
        masks := MaskKit.chainFree hs.1 }⟩ := by
    show (R.rs.map REdge.free)[R.chainIdx]'_ = _
    rw [List.getElem_map]
    simp only [REdge.free, hs, and_self, dite_true]
  rw [FieldReady.FrobOk.deg, FieldReady.FrobOk.child, e]
  rfl

/-- **The Frobenius response's cell `j`** of the product-free domain (`FrobPads.cell`). -/
def frobCell (h : R.FrobOk) (j : Fin 2) : ir.FCell src R.forms R.Pk R.rsFree :=
  .inr (.inr (.pad (.inr (.inr (FrobPads.cell _ h.frob j)))))

/-- **The Frobenius response's cells of the product-free domain**: the squaring relations of the
squaring-chain edge's own cells (`MaskKit.chainCells`, `Frobenius.FrobCells.ofSquaringChain`) and
the two response cells (`frobCell`). -/
def fieldFrobCells (h : R.FrobOk) :
    Frobenius.FrobCells (ir.FCell src R.forms R.Pk R.rsFree) (∑ k : Fin h.deg, h.child * (k : ℕ)) :=
  Frobenius.FrobCells.ofSquaringChain
    (MaskKit.chainCells (b := h.child) fun o => .inr (.inr (.mask ⟨⟨R.chainIdx, h.chainIdx_lt_free⟩,
      ⟨o.1, lt_of_lt_of_eq o.2 h.nOwn_eq⟩⟩)))
    (frobCell src R h 0) (frobCell src R h 1)

/-- **The squaring relations give the free tree's residual condition** (`PEdge.residualOf`): at
the squaring-chain edge its triples (`REdge.residual_free`), elsewhere the registry's
trivial one. -/
theorem residual_of_chainsAt (h : R.FrobOk)
    (x : ir.FCell src R.forms R.Pk R.rsFree → (I (ir.domainField d)).K)
    (hc : (fieldFrobCells src R h).ChainsAt x) :
    PEdge.residualOf (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) x := by
  intro e he
  obtain ⟨b, hb, rfl⟩ := List.mem_mapIdx.1 he
  have hbl : b < R.rs.length := by simpa using hb
  have hfree : R.rsFree[b] = (R.rs[b]'hbl).free := List.getElem_map _
  by_cases hab : b = R.chainIdx
  · subst hab
    have hs := h.chain_spec
    have hmo : (ir.plannedEdge d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk) R.chainIdx
        R.rsFree[R.chainIdx]).maskOwn = fun j => .inr (.inr (.mask ⟨⟨R.chainIdx, hb⟩, j⟩)) := by
      funext j
      simp [plannedEdge, hbl]
    show (R.rsFree[R.chainIdx]).kit.masks.Residual _ _ x
    rw [hmo]
    revert hc
    simp only [fieldFrobCells, Frobenius.chainsAt_ofSquaringChain_iff]
    intro hc
    exact REdge.residual_free (R.rs[R.chainIdx]'hbl) hs hfree _ _ x h.nOwn_eq hc
  · have hn : ¬ (R.Pk.p = 2 ∧ (R.rs[b]'hbl).plan.childDegree = 1 ∧
        (R.rs[b]'hbl).plan.mode = .squaringChain) := by
      rintro ⟨-, -, hm⟩
      refine hab (eq_of_countP_eq_one
        (p := fun r : REdge _ R.Pk => r.plan.mode == PackingMode.squaringChain)
        ?_ hbl h.chainIdx_lt (by simpa using hm) (by simpa using h.chain_spec.2.2))
      obtain ⟨e₀, he₀, -⟩ := h.exists_chain
      have hl := congrArg List.length he₀
      rw [chainEdges, ← R.rs_plan, List.filter_map, List.length_map,
        ← List.countP_eq_length_filter] at hl
      simpa [Function.comp_def] using hl
    exact REdge.residual_of_eq (hfree.trans (REdge.free_of_not _ hn))
      (residualFree_realizedEdges _ _ (List.getElem_mem hbl)) _ _ x

variable {R} in
/-- **A domain with the Frobenius response has characteristic `2`** (`FrobOk.p_eq`). -/
theorem FieldReady.FrobOk.charP (h : R.FrobOk) : CharP (I (ir.domainField d)).K 2 :=
  (expChar_prime_iff (R := (I (ir.domainField d)).K) Nat.prime_two).1 (h.p_eq ▸ inferInstance)

variable {R} in
/-- **Under the product-free commitment's fit every free edge's kit commits no product triple**: a
subfield-mask edge's by the registry's law (`productFree_realizedEdges`), the one squaring-chain
edge's, over `GF(2)` in characteristic `2`, by the free squaring chain
(`MaskKit.productFree_chainFree`). -/
theorem FieldReady.productFree_rsFree (hc : ir.CommitFreeOk d (P.packingOf d) R.Pk.p) :
    ∀ r ∈ R.rsFree, r.kit.masks.ProductFree := by
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
  cases hmode : r.plan.mode with
  | subfieldMasks =>
    rw [r.free_of_not (by rintro ⟨-, -, h⟩; rw [hmode] at h; cases h)]
    exact productFree_realizedEdges _ r hr hmode
  | squaringChain =>
    have hmem : r.plan ∈ chainEdges (P.packingOf d) := by
      simp only [chainEdges, List.mem_filter, beq_iff_eq, hmode, and_true]
      rw [← R.rs_plan]
      exact List.mem_map_of_mem hr
    have hs : R.Pk.p = 2 ∧ r.plan.childDegree = 1 ∧ r.plan.mode = .squaringChain := by
      have hch := hc.chains
      generalize chainEdges (P.packingOf d) = l at hch hmem
      cases hch with
      | nil => cases hmem
      | single hp he =>
        rw [List.mem_singleton] at hmem
        exact ⟨hp, by rw [hmem]; exact he, hmode⟩
    have e : r.free = ⟨r.plan, { r.kit with masks := MaskKit.chainFree hs.1 }⟩ := by
      simp only [REdge.free, hs, and_self, dite_true]
    rw [e]
    intro ι cp co
    exact MaskKit.productFree_chainFree (K := (I (ir.domainField d)).K) (S0 := R.Pk.S0)
      (d := r.plan.degree) hs.1 cp co

/-- **The product-free domain commits no product cell** when the masked reduction has no product
triple and no stage of the free tree has one (`Tree.isEmpty_closeFrob_Q`): its closed reduction,
the run followed by the Frobenius response, has no product triple. -/
theorem isEmpty_fieldDomainFree_Q (h : R.FrobOk)
    (hM : IsEmpty (ir.fieldMaskedReduction src R.forms R.rsFree).Q)
    (hP : (treeOn src R R.rsFree R.claimOk_free).path.ProductFree) :
    IsEmpty ((treeOn src R R.rsFree R.claimOk_free).path.closeFrob
      (ir.fieldMaskedReduction src R.forms R.rsFree) (fieldFrobCells src R h)).Q :=
  (treeOn src R R.rsFree R.claimOk_free).path.isEmpty_closeFrob_Q _ hM hP

/-- **At the evaluation test the product-free domain's closed reduction has no product triple**:
the masked reduction has none (`isEmpty_fieldMaskedReduction_Q`) and neither has any stage of the
free tree (`productFree_rsFree`), so neither has the run followed by the Frobenius response
(`isEmpty_fieldDomainFree_Q`). Its opening test needs it only at the evaluation test
(`OpeningNumbers.NeedsProductFree`). -/
theorem FieldReady.frobFree (h : R.FrobOk) (hN : R.numbers.NeedsProductFree) :
    IsEmpty ((treeOn src R R.rsFree R.claimOk_free).path.closeFrob
      (ir.fieldMaskedReduction src R.forms R.rsFree) (fieldFrobCells src R h)).Q :=
  have he := R.opening_of_needsProductFree hN
  isEmpty_fieldDomainFree_Q src R h (isEmpty_fieldMaskedReduction_Q src he R.rsFree)
    (productFree_treeOn src R R.rsFree R.claimOk_free
      (FieldReady.productFree_rsFree (FieldReady.commitFreeOk_of_eval he)))

/-- **The product-free domain `d`** (`TreeSpec.layoutFrob`): the free tree's run on the domain's
masked reduction followed by the Frobenius response, the opening test on the layout at the domain's
numbers (`FieldReady.numbers`), whose closed reduction has no product triple where the test needs
none (`FieldReady.frobFree`). -/
def fieldDomainFree (h : R.FrobOk) :
    RingSwitching.ClosedDomain (I (ir.domainField d)).K (ir.FCell src R.forms R.Pk R.rsFree)
      (ir.DomainPub I)
      ((treeOn src R R.rsFree R.claimOk_free).path.closeFrob
        (ir.fieldMaskedReduction src R.forms R.rsFree)
        (fieldFrobCells src R h)) :=
  (treeOn src R R.rsFree R.claimOk_free).layoutFrob R.numbers
    (ir.fieldMaskedReduction src R.forms R.rsFree) (fieldFrobCells src R h)
    (residual_of_chainsAt src R h) (R.frobFree src h)

/-- **The circuit proof of the product-free domain `d`** under the circuits' correspondence
(`CircuitsEnforce`; `fieldProofOn` at the free edges and `fieldDomainFree`). -/
def fieldProofFree (h : R.FrobOk) :
    DomainProof (ir.layout I) (ir.Valuation I)
      ((ir.domainOf I d).guard (ir.CircuitsEnforce I src)) :=
  fieldProofOn src R R.rsFree R.claimOk_free (fieldDomainFree src R h)

/-- **The soundness of the product-free domain's circuit proof** (`ClosedDomain.sound`): the
masked reduction's at the free tree's level (`fieldClaimSoundOn`), the run followed by the
Frobenius response (`Tree.soundCloseFrob`), and the layout's opening test (`TreeSpec.frobSound`). -/
noncomputable def fieldSoundFree (h : R.FrobOk) : (fieldProofFree src R h).proof.Sound :=
  haveI := h.charP
  (fieldDomainFree src R h).sound (fieldRelationOn src R R.rsFree R.claimOk_free _)
    ((treeOn src R R.rsFree R.claimOk_free).frobSound R.numbers
      (ir.fieldMaskedReduction src R.forms R.rsFree) (fieldFrobCells src R h)
      (residual_of_chainsAt src R h) (R.frobFree src h))
    ((treeOn src R R.rsFree R.claimOk_free).path.soundCloseFrob (fieldFrobCells src R h)
      (fieldClaimSoundOn src R R.rsFree R.claimOk_free)
      (routes_path _ 0 _ _ _ _ (readsOnly_fieldMaskedReduction src R.forms R.rsFree)))

/-! ### The domain's dispatch on the Frobenius response -/

/-- **A ready datum whose forms name the Frobenius response gives `FrobOk`**: its forms name the
product-free commitment (`frobB_eq_true`), so the domain's check (`FieldReady.commitFreeOk`,
`commitFreeB_iff`) gives the commitment's fit at the declared characteristic of the domain's
field, which is the packing facts' (`FieldReady.p_eq`). -/
theorem FieldReady.frobOk
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = true) : R.FrobOk := by
  refine ⟨hb, ?_⟩
  have hc := (commitFreeB_iff R.formsOk.domain).1 R.commitFreeOk (frobB_eq_true.1 hb).1
  rw [R.p_eq]
  exact hc

/-- **The committed cells' values of domain `d`** at whether it has the Frobenius response: at
the ready data's edges or at the free edges. -/
abbrev fieldWitOf : Bool → Type
  | false => ir.FCell src R.forms R.Pk R.rs → (I (ir.domainField d)).K
  | true => ir.FCell src R.forms R.Pk R.rsFree → (I (ir.domainField d)).K

/-- **What domain `d`'s proof proves** at whether it has the Frobenius response (`FieldHolds` at
the ready data's or the free edges). -/
abbrev fieldHoldsOf : (b : Bool) → ir.DomainPub I → fieldWitOf src R b → Prop
  | false => ir.FieldHolds I src R.forms R.rs
  | true => ir.FieldHolds I src R.forms R.rsFree

/-- **The cells decoded from the committed cells** at whether the domain has the Frobenius
response (`treeDecode`). -/
abbrev fieldDecodeOf : (b : Bool) → fieldWitOf src R b → ir.Cell d → (I (ir.domainField d)).K
  | false => ir.treeDecode d R.rs (ir.ClaimPads d src R.forms R.Pk)
  | true => ir.treeDecode d R.rsFree (ir.ClaimPads d src R.forms R.Pk)

/-- **The circuit proof of domain `d`'s committed cells** at whether it has the Frobenius response
(`frobB`, given as `b` with its equation): the tree domain's (`fieldDomain`) or the product-free
domain's (`fieldDomainFree`). -/
def fieldCircuitOf : (b : Bool) → frobB R.forms.commitment R.Pk.p R.forms.chain = b →
    FieldProof (ir.DomainPub I) (fieldWitOf src R b) (fieldHoldsOf src R b)
  | false, hb => (ir.fieldDomain src R hb).proof (ir.fieldRelation src R hb)
  | true, hb => (fieldProofFree src R (R.frobOk hb)).proof

/-- **The circuit proof of domain `d` at whether it has the Frobenius response** (`frobB`, given as
`b` with its equation): the public input, the witness, the relation and the decoding read at the
dispatch, the circuit proof `fieldCircuitOf`. At `b = false` it is the tree domain's
(`fieldProof`), at `b = true` the product-free domain's (`fieldProofFree`). -/
def fieldProofOf (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) :
    DomainProof (ir.layout I) (ir.Valuation I)
      ((ir.domainOf I d).guard (ir.CircuitsEnforce I src)) where
  Pub := ir.DomainPub I
  Wit := fieldWitOf src R b
  holds := fieldHoldsOf src R b
  proof := fieldCircuitOf src R b hb
  pub x r := ⟨x, r⟩
  decode := fieldDecodeOf src R b
  enforce _ _ _ h := by
    cases b <;> exact GordieHowe.Domain.holds_guard_iff.2 h

/-- **The soundness of domain `d`'s circuit proof** at its dispatch (`fieldSound`,
`fieldSoundFree`). -/
noncomputable def fieldSoundOf : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
    (fieldCircuitOf src R b hb).Sound
  | false, hb => ir.fieldSound src R hb
  | true, hb => fieldSoundFree src R (R.frobOk hb)

/-- **The circuit proof of domain `d`**: with the Frobenius response (`frobB`: the product-free
commitment in characteristic `2`) the product-free domain, otherwise the tree domain
(`fieldProofOf`). -/
abbrev fieldProofAt := fieldProofOf src R _ rfl

/-- **The soundness of domain `d`'s circuit proof** (`fieldSoundOf`). -/
noncomputable abbrev fieldSoundAt : (fieldProofAt src R).proof.Sound := fieldSoundOf src R _ rfl

/-- **The product-free arm of the dispatch is the product-free domain's circuit proof.** -/
theorem fieldProofOf_true (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = true) :
    fieldProofOf src R true hb = fieldProofFree src R (R.frobOk hb) :=
  rfl

end Free

end GordieHowe.RealizedProgram
