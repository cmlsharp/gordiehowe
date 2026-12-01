-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.HandAt
public import GordieHowe.ProofSystem.FieldProof.PartCodec

public section

/-!
# The codecs and challenge readers of the single-hand GKR

The write codecs (`writes`) and challenge readers (`readers`) of the single-hand GKR (`spec`), in
the order of the implementation's writes and draws (`lib/sumcheck/single_hand.h`,
`SingleHand::replay`, `draw_weights`):

The weights point draws the output weights and the assertion weights at the first layer, the
previous layer's `alpha` and the assertion weights at a later layer; it is one point, granted
`4 (weights + 1)` field elements' bytes.

| move, per layer | codec or reader |
|---|---|
| the weights point | output and assertion weights, or `alpha` and assertion weights; one point |
| round `j`: the pair, then `z_j` | one array of two elements, then one field element |
| `d` | one field element (a single-element write) |
| terminal challenge `r` | one nonzero field element |
| `(m_A, m_B)` | one array of two elements |

After the last layer the last `alpha` is one field element, its own point, not granted.

The grant of a weights point (`weightsGrant`) follows the implementation's
`ts.extend_point_budget_for(ix.weights(ly) + 1, F)`: `4 · (weights + 1) · fb` bytes, `weights`
the elements the point draws besides `alpha`. At the first layer the model draws one output weight
per output a term writes (`LayeredCircuit.outCount`), the implementation one per circuit output
(`nout`); the two counts are equal when the circuit's last output is written by a term.
-/

namespace GordieHowe.GKR.SingleHand

open IOP GordieHowe.SPBCS GKR.Schedule FieldProof
open FieldProof.OpeningTest (elemsGrant)

variable {F : Type} [Field F] [DecidableEq F] {fb B : ℕ}

/-! ### The codecs -/

section Writes

variable (Ch : Type) (FB : SPBCS.Codec.FieldBytes F fb) (h : 9 + 2 * fb ≤ B)

/-- **The codecs of one layer's phase**: the rounds' pairs and the terminal pair as arrays of two
elements, `d` as one field element; the challenges have no codec. -/
@[expose] def layerWrites (Wt : Type) (b : ℕ) : SpecWrites (layerPhase F Ch Wt b) B :=
  SpecWrites.oneV (M := Wt) (B := B) ++
    (SpecWrites.pairRounds FB h b ++
      (SpecWrites.one (WriteCodec.fieldElem FB)
          ((WriteCodec.fieldElem_B FB).trans_le (show 1 + fb ≤ B by omega)) ++
        (SpecWrites.oneV (M := Ch) (B := B) ++
          SpecWrites.one (WriteCodec.pairArray FB) ((WriteCodec.pairArray_B FB).trans_le h))))

/-- **The codecs of the later layers**: every layer's, then the last `alpha` (no codec). -/
@[expose] def tailWrites : {d : ℕ} → (C : GKR.Circuit F d) → SpecWrites (tailSpec F Ch C) B
  | _, .input _ => SpecWrites.oneV
  | _, .layer (inDim := b) Q tail =>
    layerWrites Ch FB h (PointWeights F (assertCount Q)) b ++ tailWrites tail

/-- **The codecs of the single-hand GKR** of a layered circuit, with output weights indexed by
`Out`. -/
@[expose] def writes (Out : Type) {d : ℕ} (S : LayeredCircuit F d) :
    SpecWrites (spec F Ch Out S) B :=
  layerWrites Ch FB h _ S.inDim ++ tailWrites Ch FB h S.tail

end Writes

/-! ### The readers -/

section Readers

variable [Fintype F]

/-- **The grant of a weights point drawing `m` elements besides `alpha`**: four times the bytes of
`m + 1` field elements (`single_hand.h`, `draw_weights`). -/
@[expose] def weightsGrant (m fb : ℕ) : ℕ := elemsGrant (m + 1) fb

/-- **The reader of the first layer's weights point**: the `m` output weights, then the `n`
assertion weights, one point granted `weightsGrant (m + n)`. -/
@[expose] def firstWeightsReader (r : CReader F) (m n fb : ℕ) :
    CReader (FirstWeights F (Fin m) n) :=
  (((CReader.pi m r).prod (CReader.pi n r)).map
    (FirstWeights.equiv F (Fin m) n).symm).extend (weightsGrant (m + n) fb)

/-- **The reader of a later layer's weights point**: the previous layer's `alpha`, then the `n`
assertion weights, one point granted `weightsGrant n`. -/
@[expose] def pointWeightsReader (r : CReader F) (n fb : ℕ) : CReader (PointWeights F n) :=
  ((r.prod (CReader.pi n r)).map (PointWeights.equiv F n).symm).extend (weightsGrant n fb)

/-- **The readers of one layer's phase** at the weights point's reader `wr`: the rounds' `z_j` by
the field reader, the terminal challenge by the nonzero reader. -/
@[expose] def layerReaders (r : FieldReaders F) {Wt : Type} (wr : CReader Wt) (b : ℕ) :
    SpecReaders (layerPhase F (NonzeroCh F) Wt b) :=
  SpecReaders.one Wt wr ++
    (SpecReaders.gkrRounds r.elem b ++
      (SpecReaders.oneP F ++
        (SpecReaders.one (NonzeroCh F) r.nonzero ++ SpecReaders.oneP (F × F))))

/-- **The readers of the later layers**: every layer's at its weights point's reader, then the
last `alpha` by the field reader. -/
@[expose] def tailReaders (r : FieldReaders F) (fb : ℕ) :
    {d : ℕ} → (C : GKR.Circuit F d) → SpecReaders (tailSpec F (NonzeroCh F) C)
  | _, .input _ => SpecReaders.one F r.elem
  | _, .layer (inDim := b) Q tail =>
    layerReaders r (pointWeightsReader r.elem (assertCount Q) fb) b ++ tailReaders r fb tail

/-- **The readers of the single-hand GKR** of a layered circuit, the written outputs weighted
(`LayeredCircuit.outCount`), at field width `fb`. -/
@[expose] def readers (r : FieldReaders F) (fb : ℕ) {d : ℕ} (S : LayeredCircuit F d) :
    SpecReaders (spec F (NonzeroCh F) (Fin S.outCount) S) :=
  layerReaders r (firstWeightsReader r.elem S.outCount (assertCount S.layer) fb) S.inDim ++
    tailReaders r fb S.tail

/-- **The largest grant of the later layers**: their weights points'. -/
@[expose] def tailGrant (fb : ℕ) : {d : ℕ} → GKR.Circuit F d → ℕ
  | _, .input _ => 0
  | _, .layer Q tail => max (weightsGrant (assertCount Q) fb) (tailGrant fb tail)

/-- **The largest grant of the single-hand GKR**: the largest weights point's. -/
@[expose] def grant (fb : ℕ) {d : ℕ} (S : LayeredCircuit F d) : ℕ :=
  max (weightsGrant (S.outCount + assertCount S.layer) fb) (tailGrant fb S.tail)

/-- **The most elements a later layer's weights point draws**: `1 + n` at `n` assertion terms. -/
@[expose] def tailWeights : {d : ℕ} → GKR.Circuit F d → ℕ
  | _, .input _ => 1
  | _, .layer Q tail => max (1 + assertCount Q) (tailWeights tail)

/-- **The most elements a weights point draws**, and at least one. -/
@[expose] def maxWeights {d : ℕ} (S : LayeredCircuit F d) : ℕ :=
  max (max (S.outCount + assertCount S.layer) (tailWeights S.tail)) 1

omit [Fintype F] in
/-- **A layer with one assertion term per gate has at most `G` assertion terms**: the gates of
its assertion terms are distinct. -/
theorem assertCount_le {G W T : ℕ} (Q : GKR.Layer F G W T) (hQ : GKR.Layer.UniqueAssertions Q) :
    assertCount Q ≤ G := by
  classical
  unfold assertCount
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin G))) (fun i => (Q i).gate)
    (by intro _ _; exact Finset.mem_univ _) ?_).trans_eq (Finset.card_fin G)
  intro i hi j hj h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
  exact hQ i j hi hj h

omit [Fintype F] in
/-- **The later layers' weights points draw at most `1 + 2^W` elements** at one assertion term per
gate and at most `2^W` gates per layer. -/
theorem tailWeights_le {W : ℕ} : {d : ℕ} → (C : GKR.Circuit F d) → d ≤ W →
    AllUniqueAssertions C → CircuitBudget.WidthsAtMost C W → tailWeights C ≤ 1 + 2 ^ W
  | _, .input _, _, _, _ => Nat.le_add_right _ _
  | _, .layer Q tail, hd, hu, hw => by
    show max (1 + assertCount Q) (tailWeights tail) ≤ _
    exact max_le (Nat.add_le_add_left ((assertCount_le Q hu.1).trans
      (Nat.pow_le_pow_right (by norm_num) hd)) 1) (tailWeights_le tail hw.1 hu.2 hw.2)

/-- **A weights point draws at most `2 · 2^W` elements** at one assertion term per gate and a shape
of at most `2^W` wires per layer: the written outputs and the first layer's assertion terms at most
`2^W` each, a later layer's at most `1 + 2^W`. -/
theorem maxWeights_le {d W L : ℕ} {S : LayeredCircuit F d} (hu : AllUniqueAssertions S.circuit)
    (h : S.ShapeAtMost W L) : maxWeights S ≤ 2 * 2 ^ W := by
  obtain ⟨hi, hw⟩ : S.inDim ≤ W ∧ CircuitBudget.WidthsAtMost S.tail W := h.widths
  obtain ⟨hl, ht⟩ : GKR.Layer.UniqueAssertions S.layer ∧ AllUniqueAssertions S.tail := hu
  have ho : 2 ^ S.outDim ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) h.outDim_le
  have h1 := S.outCount_le
  have h2 := assertCount_le S.layer hl
  have h3 := tailWeights_le S.tail hi ht hw
  have h4 := Nat.one_le_two_pow (n := W)
  unfold maxWeights
  omega

/-- **The grant of `m` elements grows with `m`** (`elemsGrant`). -/
theorem elemsGrant_mono {m m' : ℕ} (h : m ≤ m') (fb : ℕ) : elemsGrant m fb ≤ elemsGrant m' fb :=
  Nat.mul_le_mul_right fb (Nat.mul_le_mul_left 4 h)

/-- **The later layers' largest grant is at most the grant of `tailWeights` elements.** -/
theorem tailGrant_le (fb : ℕ) : {d : ℕ} → (C : GKR.Circuit F d) →
    tailGrant fb C ≤ elemsGrant (tailWeights C) fb
  | _, .input _ => Nat.zero_le _
  | _, .layer Q tail => by
    have h1 : assertCount Q + 1 ≤ max (1 + assertCount Q) (tailWeights tail) := by omega
    exact max_le (elemsGrant_mono h1 fb)
      ((tailGrant_le fb tail).trans (elemsGrant_mono (le_max_right _ _) fb))

/-- **The single-hand GKR's largest grant is at most a weights point's of `maxWeights`
elements** (`weightsGrant`). -/
theorem grant_le_weightsGrant (fb : ℕ) {d : ℕ} (S : LayeredCircuit F d) :
    grant fb S ≤ weightsGrant (maxWeights S) fb := by
  have h1 : S.outCount + assertCount S.layer + 1 ≤ maxWeights S + 1 := by
    unfold maxWeights
    omega
  have h2 : tailWeights S.tail ≤ maxWeights S + 1 := by
    unfold maxWeights
    omega
  exact max_le (elemsGrant_mono h1 fb) ((tailGrant_le fb S.tail).trans (elemsGrant_mono h2 fb))

/-- **The single-hand GKR's largest grant is at most a weights point's of `2 · 2^W` elements** at
one assertion term per gate and a shape of at most `2^W` wires per layer (`maxWeights_le`). -/
theorem grant_le {d W L : ℕ} {S : LayeredCircuit F d} (hu : AllUniqueAssertions S.circuit)
    (h : S.ShapeAtMost W L) (fb : ℕ) : grant fb S ≤ weightsGrant (2 * 2 ^ W) fb :=
  (grant_le_weightsGrant fb S).trans (elemsGrant_mono (Nat.add_le_add_right (maxWeights_le hu h) 1) fb)

/-- **The bound on the loads of the single-hand GKR's readers**: `maxWeights` field elements, and
the nonzero reader's. -/
@[expose] def loadBound (r : FieldReaders F) {d : ℕ} (S : LayeredCircuit F d) : Load :=
  (r.elem.load.nsmul (maxWeights S)).max r.nonzero.load

omit [Field F] [DecidableEq F] in
/-- **The first weights point loads `m + n` field elements.** -/
theorem firstWeightsReader_load_le (r : CReader F) (m n fb : ℕ) :
    (firstWeightsReader r m n fb).load ≤ r.load.nsmul (m + n) := by
  have h := CReader.prod_pi_load_le r 0 m n
  rw [zero_add] at h
  exact h

omit [Field F] [DecidableEq F] in
/-- **A later weights point loads `1 + n` field elements.** -/
theorem pointWeightsReader_load_le (r : CReader F) (n fb : ℕ) :
    (pointWeightsReader r n fb).load ≤ r.load.nsmul (1 + n) :=
  ⟨by simp [pointWeightsReader, Load.add, Load.nsmul, add_mul],
    by simp [pointWeightsReader, Load.add, Load.nsmul]⟩

omit [DecidableEq F] [Fintype F] in
/-- **One layer's loads** are at most `L` when the weights point's, the field reader's and the
nonzero reader's are. -/
theorem layerReaders_allLoads (r : FieldReaders F) {Wt : Type} {wr : CReader Wt} {L : Load}
    (hw : wr.load ≤ L) (h1 : r.elem.load ≤ L) (hz : r.nonzero.load ≤ L) (b : ℕ) :
    (layerReaders r wr b).AllLoads (· ≤ L) :=
  SpecReaders.append_allLoads (SpecReaders.one_allLoads _ hw)
    (SpecReaders.append_allLoads (SpecReaders.gkrRounds_allLoads_of h1 b)
      (SpecReaders.append_allLoads (SpecReaders.oneP_allLoads _ _)
        (SpecReaders.append_allLoads (SpecReaders.one_allLoads _ hz)
          (SpecReaders.oneP_allLoads _ _))))

/-- **The later layers' loads** are at most `L` when `max (tailWeights C) 1` field elements and the
nonzero reader's are. -/
theorem tailReaders_allLoads (r : FieldReaders F) (fb : ℕ) {L : Load} (hz : r.nonzero.load ≤ L) :
    {d : ℕ} → (C : GKR.Circuit F d) → r.elem.load.nsmul (max (tailWeights C) 1) ≤ L →
      (tailReaders r fb C).AllLoads (· ≤ L)
  | _, .input _, h =>
    SpecReaders.one_allLoads _ ((CReader.load_le_nsmul _ (le_max_right _ _)).trans h)
  | _, .layer Q tail, h => by
    have hm : max (tailWeights tail) 1 ≤ max (max (1 + assertCount Q) (tailWeights tail)) 1 :=
      max_le_max (le_max_right _ _) le_rfl
    have hq : 1 + assertCount Q ≤ max (max (1 + assertCount Q) (tailWeights tail)) 1 :=
      (le_max_left _ _).trans (le_max_left _ _)
    exact SpecReaders.append_allLoads
      (layerReaders_allLoads r ((pointWeightsReader_load_le _ _ _).trans
          ((Load.nsmul_le_nsmul _ hq).trans h))
        ((CReader.load_le_nsmul _ (le_max_right _ _)).trans h) hz _)
      (tailReaders_allLoads r fb hz tail ((Load.nsmul_le_nsmul _ hm).trans h))

/-- **Every load of the single-hand GKR's readers is at most `loadBound`.** -/
theorem readers_allLoads (r : FieldReaders F) (fb : ℕ) {d : ℕ} (S : LayeredCircuit F d) :
    (readers r fb S).AllLoads (· ≤ loadBound r S) := by
  have hz : r.nonzero.load ≤ loadBound r S := Load.le_max_right _ _
  have hn : r.elem.load.nsmul (maxWeights S) ≤ loadBound r S := Load.le_max_left _ _
  have hf : S.outCount + assertCount S.layer ≤ maxWeights S :=
    (le_max_left _ _).trans (le_max_left _ _)
  have ht : max (tailWeights S.tail) 1 ≤ maxWeights S :=
    max_le_max (le_max_right _ _) le_rfl
  exact SpecReaders.append_allLoads
    (layerReaders_allLoads r ((firstWeightsReader_load_le _ _ _ _).trans
        ((Load.nsmul_le_nsmul _ hf).trans hn))
      ((CReader.load_le_nsmul _ (le_max_right _ _)).trans hn) hz _)
    (tailReaders_allLoads r fb hz S.tail ((Load.nsmul_le_nsmul _ ht).trans hn))

omit [DecidableEq F] [Fintype F] in
/-- **One layer's largest grant is its weights point's** when neither field reader grants. -/
theorem maxGrant_layerReaders {r : FieldReaders F} (hr : r.Ungranted) {Wt : Type}
    (wr : CReader Wt) (b : ℕ) : (layerReaders r wr b).maxGrant = wr.grant := by
  change (SpecReaders.one Wt wr ++ (SpecReaders.gkrRounds r.elem b ++ (SpecReaders.oneP F ++
    (SpecReaders.one (NonzeroCh F) r.nonzero ++ SpecReaders.oneP (F × F))))).maxGrant = _
  rw [SpecReaders.maxGrant_append, SpecReaders.maxGrant_append, SpecReaders.maxGrant_append,
    SpecReaders.maxGrant_append, SpecReaders.maxGrant_one, SpecReaders.maxGrant_one,
    (SpecReaders.gkrRounds_ungranted hr.elem b).maxGrant_eq,
    (SpecReaders.Ungranted.oneP F).maxGrant_eq, (SpecReaders.Ungranted.oneP (F × F)).maxGrant_eq,
    hr.nonzero]
  simp

omit [Field F] [DecidableEq F] in
/-- The first weights point's grant. -/
theorem firstWeightsReader_grant {r : CReader F} (hr : r.grant = 0) (m n fb : ℕ) :
    (firstWeightsReader r m n fb).grant = weightsGrant (m + n) fb := by
  simp [firstWeightsReader, CReader.map, CReader.prod_grant, CReader.pi_grant, hr]

omit [Field F] [DecidableEq F] in
/-- A later weights point's grant. -/
theorem pointWeightsReader_grant {r : CReader F} (hr : r.grant = 0) (n fb : ℕ) :
    (pointWeightsReader r n fb).grant = weightsGrant n fb := by
  simp [pointWeightsReader, CReader.map, CReader.prod_grant, CReader.pi_grant, hr]

/-- **The later layers' largest grant is `tailGrant`** when neither field reader grants. -/
theorem maxGrant_tailReaders {r : FieldReaders F} (hr : r.Ungranted) (fb : ℕ) :
    {d : ℕ} → (C : GKR.Circuit F d) → (tailReaders r fb C).maxGrant = tailGrant fb C
  | _, .input _ => (SpecReaders.maxGrant_one _ _).trans hr.elem
  | _, .layer Q tail => by
    change (layerReaders r _ _ ++ tailReaders r fb tail).maxGrant = _
    rw [SpecReaders.maxGrant_append, maxGrant_layerReaders hr, maxGrant_tailReaders hr fb tail,
      pointWeightsReader_grant hr.elem]
    rfl

/-- **The largest grant of the single-hand GKR's readers is `grant`** when neither field reader
grants. -/
theorem maxGrant_readers {r : FieldReaders F} (hr : r.Ungranted) (fb : ℕ) {d : ℕ}
    (S : LayeredCircuit F d) : (readers r fb S).maxGrant = grant fb S := by
  change (layerReaders r (firstWeightsReader r.elem S.outCount (assertCount S.layer) fb) S.inDim ++
    tailReaders r fb S.tail).maxGrant = _
  rw [SpecReaders.maxGrant_append, maxGrant_layerReaders hr, maxGrant_tailReaders hr fb,
    firstWeightsReader_grant hr.elem]
  rfl

/-! ### The loads at their grants -/

omit [DecidableEq F] [Fintype F] in
/-- **One layer's loads at their grants satisfy `good`**, a predicate larger grants keep, when the
weights point's does and every load within one field element's and the nonzero reader's passes
at grant `0`. -/
theorem layerReaders_allGranted (r : FieldReaders F) {Wt : Type} {wr : CReader Wt}
    {good : ℕ → Load → Prop} (hg : ∀ g L, good 0 L → good g L) (hw : good wr.grant wr.load)
    (hrest : ∀ L, L ≤ r.elem.load.max r.nonzero.load → good 0 L) (b : ℕ) :
    (layerReaders r wr b).AllGranted good :=
  SpecReaders.AllGranted.append (SpecReaders.AllGranted.one _ hw)
    (SpecReaders.AllGranted.append (SpecReaders.AllGranted.of_allLoads hg
        ((SpecReaders.gkrRounds_allLoads_of (Load.le_max_left _ _) b).mono hrest))
      (SpecReaders.AllGranted.append
        (SpecReaders.AllGranted.of_allLoads hg (SpecReaders.oneP_allLoads _ _))
        (SpecReaders.AllGranted.append
          (SpecReaders.AllGranted.one _ (hg _ _ (hrest _ (Load.le_max_right _ _))))
          (SpecReaders.AllGranted.of_allLoads hg (SpecReaders.oneP_allLoads _ _)))))

/-- **The later layers' loads at their grants satisfy `good`** when every weights point of `m`
elements, at most `tailWeights C`, passes at every grant from `elemsGrant m` and every load within
`m` field elements', and every load within one field element's and the nonzero reader's passes at
grant `0`. -/
theorem tailReaders_allGranted (r : FieldReaders F) (hr : r.Ungranted) (fb : ℕ)
    {good : ℕ → Load → Prop} (hg : ∀ g L, good 0 L → good g L)
    (hrest : ∀ L, L ≤ r.elem.load.max r.nonzero.load → good 0 L) :
    {d : ℕ} → (C : GKR.Circuit F d) →
      (∀ m ≤ tailWeights C, ∀ g L, elemsGrant m fb ≤ g → L ≤ r.elem.load.nsmul m → good g L) →
      (tailReaders r fb C).AllGranted good
  | _, .input _, _ => SpecReaders.AllGranted.one _ (hg _ _ (hrest _ (Load.le_max_left _ _)))
  | _, .layer Q tail, hw => by
    have hq : 1 + assertCount Q ≤ max (1 + assertCount Q) (tailWeights tail) := le_max_left _ _
    refine SpecReaders.AllGranted.append (layerReaders_allGranted r hg ?_ hrest _)
      (tailReaders_allGranted r hr fb hg hrest tail fun m hm =>
        hw m (hm.trans (le_max_right _ _)))
    rw [pointWeightsReader_grant hr.elem]
    exact hw _ hq _ _ (elemsGrant_mono (by omega) fb) (pointWeightsReader_load_le _ _ _)

/-- **The single-hand GKR's loads at their grants satisfy `good`**, a predicate larger grants
keep, when every weights point of `m` elements, at most `maxWeights S`, passes at every grant from
`elemsGrant m` and every load within `m` field elements', and every load within one field
element's and the nonzero reader's passes at grant `0`: a weights point's grant (`weightsGrant`)
is at least `elemsGrant` of the elements it draws. -/
theorem readers_allGranted (r : FieldReaders F) (hr : r.Ungranted) (fb : ℕ) {d : ℕ}
    (S : LayeredCircuit F d) {good : ℕ → Load → Prop} (hg : ∀ g L, good 0 L → good g L)
    (hrest : ∀ L, L ≤ r.elem.load.max r.nonzero.load → good 0 L)
    (hw : ∀ m ≤ maxWeights S, ∀ g L, elemsGrant m fb ≤ g → L ≤ r.elem.load.nsmul m → good g L) :
    (readers r fb S).AllGranted good := by
  have hf : S.outCount + assertCount S.layer ≤ maxWeights S :=
    (le_max_left _ _).trans (le_max_left _ _)
  have ht : tailWeights S.tail ≤ maxWeights S :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine SpecReaders.AllGranted.append (layerReaders_allGranted r hg ?_ hrest _)
    (tailReaders_allGranted r hr fb hg hrest S.tail fun m hm => hw m (hm.trans ht))
  rw [firstWeightsReader_grant hr.elem]
  exact hw _ hf _ _ (elemsGrant_mono (by omega) fb) (firstWeightsReader_load_le _ _ _ _)

end Readers

end GordieHowe.GKR.SingleHand
