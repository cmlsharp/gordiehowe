-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Honest
public import GordieHowe.ProofSystem.Zerocheck.AffineBatch

@[expose] public section

/-!
# A batch on affine operands under the linear terminal

The linear form of `AffineBatch` (the batch kind of a compiled program's domain), for a batch of
degree two (`hD : B.D = 2`) with its zerocheck point in the form `pt`: the batch under the linear
terminal (`maskedReductionLin`) at the
batch's relation read at degree two (`linRel`), its skip domain (`linDom`), its affine operand map
(`linMap`) and an embedding of the linear terminal's pads (`PadIdxLin`: the skip pads, two per
round, the `k` operand pads, `p_D` and `p_top`) among the cells. The relation proved is the batch on
the logical assignment (`AffineBatch.Holds`); there are no product cells.

* `ipLin`, `soundLin` (the errors `errorLin`, no hypothesis on the embedding `e` of the terminal
  challenges), `simLin`, `honestLin` (for terminal challenges outside zero), `hvzkLin`.
* The bit forms (`bitIpLin`, `bitSoundLin`, `bitSimLin`, `bitHonestLin`, `bitHvzkLin`): the bit
  sumcheck after the linear form (`MaskedReduction.bitSumcheck`), which takes the opening claim
  (`openingClaimLin`, pad scale `r`, no `p_top`) as its input claim.

Merged batches (`MergedAffineBatch`, `MergedAffineBatchFused`) are not modelled under the linear
terminal.
-/

namespace GordieHowe.BatchedZerocheck

open IOP Sumcheck.FieldSkip BatchedZerocheck.Linear
open GordieHowe.RealizedProgram (BatchPoint)
open scoped NNReal

/-- **The index of a batch's pads under the linear terminal** (`MaskedFieldSkip::Layout`): the skip
values, two per round of `n`, the `k` operand pads, `p_D`, `p_top`. -/
inductive PadIdxLin (w n k : ℕ)
  /-- The pad of skip value `i`. -/
  | skip (i : Fin ((2 - 1) * (w - 1)))
  /-- The pad of coefficient `d` of round `i`. -/
  | round (i : Fin n) (d : Fin 2)
  /-- The operand pad `j`. -/
  | terminal (j : Fin k)
  /-- The mask of `d`. -/
  | pD
  /-- The top cell. -/
  | pTop
  deriving DecidableEq

/-- **The linear terminal's pads as a sum**: the skip pads, the rounds' pads, the operand pads,
`p_D`, `p_top`. -/
def PadIdxLin.equivSum (w n k : ℕ) :
    PadIdxLin w n k ≃ Fin ((2 - 1) * (w - 1)) ⊕ (Fin n × Fin 2) ⊕ Fin k ⊕ Unit ⊕ Unit where
  toFun
    | .skip i => .inl i
    | .round i d => .inr (.inl (i, d))
    | .terminal j => .inr (.inr (.inl j))
    | .pD => .inr (.inr (.inr (.inl ())))
    | .pTop => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl i => .skip i
    | .inr (.inl (i, d)) => .round i d
    | .inr (.inr (.inl j)) => .terminal j
    | .inr (.inr (.inr (.inl ()))) => .pD
    | .inr (.inr (.inr (.inr ()))) => .pTop
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨i, d⟩ | j | ⟨⟩ | ⟨⟩ <;> rfl

instance (w n k : ℕ) : Fintype (PadIdxLin w n k) := Fintype.ofEquiv _ (PadIdxLin.equivSum w n
    k).symm

instance (w n k : ℕ) : Encodable (PadIdxLin w n k) := Encodable.ofEquiv _ (PadIdxLin.equivSum w n k)

namespace AffineBatch

variable {K Pub V : Type} [Field K] (B : AffineBatch K Pub V) (hD : B.D = 2)

/-- **The batch's relation at degree two.** -/
def linRel : MonoRelation K B.k 2 where
  toMonoShape := B.rel.toMonoShape
  coeff := B.rel.coeff
  deg_pos := B.rel.deg_pos
  deg_le i := hD ▸ B.rel.deg_le i

/-- The extra points of the skip domain at degree two are the batch's. -/
theorem extra_eq (hD : B.D = 2) : (2 - 1) * (B.w - 1) = (B.D - 1) * (B.w - 1) := by rw [hD]

/-- **The batch's skip domain at degree two**: its points, the extra points reindexed. -/
def linDom : SkipPoints K B.w 2 where
  point x := B.dom.point (Sum.map id (Fin.cast (B.extra_eq hD)) x)
  injective := B.dom.injective.comp (Sum.map_injective.mpr ⟨Function.injective_id,
    Fin.cast_injective (B.extra_eq hD)⟩)

/-- **The batch's affine operand map** on the degree-two skip domain. -/
def linMap : OperandMap (B.linDom hD) Pub V B.n B.k := OperandMap.affine (B.linDom hD) B.N B.form

/-- **The relation under the linear terminal is the batch.** -/
theorem satLin_iff {ι : Type} (Lv : Level K ι V) (p : Pub) (x : ι → K) :
    SatLin (B.linDom hD) (B.linRel hD) (B.linMap hD) Lv p x ↔ B.Holds p (Lv.view x) := by
  rw [SatLin, ← MonoRelation.holds_toRelation_iff]
  exact affine_holds_iff (B.linDom hD) (B.linRel hD).chainSkip_computes B.fits B.form p _

/-- **The batch's pad cells under the linear terminal** at an embedding `e` of its pads. -/
def padCellsLin {ι : Type} (e : PadIdxLin B.w B.n B.k → ι) : PadCellsLin ι B.w B.n B.k where
  skip i := e (.skip i)
  rounds i d := e (.round i d)
  terminal j := e (.terminal j)
  pD := e .pD
  pTop := e .pTop

/-- **The honest values of the batch's pads under the linear terminal** at the free pads `v`: the
skip, round and operand pads and `p_D` as drawn, `p_top` the relation's top at the operand pads
(`CommitsLin`). -/
def padValueLin (v : FreeLin K B.w B.n B.k) : PadIdxLin B.w B.n B.k → K
  | .skip i => v.1 i
  | .round i 0 => (v.2.1 i).1
  | .round i 1 => (v.2.1 i).2
  | .terminal j => v.2.2.1 j
  | .pD => v.2.2.2
  | .pTop => top (B.linRel hD) v.2.2.1

variable {Ch ι : Type} [Fintype ι] [Fintype K] [DecidableEq K] [Fintype Ch] [DecidableEq Ch]
  [Inhabited Ch] (ec : Ch ↪ K) (pt : BatchPoint) (Pub)

/-- **The batch's masked reduction under the linear terminal** at the pad embedding `e` and the
level `Lv`. It has no product rows: its relation (`soundLin`) is the batch on the logical
assignment, without the pads' products that the product terminal's relation (`AffineBatch.Sat`)
carries. -/
def ipLin (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V) :
    FieldProof.MaskedReduction K ι Pub (ι → K) id V 1 :=
  maskedReductionLin ec Pub (B.linDom hD) (B.linRel hD) pt (B.linMap hD) (B.padCellsLin e) Lv

variable {Pub}

/-- **Soundness of the batch under the linear terminal**: from the batch on the logical
assignment, with the errors `errorLin`; no hypothesis on `ec`. The relation does not include the
pads' products (`AffineBatch.Sat.product`): the linear terminal commits no product cells.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def soundLin (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V) :
    (B.ipLin Pub hD ec pt e Lv).Sound Lv.view (fun p x => B.Holds p (Lv.view x))
      (errorLin K Ch B.w B.n B.k pt) :=
  (maskedSoundLin ec (B.linDom hD) (B.linRel hD) pt (B.linMap hD) (B.padCellsLin e) Lv).congr
    fun p x => B.satLin_iff hD Lv p x

variable (Pub)

/-- **The simulator of the batch under the linear terminal**: the honest prover at the zero
operands (`Linear.simLin`).

Running time: that of `Linear.honestLin` on zero operands, linear in the batch's operands. This
running time is argued here, not proved in Lean. -/
def simLin (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V) : (B.ipLin Pub hD ec pt e Lv).Sim :=
  Linear.simLin ec (B.linRel hD) (B.linDom hD) pt (B.linMap hD) (B.padCellsLin e) Lv

/-- **The honest batch under the linear terminal**, on assignments where the batch holds, for
terminal challenges outside zero, simulated by `simLin`. -/
def honestLin (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V) :
    (B.ipLin Pub hD ec pt e Lv).Honest Lv.view (V → K) (fun p z => B.Holds p z)
      (B.simLin Pub hD ec pt e Lv) :=
  (maskedHonestLin ec (B.linRel hD) (B.linDom hD) pt he (B.linMap hD) (B.padCellsLin e) Lv).comap
    (fun _ z => z) fun p z h => (MonoRelation.holds_toRelation_iff _ _).mp
      ((affine_holds_iff (B.linDom hD) (B.linRel hD).chainSkip_computes B.fits B.form p z).mpr h)

/-- **Committed cells commit the honest batch under the linear terminal** when the operands read
the same values and the pad cells hold the pad values (`CommitsLin`). -/
theorem commitsLin_of (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V)
    (p : Pub) (z : V → K) (v : FreeLin K B.w B.n B.k) (x : ι → K)
    (hz : B.map.ops p (Lv.view x) = B.map.ops p z) (hp : x ∘ e = B.padValueLin hD v) :
    (B.honestLin Pub hD ec pt he e Lv).Commits p z v x := by
  have h : ∀ q, x (e q) = B.padValueLin hD v q := fun q => congrFun hp q
  exact ⟨fun j => h (.skip j), fun i => ⟨h (.round i 0), h (.round i 1)⟩, fun j => h (.terminal j),
    h .pD, h .pTop, hz⟩

variable {Pub}

/-- **The opening claim of the batch under the linear terminal reads what the operands' forms read
and the cells.** -/
theorem readsOnly_ipLin [DecidableEq V] [DecidableEq ι] (e : PadIdxLin B.w B.n B.k → ι)
    (Lv : Level K ι V) {T : V → Prop} (h : ∀ p t j, (B.form p t j).ReadsOnly T)
    (hT : ∀ i, T (Lv.cell i)) : (B.ipLin Pub hD ec pt e Lv).ReadsOnly fun _ => T := fun p _ _ =>
  (AffineForm.ReadsOnly.sumFin fun _ => ((AffineForm.ReadsOnly.ofConst _).sub
    ((AffineForm.ReadsOnly.var (hT _)).smul _)).smul _).sub
    (readsOnly_affine_adjoint _ _ _ h _ _ _ _)

/-- The message types of the batch under the linear terminal are finite. -/
instance ipLin_typeFintype (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V) :
    ∀ i, Fintype ((B.ipLin Pub hD ec pt e Lv).spec.Type i) :=
  phaseLin_typeFintype B.w B.n B.k pt

/-- The message types of the batch under the linear terminal are nonempty. -/
instance ipLin_typeNonempty (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V) :
    ∀ i, Nonempty ((B.ipLin Pub hD ec pt e Lv).spec.Type i) :=
  phaseLin_typeNonempty B.w B.n B.k pt

/-- The batch's simulator under the linear terminal is a bijection onto the full transcripts. -/
theorem honestLin_simBijective (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.w B.n B.k → ι)
    (Lv : Level K ι V) : (B.honestLin Pub hD ec pt he e Lv).SimBijective := fun _ =>
  valuesBijective_honestLin (B.linRel hD) (B.linDom hD) pt he 0

/-- **Honest-verifier zero knowledge of the batch under the linear terminal** with error `0` with
respect to the uniform simulator, for terminal challenges outside zero. -/
theorem hvzkLin (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V) :
    (B.honestLin Pub hD ec pt he e Lv).UniformHVZK :=
  (B.honestLin_simBijective hD ec pt he e Lv).uniformHVZK

/-! ### The bit sumcheck -/

section BitSumcheck

variable [DecidableEq V] {m nw : ℕ}

variable (Pub) in
/-- **The batch under the linear terminal with the bit sumcheck** at the bit layout `L`: the
linear form, then the masked sumcheck over the bit-index variables of its words, whose output
claim replaces the opening claim (`openingClaimLin`, pad scale `r`). -/
def bitIpLin (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V) (L : BitLayout K ι V m nw) :
    FieldProof.MaskedReduction K ι Pub (ι → K) id V 1 :=
  (B.ipLin Pub hD ec pt e Lv).bitSumcheck L Lv

/-- **Soundness of the batch under the linear terminal with the bit sumcheck**: the batch on the
logical assignment, with `errorLin` and `2/|K|` per bit round.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def bitSoundLin (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V)
    (L : BitLayout K ι V m nw) :
    (B.bitIpLin Pub hD ec pt e Lv L).Sound Lv.view (fun p x => B.Holds p (Lv.view x))
      (FieldProof.MaskedReduction.coordSumcheckError (K := K) m (errorLin K Ch B.w B.n B.k pt)) :=
  (B.soundLin hD ec pt e Lv).bitSumcheck

variable (Pub) in
/-- **The simulator of the batch under the linear terminal with the bit sumcheck**: the linear
form's simulator, then uniform values (`MaskedReduction.Sim.coordSumcheck`).

Running time: the linear form's simulator's and a copy of `2m` coins, linear in the transcript.
This running time is argued here, not proved in Lean. -/
def bitSimLin (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V) (L : BitLayout K ι V m nw) :
    (B.bitIpLin Pub hD ec pt e Lv L).Sim :=
  FieldProof.MaskedReduction.Sim.coordSumcheck L (B.simLin Pub hD ec pt e Lv)

variable (Pub) in
/-- **The honest batch under the linear terminal with the bit sumcheck**, on assignments where the
batch holds: the honest linear form, then the honest bit rounds at the assignment's bits. -/
def bitHonestLin (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V)
    (L : BitLayout K ι V m nw) :
    (B.bitIpLin Pub hD ec pt e Lv L).Honest Lv.view (V → K) (fun p z => B.Holds p z)
      (B.bitSimLin Pub hD ec pt e Lv L) :=
  (B.honestLin Pub hD ec pt he e Lv).bitSumcheck L fun _ z => L.values z

/-- The message types of the batch under the linear terminal with the bit sumcheck are finite. -/
instance bitIpLin_typeFintype (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V)
    (L : BitLayout K ι V m nw) : ∀ i, Fintype ((B.bitIpLin Pub hD ec pt e Lv L).spec.Type i) :=
  FieldProof.MaskedReduction.coordSumcheck_typeFintype (M := B.ipLin Pub hD ec pt e Lv)

/-- The message types of the batch under the linear terminal with the bit sumcheck are
nonempty. -/
instance bitIpLin_typeNonempty (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V)
    (L : BitLayout K ι V m nw) : ∀ i, Nonempty ((B.bitIpLin Pub hD ec pt e Lv L).spec.Type i) :=
  FieldProof.MaskedReduction.coordSumcheck_typeNonempty (M := B.ipLin Pub hD ec pt e Lv)

/-- **Honest-verifier zero knowledge of the batch under the linear terminal with the bit
sumcheck** with error `0` with respect to the uniform simulator, for terminal challenges outside
zero. -/
theorem bitHvzkLin (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.w B.n B.k → ι) (Lv : Level K ι V)
    (L : BitLayout K ι V m nw) : (B.bitHonestLin Pub hD ec pt he e Lv L).UniformHVZK :=
  ((B.honestLin_simBijective hD ec pt he e Lv).bitSumcheck _).uniformHVZK

end BitSumcheck

end AffineBatch

end GordieHowe.BatchedZerocheck
