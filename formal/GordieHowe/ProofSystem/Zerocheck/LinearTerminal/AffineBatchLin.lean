-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Honest
public import GordieHowe.ProofSystem.Zerocheck.AffineBatch

@[expose] public section

/-!
# A batch on affine operands under the linear terminal

The linear form of `AffineBatch` (the batch kind of a compiled program's domain), with its zerocheck
point in the form `pt`: the batch under the linear terminal (`maskedReductionLin`) at the batch's
relation, skip domain and affine operand map, and an embedding of the linear terminal's pads
(`PadIdxLin`: the skip pads, `D` per round, the `k` operand pads, the `D − 1` masks `p_D` and
`p_top`) among the cells. The relation proved is the batch on the logical assignment
(`AffineBatch.Holds`); there are no product cells.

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
values, `D` per round of `n`, the `k` operand pads, the `D − 1` masks `p_D` (`middle_pad`),
`p_top` (`top_pad`). -/
inductive PadIdxLin (D w n k : ℕ)
  /-- The pad of skip value `i`. -/
  | skip (i : Fin ((D - 1) * (w - 1)))
  /-- The pad of coefficient `d` of round `i`. -/
  | round (i : Fin n) (d : Fin D)
  /-- The operand pad `j`. -/
  | terminal (j : Fin k)
  /-- The mask of value `j` of `d`. -/
  | pD (j : Fin (D - 1))
  /-- The top cell. -/
  | pTop
  deriving DecidableEq

/-- **The linear terminal's pads as a sum**: the skip pads, the rounds' pads, the operand pads,
the masks `p_D`, `p_top`. -/
def PadIdxLin.equivSum (D w n k : ℕ) :
    PadIdxLin D w n k ≃
      Fin ((D - 1) * (w - 1)) ⊕ (Fin n × Fin D) ⊕ Fin k ⊕ Fin (D - 1) ⊕ Unit where
  toFun
    | .skip i => .inl i
    | .round i d => .inr (.inl (i, d))
    | .terminal j => .inr (.inr (.inl j))
    | .pD j => .inr (.inr (.inr (.inl j)))
    | .pTop => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl i => .skip i
    | .inr (.inl (i, d)) => .round i d
    | .inr (.inr (.inl j)) => .terminal j
    | .inr (.inr (.inr (.inl j))) => .pD j
    | .inr (.inr (.inr (.inr ()))) => .pTop
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨i, d⟩ | j | j | ⟨⟩ <;> rfl

instance (D w n k : ℕ) : Fintype (PadIdxLin D w n k) :=
  Fintype.ofEquiv _ (PadIdxLin.equivSum D w n k).symm

instance (D w n k : ℕ) : Encodable (PadIdxLin D w n k) :=
  Encodable.ofEquiv _ (PadIdxLin.equivSum D w n k)

namespace AffineBatch

variable {K Pub V : Type} [Field K] (B : AffineBatch K Pub V)

/-- **The relation under the linear terminal is the batch.** -/
theorem satLin_iff {ι : Type} (Lv : Level K ι V) (p : Pub) (x : ι → K) :
    SatLin B.dom B.rel B.map Lv p x ↔ B.Holds p (Lv.view x) := by
  rw [SatLin, ← MonoRelation.holds_toRelation_iff]
  exact affine_holds_iff B.dom B.rel.chainSkip_computes B.fits B.form p _

/-- **The batch's pad cells under the linear terminal** at an embedding `e` of its pads. -/
def padCellsLin {ι : Type} (e : PadIdxLin B.D B.w B.n B.k → ι) :
    PadCellsLin ι B.D B.w B.n B.k where
  skip i := e (.skip i)
  rounds i d := e (.round i d)
  terminal j := e (.terminal j)
  pD j := e (.pD j)
  pTop := e .pTop

/-- **The honest values of the batch's pads under the linear terminal** at the free pads `v`: the
skip, round and operand pads and the masks `p_D` as drawn, `p_top` the relation's top at the
operand pads (`CommitsLin`). -/
def padValueLin (v : FreeLin K B.D B.w B.n B.k) : PadIdxLin B.D B.w B.n B.k → K
  | .skip i => v.1 i
  | .round i d => v.2.1 i d
  | .terminal j => v.2.2.1 j
  | .pD j => v.2.2.2 j
  | .pTop => top B.rel v.2.2.1

variable {Ch ι : Type} [Fintype ι] [Fintype K] [DecidableEq K] [Fintype Ch] [DecidableEq Ch]
  [Inhabited Ch] (ec : Ch ↪ K) (pt : BatchPoint) (Pub)

/-- **The batch's masked reduction under the linear terminal** at the pad embedding `e` and the
level `Lv`. It has no product rows: its relation (`soundLin`) is the batch on the logical
assignment, without the pads' products that the product terminal's relation (`AffineBatch.Sat`)
carries. -/
def ipLin (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V) :
    FieldProof.MaskedReduction K ι Pub (ι → K) id V 1 :=
  maskedReductionLin ec Pub B.dom B.rel pt B.map (B.padCellsLin e) Lv

variable {Pub}

/-- **Soundness of the batch under the linear terminal**: from the batch on the logical
assignment, with the errors `errorLin`; no hypothesis on `ec`. The relation does not include the
pads' products (`AffineBatch.Sat.product`): the linear terminal commits no product cells.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def soundLin (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V) :
    (B.ipLin Pub ec pt e Lv).Sound Lv.view (fun p x => B.Holds p (Lv.view x))
      (errorLin K Ch B.D B.w B.n B.k pt) :=
  haveI : NeZero B.D := ⟨B.degree_ne⟩
  (maskedSoundLin ec B.dom B.rel pt B.map (B.padCellsLin e) Lv).congr
    fun p x => B.satLin_iff Lv p x

variable (Pub)

/-- **The simulator of the batch under the linear terminal**: the honest prover at the zero
operands (`Linear.simLin`).

Running time: that of `Linear.honestLin` on zero operands, linear in the batch's operands. This
running time is argued here, not proved in Lean. -/
def simLin (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V) : (B.ipLin Pub ec pt e Lv).Sim :=
  Linear.simLin ec B.rel B.dom pt B.map (B.padCellsLin e) Lv

/-- **The honest batch under the linear terminal**, on assignments where the batch holds, for
terminal challenges outside zero, simulated by `simLin`. -/
def honestLin (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V) :
    (B.ipLin Pub ec pt e Lv).Honest Lv.view (V → K) (fun p z => B.Holds p z)
      (B.simLin Pub ec pt e Lv) :=
  haveI : NeZero B.D := ⟨B.degree_ne⟩
  (maskedHonestLin ec B.rel B.dom pt he B.map (B.padCellsLin e) Lv).comap
    (fun _ z => z) fun p z h => (MonoRelation.holds_toRelation_iff _ _).mp
      ((affine_holds_iff B.dom B.rel.chainSkip_computes B.fits B.form p z).mpr h)

/-- **Committed cells commit the honest batch under the linear terminal** when the operands read
the same values and the pad cells hold the pad values (`CommitsLin`). -/
theorem commitsLin_of (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V)
    (p : Pub) (z : V → K) (v : FreeLin K B.D B.w B.n B.k) (x : ι → K)
    (hz : B.map.ops p (Lv.view x) = B.map.ops p z) (hp : x ∘ e = B.padValueLin v) :
    (B.honestLin Pub ec pt he e Lv).Commits p z v x := by
  have h : ∀ q, x (e q) = B.padValueLin v q := fun q => congrFun hp q
  exact ⟨fun j => h (.skip j), fun i d => h (.round i d), fun j => h (.terminal j),
    fun j => h (.pD j), h .pTop, hz⟩

variable {Pub}

/-- **The opening claim of the batch under the linear terminal reads what the operands' forms read
and the cells.** -/
theorem readsOnly_ipLin [DecidableEq V] [DecidableEq ι] (e : PadIdxLin B.D B.w B.n B.k → ι)
    (Lv : Level K ι V) {T : V → Prop} (h : ∀ p t j, (B.form p t j).ReadsOnly T)
    (hT : ∀ i, T (Lv.cell i)) : (B.ipLin Pub ec pt e Lv).ReadsOnly fun _ => T := fun p _ _ =>
  (AffineForm.ReadsOnly.sumFin fun _ => ((AffineForm.ReadsOnly.ofConst _).sub
    ((AffineForm.ReadsOnly.var (hT _)).smul _)).smul _).sub
    (readsOnly_affine_adjoint _ _ _ h _ _ _ _)

/-- The message types of the batch under the linear terminal are finite. -/
instance ipLin_typeFintype (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V) :
    ∀ i, Fintype ((B.ipLin Pub ec pt e Lv).spec.Type i) :=
  phaseLin_typeFintype B.D B.w B.n B.k pt

/-- The message types of the batch under the linear terminal are nonempty. -/
instance ipLin_typeNonempty (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V) :
    ∀ i, Nonempty ((B.ipLin Pub ec pt e Lv).spec.Type i) :=
  phaseLin_typeNonempty B.D B.w B.n B.k pt

/-- The batch's simulator under the linear terminal is a bijection onto the full transcripts. -/
theorem honestLin_simBijective (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.D B.w B.n B.k → ι)
    (Lv : Level K ι V) : (B.honestLin Pub ec pt he e Lv).SimBijective := fun _ =>
  valuesBijective_honestLin B.rel B.dom pt he 0

/-- **Honest-verifier zero knowledge of the batch under the linear terminal** with error `0` with
respect to the uniform simulator, for terminal challenges outside zero. -/
theorem hvzkLin (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V) :
    (B.honestLin Pub ec pt he e Lv).UniformHVZK :=
  (B.honestLin_simBijective ec pt he e Lv).uniformHVZK

/-! ### The bit sumcheck -/

section BitSumcheck

variable [DecidableEq V] {m nw : ℕ}

variable (Pub) in
/-- **The batch under the linear terminal with the bit sumcheck** at the bit layout `L`: the
linear form, then the masked sumcheck over the bit-index variables of its words, whose output
claim replaces the opening claim (`openingClaimLin`, pad scale `r`). -/
def bitIpLin (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V) (L : BitLayout K ι V m nw) :
    FieldProof.MaskedReduction K ι Pub (ι → K) id V 1 :=
  (B.ipLin Pub ec pt e Lv).bitSumcheck L Lv

/-- **Soundness of the batch under the linear terminal with the bit sumcheck**: the batch on the
logical assignment, with `errorLin` and `2/|K|` per bit round.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def bitSoundLin (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V)
    (L : BitLayout K ι V m nw) :
    (B.bitIpLin Pub ec pt e Lv L).Sound Lv.view (fun p x => B.Holds p (Lv.view x))
      (FieldProof.MaskedReduction.coordSumcheckError (K := K) m
        (errorLin K Ch B.D B.w B.n B.k pt)) :=
  (B.soundLin ec pt e Lv).bitSumcheck

variable (Pub) in
/-- **The simulator of the batch under the linear terminal with the bit sumcheck**: the linear
form's simulator, then uniform values (`MaskedReduction.Sim.coordSumcheck`).

Running time: the linear form's simulator's and a copy of `2m` coins, linear in the transcript.
This running time is argued here, not proved in Lean. -/
def bitSimLin (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V) (L : BitLayout K ι V m nw) :
    (B.bitIpLin Pub ec pt e Lv L).Sim :=
  FieldProof.MaskedReduction.Sim.coordSumcheck L (B.simLin Pub ec pt e Lv)

variable (Pub) in
/-- **The honest batch under the linear terminal with the bit sumcheck**, on assignments where the
batch holds: the honest linear form, then the honest bit rounds at the assignment's bits. -/
def bitHonestLin (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V)
    (L : BitLayout K ι V m nw) :
    (B.bitIpLin Pub ec pt e Lv L).Honest Lv.view (V → K) (fun p z => B.Holds p z)
      (B.bitSimLin Pub ec pt e Lv L) :=
  (B.honestLin Pub ec pt he e Lv).bitSumcheck L fun _ z => L.values z

/-- The message types of the batch under the linear terminal with the bit sumcheck are finite. -/
instance bitIpLin_typeFintype (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V)
    (L : BitLayout K ι V m nw) : ∀ i, Fintype ((B.bitIpLin Pub ec pt e Lv L).spec.Type i) :=
  FieldProof.MaskedReduction.coordSumcheck_typeFintype (M := B.ipLin Pub ec pt e Lv)

/-- The message types of the batch under the linear terminal with the bit sumcheck are
nonempty. -/
instance bitIpLin_typeNonempty (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V)
    (L : BitLayout K ι V m nw) : ∀ i, Nonempty ((B.bitIpLin Pub ec pt e Lv L).spec.Type i) :=
  FieldProof.MaskedReduction.coordSumcheck_typeNonempty (M := B.ipLin Pub ec pt e Lv)

/-- **Honest-verifier zero knowledge of the batch under the linear terminal with the bit
sumcheck** with error `0` with respect to the uniform simulator, for terminal challenges outside
zero. -/
theorem bitHvzkLin (he : ∀ c, ec c ≠ 0) (e : PadIdxLin B.D B.w B.n B.k → ι) (Lv : Level K ι V)
    (L : BitLayout K ι V m nw) : (B.bitHonestLin Pub ec pt he e Lv L).UniformHVZK :=
  ((B.honestLin_simBijective ec pt he e Lv).bitSumcheck _).uniformHVZK

end BitSumcheck

end AffineBatch

end GordieHowe.BatchedZerocheck
