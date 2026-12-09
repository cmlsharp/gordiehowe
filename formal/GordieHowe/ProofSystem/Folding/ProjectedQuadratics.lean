-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.QuadraticSwitch
public import GordieHowe.ProofSystem.Folding.Projection
public import GordieHowe.ProofSystem.Folding.SwitchExtraClaims

@[expose] public section

/-!
# Running the projected verifier on the first switch commitment

A batch contains a finite system of local verifier equations and finitely
many repeated linear operations. Each operation can have its own dimensions
and map. Its input and output coordinates are public affine forms on the
same witness cells as the local equations. All operations share one lane
point. At that point we construct actual multivariate polynomials and run
the GKR and recursive switch protocol on them.
-/

namespace GordieHowe.Folding.ProjectedQuadratics

open GKR IOP GKRClaims SwitchChain SwitchGame UnmaskedGKR
open scoped Classical ENNReal NNReal

variable {K Cell : Type} [Field K] {b : ℕ}

structure Site (K Cell : Type) [Field K] (b : ℕ) where
  inputs : ℕ
  outputs : ℕ
  op : (Fin inputs → K) →ₗ[K] (Fin outputs → K)
  input : Projection.Lane b → Fin inputs → AffineForm K Cell
  output : Projection.Lane b → Fin outputs → AffineForm K Cell

structure Batch (K Cell : Type) [Field K] (b : ℕ) where
  localEquations : QuadraticSystem K Cell
  sites : ℕ
  site : Fin sites → Site K Cell b

def values {d : ℕ} (forms : Projection.Lane b → Fin d → AffineForm K Cell)
    (a : Cell → K) (lane : Projection.Lane b) (j : Fin d) : K := (forms lane j).eval a

noncomputable def laneForm {d : ℕ} (forms : Projection.Lane b → Fin d → AffineForm K Cell)
    (r : Fin b → K) (j : Fin d) : AffineForm K Cell :=
  AffineForm.sumFin fun u : Fin (2 ^ b) =>
    let lane := ClaimEvaluation.binaryLabelEquiv b u
    Projection.weight lane r • forms lane j

theorem eval_laneForm {d : ℕ} (forms : Projection.Lane b → Fin d → AffineForm K Cell)
    (r : Fin b → K) (a : Cell → K) (j : Fin d) :
    (laneForm forms r j).eval a = Projection.project (values forms a) r j := by
  simp only [laneForm, AffineForm.eval_sumFin, AffineForm.eval_smul, smul_eq_mul,
    Projection.project, Finset.sum_apply, Pi.smul_apply, values]
  exact (ClaimEvaluation.binaryLabelEquiv b).sum_comp
    (fun lane => Projection.weight lane r * (forms lane j).eval a)

noncomputable def Site.residual (C : Site K Cell b) (r : Fin b → K) (j : Fin C.outputs) :
    AffineForm K Cell :=
  laneForm C.output r j - AffineForm.sumFin fun i =>
    C.op (Pi.single i 1) j • laneForm C.input r i

theorem Site.eval_residual (C : Site K Cell b) (r : Fin b → K) (a : Cell → K)
    (j : Fin C.outputs) : (C.residual r j).eval a =
      Projection.project (values C.output a) r j -
        C.op (Projection.project (values C.input a) r) j := by
  simp only [Site.residual, AffineForm.eval_sub, AffineForm.eval_sumFin, AffineForm.eval_smul,
    eval_laneForm]
  congr 1
  let v := Projection.project (values C.input a) r
  have h := congrArg (fun z => C.op z j) (pi_eq_sum_univ' v)
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h.symm

def Batch.Literal (C : Batch K Cell b) (a : Cell → K) : Prop :=
  C.localEquations.Holds a ∧ ∀ s lane,
    values (C.site s).output a lane = (C.site s).op (values (C.site s).input a lane)

noncomputable def Batch.system (C : Batch K Cell b) (r : Fin b → K) : QuadraticSystem K Cell :=
  C.localEquations.and {
    Eq := Σ s : Fin C.sites, Fin (C.site s).outputs
    polynomial := fun ⟨s,j⟩ => ((C.site s).residual r j).toMvPolynomial
    degree := fun ⟨s,j⟩ => ((C.site s).residual r j).totalDegree_toMvPolynomial_le.trans (by decide) }

theorem Batch.holds_iff (C : Batch K Cell b) (r : Fin b → K) (a : Cell → K) :
    (C.system r).Holds a ↔ C.localEquations.Holds a ∧ ∀ s,
      Projection.project (values (C.site s).output a) r =
        (C.site s).op (Projection.project (values (C.site s).input a) r) := by
  rw [Batch.system, QuadraticSystem.holds_and]
  apply and_congr_right
  intro _
  constructor
  · intro h s
    funext j
    have hj := h ⟨s,j⟩
    change MvPolynomial.eval a ((C.site s).residual r j).toMvPolynomial = 0 at hj
    rw [AffineForm.eval_toMvPolynomial, Site.eval_residual] at hj
    exact sub_eq_zero.mp hj
  · rintro h ⟨s,j⟩
    change MvPolynomial.eval a ((C.site s).residual r j).toMvPolynomial = 0
    rw [AffineForm.eval_toMvPolynomial, Site.eval_residual, h s, sub_self]

theorem Batch.complete (C : Batch K Cell b) (a : Cell → K) (h : C.Literal a) (r : Fin b → K) :
    (C.system r).Holds a := by
  apply (C.holds_iff r a).mpr
  refine ⟨h.1, fun s => ?_⟩
  exact Projection.complete _ _ _ (h.2 s) r

theorem Batch.invalid_count [Fintype K] (C : Batch K Cell b) (a : Cell → K)
    (hn : ¬ C.Literal a) :
    (Finset.univ.filter fun r => (C.system r).Holds a).card * Fintype.card K ≤
      b * Fintype.card K ^ b := by
  by_cases hlocal : C.localEquations.Holds a
  · have hbad : ∃ s lane, values (C.site s).output a lane ≠
        (C.site s).op (values (C.site s).input a lane) := by
      by_contra! h
      exact hn ⟨hlocal,h⟩
    obtain ⟨s,l,hl⟩ := hbad
    refine (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans
      (Projection.false_accept_count_of_bad_lane (C.site s).op
        (values (C.site s).input a) (values (C.site s).output a) ⟨l,hl⟩)
    exact fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((C.holds_iff r a).mp (Finset.mem_filter.mp hr).2).2 s⟩
  · have he : (Finset.univ.filter fun r => (C.system r).Holds a) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun r hr =>
        hlocal ((C.holds_iff r a).mp (Finset.mem_filter.mp hr).2).1
    simp [he]

variable [Fintype K] [DecidableEq K] [Fintype Cell]

set_option maxHeartbeats 2400000

/-- An arbitrary prover for the real quadratic source circuit and every
later switch. Its choices can depend on the public projection point. -/
structure CircuitExecution (O : Oracle K) {d : ℕ} (S : LayeredCircuit K d)
    (I : SourceInput.InputForms K (Coordinate O.code.k) Unit d) {n : ℕ}
    (extra : Fin n → SwitchLink.Claim K O.code.k 16) where
  nodes : Sumcheck.Nodes K
  pad : S.PadIdx → Coordinate O.code.k
  prover : Prover (S.interaction nodes).spec Unit
  factors : SwitchCircuitGame.Transcript S nodes → Factors S
  budgets : List ℝ≥0
  switches : (tr : SwitchCircuitGame.Transcript S nodes) →
    Game (SwitchExtraClaims.append (initial O S nodes I pad () tr (factors tr)) extra) budgets

abbrev Execution (O : Oracle K) (S : QuadraticSystem K Cell)
    (f : Cell → AffineForm K (Coordinate O.code.k)) {n : ℕ}
    (extra : Fin n → SwitchLink.Claim K O.code.k 16) :=
  CircuitExecution O (QuadraticLayer.source S) (QuadraticSwitch.forms (fun _ : Unit => f)) extra

variable {O : Oracle K} {S : QuadraticSystem K Cell} {f : Cell → AffineForm K (Coordinate O.code.k)}
  {n : ℕ} {extra : Fin n → SwitchLink.Claim K O.code.k 16}

noncomputable def Execution.verdict (E : Execution O S f extra) : PMF Bool :=
  (PMF.uniformOfFintype (SwitchCircuitGame.Challenges (QuadraticLayer.source S) E.nodes)).bind
    fun ch => SwitchGame.verdict (E.switches (E.prover.run () ch))

noncomputable def Execution.error (E : Execution O S f extra) : ℝ≥0 :=
  E.budgets.sum + ∑ i, (QuadraticLayer.source S).error E.nodes i

theorem Execution.extraction_with_claims (E : Execution O S f extra)
    (h : ¬∃ M, O.decodeMessage = some M ∧ S.Holds (fun i => (f i).eval (assignment M)) ∧
      ∀ j, (extra j).Holds M) : E.verdict true ≤ (E.error : ℝ≥0∞) := by
  apply SwitchExtraClaims.extraction_probability O (QuadraticLayer.source S) E.nodes
    (QuadraticSwitch.forms (fun _ : Unit => f)) E.pad () extra
    E.prover E.factors E.budgets E.switches
  rintro ⟨M,hm,hs,he⟩
  rw [QuadraticSwitch.input_eq] at hs
  exact h ⟨M,hm,(QuadraticLayer.satisfied_iff S _).mp hs,he⟩

theorem Execution.extraction_probability (E : Execution O S f extra)
    (h : ¬∃ M, O.decodeMessage = some M ∧ S.Holds (fun i => (f i).eval (assignment M))) :
    E.verdict true ≤ (E.error : ℝ≥0∞) :=
  E.extraction_with_claims (fun ⟨M,hm,hs,_⟩ => h ⟨M,hm,hs⟩)

/-- The commitment comes first, then one projection draw across all sites,
then the GKR and switch randomness. The extracted message must satisfy every
original lane equation and all the local polynomial checks. -/
theorem Batch.extraction_probability (C : Batch K Cell b)
    (E : (r : Fin b → K) → Execution O (C.system r) f extra)
    (δ : ℝ≥0) (budget : ∀ r, (E r).error ≤ δ)
    (reject : ¬∃ M, O.decodeMessage = some M ∧ C.Literal (fun i => (f i).eval (assignment M))) :
    ((PMF.uniformOfFintype (Fin b → K)).bind fun r => (E r).verdict) true ≤
      ((δ + b / Fintype.card K : ℝ≥0) : ℝ≥0∞) := by
  let good (r : Fin b → K) := ∃ M, O.decodeMessage = some M ∧
    (C.system r).Holds (fun i => (f i).eval (assignment M))
  have hg : Pr[r ← Fin b → K : good r] ≤ ((b : ℝ≥0) / Fintype.card K : ℝ≥0) := by
    cases hd : O.decodeMessage with
    | none =>
      exact (QROM.probUniform_eq_zero (fun r ⟨_,hm,_⟩ => by simp [hd] at hm)).le.trans bot_le
    | some M =>
      let a := fun i => (f i).eval (assignment M)
      have hn : ¬C.Literal a := fun h => reject ⟨M,hd,h⟩
      have hcount := C.invalid_count a hn
      apply (card_le_iff_probUniform_le _ _ _).mp
      rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := K))]
      simpa [good, hd, a] using (show
        ((Finset.univ.filter fun r => (C.system r).Holds a).card : ℝ≥0) * Fintype.card K ≤
          b * Fintype.card K ^ b by exact_mod_cast hcount)
  refine (SwitchGame.bind_accept_le good _ δ fun r hn =>
    ((E r).extraction_probability hn).trans (by exact_mod_cast budget r)).trans ?_
  simpa only [ENNReal.coe_add] using add_le_add_right hg (δ : ℝ≥0∞)

end GordieHowe.Folding.ProjectedQuadratics
