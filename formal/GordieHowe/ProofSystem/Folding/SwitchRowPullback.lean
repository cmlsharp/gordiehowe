-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatProtocol
public import GordieHowe.ProofSystem.Folding.SwitchFlatSchedule

@[expose] public section

/-! Exact adjoint arithmetic for a 16-row switch. The child message is read
through the deployed placement and interpolated on the parent's message grid.
The transpose expands each of those evaluations into sixteen equality-weighted
rows. The other batched child claims are ordinary parent-domain RS evaluations.
No validity or terminal scalar equation is assumed here. -/

namespace GordieHowe.Folding.SwitchRowPullback

open Finset Polynomial SwitchChain SwitchLink ConstrainedSwitch
open scoped Classical

variable {K : Type} [Field K]

def expansion {k : ℕ} (nodes : Fin k → K) (r : Fin 4 → K)
    (p : K[X]) : Message K k 16 :=
  fun q row => PolyTest.Fold.eqWeight r row.val * p.eval (nodes q)

/-- The transpose identity for the actual `SwitchLink.dot` and four-round
`mle`, with the row coordinate in native 16-way order. -/
theorem dot_expansion {k : ℕ} (nodes : Fin k → K)
    (W : Message K k 16) (r : Fin 4 → K) (p : K[X]) :
    dot W (expansion nodes r p) =
      ∑ q, PolyTest.Fold.mle (W q) r * p.eval (nodes q) := by
  simp only [dot, expansion, PolyTest.Fold.mle, Finset.sum_mul]
  congr 1
  funext q
  apply Finset.sum_congr rfl
  intro row _
  ring

/-- The inner product distributes over a linear combination of claim rows. -/
theorem dot_batch {w m a : ℕ} (cs : Fin a → Claim K w m)
    (u : Fin a → K) (M : Message K w m) :
    dot (batch cs u).weights M = ∑ j, u j * dot (cs j).weights M := by
  simp only [batch, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro lane _
  ring

/-- The endpoint row of a switch is the parent row against the transposed
expansion of the child polynomial. -/
theorem endpoint_pullback {state : State K} (S : Step state)
    (M : Message K S.child.code.k 16) :
    dot (S.carry none).weights M =
      dot S.merged.weights
        (expansion state.O.nodes S.point (reassemble S.place state.O.nodes M)) := by
  change dot (coeffs (endpoint S.place state.O.nodes S.merged.weights S.point)) M = _
  rw [dot_coeffs]
  simp only [endpoint, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, atPoint, LinearMap.comp_apply, Polynomial.leval_apply]
  exact (dot_expansion state.O.nodes S.merged.weights S.point
    (reassemble S.place state.O.nodes M)).symm

/-- The interpolation uses exactly the `k` slots named by the placement.
Padding in the rectangular child message cannot change the parent row. -/
theorem reassemble_agree_on_place {k w m : ℕ} (I : Placement k w m)
    (nodes : Fin k → K) (M N : Message K w m)
    (agree : ∀ q, M (I q).1 (I q).2 = N (I q).1 (I q).2) :
    reassemble I nodes M = reassemble I nodes N := by
  have hread : read I M = read I N := by
    funext q
    exact agree q
  exact congrArg (LigeroInterpolation.interpolate nodes) hread

theorem expansion_agree_on_place {k w m : ℕ} (I : Placement k w m)
    (nodes : Fin k → K) (r : Fin 4 → K) (M N : Message K w m)
    (agree : ∀ q, M (I q).1 (I q).2 = N (I q).1 (I q).2) :
    expansion nodes r (reassemble I nodes M) =
      expansion nodes r (reassemble I nodes N) := by
  rw [reassemble_agree_on_place I nodes M N agree]

/-- The full one-stage backward arithmetic. Index zero is the endpoint
claim. Each later index selects a queried parent-domain RS evaluation.
The child polynomial is reconstructed only from placed message slots. -/
noncomputable def nextClaims {state : State K} (S : Step state) :
    Fin (S.queries.card + 1) → Claim K S.child.code.k 16 :=
  Fin.cases (S.carry none)
    (fun t => S.carry (some (S.queries.orderIsoOfFin rfl t)))

theorem nextClaims_eq_out {state : State K} (S : Step state) :
    nextClaims S = S.out.claim := rfl

theorem batch_pullback {state : State K} (S : Step state)
    (u : Fin (S.queries.card + 1) → K) (M : Message K S.child.code.k 16) :
    dot (batch (nextClaims S) u).weights M =
      u (0 : Fin (S.queries.card + 1)) * dot S.merged.weights
        (expansion state.O.nodes S.point (reassemble S.place state.O.nodes M)) +
      ∑ t : Fin S.queries.card,
        u t.succ *
          (reassemble S.place state.O.nodes M).eval
            (state.O.code.D (S.queries.orderIsoOfFin rfl t).val) := by
  rw [dot_batch]
  rw [Fin.sum_univ_succ]
  change u (0 : Fin (S.queries.card + 1)) * dot (S.carry none).weights M +
    ∑ t : Fin S.queries.card,
      u t.succ * dot (S.carry (some (S.queries.orderIsoOfFin rfl t))).weights M = _
  rw [endpoint_pullback]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  simp only [Step.carry, childClaims, dot_coeffs, atPoint,
    LinearMap.comp_apply, Polynomial.leval_apply]

/-- Apply the same identity twice. The second expansion is the intermediate
message read by the first switch; its placed slots determine the first-stage
polynomial. The two RS sums are the actual queried rows of each stage. -/
theorem two_stage_pullback {state : State K}
    (S₀ : Step state) (S₁ : Step S₀.out)
    (u : Fin (S₁.queries.card + 1) → K)
    (M : Message K S₁.child.code.k 16) :
    let p₁ := reassemble S₁.place S₀.out.O.nodes M
    let mid := expansion S₀.out.O.nodes S₁.point p₁
    let p₀ := reassemble S₀.place state.O.nodes mid
    dot (batch (nextClaims S₁) u).weights M =
      u (0 : Fin (S₁.queries.card + 1)) *
        (S₁.weights (0 : Fin (S₀.queries.card + 1)) *
            dot S₀.merged.weights (expansion state.O.nodes S₀.point p₀) +
          ∑ t : Fin S₀.queries.card,
            S₁.weights t.succ * p₀.eval
              (state.O.code.D (S₀.queries.orderIsoOfFin rfl t).val)) +
      ∑ t : Fin S₁.queries.card,
        u t.succ * p₁.eval
          (S₀.out.O.code.D (S₁.queries.orderIsoOfFin rfl t).val) := by
  dsimp only
  let p₁ := reassemble S₁.place S₀.out.O.nodes M
  let mid := expansion S₀.out.O.nodes S₁.point p₁
  let p₀ := reassemble S₀.place state.O.nodes mid
  have h₁ := batch_pullback S₁ u M
  have h₀ := batch_pullback S₀ (fun j => S₁.weights j) mid
  calc
    dot (batch (nextClaims S₁) u).weights M =
        u (0 : Fin (S₁.queries.card + 1)) * dot S₁.merged.weights mid +
          ∑ t : Fin S₁.queries.card,
            u t.succ * p₁.eval
              (S₀.out.O.code.D (S₁.queries.orderIsoOfFin rfl t).val) := h₁
    _ = _ := by
      congr 1
      congr 1

/-- The same equation for the actual 23-round flat transcript. `M` is its
round-21 disclosed child, and both switch steps are read from the sparse
transcript used by the flat terminal verifier. -/
theorem flat_disclosed_pullback (state : State K)
    (middle : SwitchTerminal.Shape K state.O.code.k)
    (final : SwitchTerminal.Shape K middle.code.k)
    (tr : (SwitchFlatProtocol.spec state middle final).Transcript (Fin.last 23))
    (u : Fin ((SwitchFlatProtocol.secondStep state middle final
      (SwitchFlatProtocol.sparseTranscript state middle final tr)).queries.card + 1) → K) :
    let sparse := SwitchFlatProtocol.sparseTranscript state middle final tr
    let S₀ := SwitchFlatProtocol.firstStep state middle final sparse
    let S₁ := SwitchFlatProtocol.secondStep state middle final sparse
    let M := SwitchFlatProtocol.read state middle final sparse 21
    let p₁ := reassemble S₁.place S₀.out.O.nodes M
    let mid := expansion S₀.out.O.nodes S₁.point p₁
    let p₀ := reassemble S₀.place state.O.nodes mid
    dot (batch (nextClaims S₁) u).weights M =
      u (0 : Fin (S₁.queries.card + 1)) *
        (S₁.weights (0 : Fin (S₀.queries.card + 1)) *
            dot S₀.merged.weights (expansion state.O.nodes S₀.point p₀) +
          ∑ t : Fin S₀.queries.card,
            S₁.weights t.succ * p₀.eval
              (state.O.code.D (S₀.queries.orderIsoOfFin rfl t).val)) +
      ∑ t : Fin S₁.queries.card,
        u t.succ * p₁.eval
          (S₀.out.O.code.D (S₁.queries.orderIsoOfFin rfl t).val) := by
  dsimp only
  exact two_stage_pullback
    (SwitchFlatProtocol.firstStep state middle final
      (SwitchFlatProtocol.sparseTranscript state middle final tr))
    (SwitchFlatProtocol.secondStep state middle final
      (SwitchFlatProtocol.sparseTranscript state middle final tr)) u
    (SwitchFlatProtocol.read state middle final
      (SwitchFlatProtocol.sparseTranscript state middle final tr) 21)

end GordieHowe.Folding.SwitchRowPullback
