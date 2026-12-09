-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchChain

@[expose] public section

/-!
# Honest generation for the finite code-switch chain

The next oracle and its contents are computed solely from the committed
parent message, the batch coefficients and the row-fold point. The positions
queried in the parent only determine which claims are passed to the next
stage. The final small message suffices for the base disclosure.
-/

namespace GordieHowe.Folding.SwitchChain

open RSCode SwitchLink ConstrainedSwitch Polynomial
open scoped Classical

variable {K : Type} [Field K]

noncomputable def Oracle.polys (O : Oracle K) (M : Message K O.code.k 16) : Fin 16 → K[X] :=
  fun i => LigeroInterpolation.interpolate O.nodes (fun q => M q i)

noncomputable def Oracle.encode (O : Oracle K) (M : Message K O.code.k 16) : Oracle K :=
  {O with table := fun i j => (O.polys M i).eval (O.code.D j)}

theorem Oracle.message_polys (O : Oracle K) (M : Message K O.code.k 16) :
    O.message (O.polys M) = M := by
  funext q i
  exact LigeroInterpolation.interpolate_eval O.distinct _ q

variable (state : State K) (M : Message K state.O.code.k 16)

noncomputable def nextMessage (template : Oracle K)
    (I : Placement state.O.code.k template.code.k 16) (r : Fin 4 → K) : Message K template.code.k 16 :=
  split I (fun q => (folded (state.O.polys M) r).eval (state.O.nodes q))

noncomputable def honestStep (template : Oracle K) (I : Placement state.O.code.k template.code.k 16)
    (u : Fin state.num → K) (r : Fin 4 → K) (Q : Finset (Fin state.O.n)) : Step state where
  weights := u
  point := r
  roundMsg := PolyTest.Fold.roundCoeffs (batch state.claim u).weights M r
  child := template.encode (nextMessage state M template I r)
  place := I
  queries := Q

set_option maxHeartbeats 650000 in
theorem honest_next (template : Oracle K) (I : Placement state.O.code.k template.code.k 16)
    (u : Fin state.num → K) (r : Fin 4 → K) (Q : Finset (Fin state.O.n))
    (h : baseAccepts state M) :
    baseAccepts (honestStep state M template I u r Q).out (nextMessage state M template I r) := by
  classical
  let S := honestStep state M template I u r Q
  let fs := state.O.polys M
  let p := folded fs r
  let M' := nextMessage state M template I r
  have hp : p.natDegree < state.O.code.k :=
    degree_folded (v := 4) state.O.code fs (fun _ => LigeroInterpolation.interpolate_degree
      state.O.code.k_pos state.O.distinct _) r
  have hpdeg : p.degree < (state.O.code.k : WithBot ℕ) :=
    (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hp)
  have hread : reassemble I state.O.nodes M' = p := reassemble_honest I _ state.O.distinct p hpdeg
  have hmerged := batch_complete state.claim u M h.2
  have htarget : S.merged.target = ∑ q, ∑ i, S.merged.weights q i * M q i := hmerged.symm
  have hval (q) : p.eval (state.O.nodes q) = PolyTest.Fold.mle (M q) r := by
    rw [eval_folded]
    congr 1
    exact congrFun (state.O.message_polys M) q
  constructor
  · intro i j
    rfl
  · apply (S.out_claims M').mpr
    apply (holds_childClaims_iff (v := 4) state.O.code state.O.nodes I state.O.table S.merged.weights
      S.merged.target S.roundMsg S.point Q M').mpr
    rw [hread]
    constructor
    · change PolyTest.Fold.claims S.merged.target
        (PolyTest.Fold.roundCoeffs S.merged.weights M r) r (Fin.last 4) = _
      rw [htarget]
      calc
        _ = PolyTest.Fold.partialSum S.merged.weights M r 4 :=
          PolyTest.Fold.claims_roundCoeffs (ν := 4) S.merged.weights M r (Fin.last 4)
        _ = _ := by
          rw [PolyTest.Fold.partialSum_last]
          exact Finset.sum_congr rfl fun q _ => congrArg (_ * ·) (hval q).symm
    · intro j _
      change received state.O.table r j = p.eval (state.O.code.D j)
      rw [eval_folded, received]
      congr 1
      exact funext fun i => h.1 i j

/-- A prescribed finite sequence of domains and verifier coins. Every step
binds its child before its positions, as witnessed by `honestStep.child`. -/
inductive Schedule (K : Type) [Field K] : ℕ → ℕ → ℕ → Type where
  | stop {k n a} : Schedule K k n a
  | step {k n a} (template : Oracle K) (I : Placement k template.code.k 16)
      (u : Fin a → K) (r : Fin 4 → K) (Q : Finset (Fin n))
      (rest : Schedule K template.code.k template.n (Q.card+1)) : Schedule K k n a

noncomputable def Schedule.prove {k n a : ℕ} (P : Schedule K k n a) :
    (state : State K) → (M : Message K state.O.code.k 16) →
    state.O.code.k = k → state.O.n = n → state.num = a → Chain state := by
  induction P with
  | stop =>
    intro state M _ _ _
    exact .disclose M
  | step template I u r Q _ ih =>
    intro state M hk hn ha
    subst_vars
    let S := honestStep state M template I u r Q
    let M' := nextMessage state M template I r
    exact .switch S (ih S.out M' rfl rfl rfl)

theorem Schedule.complete {k n a : ℕ} (P : Schedule K k n a) :
    ∀ (state : State K) (M : Message K state.O.code.k 16)
      (hk : state.O.code.k = k) (hn : state.O.n = n) (ha : state.num = a),
      baseAccepts state M → (P.prove state M hk hn ha).accepts := by
  induction P with
  | stop => intro state M _ _ _ h; exact h
  | step template I u r Q _ ih =>
    intro state M hk hn ha h
    subst_vars
    exact ih _ _ rfl rfl rfl (honest_next state M template I u r Q h)

end GordieHowe.Folding.SwitchChain
