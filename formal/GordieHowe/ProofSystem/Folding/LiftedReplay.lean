-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2ResponseReplay
public import GordieHowe.ProofSystem.Folding.SwitchFields

@[expose] public section

/-!
# Running an issued-wallet verifier with larger projection challenges

The wallet parser and transcript continue to operate in the original
field. Only the shared linear calls are extended to the outer field. A
claimed response that cannot be read back as an inner vector is rejected.
Literal execution, including all later challenge-dependent checks, agrees
with the original verifier on every packet. The same construction applies
to either pinned field inclusion in `SwitchFields`.
-/

namespace GordieHowe.Folding.LiftedReplay

open VerifierReplay
open scoped Classical

variable {F K W X S : Type} [Field F] [Field K] {n m d : ℕ}

def liftVec (e : F →+* K) (x : Fin n → F) : Fin n → K := fun i => e (x i)

theorem liftVec_injective (e : F →+* K) :
    Function.Injective (liftVec (n := n) e) := fun _ _ h => funext fun i => e.injective (congrFun h i)

/-- Scalar extension of a linear map in the two standard coordinate bases. -/
def liftMap (e : F →+* K) (A : (Fin n → F) →ₗ[F] (Fin m → F)) :
    (Fin n → K) →ₗ[K] (Fin m → K) where
  toFun v j := ∑ i, v i * e (A (Pi.single i 1) j)
  map_add' u v := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a v := by ext j; simp [Finset.mul_sum, mul_assoc]

theorem liftMap_apply (e : F →+* K) (A : (Fin n → F) →ₗ[F] (Fin m → F)) (v : Fin n → F) :
    liftMap e A (liftVec e v) = liftVec e (A v) := by
  funext j
  have h := congrArg (fun z => e (A z j)) (pi_eq_sum_univ' v)
  change (∑ i, e (v i) * e (A (Pi.single i 1) j)) = e (A v j)
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul] using h.symm

theorem extension_lift (e : F →+* K) (nodes : Fin n → F) (grid : Fin m → F) (v : Fin n → F) :
    V2ResponseReplay.extension (liftVec e nodes) (liftVec e grid) (liftVec e v) =
      liftVec e (V2ResponseReplay.extension nodes grid v) := by
  funext j
  simp [liftVec, V2ResponseReplay.extension, LigeroInterpolation.interpolateEval, Lagrange.basisEval]

/-- A finite inner field admits a membership check in any pinned larger
field. The relation here only needs the unique preimage; the two concrete
codecs can check canonical bit decompositions instead of searching. -/
noncomputable def readBack (e : F →+* K) (v : Fin n → K) : Option (Fin n → F) :=
  if h : ∃ u, liftVec e u = v then some h.choose else none

theorem readBack_lift (e : F →+* K) (v : Fin n → F) : readBack e (liftVec e v) = some v := by
  have h : ∃ u, liftVec e u = liftVec e v := ⟨v, rfl⟩
  rw [readBack, dite_eq_left h, (liftVec_injective e) h.choose_spec]

noncomputable def program (e : F →+* K) (P : Program F W X S d) : Program K W X (Option S) d where
  start pub := some (P.start pub)
  inputWidth := P.inputWidth
  outputWidth := P.outputWidth
  map s := liftMap e (P.map s)
  args s st := (st.map (fun u => liftVec e (P.args s u))).getD 0
  resume s st v := do
    let u ← st
    let y ← readBack e v
    return P.resume s u y
  finish st := (st.map P.finish).getD false

/-- The wider linear map preserves every prefix of the wallet verifier.
In particular it does not silently change its native Fiat–Shamir draws. -/
theorem run_eq (e : F →+* K) (P : Program F W X S d) (pub : W × X × ByteArray) (i : Fin (d+1)) :
    (program e P).run pub i = some (P.run pub i) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ s ih =>
    change (program e P).resume s ((program e P).run pub s.castSucc)
      ((program e P).map s ((program e P).args s ((program e P).run pub s.castSucc))) = _
    rw [ih]
    let u := P.run pub s.castSucc
    let v := P.args s u
    have hread := (congrArg (readBack e) (liftMap_apply e (P.map s) v)).trans
      (readBack_lift e (P.map s v))
    exact congrArg (fun o : Option (Fin (P.outputWidth s) → F) =>
      o.bind fun y => some (P.resume s u y)) hread

/-- A block rejected by the original wallet verifier has the projection
error of the *outer* field, for every fixed tape and common lane point. -/
theorem rejected_shared_count [Fintype K] {B b : ℕ} (e : F →+* K) (P : Program F W X S d)
    (L : VerifierReplay.Layout B b) (hB : 0 < B) (w : Fin B → W) (x : Fin B → X)
    (bytes : IssuedWalletProof.ProofBytes B) (tapes : Fin B → (program e P).Tape)
    (reject : ¬IssuedWalletProof.accepts (P.block hB w x) bytes) :
    (Finset.univ.filter fun r : Fin b → K => VerifierTrace.projectedValid
      ((program e P).decode L hB w x bytes tapes).trace (fun _ => r)).card *
      Fintype.card K ≤ b * Fintype.card K ^ b := by
  apply (program e P).rejected_shared_count L hB w x bytes tapes
  intro h
  apply reject
  intro j
  have hj := h j
  change (program e P).finish ((program e P).run (w j, x j, bytes j) (Fin.last d)) = true at hj
  rw [run_eq] at hj
  exact hj

end GordieHowe.Folding.LiftedReplay
