-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Chains
public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Honest
public import GordieHowe.ProofSystem.RingSwitching.TreeSpec
public import GordieHowe.ProofSystem.RingSwitching.ClosedDomain

@[expose] public section

/-!
# The packing tree's closed reduction followed by the Frobenius response

A stage's masks are valid (`MaskScheme.Valid`) from the prefix condition and a **residual
condition** `R` on the cells (`StageCheck`). The three modes of `StageMode` need no residual
condition (`StageMode.stageCheck`, any `R`); squaring-chain masks without product rows
(`MaskScheme.squaringChainFree`) need their squaring triples (`StageCheck.squaringChainFree`).
Every stage of a tree checked under one residual condition (`Tree.Checks`) has its masks valid
from the prefix condition and `R` (`Tree.masksValid_of_checks`).

The Frobenius response (`Frobenius.response`) supplies the residual condition: after the tree's run,
at the level of the cells (`Tree.closeFrob`), it reduces its squaring relations (`ChainsAt`) to two
rows. So the closed reduction is sound for "`ChainsAt` implying the masks' condition implies the
relation" (`Tree.soundCloseFrob`), with the run's errors and the response's `1/|K|`, and it is a
closed domain under that condition (`Tree.closedFrob`). The honest prover is the honest run
followed by the honest response on the cells' values (`Tree.honestCloseFrob`).
-/

namespace GordieHowe

open IOP IOP.ProtocolSpec PackingStage
open scoped NNReal

variable {K ι : Type} [Field K]

variable {S0 : Subfield K} {pre : ι → Prop}

/-- **Squaring-chain masks without product rows are valid under their squaring triples.** -/
theorem StageCheck.squaringChainFree {p m d : ℕ} [ExpChar K p] (hp : p = 2) (hm : m = 1)
    (C : SquaringChainCells ι d) :
    StageCheck S0 pre (MaskScheme.squaringChainFree (F := K) hp hm C)
      (Ligero.Routing.SourceProducts C.products) :=
  fun _ _ h => h

namespace RingSwitching.Tree

variable {p : ℕ} [ExpChar K p]

/-- **The squaring relations give a checked tree's masks' condition** on cells whose prefix lies
in `S0`, when they give its residual condition (`masksValid_of_checks`). -/
theorem chains_masksValid {R : (ι → K) → Prop} {V : Type} {nc n : ℕ} (P : Tree K p ι V nc)
    (h : P.Checks S0 pre R)
    (C : Frobenius.FrobCells ι n) (hR : ∀ x, C.ChainsAt x → R x) {x : ι → K}
    (hx : ∀ i, pre i → x i ∈ S0) (hc : C.ChainsAt x) : P.MasksValid x :=
  P.masksValid_of_checks h hx (hR x hc)

/-! ### The closed reduction followed by the Frobenius response -/

variable [Fintype K] [DecidableEq K] [Fintype ι] {Pub Wit : Type} {cells : Wit → ι → K}
  {V : Type} {nc n : ℕ}

/-- **The tree's run followed by the Frobenius response on the cells `C`**, closed: the run's
rows and claims on the cells, then the response's two rows (`MaskedReduction.append`,
`MaskedReduction.close`). -/
def closeFrob (P : Tree K p ι V nc) (M : FieldProof.MaskedReduction K ι Pub Wit cells V nc)
    (C : Frobenius.FrobCells ι n) : FieldProof.MaskedRowReduction K ι Pub Wit cells :=
  ((P.run M).append (Frobenius.response C)).close

/-- **Soundness of the closed run followed by the Frobenius response** in characteristic 2: from
the masked reduction's soundness at the path's logical assignment and the routing obligations,
the closed reduction is sound for "`ChainsAt` implying the masks' condition implies the
relation", with the run's errors, then `1/|K|` at the response's point (`soundRun`,
`Frobenius.sound`, `MaskedReduction.Sound.append`, `Sound.weaken`). -/
noncomputable def soundCloseFrob [CharP K 2] (P : Tree K p ι V nc)
    {M : FieldProof.MaskedReduction K ι Pub Wit cells V nc} (C : Frobenius.FrobCells ι n)
    {sat : Pub → Wit → Prop} {ε : M.spec.ChallengeIdx → ℝ≥0} (H : M.Sound P.level.view sat ε)
    (hR : P.Routes M) :
    (P.closeFrob M C).Sound
      (fun p w => (C.ChainsAt (cells w) → P.MasksValid (cells w)) → sat p w)
      (appendError (P.runError M ε) (Frobenius.error K n)) :=
  ((P.soundRun H hR).append (Frobenius.sound C (Level.base (F := K)).view)).close.weaken
    fun _ _ h hc => h.1 (hc h.2)

/-- **The honest run followed by the honest Frobenius response** in characteristic 2: the honest
run (`honestRun`), then the honest response on the values `z` of the cells, whose squaring
relations hold on the honest domain (`hz`); simulated by the run's simulator followed by the
response's (`Frobenius.sim`).

Running time: the honest run's and `n` multiplications and additions in `K` for the response
(`Frobenius.respProver`). This running time is argued here, not proved in Lean. -/
def honestCloseFrob [CharP K 2] (P : Tree K p ι V nc)
    {M : FieldProof.MaskedReduction K ι Pub Wit cells V nc} (C : Frobenius.FrobCells ι n)
    {In : Type} {dom : Pub → In → Prop} (hR : P.Routes M) {SM : M.Sim}
    (H : M.Honest P.level.view In dom SM) (MH : P.MaskHonest)
    (val : Pub → In → H.Pads → V → K)
    (hval : ∀ p x π w, H.Commits p x π w → ∀ z, P.IsWord z → P.level.view (cells w) z = val p x π z)
    (z : In → (P.honestRun hR H MH val hval).Pads → ι → K)
    (hz : ∀ p x π, dom p x → C.ChainsAt (z x π)) :
    (P.closeFrob M C).Honest In dom ((P.simRun SM).append (Frobenius.sim C)) :=
  ((P.honestRun hR H MH val hval).append
    ((Frobenius.honest C (Level.base (F := K)).view).comap (fun _ x => z x.input x.pads)
      fun p x hx => hz p x.input x.pads hx)).close

/-- **The tree's closed reduction followed by the Frobenius response as a closed domain**: an
opening test on its rows and the condition "`ChainsAt` implies the masks' condition", which the
prefix condition gives (`hcond`; for a checked tree, `chains_masksValid`). -/
def closedFrob (P : Tree K p ι V nc) (M : FieldProof.MaskedReduction K ι Pub (ι → K) id V nc)
    (C : Frobenius.FrobCells ι n) (np : ℕ)
    (cp : FieldProof.OpeningTest K ι (P.closeFrob M C).products (P.closeFrob M C).Lin np
      (P.closeFrob M C).Context (P.closeFrob M C).rowsAt)
    (cpData : cp.Data) (hcond : ∀ x, cp.PrefixIn x → C.ChainsAt x → P.MasksValid x) :
    RingSwitching.ClosedDomain K ι Pub (P.closeFrob M C) where
  np := np
  cp := cp
  cpData := cpData
  Cond x := C.ChainsAt x → P.MasksValid x
  cond_prefix := hcond

/-- **Every stage's masks have no product triple.** -/
def ProductFree : {V : Type} → {nc : ℕ} → Tree K p ι V nc → Prop
  | _, _, .nil => True
  | _, _, (@Tree.cons _ _ _ _ _ _ _ _ _ _ _ _ S rest) => IsEmpty S.masks.Q ∧ rest.ProductFree
  | _, _, (@Tree.route _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ rest) => IsEmpty S.masks.Q ∧ rest.ProductFree

/-- **The run has no product triple** when the masked reduction and every stage's masks have
none. -/
theorem isEmpty_run_Q {V₀ : Type} {m : ℕ} (P : Tree K p ι V₀ m)
    {M : FieldProof.MaskedReduction K ι Pub Wit cells V₀ m} (hM : IsEmpty M.Q)
    (hP : P.ProductFree) : IsEmpty (P.run M).Q := by
  induction P with
  | nil => exact hM
  | cons S rest ih =>
    have := hP.1
    exact ih (M := M.stage S rest.level) (show IsEmpty (M.Q ⊕ S.masks.Q) from inferInstance) hP.2
  | route S R rest ih =>
    have := hP.1
    have : IsEmpty (M.touch R).Q := by cases R <;> exact hM
    exact ih (M := M.routedStage R S rest.level)
      (show IsEmpty ((M.touch R).Q ⊕ S.masks.Q) from inferInstance) hP.2

/-- **The tree's masked row reduction has no product triple** when the masked reduction and every
stage's masks have none (`isEmpty_run_Q`). -/
theorem isEmpty_close_Q (P : Tree K p ι V nc)
    {M : FieldProof.MaskedReduction K ι Pub Wit cells V nc} (hM : IsEmpty M.Q)
    (hP : P.ProductFree) : IsEmpty (P.close M).Q :=
  P.isEmpty_run_Q hM hP

/-- **The closed run followed by the Frobenius response has no product triple** when the masked
reduction and every stage's masks have none (`isEmpty_run_Q`; the response has none). -/
theorem isEmpty_closeFrob_Q (P : Tree K p ι V nc)
    {M : FieldProof.MaskedReduction K ι Pub Wit cells V nc} (C : Frobenius.FrobCells ι n)
    (hM : IsEmpty M.Q) (hP : P.ProductFree) : IsEmpty (P.closeFrob M C).Q :=
  haveI := P.isEmpty_run_Q hM hP
  show IsEmpty ((P.run M).Q ⊕ Empty) from inferInstance

end RingSwitching.Tree

end GordieHowe
