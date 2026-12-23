-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.CommitFree
public import GordieHowe.ProofSystem.Program.FieldHonest

@[expose] public section

/-!
# The honest prover of the product-free domain

The simulator and the honest prover of the product-free domain `d` (`fieldProofFree`):

* **the simulator** (`fieldSimFree`): the free tree's run's simulator followed by the Frobenius
  response's (`Frobenius.sim`), and the layout's opening simulator (`TreeSpec.frobSim`);
* **the honest data** (`fieldHonestDataFree`): the honest run at the free edges
  (`fieldClaimHonest`, `masksOn`) followed by the honest Frobenius response
  (`RingSwitching.Tree.honestCloseFrob`) on the honest committed cells, whose squaring relations
  hold (`chainsAt_honestCellsOn`); the committed cells are the honest cells at the free edges with
  the response's mask `r` and `r ^ 2` in its two cells (`honestCellsOn` at `FrobPads.vals`);
* **the honest prover** (`fieldHonestFree`).

The circuit proof of domain `d` dispatches on whether it has the Frobenius response (`frobB`):
`fieldSimOf`, `fieldCircuitHonestOf`, `fieldHonestOf` (its honest input and domain outside the
dispatch).
-/

namespace GordieHowe.RealizedProgram

open Export PEdge IOP

section

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The simulator data of the product-free domain** (`ClosedDomain.SimData`): the free tree's
run's simulator (`simRun` at `fieldClaimSim`) followed by the Frobenius response's
(`Frobenius.sim`), and the layout's opening simulator (`TreeSpec.frobSim`). -/
def fieldSimDataFree (h : R.FrobOk) : (fieldDomainFree src R h).SimData where
  ip := ((treeOn src R R.rsFree R.claimOk_free).path.simRun (ir.fieldClaimSim src R.forms R.rsFree)).append
    (Frobenius.sim (fieldFrobCells src R h))
  opening := (treeOn src R R.rsFree R.claimOk_free).frobSim R.numbers
    (ir.fieldMaskedReduction src R.forms R.rsFree) (fieldFrobCells src R h)
    (residual_of_chainsAt src R h) (R.frobFree src h)

/-- **The simulator of the product-free domain's circuit proof** (`ClosedDomain.sim` at
`fieldSimDataFree`).

Running time: the run's simulator, the response's and the opening test's (their docstrings). This
running time is argued here, not proved in Lean. -/
def fieldSimFree (h : R.FrobOk) : (fieldProofFree src R h).proof.Sim :=
  (fieldDomainFree src R h).sim (fieldRelationOn src R R.rsFree R.claimOk_free _)
    (fieldSimDataFree src R h)

variable (TA : ir.CircuitsAccept I src)

/-- **The squaring relations hold on the honest committed cells** at the free edges, at any
branches' pads, masks' pads and Frobenius values: the squaring-chain edge's mask condition
(`MaskCommits.valid`, `REdge.chains_of_valid_free`). -/
theorem chainsAt_fieldHonestCells (h : R.FrobOk) {a : ir.Cell d → (I (ir.domainField d)).K}
    (bp : ir.BranchPads src R.forms R.rsFree R.claimOk_free TA (handOk_forms src R TA))
    (mp : MaskPads (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)))
    (fv : FrobPads (frobB R.forms.commitment R.Pk.p R.forms.chain) → (I (ir.domainField d)).K) :
    (fieldFrobCells src R h).ChainsAt (ir.fieldHonestCells a bp mp fv) := by
  have hmc := maskCommits_of_maskVal _ mp (maskCellsDistinct_fieldEdges R.rsFree)
    (ir.fieldHonestCells a bp mp fv)
    (fieldHonestCells_maskVal src R TA R.rsFree R.claimOk_free bp mp)
  have hb := h.chainIdx_lt_free
  have he : ir.plannedEdge d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk) R.chainIdx
      R.rsFree[R.chainIdx] ∈ ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk) :=
    List.mem_mapIdx.2 ⟨_, hb, rfl⟩
  have hv := MaskCommits.valid _ _ _ hmc _ he
  have hmo : (ir.plannedEdge d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk) R.chainIdx
      R.rsFree[R.chainIdx]).maskOwn = fun j => .inr (.inr (.mask ⟨⟨R.chainIdx, hb⟩, j⟩)) := by
    funext j
    simp [plannedEdge, h.chainIdx_lt]
  rw [hmo] at hv
  have hfree : R.rsFree[R.chainIdx] = (R.rs[R.chainIdx]'h.chainIdx_lt).free := List.getElem_map _
  exact (Frobenius.chainsAt_ofSquaringChain_iff _ _ _ _).2
    (REdge.chains_of_valid_free _ h.chain_spec hfree _ _ _ h.nOwn_eq hv)

/-- **The squaring relations hold on the honest committed cells** at the free edges
(`chainsAt_fieldHonestCells`). -/
theorem chainsAt_honestCellsOn (h : R.FrobOk)
    (fv : FrobPads (frobB R.forms.commitment R.Pk.p R.forms.chain) → (I (ir.domainField d)).K)
    (a : ir.Cell d → (I (ir.domainField d)).K) π :
    (fieldFrobCells src R h).ChainsAt (honestCellsOn src R TA R.rsFree R.claimOk_free fv a π) :=
  chainsAt_fieldHonestCells src R TA h _ _ fv

/-- **The honest committed cells commit the Frobenius response**: the mask cell holds `r`, the
cell `b` holds `r ^ 2` (`FrobPads.vals`), and the squaring relations' cells, which are mask cells,
hold the values at any Frobenius values (`fieldHonestCells_mask`). -/
theorem frobCommits_fieldHonestCells (h : R.FrobOk) {a : ir.Cell d → (I (ir.domainField d)).K}
    (bp : ir.BranchPads src R.forms R.rsFree R.claimOk_free TA (handOk_forms src R TA))
    (mp : MaskPads (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)))
    (r : (I (ir.domainField d)).K) :
    Frobenius.FrobCommits (fieldFrobCells src R h) (ir.fieldHonestCells a bp mp fun _ => 0) r
      (ir.fieldHonestCells a bp mp (FrobPads.vals _ h.frob r)) where
  mask := (fieldHonestCells_pad a bp mp _ _).trans (FrobPads.vals_cell _ h.frob r 0)
  maskSq := (fieldHonestCells_pad a bp mp _ _).trans (FrobPads.vals_cell _ h.frob r 1)
  src i := by
    simp only [fieldFrobCells, Frobenius.FrobCells.ofSquaringChain, ChainCells.prev]
    split <;> exact fieldHonestCells_mask a bp mp _ _ _
  tgt _ := fieldHonestCells_mask a bp mp _ _ _

/-- **The honest data of the product-free domain** (`ClosedDomain.HonestData`) on the honest
domain (`HonestDom`): the honest run at the free edges followed by the honest Frobenius response
(`Tree.honestCloseFrob`), the committed cells holding the response's mask and its square
(`honestCellsOn` at `FrobPads.vals`), and the layout's opening honest prover
(`TreeSpec.frobHonest`), for which the cells are admissible. -/
noncomputable def fieldHonestDataFree (h : R.FrobOk) :
    (fieldDomainFree src R h).HonestData (fieldSimDataFree src R h)
      (ir.Cell d → (I (ir.domainField d)).K) (ir.HonestDom d) where
  ip := haveI := h.charP
    (treeOn src R R.rsFree R.claimOk_free).path.honestCloseFrob (fieldFrobCells src R h)
      (routes_path _ 0 _ _ _ _ (readsOnly_fieldMaskedReduction src R.forms R.rsFree))
      (fieldClaimHonest src R TA R.rsFree R.claimOk_free) (masksOn src R R.rsFree)
      (fun _ a _ => ir.fieldHonestLog src R.forms R.rsFree a)
      (fieldClaimHonest_val_word src R TA R.rsFree R.claimOk_free)
      (fun a π => honestCellsOn src R TA R.rsFree R.claimOk_free (fun _ => 0) a π)
      fun _ a π _ => chainsAt_honestCellsOn src R TA h _ a π
  cells a π :=
    honestCellsOn src R TA R.rsFree R.claimOk_free (FrobPads.vals _ h.frob π.2) a π.1
  commits p a π hd :=
    ⟨commits_honestCellsOn src R TA R.rsFree R.claimOk_free _ p a π.1 hd,
      frobCommits_fieldHonestCells src R TA h _ _ π.2⟩
  cpHonest := (treeOn src R R.rsFree R.claimOk_free).frobHonest R.numbers
    (ir.fieldMaskedReduction src R.forms R.rsFree) (fieldFrobCells src R h)
    (residual_of_chainsAt src R h) (R.frobFree src h)
  admissible p a π hd := by
    refine TreeSpec.admissible_frob _ _ _ _ _ _ fun j => ?_
    change ir.fieldHonestCells a _ _ _ (.inl j) ∈ R.Pk.S0
    simp only [fieldHonestCells, treeHonestCells, cellVal, treeRootAt, treeBase]
    cases hv : maskVal (ir.fieldEdges d R.Pk R.rsFree (ir.ClaimPads d src R.forms R.Pk)) _
        (.inl j) with
    | none => exact R.Pk.S0.zero_mem
    | some v =>
      obtain ⟨e, he, πe, c, hc, rfl⟩ := exists_of_maskVal (h := hv) ..
      rcases c with j0 | o
      · exact e.kit.masks.preVal_mem πe j0
      · obtain ⟨o', ho'⟩ := fieldEdges_maskOwn he o
        exact absurd (hc.symm.trans ho') (by simp)

/-- **The honest prover of the product-free domain's circuit proof** at an honest predicate
`hpred` giving the domain's predicate (`hh`): the cells with filler `0` as the honest input
(`zeroFiller`), the closed domain's honest prover at `fieldHonestDataFree`. -/
noncomputable def fieldHonestFree (h : R.FrobOk)
    {hpred : (ir.layout I).Constraint (ir.Valuation I) (ir.domainOf I d).Cells}
    (hh : ∀ x a r, hpred x a r → (ir.domainOf I d).Holds x a r) :
    (fieldProofFree src R h).Honest hpred (fieldSimFree src R h) :=
  fieldHonestOn src R R.rsFree R.claimOk_free (fieldDomainFree src R h)
    (fieldHonestDataFree src R TA h) hh

/-! ### The dispatch -/

/-- **The simulator of domain `d`'s circuit proof** at its dispatch (`fieldSim`,
`fieldSimFree`). -/
def fieldSimOf : (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
    (fieldProofOf src R b hb).proof.Sim
  | false, hb => fieldSim src R hb
  | true, hb => fieldSimFree src R (R.frobOk hb)

/-- **The circuit's honest prover of domain `d`** at its dispatch, on the cells in the honest
domain (`fieldHonest`, `fieldHonestFree`). -/
noncomputable def fieldCircuitHonestOf
    {hpred : (ir.layout I).Constraint (ir.Valuation I) (ir.domainOf I d).Cells}
    (hh : ∀ x a r, hpred x a r → (ir.domainOf I d).Holds x a r) :
    (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      (fieldCircuitOf src R b hb).Honest (fieldSimOf src R b hb)
        (ir.Cell d → (I (ir.domainField d)).K) (ir.HonestDom d)
  | false, hb => (fieldHonest src R TA hb hh).circuit
  | true, hb => (fieldHonestFree src R TA (R.frobOk hb) hh).circuit

/-- **The honest prover of domain `d`'s circuit proof** at its dispatch: at both arms the cells
with filler `0` as the honest input (`zeroFiller`) in the honest domain, the circuit's honest
prover `fieldCircuitHonestOf`. -/
noncomputable def fieldHonestOf
    {hpred : (ir.layout I).Constraint (ir.Valuation I) (ir.domainOf I d).Cells}
    (hh : ∀ x a r, hpred x a r → (ir.domainOf I d).Holds x a r)
    (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) :
    (fieldProofOf src R b hb).Honest hpred (fieldSimOf src R b hb) where
  In := ir.Cell d → (I (ir.domainField d)).K
  dom p a := ir.HonestDom d p a
  encode := zeroFiller
  dom_of x a r h := ⟨holds_zeroFiller (hh x a r h), fillerZero_zeroFiller a⟩
  circuit := fieldCircuitHonestOf src R TA hh b hb

/-- **The simulator of domain `d`'s circuit proof** (`fieldSimOf`). -/
abbrev fieldSimAt : (fieldProofAt src R).proof.Sim := fieldSimOf src R _ rfl

/-- **The honest prover of domain `d`'s circuit proof** (`fieldHonestOf`). -/
noncomputable abbrev fieldHonestAt
    {hpred : (ir.layout I).Constraint (ir.Valuation I) (ir.domainOf I d).Cells}
    (hh : ∀ x a r, hpred x a r → (ir.domainOf I d).Holds x a r) :
    (fieldProofAt src R).Honest hpred (fieldSimAt src R) :=
  fieldHonestOf src R TA hh _ rfl

end

end GordieHowe.RealizedProgram
