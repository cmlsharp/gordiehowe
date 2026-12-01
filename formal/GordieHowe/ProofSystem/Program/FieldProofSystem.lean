-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldForkFree
public import GordieHowe.ProofSystem.Program.ForkProofSystem

@[expose] public section

/-!
# GordieHowe: a proof system on the generic per-field domain proofs

A proof system of a valid realized program (`GordieHowe.RealizedProgram.ProofSystem`) with every
domain's circuit proof the generic per-field one at the domain's ready data
(`GordieHowe.RealizedProgram.FieldReady`), dispatched on whether the domain has the Frobenius
response (`frobB`): the tree domain's (`GordieHowe.RealizedProgram.fieldProof`) or the product-free
domain's (`GordieHowe.RealizedProgram.fieldProofFree`), `GordieHowe.RealizedProgram.fieldProofAt`:

* **the proof system** (`GordieHowe.RealizedProgram.ProofSystem.ofFieldProofs`): a program's checks,
  the model of its interpretation and its GKR sources, every domain's circuit proof `fieldProofAt`
  at its ready data and its soundness `fieldSoundAt`; a proof system's validity facts and GKR
  sources with those proofs (`GordieHowe.RealizedProgram.ProofSystem.withFieldProofs`);
* **the domains' honest provers** (`GordieHowe.RealizedProgram.ProofSystem.fieldHonestDomains`):
  every domain's `fieldHonestAt`;
* **the forked domains** (`GordieHowe.RealizedProgram.ProofSystem.fieldBranches`): every domain's
  forked circuit proof, its soundness and the reading of its oracle message at the dispatch
  (`fieldForkShapeOf`, `fieldForkFullOf`), and their honest provers
  (`GordieHowe.RealizedProgram.ProofSystem.fieldForkHonestDomains`, `fieldForkHonestOf`).
-/

namespace GordieHowe.RealizedProgram

open Export

namespace ProofSystem

variable {P : ProofParams} {ir : RealizedProgram} {I : Interp}

/-- **The proof system of a program on the generic per-field domain proofs**: the program's checks
`checks` at the opaque ranges `orng`, the model `model` of the interpretation, the GKR sources
`src` with their facts (`enforce`, `accept`) and every domain's circuit proof `fieldProofAt` at its
ready data `R d`. -/
def ofFieldProofs {orng : List (ℕ × ℕ)} (checks : ir.Checks P orng)
    (model : I.Model P ir orng) (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c)
    (enforce : ir.CircuitsEnforce I src) (accept : ir.CircuitsAccept I src)
    (R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P) :
    ir.ProofSystem P I where
  opaqueRanges := orng
  checks := checks
  model := model
  src := src
  enforce := enforce
  accept := accept
  proof d := (fieldProofAt src (R d)).unguard enforce

end ProofSystem

namespace ProofSystem

variable {P : ProofParams} {ir : RealizedProgram} {I : Interp}

variable (B : ir.ProofSystem P I) (R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P)

/-- **A proof system on the generic per-field domain proofs**: `B`'s validity facts and GKR sources,
every domain's circuit proof `fieldProofAt` at its ready data `R d` (`ofFieldProofs`). A proof
system
built by `ofFieldProofs` at `R` is its own `withFieldProofs R`. -/
def withFieldProofs : ir.ProofSystem P I :=
  ofFieldProofs B.checks B.model B.src B.enforce B.accept R

/-- **The domains' simulator data of the proof system** (`fieldSimAt`). -/
def fieldSims : (B.withFieldProofs R).DomainSims := fun d => fieldSimAt B.src (R d)

/-- **The domains' honest provers of the proof system** (`fieldHonestAt`), at the proof system's
`accept`, simulated by `fieldSims`. -/
noncomputable def fieldHonestDomains : (B.withFieldProofs R).HonestDomains (B.fieldSims R) := fun d =>
  (fieldHonestAt B.src (R d) B.accept fun _ _ _ h => h).unguard B.enforce

/-- **The forked domain proofs of the proof system**: every domain's forked circuit proof and the
reading of its oracle message (their soundness: `fieldBranchesSound`). -/
def fieldBranches : (B.withFieldProofs R).FieldBranches where
  fork d := fieldForkShapeOf B.src (R d) _ rfl
  oracle d := fieldForkOracleOf B.src (R d) _ rfl

/-- **The soundness of the forked domain proofs of the proof system** (`fieldForkFullOf`). -/
noncomputable def fieldBranchesSound : (B.fieldBranches R).Sound := fun d =>
  fieldForkFullOf B.src (R d) _ rfl

/-- **The simulators of the forked domains** (`fieldForkSimOf`).

Running time: that of `fieldForkSimOf` at each domain. This running time is argued here, not
proved in Lean. -/
def fieldForkSims : (B.fieldBranches R).ForkSims := fun d => fieldForkSimOf B.src (R d) _ rfl

/-- **The honest provers of the forked domains** (`fieldForkHonestOf`) on the domains' honest inputs
of `fieldHonestDomains`, simulated by `fieldForkSims`, at the proof system's `accept`. -/
noncomputable def fieldForkHonestDomains :
    ∀ d, (B.fieldBranches R).ForkDomainHonest d (B.fieldHonestDomains R d).In
      (B.fieldHonestDomains R d).dom (B.fieldForkSims R d) := fun d =>
  { circuit := fieldForkHonestOf B.src (R d) B.accept _ rfl
    accepts := fieldForkHonestOf_accepts B.src (R d) B.accept _ rfl
    perfect := fieldForkSimOf_perfect B.src (R d) B.accept _ rfl }

variable {Inp : Type} {relH : Set (ir.Valuation I × Inp)}

/-- **The honest prover of the protocol with forked domains on the generic per-field domain proofs**
at the honest prover `H` (`FieldBranches.honest` at `fieldHonestDomains` and `fieldForkHonestDomains`). -/
noncomputable abbrev fieldForkHonest (H : ir.HonestCore I relH) :
    (B.fieldBranches R).protocol.Honest ((B.fieldBranches R).simData (B.fieldForkSims R)) Inp relH :=
  (B.fieldBranches R).honest (B.fieldHonestDomains R) (B.fieldForkHonestDomains R) H

end ProofSystem

end GordieHowe.RealizedProgram
