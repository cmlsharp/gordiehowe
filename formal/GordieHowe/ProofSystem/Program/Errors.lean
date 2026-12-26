-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.Definition

@[expose] public section

/-!
# GordieHowe: the round errors of a program's proof system

The errors of the soundness IOP (`GordieHowe.RealizedProgram.ProofSystem.soundIOP`) are `GordieHowe.RealizedProgram.ProofSystem.roundError`
(`GordieHowe.RealizedProgram.ProofSystem.error_soundIOP`), by round:

* **a phase's challenge round**: the sum over the phase's challenges of `Π_P₀`'s round error at the
  challenge (`GordieHowe.RealizedProgram.chalError`: `0` at a realization challenge, which is no
  round of `Π_P₀`) and the realization step's error at it (`GordieHowe.RealizedProgram.realError`:
  per group at a table's `α`, LogUp's `(N_g + T − 1)/(|F| − tmax)`; per MAC keyed by the challenge,
  `chunks/(|F| − tmax)`); the per-phase error is `GordieHowe.RealizedProgram.phaseError`, and the
  lowering's events have probability at most it
  (`GordieHowe.RealizedProgram.ProofSystem.eventBound_lowering`, through
  `GordieHowe.RealizedProgram.sum_chalPhase_eq`: the challenge rounds of `Π_P₀` of phase `k + 1` are
  the source challenges of the phase);
* **a domain's commit round**: the domain proof's commit-phase
  error;
* **a domain proof's round**: the domain proof's error (its masked row reduction's,
  then its commit-and-prove system's).

The soundness data of the soundness IOP (`GordieHowe.RealizedProgram.ProofSystem.soundIOPSound`) and its state function
(`GordieHowe.RealizedProgram.ProofSystem.stateFn`, not required to be efficient) are defined here.
-/

namespace GordieHowe.RealizedProgram

open Export ProofSystem.PhaseLayout IOP IOP.ProtocolSpec
open scoped NNReal

section

variable (ir : RealizedProgram) (I : Interp)

/-! ## The per-phase errors -/

/-- **The error of phase `k + 1`**: the sum over its challenges of `Π_P₀`'s round error at the
challenge and the realization step's error at it. -/
noncomputable def phaseError (ε : (ir.sourceSpec I).ChallengeIdx → ℝ≥0) (k : Fin ir.phases) : ℝ≥0 :=
  ∑ jj : ir.ChalAt k, (ir.chalError I ε jj.1 + ir.realError I jj.1)

end

namespace ProofSystem

variable {P : ProofParams} {ir : RealizedProgram} {I : Interp} (B : ir.ProofSystem P I)
  {W : Type} {rel : Set (ir.Valuation I × W)} {proj : ir.Valuation I → ir.Assignment I → W}
  {S : KnowledgeStateFunction (ir.sourceVerifier I)} {ε : (ir.sourceSpec I).ChallengeIdx → ℝ≥0}

/-- **The events of the soundness theorem's lowering have the phases' errors** (`phaseError`):
`Π_P₀`'s events at a phase have probability at most the sum of its challenge rounds' errors
(`hS.phase`, `eventBound_loweringOfRbr`, `sum_chalPhase_eq`), the realization step's the sum of its
challenges' `realError` (`eventBound_realizeSource`), the cells lowering none; errors add along the
composite (`Lowering.eventBound_comp`). -/
theorem eventBound_lowering (hS : ir.SourceSound I rel proj S ε) :
    (B.lowering hS.rbr).EventBound (ir.phaseError I ε) := by
  have hc := Lowering.eventBound_comp
    (Lowering.eventBound_comp (B.eventBound_rbrRanged hS.rbr
        (ir.eventBound_loweringOfRbr I B.source proj S hS.phase hS.rbr))
      B.eventBound_realizeSource)
    (B.eventBound_cellsLowering)
  rw [B.lowering_eq hS.rbr]
  intro k x b r
  refine (hc k x b r).trans (le_of_eq ?_)
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, phaseError, Finset.sum_add_distrib,
    sum_chalPhase_eq]

/-- **The events of the soundness lowering at `hS` have the phases' errors** (`eventBound_lowering`). -/
theorem eventBound_soundLowering (hS : ir.SourceSound I rel proj S ε) :
    (B.soundLowering hS).EventBound (ir.phaseError I ε) :=
  B.eventBound_lowering hS

/-- **The soundness of the soundness IOP**: the domain proofs' soundness `BS`, and the phases' errors
at their challenge rounds (`eventBound_soundLowering`). -/
noncomputable def soundIOPSound (BS : B.Sound) (hS : ir.SourceSound I rel proj S ε) :
    (B.soundIOP hS).Sound where
  circuitSound := BS
  appε := (ir.layout I).error (ir.phaseError I ε)
  appBound := Phased.eventBound_toAppPhase _
    (Lowering.eventBound_toPhased (Lowering.eventBound_check (B.eventBound_soundLowering hS)))

/-- **The state function of the proof system**: the soundness IOP's (`MultiCircuitIOP.stateFn`), on the
protocol's verifier (`verifier_eq`). It reads `S` through the lowering's events. Not required to be
efficient. -/
noncomputable def stateFn [Inhabited W] (BS : B.Sound) (hS : ir.SourceSound I rel proj S ε) :
    KnowledgeStateFunction B.verifier :=
  (B.soundIOP hS).stateFn (B.soundIOPSound BS hS)

/-! ## The round errors -/

/-- **The round errors of the proof system** at the domain proofs' soundness `BS` and `Π_P₀`'s round
errors `ε`: every domain proof's
commit-phase errors at its commit rounds, the phases' errors (`phaseError`) at their challenge
rounds, then every domain proof's errors. -/
noncomputable def roundError (BS : B.Sound) (ε : (ir.sourceSpec I).ChallengeIdx → ℝ≥0) :
    B.spec.ChallengeIdx → ℝ≥0 :=
  B.protocol.app.fullError (fun d => (BS d).toShape) ((ir.layout I).error (ir.phaseError I ε))

/-- **The round errors of the soundness IOP are the proof system's.** -/
theorem error_soundIOP (BS : B.Sound) (hS : ir.SourceSound I rel proj S ε) :
    (B.soundIOP hS).error (B.soundIOPSound BS hS) = B.roundError BS ε :=
  rfl

end ProofSystem

end GordieHowe.RealizedProgram
