-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.RealizedProgram
public import GordieHoweNative.Language.Export
public import GordieHoweNative.Language.ProofParams

@[expose] public section

/-!
# The forms of a domain's proof

The forms of a domain's proof (`DomainForms`) are:
- the GKR form of its circuits (`GkrForm`);
- the commitment form of its packing stages (`StageCommitment`);
- whether its packing has a squaring-chain stage;
- the terminal of the covered batch of each program batch (`BatchTerminal`);
- the kind of its opening test (`OpeningKind`).

`RealizedProgram.domainForms` reads them from the program (the domain's declaration and each
batch's terminal, at a domain and at batches in range) and, for the squaring-chain stage, from the
parameters' packing edges of the domain. The program layer reads forms that fit the
domain's batches (`FitForms`).
-/

namespace GordieHowe.RealizedProgram

/-- **The forms of a domain's proof** for a program of `nb` batches: the GKR form of its circuits,
the commitment form of its packing stages, whether its packing has a squaring-chain stage, the
terminal of the covered batch of each program batch, and the kind of its opening test. -/
structure DomainForms (nb : Nat) where
  /-- The GKR form of the circuits. -/
  gkr : GkrForm
  /-- The commitment form of the packing stages. -/
  commitment : StageCommitment
  /-- The packing has a squaring-chain stage. -/
  chain : Bool
  /-- The terminal of the covered batch of each program batch. -/
  batch : Fin nb → BatchTerminal
  /-- The kind of the opening test. -/
  opening : OpeningKind

/-- **Forms of domain `d`'s proof that fit its batches**: forms (`DomainForms`) under which every
batch of domain `d` fits the terminal the forms name for it (`BatchTerminal.Fits` at the batch's
degree). The program layer is stated at such forms; a covered batch's terminal is the one the
forms name, with its fit (`FitForms.fits`). -/
structure FitForms (ir : RealizedProgram) (d : Nat) extends DomainForms ir.batches.length where
  /-- Every batch of domain `d` fits the terminal the forms name for it. -/
  fit : ∀ b : Fin ir.batches.length, (ir.batch b).domain = d →
    (batch b).Fits (ir.batch b).degree

/-- **The forms of domain `d`'s proof**: the program's, read from the declaration of domain `d`
and from each batch, with `chain` whether the packing has a squaring-chain stage. -/
def domainForms (ir : RealizedProgram) (d : Nat) (hd : d < ir.domains.length) (chain : Bool) :
    DomainForms ir.batches.length where
  gkr := ir.domains[d].gkr
  commitment := ir.domains[d].commitment
  chain := chain
  batch b := ir.batches[b.1].terminal
  opening := ir.domains[d].opening

end GordieHowe.RealizedProgram
