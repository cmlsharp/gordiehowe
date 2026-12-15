-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Program
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Params
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Structure
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Cert
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Derivs
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Honest.Nodes
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.GKR.H
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.GKR.A
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.GKR.HLink
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.FieldTable
public import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Data
public import GordieHowe.Language.ProgramCheck
public import GordieHowe.Language.Realizations.Circuit.LoadNative
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Program
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Params
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Structure
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Cert
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Derivs
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Honest.Nodes
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.GKR.H
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.GKR.A
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.GKR.HLink
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.FieldTable
meta import GordieHoweCerts.Generated.Test.LinkExact.V2Params.Data
meta import GordieHowe.Language.ProgramCheck
meta import GordieHowe.Language.Realizations.Circuit.LoadNative
public import GordieHoweTest.LinkTamperedEdits
meta import GordieHoweTest.LinkTamperedEdits

/-!
# Tampered exports of the small exact link refused

Each test edits one field of the exported small exact linked system
(`GordieHoweCerts/Generated/Test/LinkExact/V2Params`, whose program passes its check, its
`GordieHoweCheck` module) and checks natively (`gh_native_check`, as the fixture's own check)
that the program check (`ProgramData.programOkB`, figures absent) refuses it, and that the part
named refuses it. The edits locate their fields by structure (the link's predicate, its circuit,
the circuit holding `X_A`), not by index:

- a `.linked` block over a committed value (the field checks);
- the link tree record's shared-bits block (`X_H`) shifted by one block (the GKR part);
- the link circuit's constant of the first quotient coefficient `Q^(2^0) − 1` changed (the GKR
  part);
- `X_A` read by an affine row: a predicate reading it placed `.affine` (the link check, in
  `wellFormedB`);
- a `link` derivation step cited for a predicate that is no link (the derivations).
-/

namespace GordieHoweTest.LinkTampered

open GordieHowe RealizedProgram GordieHowe.Generated.Test.LinkExact.V2Params

/-- The edits locate their fields: each finds what it edits. -/
theorem located : (xa != [] && linkedCircuit != site.2.2.circuit &&
    (List.range ir.predicates.length).contains affineReader &&
    ((List.range constBound).any fun i =>
      ((data.circuits.find? (·.c == site.2.2.circuit)).map fun cd =>
        cd.consts.code i == quotCoef cd).getD false)) = true := by
  delta data
  gh_native_check

/-- **A `.linked` block over a committed value: refused** (the field checks). -/
theorem linkedOverCommitted_refused :
    (!linkedOverCommitted.programOkB false && !linkedOverCommitted.fieldsB) = true := by
  delta linkedOverCommitted sharedShifted quotCoefChanged readByAffine linkStepElsewhere
    withProgram withCert data
  gh_native_check

/-- **The link tree record's `X_H` block shifted by one: refused** (the GKR part). -/
theorem sharedShifted_refused :
    (!sharedShifted.programOkB false && !sharedShifted.gkrPartB) = true := by
  delta linkedOverCommitted sharedShifted quotCoefChanged readByAffine linkStepElsewhere
    withProgram withCert data
  gh_native_check

/-- **A quotient coefficient changed in the link circuit's constants: refused** (the GKR part). -/
theorem quotCoefChanged_refused :
    (!quotCoefChanged.programOkB false && !quotCoefChanged.gkrPartB) = true := by
  delta linkedOverCommitted sharedShifted quotCoefChanged readByAffine linkStepElsewhere
    withProgram withCert data
  gh_native_check

/-- **`X_A` read by an affine row: refused** (the link check, in `wellFormedB`). -/
theorem readByAffine_refused :
    (!readByAffine.programOkB false && !readByAffine.wellFormedB) = true := by
  delta linkedOverCommitted sharedShifted quotCoefChanged readByAffine linkStepElsewhere
    withProgram withCert data
  gh_native_check

/-- **A `link` step for a predicate that is no link: refused** (the derivations). -/
theorem linkStepElsewhere_refused :
    (!linkStepElsewhere.programOkB false && !linkStepElsewhere.derivsB) = true := by
  delta linkedOverCommitted sharedShifted quotCoefChanged readByAffine linkStepElsewhere
    withProgram withCert data
  gh_native_check

end GordieHoweTest.LinkTampered
