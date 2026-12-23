-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweCerts.Generated.MLDSA44.Emulated.V2Params.Plan
import GordieHoweCerts.Generated.MLDSA44.Native.V2Params.Plan
import GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams.Plan
import GordieHoweCerts.Generated.MLDSA44.Native.V2QParams.Plan
import GordieHoweCerts.Generated.Falcon512.Emulated.V2Params.Plan
import GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.Plan
import GordieHoweCerts.Generated.Falcon512.Native.V2Params.Plan
import GordieHoweCerts.Generated.Falcon512.Native.V2QParams.Plan
import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.Plan
import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource.Plan
import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Plan
import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.Plan
import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Plan
import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Plan
import GordieHoweCerts.Generated.Falcon512.Ring.Native.V2Params.Plan
import GordieHoweCerts.Generated.Falcon512.Ring.Native.V2QParams.Plan
import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2Params.Plan
import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.Plan
import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Plan
import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.V2Params.Plan
import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.V2QParams.Plan
import GordieHoweCerts.Generated.MDL.ECDSA.V2Params.Plan
import GordieHoweCerts.Generated.Test.Quartic.V2Params.Plan
import GordieHoweCerts.Generated.Test.QuarticGF128.V2Params.Plan
import GordieHoweCerts.Generated.Test.QuarticGF128Free.V2Params.Plan
import GordieHoweNative.Language.ExportChecks

/-!
# The reader's checks pass on every generated V2 plan

Each generated V2 plan passes `Plan.formatValidB` (with `Plan.modeledB`), so a change of the
exporter or of the reader that breaks the other fails this module. Every linear terminal of the
generated plans is of degree 2 (`linearDegreeTwoB`), where `Batch.linearValidB` at every degree `D`
states what it states at degree 2, so their `formatValidB` results do not depend on the reader's
other degrees. The fixtures `Test.Quartic.V2Params` (over Goldilocks²),
`Test.QuarticGF128.V2Params` (over `GF(2¹²⁸)`) and `Test.QuarticGF128Free.V2Params` (over
`GF(2¹²⁸)`, product-free without a squaring-chain stage, so without the Frobenius response), each
a batch of degree 4 (`tests/gordiehowe_degree_d_export_test.cc`), pass at degree 4, and in each
two edits of its terminal are refused: `p_top` placed one cell after `p_D` (the degree-2 place)
and the terminal's degree 2 against the batch's 4. The checks are syntactic conditions of the
reader; no theorem reads them.
-/

namespace GordieHoweTest.PlanReader

open GordieHowe.RealizedProgram.Export

#guard GordieHowe.Generated.MLDSA44.Emulated.V2Params.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Native.V2Params.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Emulated.V2QParams.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Native.V2QParams.Plan.plan.formatValidB
#guard GordieHowe.Generated.Falcon512.Emulated.V2Params.Plan.plan.formatValidB
#guard GordieHowe.Generated.Falcon512.Emulated.V2QParams.Plan.plan.formatValidB
#guard GordieHowe.Generated.Falcon512.Native.V2Params.Plan.plan.formatValidB
#guard GordieHowe.Generated.Falcon512.Native.V2QParams.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Plan.plan.formatValidB
#guard GordieHowe.Generated.Falcon512.Ring.Native.V2Params.Plan.plan.formatValidB
#guard GordieHowe.Generated.Falcon512.Ring.Native.V2QParams.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Ring.Native.V2Params.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Ring.Native.V2QParams.Plan.plan.formatValidB
#guard GordieHowe.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Plan.plan.formatValidB
#guard GordieHowe.Generated.Falcon512.Ring.Carrier.V2Params.Plan.plan.formatValidB
#guard GordieHowe.Generated.Falcon512.Ring.Carrier.V2QParams.Plan.plan.formatValidB
#guard GordieHowe.Generated.MDL.ECDSA.V2Params.Plan.plan.formatValidB

/-- **Every linear terminal of the plan is of degree 2.** -/
def linearDegreeTwoB (P : Plan) : Bool :=
  P.domains.all fun d => d.batches.all fun b =>
    match b.terminal with
    | .linear t => t.degree == 2
    | .products => true

#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Emulated.V2Params.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Native.V2Params.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Emulated.V2QParams.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Native.V2QParams.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.Falcon512.Emulated.V2Params.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.Falcon512.Emulated.V2QParams.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.Falcon512.Native.V2Params.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.Falcon512.Native.V2QParams.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.Falcon512.Ring.Native.V2Params.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.Falcon512.Ring.Native.V2QParams.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Ring.Native.V2Params.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Ring.Native.V2QParams.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.Falcon512.Ring.Carrier.V2Params.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.Falcon512.Ring.Carrier.V2QParams.Plan.plan
#guard linearDegreeTwoB GordieHowe.Generated.MDL.ECDSA.V2Params.Plan.plan

/-- The degree-4 fixtures' plans: over Goldilocks² and over `GF(2¹²⁸)`. -/
abbrev quartic : Plan := GordieHowe.Generated.Test.Quartic.V2Params.Plan.plan
abbrev quarticGF128 : Plan := GordieHowe.Generated.Test.QuarticGF128.V2Params.Plan.plan
/-- The degree-4 fixture over `GF(2¹²⁸)` under the product-free commitment without bit cells: no
squaring-chain stage, so no Frobenius response. -/
abbrev quarticGF128Free : Plan := GordieHowe.Generated.Test.QuarticGF128Free.V2Params.Plan.plan

/-- **`P` with `f` applied to every linear terminal.** -/
def tamperLinear (P : Plan) (f : LinearTerminal → LinearTerminal) : Plan :=
  { P with domains := P.domains.map fun d => { d with batches := d.batches.map fun b =>
    match b.terminal with
    | .linear t => { b with terminal := .linear (f t) }
    | .products => b } }

/-- **The plan has a batch of degree 4 under the linear terminal of degree 4.** -/
def linearDegreeFourB (P : Plan) : Bool :=
  P.domains.any fun d => d.batches.any fun b =>
    b.degree == 4 && match b.terminal with
      | .linear t => t.degree == 4
      | .products => false

#guard linearDegreeFourB quartic
#guard quartic.formatValidB
#guard !(tamperLinear quartic fun t => { t with pTop := t.pD + 1 }).formatValidB
#guard !(tamperLinear quartic fun t => { t with degree := 2 }).formatValidB

#guard linearDegreeFourB quarticGF128
#guard quarticGF128.formatValidB
#guard !(tamperLinear quarticGF128 fun t => { t with pTop := t.pD + 1 }).formatValidB
#guard !(tamperLinear quarticGF128 fun t => { t with degree := 2 }).formatValidB

#guard linearDegreeFourB quarticGF128Free
#guard quarticGF128Free.formatValidB
#guard !(tamperLinear quarticGF128Free fun t => { t with pTop := t.pD + 1 }).formatValidB
#guard !(tamperLinear quarticGF128Free fun t => { t with degree := 2 }).formatValidB
#guard quarticGF128Free.domains.all fun d => d.commitment == .productFree { frobenius := none }

end GordieHoweTest.PlanReader
