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
import GordieHoweNative.Language.ExportChecks

/-!
# The reader's checks pass on every generated V2 plan

Each generated V2 plan passes `Plan.formatValidB` (with `Plan.modeledB`), so a change of the
exporter or of the reader that breaks the other fails this module. The checks are syntactic
conditions of the reader; no theorem reads them.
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

end GordieHoweTest.PlanReader
