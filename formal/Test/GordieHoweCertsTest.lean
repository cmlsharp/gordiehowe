-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweTest.GKRRelUnit
import GordieHoweTest.StructureRecords
import GordieHoweTest.ProgramDataTypes
import GordieHoweTest.FiguresCheck
import GordieHoweTest.MacStructure
import GordieHoweTest.StructureRows
import GordieHoweTest.StructureLookups
import GordieHoweTest.StructurePlacement
import GordieHoweTest.StructurePlacementRSA
import GordieHoweTest.StructureNames
import GordieHoweTest.NamesDecide
import GordieHoweTest.ProgramCerts
import GordieHoweTest.SelectionCheck
import GordieHoweTest.PlanReader
import GordieHoweTest.LinksCheck
import GordieHoweTest.LinkTampered
import GordieHoweTest.EdgeBases

/-! The tests that read exported programs, plans or certificates (`GordieHoweCerts/Generated/`). Their
modules keep the `GordieHoweTest` names; this root collects them apart from `GordieHoweTest`, so
`lake build GordieHoweTest` checks no certificate. -/
