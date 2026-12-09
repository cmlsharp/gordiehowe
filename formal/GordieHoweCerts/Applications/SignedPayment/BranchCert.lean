-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireBranches
public import GordieHoweCerts.Generated.SignedV2Seed41.Plan
import all GordieHoweCerts.Generated.SignedV2Seed41.Plan
public import GordieHowe.Language.Export

@[expose] public section

/-!
# The branch schedule agrees with the exact compiled signed-payment plan

The exported plan is data from `typed.compiled()` of the verified seed-41
benchmark. The finite shape checks below pin the hand-written wire event
schedule to its batch and single-hand GKR records.
-/

namespace GordieHowe.Folding.V2WalletWireBranchCert

open GordieHowe.Folding.V2WalletWireBranches
open GordieHowe.RealizedProgram.Export

def compiled := GordieHowe.Generated.SignedV2Seed41.Plan.plan

def gkrGroups (d : GordieHowe.RealizedProgram.Export.Domain) : List Nat :=
  match d.gkrForm with
  | .twoHand => []
  | .singleHand g =>
      match g.layers.map (·.logw) with
      | [] => []
      | first :: rest => first :: rest.map (· + 1)

def gkrPads (d : GordieHowe.RealizedProgram.Export.Domain) : Nat × Nat :=
  match d.gkrForm with
  | .twoHand => (0, 0)
  | .singleHand g => (g.padStart, g.pads)

def gkrMessages (d : GordieHowe.RealizedProgram.Export.Domain) : Nat :=
  match d.gkrForm with
  | .twoHand => 0
  | .singleHand g => g.messages

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem native_gkr_messages :
    compiled.domains.map gkrMessages = [374, 335] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Before root packing, A has 2195 ordered rows. H has 352 ordered rows;
its bit stage adds sixteen measurement rows before its 368-row root point. -/
theorem native_root_slot_counts :
    compiled.domains.map (fun d =>
      (d.firstSlots, d.rootMeasurements, d.finalRows)) =
      [(2195, 2, [2195, 3]), (352, 8, [368, 9])] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The H bit stage actually combines 336 of its 352 ordered rows. Its
remaining sixteen slots still count toward the challenge stream budget. -/
theorem native_stage_routed_counts :
    compiled.domains.map (fun d => d.packing.map (·.routedRows)) =
      [[0], [336, 0]] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- H's stage input comprises its single-hand terminal input row, three
affine predicate families, and the bit batch's claim row. The exact family
names and sizes are
read from the exported compiled domain. -/
theorem native_h_affine_rows :
    (compiled.domains[1]?.map (·.affineRows)) =
      some [("payment.id", 256), ("h2c.sample.mem.unit", 39),
        ("h2c.sample.mem.origin", 39)] := by
  decide +kernel

theorem native_h_stage_balance : 1 + 256 + 39 + 39 + 1 = 336 := by decide

/-- Every actual single-hand challenge point in native draw order. The
round point's `count` in the export is expanded into separate points. -/
def gkrPointPlan (d : GordieHowe.RealizedProgram.Export.Domain) :
    List GordieHowe.RealizedProgram.Export.ChallengePoint :=
  match d.gkrForm with
  | .twoHand => []
  | .singleHand g =>
      (g.layers.flatMap fun layer =>
        layer.points.flatMap fun point => List.replicate point.count point) ++
      [g.lastAlpha]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem native_gkr_point_counts :
    compiled.domains.map (fun d => (gkrPointPlan d).length) = [196, 176] := by
  decide +kernel

/-- Both signed branches use only sixteen-byte field draws and the native
nonzero terminal draw. This discharges `GkrPointPlan.samplePoint`'s
unsupported-kind guard for the compiled profile. -/
def supportedGkrPoint (p : ChallengePoint) : Bool :=
  p.elementBytes == 16 &&
    match p.kind with
    | .field _ => true
    | .outside excluded => excluded == [0]
    | .columns _ _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem native_gkr_points_supported :
    compiled.domains.map (fun d => (gkrPointPlan d).all supportedGkrPoint) =
      [true, true] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem native_gkr_pads :
    compiled.domains.map gkrPads = [(12592, 390), (31712, 350)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem native_stream_points :
    compiled.domains.map (fun d =>
      d.streamPoints.map (fun p => (p.name, p.rows, p.streamBytes))) =
      [[("ligero.batch", 558, 242592), ("root", 2195, 347360),
        ("ligero.alphal", 32, 208928)],
       [("ligero.batch", 1650, 312480), ("stage:1", 352, 229408),
        ("root", 368, 230432), ("frobenius", 120, 214560),
        ("ligero.alphal", 64, 210976)]] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem native_schedule :
    compiled.domains.map (fun d => (d.batches.map (·.rounds), gkrGroups d)) =
      [([12], aGkrGroups), ([18], hGkrGroups)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The exact signed profile uses the product-free commitment in both
domains. Only H has a Frobenius response, with 120 squaring relations. -/
theorem native_commitment :
    compiled.domains.map (fun d => (d.name, d.commitment)) =
      [("A", .productFree { frobenius := none }),
       ("H", .productFree { frobenius := some {
         relations := 120, stages := 1, baseDegree := 1,
         point := { name := "frobenius", kind := .field 120,
                    elementBytes := 16, streamBytes := 214560 },
         messageElements := 1, cells := 2 } })] := by
  decide +kernel

end GordieHowe.Folding.V2WalletWireBranchCert
