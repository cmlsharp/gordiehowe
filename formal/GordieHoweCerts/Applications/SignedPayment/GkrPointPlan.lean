-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireGkrTrace
public import GordieHoweCerts.Applications.SignedPayment.BranchCert
public import GordieHowe.ProofSystem.Program.Transcript.FieldReaders
public import GordieHowe.ProofSystem.FieldProof.NonzeroChallenge

@[expose] public section

namespace GordieHowe.Folding.V2WalletWireGkrTrace

open GordieHowe.QROM
open GordieHowe.SPBCS
open GordieHowe.Folding.V2WalletHash
open GordieHowe.FieldProof
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireBranchCert
open GordieHowe.Folding.V2WalletWireNativeTranscript

/-- Attach the checked compiler's challenge shape and budget to every
physical GKR point. An absent or extra point is rejected. -/
def gkrPointSpecs (packet : Packet 32) (mainAtFork : List Byte)
    (side : Domain) : Option
      (List (GordieHowe.RealizedProgram.Export.ChallengePoint × List Byte)) := do
  let points ← gkrPoints packet mainAtFork side
  let domain ← compiled.domains[if side = .A then 0 else 1]?
  let plan := gkrPointPlan domain
  if points.length = plan.length then some (plan.zip points) else none

/-- The public statement and compiled system metadata determine the native
main transcript at the domain fork; the point prefixes then come from the
same packet's physical domain section. -/
def gkrPointSpecsFromPacket (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (side : Domain) : Option
      (List (GordieHowe.RealizedProgram.Export.ChallengePoint × List Byte)) := do
  let ps ← prefixes packet statement system
  let mainAtFork ← ps.getLast?
  gkrPointSpecs packet mainAtFork side

/-- The compiler's `field n` and `outside [0]` point kinds are sampled with
the exact per-point budget and the SHA-256/cSHAKE seed of the physical proof.
Unsupported exported kinds fail closed. -/
noncomputable def samplePoint {K : Type} [Field K] (rd : CReader K)
    (nonzero : CReader (NonzeroCh K)) (seed : Fin 32 → Byte)
    (point : GordieHowe.RealizedProgram.Export.ChallengePoint)
    (prior : List Byte) : Option (List K) := do
  if point.elementBytes != 16 then none else
  let budget := point.streamBytes
  let stream := fsXof (m := budget) (SHA256.digest prior) seed
  match point.kind with
  | .field n =>
      let xs ← (Reader.pi fun _ : Fin n => rd.R budget).sampleOf stream
      some (List.ofFn xs)
  | .outside excluded =>
      if excluded != [0] then none else
      let x ← (nonzero.R budget).sampleOf stream
      some [x.val]
  | .columns _ _ => none

/-- Every sampled challenge comes from one checked compiled point paired to
one native physical prefix. -/
noncomputable def gkrChallenges {K : Type} [Field K] (rd : CReader K)
    (nonzero : CReader (NonzeroCh K)) (packet : Packet 32)
    (mainAtFork : List Byte) (side : Domain) : Option (List (List K)) := do
  let specs ← gkrPointSpecs packet mainAtFork side
  specs.mapM fun (point, prior) => samplePoint rd nonzero packet.seed point prior

/-- Signed-wallet GKR draws at the native branch point, reconstructed from
the original packet and public statement without a supplied transcript. -/
noncomputable def gkrChallengesFromPacket {K : Type} [Field K] (rd : CReader K)
    (nonzero : CReader (NonzeroCh K)) (packet : Packet 32)
    (statement : ByteArray) (system : SystemMeta) (side : Domain) :
    Option (List (List K)) := do
  let specs ← gkrPointSpecsFromPacket packet statement system side
  specs.mapM fun (point, prior) => samplePoint rd nonzero packet.seed point prior

end GordieHowe.Folding.V2WalletWireGkrTrace
