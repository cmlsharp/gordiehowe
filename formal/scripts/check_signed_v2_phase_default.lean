import GordieHoweCerts.Applications.SignedPayment.PhasePublic
open GordieHowe.Folding.SignedPaymentPhasePublic
open GordieHowe.FieldProof
open GordieHowe
def main : IO Unit := do
  IO.eprintln "phase default: start"
  let d := outsideDefault? GoldilocksExt2 excluded
  IO.eprintln s!"phase default: {d.isSome}"
