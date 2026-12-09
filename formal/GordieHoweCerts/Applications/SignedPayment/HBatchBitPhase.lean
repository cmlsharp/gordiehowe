-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HBatchSkip
public import GordieHoweCerts.Applications.SignedPayment.RootChild

@[expose] public section

/-!
# H batch bit-phase opening row

The bit phase folds four degree-two coordinate sumcheck rounds. This module
computes the complete 11-term pad row and the part of its target determined
by the sent messages. The remaining target term is the constant component
of `BitViewMap::word_weights`, scaled by the four round L1 factors.
-/

namespace GordieHowe.Folding.SignedPaymentHBatchBitPhase

open GordieHowe
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.SignedPaymentHViewInputs
open GordieHowe.Folding.SignedPaymentHBatchSkip
open GordieHowe.Folding.SignedPaymentRootChild

local instance : Inhabited GF2_128 := ⟨0⟩

structure Opening where
  baseTarget : GF2_128
  constantScale : GF2_128
  terms : List (Fin 325780 × GF2_128)

/-- `GF2_128::poly_evaluation_point(2)` is its GF(2^16) generator. -/
def phaseLagrange (x : GF2_128) : Fin 3 → GF2_128 :=
  let g := hBitGenerator
  ![((x - 1) * (x - g)) / g,
    (x * (x - g)) / (1 - g),
    (x * (x - 1)) / (g * (g - 1))]

/-- `coord_sumcheck_rounds` starts with the three combined terminal
claims, then folds the four two-field bit messages. Characteristic two
makes each row's negated pad term equal to its expression coefficient. -/
noncomputable def opening (packet : Packet 32) (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) : Option Opening := do
  let cap ← capturedFromPacket packet statement system
  let m ← sent packet
  let beforeCross ← cap.closePrefixes[20]?
  let crossR ← crossPoint packet beforeCross
  let u := cap.u
  let mut known : GF2_128 := 0
  let mut terms : List (Fin 325780 × GF2_128) := []
  for j in [:3] do
    known := known + u[j]! * m (Fin.ofNat 63 (52+j))
    terms := terms ++ [(Fin.ofNat 325780 (52+j), u[j]! * crossR)]
  let mut cc : GF2_128 := 1
  for i in [:4] do
    let l := phaseLagrange cap.rho[i]!
    let l0 := l ⟨0, by decide⟩
    let l1 := l ⟨1, by decide⟩
    let l2 := l ⟨2, by decide⟩
    known := l1 * known +
      (l0 - l1) * m (Fin.ofNat 63 (55+2*i)) +
      l2 * m (Fin.ofNat 63 (56+2*i))
    terms := terms.map (fun (pos, c) => (pos, l1 * c)) ++
      [(Fin.ofNat 325780 (57+2*i), l0 - l1),
       (Fin.ofNat 325780 (58+2*i), l2)]
    cc := cc * l1
  pure ⟨known, cc, terms⟩

def target (row : Opening) (viewConstant : GF2_128) : GF2_128 :=
  row.baseTarget + row.constantScale * viewConstant

end GordieHowe.Folding.SignedPaymentHBatchBitPhase
