-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivatePinDecode

@[expose] public section

/-! Kernel-reduced physical examples of the bounded source-section parser. -/

namespace GordieHowe.Folding.V2SignedPrivatePinDecodeExamples

open GordieHowe.Folding.V2SignedPrivatePinDecode

set_option maxRecDepth 4096

def oneCorner : ByteArray := ByteArray.mk #[
  1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0]

def zeroCoeff : ByteArray := ByteArray.mk (oneCorner.data.set! 40 0)
def nonzeroMap : ByteArray := ByteArray.mk (oneCorner.data.set! 96 1)
def truncated : ByteArray := oneCorner.extract 0 100

/-- One complete, nonzero source corner with one packet bit is accepted. -/
theorem oneCorner_accepts : (certify? oneCorner 16 1 1 1 1).isSome = true := by rfl

/-- The four-byte tail is required for the final maps counter. -/
theorem truncated_rejects : (certify? truncated 16 1 1 1 1).isSome = false := by rfl

/-- Native source corners must have nonzero coefficients. -/
theorem zeroCoeff_rejects : (certify? zeroCoeff 16 1 1 1 1).isSome = false := by rfl

/-- This leaf-only section has no public map rows. -/
theorem nonzeroMap_rejects : (certify? nonzeroMap 16 1 1 1 1).isSome = false := by rfl

end GordieHowe.Folding.V2SignedPrivatePinDecodeExamples
