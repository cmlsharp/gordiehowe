-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAInputReplay

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAStateRefine

open AggregateNativeSHAWordRefine AggregateNativeSHARoundRefine
  AggregateNativeSHAExpansionRefine

def stateBV (s : V2WalletHash.SHA256.State) : Array (BitVec 32) :=
  #[s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec,
    s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec]

theorem roundBV_eq_reference (s : V2WalletHash.SHA256.State) (word k : UInt32) :
    roundBV s.a.toBitVec s.b.toBitVec s.c.toBitVec s.d.toBitVec
      s.e.toBitVec s.f.toBitVec s.g.toBitVec s.h.toBitVec
      word.toBitVec k.toBitVec =
      stateBV (V2WalletHash.SHA256.round s word k) := by
  simp [roundBV, stateBV, V2WalletHash.SHA256.round,
    V2WalletHash.SHA256.rotate, chooseBV, majorityBV,
    BitVec.add_assoc, BitVec.rotateRight_def]

theorem smallSigma0_eq_reference (x : UInt32) :
    smallSigma0 x.toBitVec =
      ((V2WalletHash.SHA256.rotate x 7 ^^^
        V2WalletHash.SHA256.rotate x 18) ^^^ (x >>> 3)).toBitVec := by
  simp [smallSigma0, V2WalletHash.SHA256.rotate, BitVec.rotateRight_def]

theorem smallSigma1_eq_reference (x : UInt32) :
    smallSigma1 x.toBitVec =
      ((V2WalletHash.SHA256.rotate x 17 ^^^
        V2WalletHash.SHA256.rotate x 19) ^^^ (x >>> 10)).toBitVec := by
  simp [smallSigma1, V2WalletHash.SHA256.rotate, BitVec.rotateRight_def]

theorem stepBV_eq_reference (s : V2WalletHash.SHA256.State) (word k : UInt32) :
    stepBV (stateBV s) word.toBitVec k.toBitVec =
      stateBV (V2WalletHash.SHA256.round s word k) := by
  simpa [stepBV, stateBV] using roundBV_eq_reference s word k

end GordieHowe.Folding.AggregateNativeSHAStateRefine
