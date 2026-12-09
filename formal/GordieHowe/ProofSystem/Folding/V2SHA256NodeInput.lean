-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256AdvanceGates

@[expose] public section

/-! The exact two-block SHA-256 input used for V2 Merkle parents. -/

namespace GordieHowe.Folding.V2SHA256NodeInput

open V2WalletHash GordieHowe.QROM

def message (left right : Digest 32) : List Byte :=
  2 :: List.ofFn left ++ List.ofFn right

theorem message_length (left right : Digest 32) :
    (message left right).length = 65 := by
  simp [message]

theorem padded_length (left right : Digest 32) :
    (SHA256.pad (message left right)).length = 128 := by
  simp [SHA256.pad, message_length]

theorem padded_blocks (left right : Digest 32) :
    (SHA256.pad (message left right)).toArray.size / 64 = 2 := by
  simp [padded_length]

theorem oracle_node_digest {kN kS cap extra : ℕ}
    (left right : Digest 32) :
    (oracle (kN := kN) (kS := kS) (cap := cap) (extra := extra)
      (.node left right)).digest = SHA256.digest (message left right) := by
  rfl

end GordieHowe.Folding.V2SHA256NodeInput
