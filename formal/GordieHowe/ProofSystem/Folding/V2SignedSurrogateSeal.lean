-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedSurrogate
public import GordieHowe.ProofSystem.Folding.V2SignedOpeningPair

@[expose] public section

/-! The native final seal reads the same pre-E transcript and responses as
the surrogate verifier. Leaf nonces, sent columns, and Merkle siblings do not
enter `branchInput`; their authentication is handled by the mixed leaves. -/

namespace GordieHowe.Folding.V2SignedSurrogateSeal

open GordieHowe.Folding

abbrev Byte := GordieHowe.QROM.Byte

theorem branchInput_eq_of_front {K : Type} [Field K]
    {fb g l κ n : ℕ} {L : V2WalletWire.Layout}
    (FB : GordieHowe.SPBCS.Codec.FieldBytes K fb)
    (st st' : V2OpeningReplay.State K L g l κ n 32)
    (I I' : V2OpeningReplay.Input K L g l κ n 32)
    (hI : st.inputs = some I) (hI' : st'.inputs = some I')
    (hpre : I.challenges.beforeE = I'.challenges.beforeE)
    (hresponse : I.packet.responses = I'.packet.responses) :
    V2SignedOpeningPair.branchInput FB st =
      V2SignedOpeningPair.branchInput FB st' := by
  simp [V2SignedOpeningPair.branchInput, hI, hI', hpre, hresponse]

/-- A successful native two-domain seal check survives replacing selected
H leaf material with public placeholders. The exact A/H branch inputs and
the original 32 seal bytes are explicit obligations. -/
theorem joint_eq_of_front
    (sys : V2WalletWireNativeTranscript.SystemMeta)
    (statement proof proof' : ByteArray)
    (p q : V2WalletWireSystem.Packet 32)
    (a a' : Option V2SignedOpeningPair.AState)
    (h h' : Option V2SignedOpeningPair.HState)
    (hp : V2WalletWireSigned.readNativeSignedProof proof = some p)
    (hq : V2WalletWireSigned.readNativeSignedProof proof' = some q)
    (hprefix : V2WalletWireNativeTranscript.prefixes p statement sys =
      V2WalletWireNativeTranscript.prefixes q statement sys)
    (hseal : p.sealBytes = q.sealBytes)
    (ha : (a >>= V2SignedOpeningPair.branchInput
      GordieHowe.SPBCS.Codec.FieldBytes.goldilocksExt2) =
      (a' >>= V2SignedOpeningPair.branchInput
        GordieHowe.SPBCS.Codec.FieldBytes.goldilocksExt2))
    (hh : (h >>= V2SignedOpeningPair.branchInput
      GordieHowe.SPBCS.Codec.FieldBytes.gf2_128) =
      (h' >>= V2SignedOpeningPair.branchInput
        GordieHowe.SPBCS.Codec.FieldBytes.gf2_128)) :
    V2SignedOpeningPair.joint sys ((), statement, proof) a h =
      V2SignedOpeningPair.joint sys ((), statement, proof') a' h' := by
  simp [V2SignedOpeningPair.joint, hp, hq, hprefix, hseal, ha, hh]

theorem joint_accepts_original_of_surrogate
    (sys : V2WalletWireNativeTranscript.SystemMeta)
    (statement proof proof' : ByteArray)
    (p q : V2WalletWireSystem.Packet 32)
    (a a' : Option V2SignedOpeningPair.AState)
    (h h' : Option V2SignedOpeningPair.HState)
    (hp : V2WalletWireSigned.readNativeSignedProof proof = some p)
    (hq : V2WalletWireSigned.readNativeSignedProof proof' = some q)
    (hprefix : V2WalletWireNativeTranscript.prefixes p statement sys =
      V2WalletWireNativeTranscript.prefixes q statement sys)
    (hseal : p.sealBytes = q.sealBytes)
    (ha : (a >>= V2SignedOpeningPair.branchInput
      GordieHowe.SPBCS.Codec.FieldBytes.goldilocksExt2) =
      (a' >>= V2SignedOpeningPair.branchInput
        GordieHowe.SPBCS.Codec.FieldBytes.goldilocksExt2))
    (hh : (h >>= V2SignedOpeningPair.branchInput
      GordieHowe.SPBCS.Codec.FieldBytes.gf2_128) =
      (h' >>= V2SignedOpeningPair.branchInput
        GordieHowe.SPBCS.Codec.FieldBytes.gf2_128))
    (haccept : V2SignedOpeningPair.joint sys
      ((), statement, proof') a' h' = true) :
    V2SignedOpeningPair.joint sys ((), statement, proof) a h = true := by
  rw [joint_eq_of_front sys statement proof proof' p q a a' h h'
    hp hq hprefix hseal ha hh]
  exact haccept

end GordieHowe.Folding.V2SignedSurrogateSeal
