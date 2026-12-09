-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0
module

public import GordieHowe.ProofSystem.Folding.AggregationContext
meta import GordieHowe.ProofSystem.Folding.AggregationContext

@[expose] public section

/-! Two consecutive native challenge vectors using the actual public block
codec, two root frames, the empty salt and the intermediate write-back. -/
namespace GordieHowe.Folding.AggregationTranscriptVectors

open SPBCS QROM V2WalletHash

private def block : AggregationContext.Block 2 where
  version := .v2
  walletPin := fun _ => 0
  outerPin := fun _ => 0
  capacity := 32
  statements := ![⟨[0xaa],by decide⟩,⟨[0xbb],by decide⟩]
  identities := none
  oddRoot := fun i => ⟨i.val,by omega⟩
  binaryRoot := fun i => ⟨31-i.val,by omega⟩

private def initialBytes := AggregationContext.prefixBytes block ++ [0] ++
  (Codec.bstr 32).ser block.oddRoot ++ (Codec.bstr 32).ser block.binaryRoot

private def point (bytes : List Byte) : Digest 32 :=
  fsXof (m := 32) (SHA256.digest bytes) (Fin.elim0 : FiatShamirSalt 0)

private def first : List Byte := [0xc9,0x9d,0xa3,0x28,0xc6,0x6e,0xbb,0xc9,0x41,0xa4,0x7d,0x03,
  0xf9,0x6b,0x37,0x11,0xc0,0x85,0xcb,0x9b,0x3d,0xcb,0xc8,0xb1,
  0x54,0x2c,0xff,0x4a,0xcb,0xc1,0x4b,0x31]
private def second : List Byte := [0x00,0x8d,0x60,0x1c,0x80,0xd1,0x45,0x3c,0x19,0xd1,0xae,0x93,
  0xa9,0x5f,0x21,0x0c,0xe5,0xaf,0xb0,0x2b,0x69,0xa1,0x74,0x15,
  0xfd,0xc9,0xe4,0x86,0x1f,0x44,0x8f,0x4d]

#guard List.ofFn (point initialBytes) == first
#guard List.ofFn (point (initialBytes ++ (Enc.tagAbsorb :: Enc.le64 32 ++ List.ofFn (point initialBytes)) ++
  (Codec.bstr 2).ser ![0xde,0xad])) == second

end GordieHowe.Folding.AggregationTranscriptVectors
