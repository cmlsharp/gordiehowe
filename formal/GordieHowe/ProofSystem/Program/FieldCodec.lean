-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.Semantics
public import GordieHowe.SPBCS.Format.Codec
public import GordieHowe.ProofSystem.FieldProof.PartCodec
public import GordieHowe.ProofSystem.FieldProof.OutsideReader
public import GordieHowe.ProofSystem.PolyTest.EvalLayout

@[expose] public section

/-!
# GordieHowe: the codecs of a field

The codecs of a field (`GordieHowe.RealizedProgram.FieldCodec`): its byte codec, its challenge
reader, which grants no stream bytes and serves the nonzero elements. From them: the field's
challenge readers (`FieldCodec.readers`, which grant nothing, `FieldCodec.readers_ungranted`) and
the reader of the evaluation test's first round at any evaluation numbers
(`FieldCodec.firstRound`).
-/

namespace GordieHowe.RealizedProgram

open GordieHowe.SPBCS

/-- **The codecs of a field**: its byte codec, its challenge reader, which grants no stream bytes,
and the load condition under which the reader serves the nonzero elements
(`FieldProof.nonzeroReader`). -/
structure FieldCodec (F : FieldInterp) where
  /-- The bytes of a field element. -/
  fb : ℕ
  /-- The byte codec. -/
  FB : SPBCS.Codec.FieldBytes F.K fb
  /-- The challenge reader. -/
  rd : CReader F.K
  /-- The challenge reader grants no stream bytes. -/
  grant_eq : rd.grant = 0
  /-- The challenge reader serves the nonzero elements. -/
  nonzero : FieldProof.OutsideLoadOk rd [0]

namespace FieldCodec

variable {F : FieldInterp} (c : FieldCodec F)

/-- **The challenge readers of a field**: its reader, and the reader of its nonzero elements
(`FieldProof.nonzeroReader`). -/
def readers : FieldProof.FieldReaders F.K :=
  ⟨c.rd, FieldProof.nonzeroReader c.rd c.nonzero⟩

/-- **A field's readers grant nothing**: its challenge reader grants nothing
(`FieldCodec.grant_eq`). -/
theorem readers_ungranted : c.readers.Ungranted :=
  ⟨c.grant_eq, (FieldProof.nonzeroReader_grant c.rd c.nonzero).trans c.grant_eq⟩

/-- **A field's challenge reader serves the first round of any evaluation numbers**: it serves the
nonzero elements (`FieldCodec.nonzero`, `PolyTest.Eval.firstReady_of_nonzero`). -/
theorem firstReady (n : EvalNums) : PolyTest.Eval.FirstReady F.K c.rd n.first :=
  PolyTest.Eval.firstReady_of_nonzero F.K c.nonzero n

/-- **The reader of the evaluation test's first round** at the numbers `n`: the field's challenge
reader at the round (`PolyTest.Eval.firstRoundOf`), which it serves (`firstReady`) and which
grants nothing (`grant_eq`). -/
def firstRound (n : EvalNums) :
    PolyTest.Eval.FirstRound F.K (PolyTest.Eval.FirstChallenge F.K n.first) :=
  PolyTest.Eval.firstRoundOf F.K c.rd c.grant_eq n.first (c.firstReady n)

end FieldCodec

end GordieHowe.RealizedProgram
