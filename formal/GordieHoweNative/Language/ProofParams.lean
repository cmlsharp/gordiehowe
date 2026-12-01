-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.EvalNums
public import GordieHoweNative.Language.Export
public import GordieHoweNative.Language.FirstRound
public import GordieHoweNative.Language.RealizedProgram

/-!
# GordieHowe: the parameters of a proof

`ProofParams`: the hash, the opaque-function set, and per program domain the packing tree's edges
and the opening test's parameters. A program's proof system is indexed by its parameters.
-/

@[expose] public section

namespace GordieHowe

open RealizedProgram

/-- **The opaque-function sets**: the meaning of a program's opaque public values, named by the
plan. -/
inductive OpaqueKey where
  /-- Every opaque value takes no argument: the function is `0`. -/
  | none
  /-- `mac.target_bits` (`RealizedProgram.targetBitsFn`). -/
  | targetBits
  /-- Falcon's opaque functions (`RealizedProgram.falconOps`). -/
  | falcon
  /-- mDL's opaque functions (`RealizedProgram.mdocOps`). -/
  | mdoc
  deriving DecidableEq, Repr, Inhabited

/-- **The keys of the library's Ligero tableaus** (`TableauKey.cert`,
`GordieHowe/Applications/FieldInterps/Registry.lean`). -/
inductive TableauKey where
  | gf128K265R2 | gf128K282R2 | gf128K300R2 | gf256K339R2 | fq20K271 | falconNativeROMA
  | falconRingNativeROMA | gold2K512R2 | gold4K512 | gold4K512R2 | gold4K1024
  deriving DecidableEq, Repr

/-- **A tableau's numbers with a weighted Johnson line certificate**: the Ligero numbers
(`Ligero.Relative.Shape`: rate, opened columns, encoded block length, low-degree-test repetitions,
privacy positions), the agreement threshold, the exceptional count, and the Johnson certificate
`(m, B, H)` (`IsJohnsonWeightedCertificate`). The masking is the mask test. -/
structure JohnsonDesc where
  rate : Nat
  nreq : Nat
  blockEnc : Nat
  nrep : Nat
  r : Nat
  agree : Nat
  exceptions : Nat
  m : Nat
  B : Nat
  H : Nat
  deriving DecidableEq, Repr, Inhabited

/-- **One edge of a domain's packing tree**: the child node (a subfield's name, or `bit`), the
parent node, the mode, the relative degree `[parent : child]` and the child node's degree over the
prime field. -/
structure PackingEdge where
  /-- The child node. -/
  child : String
  /-- The parent node. -/
  parent : String
  /-- The mode. -/
  mode : Export.PackingMode
  /-- The relative degree `[parent : child]`. -/
  degree : Nat
  /-- The child node's degree over the prime field. -/
  childDegree : Nat
  deriving Repr, DecidableEq, Inhabited

/-- **The opening test's parameters of a domain**: the key of a library Ligero tableau, the
numbers of a Ligero tableau with a Johnson line certificate, or the evaluation test's numbers. -/
inductive OpeningParams where
  /-- The library's Ligero tableau `k`. -/
  | library (k : TableauKey)
  /-- A Ligero tableau with a Johnson line certificate. -/
  | johnson (j : JohnsonDesc)
  /-- The evaluation test at the numbers `n`. -/
  | eval (n : EvalNums)
  deriving Repr, DecidableEq

/-- **The kind of opening test the parameters are for.** -/
def OpeningParams.kind : OpeningParams → OpeningKind
  | .library _ => .ligero
  | .johnson _ => .ligero
  | .eval _ => .eval

/-- **The parameters of a domain's proof**: the packing tree's edges and the opening test's
parameters. -/
structure DomainParams where
  /-- The packing tree's edges. -/
  packing : List PackingEdge
  /-- The opening test's parameters. -/
  opening : OpeningParams
  deriving Repr, DecidableEq

/-- **The parameters of a proof**: the hash, the opaque-function set, and one entry per domain of
the program, in the program's order. -/
structure ProofParams where
  /-- The hash's name. -/
  hash : String
  /-- The opaque-function set. -/
  opaqueSet : OpaqueKey
  /-- One entry per program domain. -/
  domains : List DomainParams
  deriving Repr, DecidableEq, Inhabited

end GordieHowe
