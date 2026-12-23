-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweCerts.Generated.Test.BitNot.QROMParams.FieldTable
import GordieHoweCerts.Generated.Test.BitNotTower.QROMParams.FieldTable
import GordieHoweCerts.Generated.Test.BitNotChain2.QROMParams.FieldTable
import GordieHoweCerts.Generated.Test.BitNotChain4.QROMParams.FieldTable
import GordieHoweCerts.Generated.Test.BitNotChain8.QROMParams.FieldTable
import GordieHoweCerts.Generated.Test.BitNotByte.QROMParams.FieldTable
import GordieHoweCerts.Generated.Test.BitNotNibble.QROMParams.FieldTable
import GordieHoweNative.Language.FieldEdges

/-!
# The exported stage bases' checks refuse tampered bases

The fixtures `Test.BitNot.QROMParams` (`GF(2²⁵⁶)`, edges `1:16:s` and `16:16:m`) and
`Test.BitNotTower.QROMParams` (`GF(2²⁵⁶)`, edges `1:16:s`, `16:2:m` and `32:8:m`), the chains
`Test.BitNotChain{2,4,8}.QROMParams` (edges `1:b:s`, `b:(16/b):s` and `16:16:m`, a squaring chain
over `GF(2^b)`), and the declared subfields `Test.BitNotByte.QROMParams` (a `GF(2⁸)` pair, edges
`1:8:s`, `8:4:s` and `32:8:m`) and `Test.BitNotNibble.QROMParams` (a `GF(2⁴)` pair, edges `1:4:s`,
`4:8:s` and `32:8:m`), the smallest relations over `GF(2²⁵⁶)`
(`tests/gordiehowe_bit_not_export_test.cc`), export each packing edge's stage basis and trace-dual
basis (`PackingDesc.bases`). Their bases pass their checks (`FieldTable.edgeBasesB`), and four
edits are refused: a node's basis code changed (the bit edges' bases are the field's subfield codes,
`FieldKey.bitBasisN`), a dual code changed, the bases of two edges swapped, and an edge's entry
removed (its shape, `FieldKey.shapeB`, then fails, so the
descriptor's answer for the edge is no longer the packing facts'). The checks are the Boolean
checks the program's check module and `Pending.Small` prove; no theorem reads this module.
-/

namespace GordieHoweTest.EdgeBases

open GordieHowe GordieHowe.EdgeBasis GordieHowe.RealizedProgram.Export

/-- The default chain's field table. -/
abbrev table : FieldTable := GordieHowe.Generated.Test.BitNot.QROMParams.fieldTable
/-- The tower chain's field table. -/
abbrev tower : FieldTable := GordieHowe.Generated.Test.BitNotTower.QROMParams.fieldTable
/-- The chain through `GF(2²)`'s field table. -/
abbrev chain2 : FieldTable := GordieHowe.Generated.Test.BitNotChain2.QROMParams.fieldTable
/-- The chain through `GF(2⁴)`'s field table. -/
abbrev chain4 : FieldTable := GordieHowe.Generated.Test.BitNotChain4.QROMParams.fieldTable
/-- The chain through `GF(2⁸)`'s field table. -/
abbrev chain8 : FieldTable := GordieHowe.Generated.Test.BitNotChain8.QROMParams.fieldTable
/-- The `GF(2⁸)` pair's field table. -/
abbrev byte : FieldTable := GordieHowe.Generated.Test.BitNotByte.QROMParams.fieldTable
/-- The `GF(2⁴)` pair's field table. -/
abbrev nibble : FieldTable := GordieHowe.Generated.Test.BitNotNibble.QROMParams.fieldTable

/-- The bases of field `0`. -/
def basesOf (t : FieldTable) : EdgeBases := (t.packing.getD 0 default).bases

/-- `t` with field `0`'s bases replaced by `f` of them. -/
def withBases (t : FieldTable) (f : EdgeBases → EdgeBases) : FieldTable :=
  { t with packing := t.packing.modifyHead fun d => { d with bases := f d.bases } }

/-- Entry `i`'s dual with its first code increased by one. -/
def bumpDual (i : Nat) (B : EdgeBases) : EdgeBases :=
  B.modify i fun e => (e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.modifyHead (· + 1))

/-- Entry `i`'s basis with its first code increased by one. -/
def bumpBasis (i : Nat) (B : EdgeBases) : EdgeBases :=
  B.modify i fun e => (e.1, e.2.1, e.2.2.1, e.2.2.2.1.modifyHead (· + 1), e.2.2.2.2)

/-- Entries `i` and `j` with their bases exchanged. -/
def swapBases (i j : Nat) (B : EdgeBases) : EdgeBases :=
  let bi := (B.getD i default).2.2.2
  let bj := (B.getD j default).2.2.2
  (B.modify i fun e => (e.1, e.2.1, e.2.2.1, bj)).modify j fun e => (e.1, e.2.1, e.2.2.1, bi)

/-! ## The exported bases pass -/

#guard (basesOf table).map (fun e => (e.1, e.2.1, e.2.2.1)) ==
  [(1, 16, .squaringChain), (16, 16, .subfieldMasks)]
#guard (basesOf tower).map (fun e => (e.1, e.2.1, e.2.2.1)) ==
  [(1, 16, .squaringChain), (16, 2, .subfieldMasks), (32, 8, .subfieldMasks)]
#guard (basesOf chain2).map (fun e => (e.1, e.2.1, e.2.2.1)) ==
  [(1, 2, .squaringChain), (2, 8, .squaringChain), (16, 16, .subfieldMasks)]
#guard (basesOf chain4).map (fun e => (e.1, e.2.1, e.2.2.1)) ==
  [(1, 4, .squaringChain), (4, 4, .squaringChain), (16, 16, .subfieldMasks)]
#guard (basesOf chain8).map (fun e => (e.1, e.2.1, e.2.2.1)) ==
  [(1, 8, .squaringChain), (8, 2, .squaringChain), (16, 16, .subfieldMasks)]
#guard table.edgeBasesB
#guard tower.edgeBasesB
#guard chain2.edgeBasesB
#guard chain4.edgeBasesB
#guard chain8.edgeBasesB
#guard (basesOf byte).map (fun e => (e.1, e.2.1, e.2.2.1)) ==
  [(1, 8, .squaringChain), (8, 4, .squaringChain), (32, 8, .subfieldMasks)]
#guard (basesOf nibble).map (fun e => (e.1, e.2.1, e.2.2.1)) ==
  [(1, 4, .squaringChain), (4, 8, .squaringChain), (32, 8, .subfieldMasks)]
#guard byte.edgeBasesB
#guard nibble.edgeBasesB
#guard FieldKey.gf256.shapeB (basesOf chain2) 2 8 .squaringChain
#guard FieldKey.gf256.shapeB (basesOf chain4) 4 4 .squaringChain
#guard FieldKey.gf256.shapeB (basesOf chain8) 8 2 .squaringChain
#guard FieldKey.gf256.shapeB (basesOf table) 1 16 .squaringChain
#guard FieldKey.gf256.shapeB (basesOf table) 16 16 .subfieldMasks
#guard FieldKey.gf256.shapeB (basesOf tower) 32 8 .subfieldMasks

/-! ## Tampered bases are refused -/

-- A node's basis code changed: the bit edge's (at `GF(2¹⁶)`, `GF(2⁸)` and `GF(2⁴)`) and the
-- chain edges' over `GF(2⁸)` and `GF(2⁴)`.
#guard !(withBases table (bumpBasis 0)).edgeBasesB
#guard !(withBases byte (bumpBasis 0)).edgeBasesB
#guard !(withBases nibble (bumpBasis 0)).edgeBasesB
#guard !(withBases byte (bumpBasis 1)).edgeBasesB
#guard !(withBases nibble (bumpBasis 1)).edgeBasesB

-- A dual code changed: the bit edge's and the subfield-mask edges'.
#guard !(withBases table (bumpDual 0)).edgeBasesB
#guard !(withBases table (bumpDual 1)).edgeBasesB
#guard !(withBases tower (bumpDual 2)).edgeBasesB
-- The chain edges' over `GF(2^b)`, and the chains' bit edges.
#guard !(withBases chain2 (bumpDual 1)).edgeBasesB
#guard !(withBases chain4 (bumpDual 1)).edgeBasesB
#guard !(withBases chain8 (bumpDual 1)).edgeBasesB
#guard !(withBases chain2 (bumpDual 0)).edgeBasesB
#guard !(withBases chain4 (bumpDual 0)).edgeBasesB
#guard !(withBases chain8 (bumpDual 0)).edgeBasesB
#guard !(withBases byte (bumpDual 1)).edgeBasesB
#guard !(withBases nibble (bumpDual 1)).edgeBasesB

-- The bases of two edges of one relative degree exchanged.
#guard !(withBases table (swapBases 0 1)).edgeBasesB

-- An edge's entry removed: its shape fails.
#guard !FieldKey.gf256.shapeB ((basesOf table).eraseIdx 1) 16 16 .subfieldMasks
#guard !FieldKey.gf256.shapeB ((basesOf tower).eraseIdx 0) 1 16 .squaringChain
#guard !FieldKey.gf256.shapeB ((basesOf chain2).eraseIdx 1) 2 8 .squaringChain
#guard !FieldKey.gf256.shapeB ((basesOf chain4).eraseIdx 1) 4 4 .squaringChain
#guard !FieldKey.gf256.shapeB ((basesOf chain8).eraseIdx 1) 8 2 .squaringChain

-- A squaring chain over `GF(2²)` has masks (`masksB`), and its shape passes whatever its bases;
-- with empty bases the bases' check refuses it (`edgeBasisOkB`).
#guard FieldKey.gf256.shapeB [(2, 8, .squaringChain, [], [])] 2 8 .squaringChain
#guard !(withBases chain2 (·.modify 1 fun e => (e.1, e.2.1, e.2.2.1, [], []))).edgeBasesB

end GordieHoweTest.EdgeBases
