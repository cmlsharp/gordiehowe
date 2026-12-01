-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.NamesRows

public section

/-!
# GordieHowe: the naming schemas of the ML-DSA-44 ring programs

The source objects of the ML-DSA-44 ring programs (C++
`lib/gordiehowe/examples/rings/mldsa_ring_native.h` and `mldsa_ring_carrier.h`) that the ring
frontends' hand-written proofs read, one field each, named by the object's source path and typed
by its kind (`GordieHowe.RealizedProgram.Id`). The compiler fills them for every ring program
(`Names.lean` beside the generated program), finding each object by its source path or by a
selector from a named object, and emits the facts the frontends read at the fields.

Both arms share their statement, member table, random-point relation, domain `A` readings and
crossing (`MldsaRingNames`, bundled by component); the native ring's objects are exactly these
(`MldsaRingNNames`; a native ring that draws SampleInBall twice adds the challenges of both draws,
`MldsaRingNSecondDrawNames`), the carrier adds the integer quotient of its relation and the ranges it checks
(`MldsaRingCNames`). Objects the ring holds from the single-signature programs are read through
those programs' schemas (`MldsaNNames`, `Emulated.MldsaENames`) at the embeddings' renamings; the
fields here are the ring program's own positions. Shared expressions, index maps and constants
have no source name; each field's selector is in the emitter contract.
-/

namespace GordieHowe.MLDSA44.Ring

open RealizedProgram

/-- **The names of the ring's statement, its member and the member table's selection**
(`MldsaRingNames`'s component). -/
structure MldsaRingTableNames where
  /-- `ring.tr`. -/
  ringTr : ValueId
  /-- `ring.keys`. -/
  ringKeys : ValueId
  /-- `ring.mu`. -/
  ringMu : ValueId
  /-- `member.a_hat`. -/
  memberAHat : ValueId
  /-- `member.t1`. -/
  memberT1 : ValueId
  /-- `member.mu`. -/
  memberMu : ValueId
  /-- `member.select.index`. -/
  memberSelectIndex : ValueId
  /-- `member.table.powers`. -/
  memberTablePowers : ValueId
  /-- `member.table.digests`. -/
  memberTableDigests : ValueId
  /-- `member.select`. -/
  memberSelect : PredId
  /-- `member.select.index.boolean`. -/
  memberSelectIndexBoolean : PredId
  /-- `member.mu.boolean`. -/
  memberMuBoolean : PredId
  /-- The challenge `member.table.gamma`. -/
  memberTableGamma : ChalId
  /-- The shared expression `member.select.shape.left.first.second.second.first.first.first`: the
  selected row's record. -/
  memberRecord : ExprId
  /-- The shared expression
  `member.select.shape.left.first.second.second.first.first.first.shared.first.second.first.first`:
  the member's `μ` bits, padded. -/
  memberMuPadded : ExprId
  /-- The constant `0` of one coordinate (`signature.relation.0.shape.right`). -/
  constZero : ConstId

/-- **The names of the signature relation at a random point**: the committed values the rows
read, the challenge `r` and its public values, the four rows and their shared expressions
(`MldsaRingNames`'s component). -/
structure MldsaRingRowNames where
  /-- `z`. -/
  z : ValueId
  /-- `challenge.c`. -/
  challengeC : ValueId
  /-- `signature.w`. -/
  signatureW : ValueId
  /-- `signature.Q`. -/
  signatureQ : ValueId
  /-- The value `signature.r`. -/
  signatureR : ValueId
  /-- The challenge `signature.r`. -/
  signatureRChal : ChalId
  /-- `signature.relation.0.public0`: the powers `r^t`, `t < 256`. -/
  signatureRelationPublic0 : ValueId
  /-- `signature.relation.0.public1`: `r^256 + 1`. -/
  signatureRelationPublic1 : ValueId
  /-- `signature.lambda`: the interpolation weights. -/
  signatureLambda : ValueId
  /-- The constant `1` of one coordinate (`signature.relation.0.public1.shape.definition.second`).
  -/
  constOne : ConstId
  /-- `signature.relation.0` … `signature.relation.3`, the rows. -/
  signatureRelation : IdFamily .pred
  /-- The shared expression of the powers `r^t` (`signature.relation.0.public0`'s definition). -/
  powersRef : ExprId
  /-- The shared expression of `r^128`
  (`signature.relation.0.public1.shape.definition.first.first`). -/
  power128Ref : ExprId
  /-- The shared expression of the first `255` powers (a row's quotient term). -/
  powersHeadRef : ExprId
  /-- The shared expression of `c(r)` (a row's challenge term). -/
  challengeEvalRef : ExprId
  /-- The shared expression of the challenge's supports (in `c(r)`). -/
  challengeSupportRef : ExprId
  /-- The shared expression of the challenge's signs (in `c(r)`). -/
  challengeSignRef : ExprId
  /-- Row `i`'s `w` (in its first vector). -/
  rowW : Fin 4 → ExprId
  /-- Row `i`'s `Q` (its quotient term). -/
  rowQ : Fin 4 → ExprId
  /-- Row `i`'s `t̂` (its challenge term). -/
  rowT : Fin 4 → ExprId
  /-- Block `(i, j)` of `â` (row `i`'s term `j`). -/
  rowA : Fin 4 → Fin 4 → ExprId
  /-- `z_j(r)` (row `0`'s term `j`). -/
  rowZ : Fin 4 → ExprId
  /-- `z_j` (in `z_j(r)`'s definition). -/
  rowZRow : Fin 4 → ExprId

/-- **The names of domain `A`'s values and checks the frontends read beside the relation**
(`MldsaRingNames`'s component). -/
structure MldsaRingAlgebraNames where
  /-- `h`. -/
  h : ValueId
  /-- `hint.w1`. -/
  hintW1 : ValueId
  /-- `hint.offset`. -/
  hintOffset : ValueId
  /-- `hint.slack`. -/
  hintSlack : ValueId
  /-- `norm.z.offset`. -/
  normZOffset : ValueId
  /-- `challenge.c.boolean`. -/
  challengeCBoolean : PredId
  /-- `norm.z`. -/
  normZ : PredId
  /-- The realization's predicates, by role: `.realization _`, or `.type v` with `v` not a source
  value, in program order. -/
  realizationPreds : List PredId

/-- **The names of domain `H`'s values the frontends read, the crossing and the held native
program's challenges** (`MldsaRingNames`'s component). -/
structure MldsaRingCrossNames where
  /-- `mu`, domain `H`'s `μ` bits. -/
  mu : ValueId
  /-- `w1`, domain `H`'s `w1` bits. -/
  w1 : ValueId
  /-- `h2c.c_tilde.out`. -/
  cTildeOut : ValueId
  /-- `mac.equal`, the crossing. -/
  macEqual : PredId
  /-- The shared expression `mac.equal.shape.left`, the crossing's operand of domain `H`. -/
  macEqualLeft : ExprId
  /-- The shared expression `mac.equal.shape.right`, the crossing's operand of domain `A`. -/
  macEqualRight : ExprId
  /-- The shared expression `mac.equal.shape.left.shared.first.second.second.first`: the decoded
  challenge's supports. -/
  macEqualSupport : ExprId
  /-- The shared expression `mac.equal.shape.left.shared.first.second.second.second`: the decoded
  challenge's signs. -/
  macEqualSign : ExprId
  /-- The shared expression `mac.equal.shape.left.shared.first.second.second.second.shared`. -/
  macEqualSignShared : ExprId
  /-- The index map read in `mac.equal.shape.left.shared`. -/
  macEqualLeftIdx : IndexMap
  /-- The index map read in `mac.equal.shape.right.shared`. -/
  macEqualRightIdx : IndexMap
  /-- The ring's images of the held native program's challenges (the native embedding's
  challenges), in order. -/
  nativeChallenges : IdFamily .chal
  /-- `A`. -/
  domainA : DomainId
  /-- `H`. -/
  domainH : DomainId

/-- **The naming schema common to the ML-DSA-44 ring programs**: the positions of the source
objects both ring frontends read, bundled by component (each component a structure, so no
constructor carries more fields than the compiler's IR allows). -/
class MldsaRingNames (program : RealizedProgram) extends MldsaRingTableNames, MldsaRingRowNames,
    MldsaRingAlgebraNames, MldsaRingCrossNames

/-- **The naming schema of a native ML-DSA-44 ring program**: the common objects, which are all
the native ring frontend reads. -/
class MldsaRingNNames (program : RealizedProgram) extends MldsaRingNames program

/-- **The naming schema of a native ML-DSA-44 ring program that draws SampleInBall's challenges
twice** (the V2 profile): the native ring's objects, and the ring program's own challenges of
SampleInBall's two draws (the ring's images of the native program's first draws and of their
redraws); a ring program with one draw has none of them. -/
class MldsaRingNSecondDrawNames (program : RealizedProgram) extends MldsaRingNNames program where
  /-- `h2c.sample.select.delta`, the ring's image of the native first draw of the selection's
  challenge. -/
  sampleSelectDelta : ChalId
  /-- `h2c.sample.mem.delta`, the ring's image of the native first draw of the memory check's
  challenge. -/
  sampleMemDelta : ChalId
  /-- `h2c.sample.select#2.delta`, the redraw of `sampleSelectDelta`. -/
  sampleSelectDeltaCopy : ChalId
  /-- `h2c.sample.mem#2.delta`, the redraw of `sampleMemDelta`. -/
  sampleMemDeltaCopy : ChalId

/-- **The naming schema of an ML-DSA-44 ring carrier**: the common objects, the integer quotient
of the signature relation and the ranges the carrier checks. -/
class MldsaRingCNames (program : RealizedProgram) extends MldsaRingNames program where
  /-- The value `signature.relation.q`, the relation's integer quotient. -/
  signatureRelationQ : ValueId
  /-- Row `i`'s quotient (in its first vector). -/
  rowQuot : Fin 4 → ExprId
  /-- The constant `−q qlo` (in a row's first vector). -/
  constQQlo : ConstId
  /-- The predicate `signature.w`, `w′`'s range. -/
  signatureWRange : PredId
  /-- The predicate `signature.relation.q`, the quotient's range. -/
  signatureRelationQRange : PredId
  /-- The carrier's images of the held emulated program's challenges (the emulated embedding's
  challenges), in order. -/
  emulatedChallenges : IdFamily .chal
  /-- The digits of `range.signature.relation.q` (`range.signature.relation.q.d0`, `…d1`, ...), in
  order; the number of digits is the program's, so a proof reads the list's length from the
  instance. -/
  signatureRelationQDigits : List ValueId
  /-- The base of `signature.relation.q`'s digits (the `b` of its bound expression
  `d_0 + b d_1 + …`). -/
  signatureRelationQBase : ℕ
  /-- The run `h2c.c_tilde.r0 .. h2c.sample.mem.fresh`: domain `H`'s core, held from the native
  program. -/
  hashCorePreds : IdRange .pred

end GordieHowe.MLDSA44.Ring
