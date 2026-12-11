-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Names.Native

public section

/-!
# GordieHowe: the naming schemas of the Falcon-512 ring programs

The source objects of the Falcon-512 ring programs (C++
`lib/gordiehowe/examples/rings/falcon_ring.h`, the native ring and the carrier) that the ring
frontends' hand-written proofs read, one field each, named by the object's source path and typed
by its kind (`GordieHowe.RealizedProgram.Id`). The compiler fills them for every ring program
(`Names.lean` beside the generated program), finding each object by its source path or by a
selector from a named object, and emits the facts the frontends read at the fields.

Both arms share their domain, the statement, the member table's selection and the signature
equation at a random point (`FalconRingNames`, bundled by component). The native ring adds its
norm and encoding (`FalconRingNNames`): the objects of the native single-signature schema's norm
component `FalconNormNames`, which the norm's facts read through
`GordieHowe.Falcon512.Norm.FalconNormSite`. The carrier adds the quotient of its signature equation
and the emulated integer algebra: the magnitudes, the norm and the encoding (`FalconRingCNames`).

The table selection's own identifiers (record, rows, row map, index bits, `γ`'s value, powers,
digests) are also in the program's selection certificate
(`GordieHowe.RealizedProgram.TableSelect`); the fields here are the ones the frontends read by
name. Shared expressions and constants without a source name have a selector, given in the
emitter contract.
-/

namespace GordieHowe.Falcon512.Ring

open RealizedProgram

/-- **The names of the ring program's domain and its realization** (`FalconRingNames`'s
component). -/
structure FalconRingProgramNames where
  /-- Domain `A`, the ring's one domain. -/
  domainA : DomainId
  /-- Domain `A`'s field. -/
  fieldA : FieldId
  /-- The realization's predicates, by role: `.realization _`, or `.type v` with `v` not a source
  value, in program order. -/
  realizationPreds : List PredId

/-- **The names of the ring's statement, the signer's spectrum and the member table's selection**
(`FalconRingNames`'s component). -/
structure FalconRingTableNames where
  /-- `statement.ring`, the ring's keys. -/
  statementRing : ValueId
  /-- `statement.c`, the signature's hashed challenge. -/
  statementC : ValueId
  /-- `key.spectrum`, the signer's key's transform. -/
  keySpectrum : ValueId
  /-- `member.signer.index`, the bits of the signer's position. -/
  memberSignerIndex : ValueId
  /-- `member.ring.powers`, the powers of `γ`. -/
  memberRingPowers : ValueId
  /-- `member.ring.digests`, the keys' fingerprints at `γ`. -/
  memberRingDigests : ValueId
  /-- `member.signer`, the membership. -/
  memberSigner : PredId
  /-- `member.signer.index.boolean`, the index bits' check. -/
  memberSignerIndexBoolean : PredId
  /-- The challenge `member.ring.gamma`. -/
  memberRingGamma : ChalId
  /-- The shared expression `member.signer.shape.left.second.first.second.first`: the digests the
  low five index bits select, between which the top bit chooses. -/
  memberSelectFold : ExprId
  /-- `member.one`, the constant `1` of one coordinate. -/
  memberOne : ConstId
  /-- `member.zero`, the membership's zero (`member.signer.shape.right`). -/
  memberZero : ConstId

/-- **The names of the signature equation at a random point**: the signature's committed values,
the challenge `r` and its public values, the equation and its shared expressions
(`FalconRingNames`'s component). -/
structure FalconRingPointNames where
  /-- `s2`, the signature polynomial. -/
  s2 : ValueId
  /-- `signature.s1`. -/
  signatureS1 : ValueId
  /-- `signature.Q`, the high half of the product by `X^512 + 1`. -/
  signatureQ : ValueId
  /-- The value `signature.r`. -/
  signatureR : ValueId
  /-- The challenge `signature.r`. -/
  signatureRChal : ChalId
  /-- `signature.equation.public0`: the powers `r^t`, `t < 512`. -/
  signatureEquationPublic0 : ValueId
  /-- `signature.lambda`: the interpolation weights `512⁻¹ Ntt_{ψ⁻¹}(1, r, …, r^511)`. -/
  signatureLambda : ValueId
  /-- `signature.equation.public1`: `r^512 + 1`. -/
  signatureEquationPublic1 : ValueId
  /-- The signature equation's zero (`signature.equation.shape.right`). -/
  signatureZero : ConstId
  /-- `signature.equation`. -/
  signatureEquation : PredId
  /-- The shared expression of the powers `r^t` (`signature.equation.public0.shape.definition`). -/
  powersRef : ExprId
  /-- The shared expression of `r^256`
  (`signature.equation.public1.shape.definition.first.first`). -/
  power256Ref : ExprId

/-- **The naming schema common to the Falcon-512 ring programs**: the positions of the source
objects both ring frontends read, bundled by component (each component a structure, so no
constructor carries more fields than the compiler's IR allows). -/
class FalconRingNames (program : RealizedProgram) extends FalconRingProgramNames,
    FalconRingTableNames, FalconRingPointNames

/-- **The naming schema of a native Falcon-512 ring program**: the common objects and domain `A`'s
norm and encoding, the native single-signature schema's norm component. -/
class FalconRingNNames (program : RealizedProgram) extends FalconRingNames program, FalconNormNames

/-- **The names of a ring carrier's signature-equation quotient and its emulated integer
algebra**: the magnitudes, the norm, the encoding and the digits of the values bound to their
digits (`FalconRingCNames`'s component). -/
structure FalconRingCAlgebraNames where
  /-- The value `signature.equation.q`, the equation's integer quotient, bound to its digits. -/
  signatureEquationQ : ValueId
  /-- The digits of `signature.equation.q` (`range.signature.equation.q.d0`, `…d1`, ...), in
  order. -/
  signatureEquationQDigits : List ValueId
  /-- The base of `signature.equation.q`'s digits (the `b` of its bound expression
  `d_0 + b d_1 + …`). -/
  signatureEquationQBase : ℕ
  /-- `magnitudes.mag1`, the magnitudes of `s1`, bound to their digits. -/
  magnitudesMag1 : ValueId
  /-- The digits of `magnitudes.mag1` (`range.magnitudes.mag1.d0`, ...), in order. -/
  mag1Digits : List ValueId
  /-- The base of `magnitudes.mag1`'s digits. -/
  mag1Base : ℕ
  /-- `magnitudes.mag2`, the magnitudes of `s2`. -/
  magnitudesMag2 : ValueId
  /-- `encoding.low2`, the magnitudes' low parts. -/
  encodingLow2 : ValueId
  /-- `encoding.budget.offset`. -/
  encodingBudgetOffset : ValueId
  /-- `norm.squares`, the squared norm, bound to its digits. -/
  normSquares : ValueId
  /-- The digits of `norm.squares` (`range.norm.bound.d0`, ...), in order. -/
  normBoundDigits : List ValueId
  /-- The base of `norm.squares`'s digits. -/
  normSquaresBase : ℕ
  /-- `signature.equation.offset`, the constant `q · 6291457` of the equation's first vector. -/
  signatureEquationOffset : ConstId
  /-- `magnitudes.modulus`, the constant `q`. -/
  magnitudesModulus : ConstId
  /-- `magnitudes.zero`, the magnitude equations' zero row. -/
  magnitudesZero : ConstId
  /-- The norm equation's zero (`norm.sum.shape.right`). -/
  normSumZero : ConstId
  /-- `magnitudes.s1`. -/
  magnitudesS1 : PredId
  /-- `magnitudes.s2`. -/
  magnitudesS2 : PredId
  /-- `norm.sum`. -/
  normSum : PredId
  /-- The range predicate of `signature.equation.q`. -/
  signatureEquationQRange : PredId
  /-- The range predicate of `magnitudes.mag1`. -/
  magnitudesMag1Range : PredId
  /-- The range predicate of `magnitudes.mag2`. -/
  magnitudesMag2Range : PredId
  /-- The range predicate of `encoding.low2`. -/
  encodingLow2Range : PredId
  /-- `encoding.budget`. -/
  encodingBudget : PredId
  /-- `norm.bound`. -/
  normBound : PredId
  /-- `encoding.high2`. -/
  encodingHigh2 : PredId

/-- **The naming schema of a Falcon-512 ring carrier**: the common objects, the signature
equation's quotient and the emulated integer algebra. -/
class FalconRingCNames (program : RealizedProgram) extends FalconRingNames program,
    FalconRingCAlgebraNames

end GordieHowe.Falcon512.Ring
