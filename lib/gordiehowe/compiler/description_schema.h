// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the fields of the Lean description records, one per line
// (`Record.field`, with ` := default` when Lean defaults it). Written by
// scripts/description_schema.py from the Lean types; do not edit.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DESCRIPTION_SCHEMA_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DESCRIPTION_SCHEMA_H_

namespace proofs::gordiehowe::compiler {

inline constexpr char kDescriptionSchema[] = R"schema(
FieldDecl.name
FieldDecl.characteristic
FieldDecl.degree
DomainDecl.name
DomainDecl.field
DomainDecl.gkr
DomainDecl.commitment
DomainDecl.opening
NodeRef.name
Value.name
Value.domain
Value.shape
Value.kind
Value.type
Value.phase := 0
Value.node := none
Value.typeSource := .none
Value.reads := []
Value.realization := .pad .full
Value.degree := []
Value.bound := none
Value.role
Value.field := none
LookupRealization.table
LookupRealization.group
LookupRealization.kind
LookupRealization.digits
LookupRealization.base
LookupRealization.digitValues := []
LookupRealization.second := []
LookupRealization.needles
GroupedMod.base
GroupedMod.digitCount
GroupedMod.groups
GroupedMod.groupBound
GroupedMod.groupDigits
GroupedMod.residues
GroupedMod.accumulators
ModRealization.form
ModRealization.lhsLo := 0
ModRealization.lhsHi := 0
ModRealization.rhsLo := 0
ModRealization.rhsHi := 0
ModRealization.quotientLo := 0
ModRealization.qmax := 0
ModRealization.quotient := none
ModRealization.digits := []
ModRealization.radix := 0
ModRealization.ranges := []
ModRealization.grouped := none
ModRealization.target := none
ModRealization.span := none
CrossKind.width
HostedTail.blind
HostedTail.accumulators
TwoTail.blindX
TwoTail.blind
TwoTail.accumulators
ModularTail.accMax
ModularTail.weights
ModularTail.taps
ModularTail.cells
ModularTail.quotient
ModularTail.carries
ModularTail.rows
MacRealization.macField
MacRealization.key
MacRealization.keys
MacRealization.tag
MacRealization.hPredicate
MacRealization.chunks
MacRealization.width
MacRealization.tail
LinkShape.shared
LinkShape.bits
LinkShape.coords
LinkShape.trees
LinkShape.qbits
LinkShape.exact
LinkShape.groupBits
LinkShape.stride
PrattStep.p
PrattStep.a
PrattStep.factors
OrderCert.factors
OrderCert.primes
LinkRealization.mask
LinkRealization.maskBits
LinkRealization.otp
LinkRealization.circuit
LinkRealization.shape
LinkRealization.generator
LinkRealization.orderCert
CrossPred.dx
CrossPred.x
CrossPred.dy
CrossPred.y
CrossPred.kind
CrossPred.real
Predicate.name
Predicate.body
Predicate.reads
Predicate.degree
Predicate.role
TableGroup.staticMult
TableGroup.lateMult
TableGroup.members
Table.name
Table.domain
Table.rows
Table.alpha
Table.groups
ExcludedTable.rows
ExcludedTable.count
ExcludedTable.arity
ExcludedTable.packing
Challenge.name
Challenge.field
Challenge.phase
Challenge.size
Challenge.sampler
Challenge.role
Message.value
Message.domain
Message.phase
Message.size
Message.space
Message.subfieldMessage
Message.codec := ""
Message.realization
Message.pad
Message.field := none
Batch.name
Batch.domain
Batch.operands
Batch.degree
Batch.instances
Batch.width
Batch.rounds
Batch.pads
Batch.skipDomain
Batch.parts
Batch.merged
Batch.terminal
Circuit.name
Circuit.domain
Circuit.predicates
Circuit.entries
Circuit.inputs
Circuit.publicInputs
Circuit.inputCount
Circuit.layers
Circuit.wires
MemberCheck.member
MemberCheck.offset
MemberCheck.bytes
MemberCheck.check
MemberCheck.args
StatementHeader.checks
SpectralConv.source
SpectralConv.read
SpectralConv.products
SpectralConv.blocks
SpectralConv.left
SpectralConv.right
SpectralConv.length
SpectralConv.root
SpectralConv.committed := none
SpectralConv.direct
SpectralConv.squares := []
RangeMessage.name
RangeMessage.phase
RangeMessage.size
RangeMessage.half
RangeMessage.after
RangeMessage.reads
PhaseGrind.phase
PhaseGrind.bits
PhaseGrind.nonceBytes
RealizedProgram.phases
RealizedProgram.statement
RealizedProgram.fields
RealizedProgram.domains
RealizedProgram.values
RealizedProgram.exprs
RealizedProgram.predicates
RealizedProgram.tables
RealizedProgram.challenges
RealizedProgram.messages
RealizedProgram.batches
RealizedProgram.circuits
RealizedProgram.realizationCircuits
RealizedProgram.convs
RealizedProgram.rangeMessages
RealizedProgram.sealing
RealizedProgram.phaseGrinds := []
JohnsonDesc.rate
JohnsonDesc.nreq
JohnsonDesc.blockEnc
JohnsonDesc.nrep
JohnsonDesc.r
JohnsonDesc.agree
JohnsonDesc.exceptions
JohnsonDesc.m
JohnsonDesc.B
JohnsonDesc.H
PackingEdge.child
PackingEdge.parent
PackingEdge.mode
PackingEdge.degree
PackingEdge.childDegree
EvalNums.N
EvalNums.k
EvalNums.s
EvalNums.t
EvalNums.w := 0
EvalNums.nb := 0
DomainParams.packing
DomainParams.opening
ProofParams.hash
ProofParams.opaqueSet
ProofParams.domains
)schema";

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DESCRIPTION_SCHEMA_H_
