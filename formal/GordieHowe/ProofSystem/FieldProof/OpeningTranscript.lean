-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.FieldProof.OpeningTest
public import GordieHowe.ProofSystem.Program.Transcript.GrantedLoads
public import GordieHoweNative.ProofSystem.FieldProof.OpeningNums

@[expose] public section

/-!
# The transcript data of an opening test

What the codec layer of a domain proof reads from its opening test (`OpeningTest.Transcript`),
all computable: its numbers (`OpeningTest.Nums`: the byte budgets the codecs need, the bytes per
leaf, the queried leaves, the leaves, the field elements the readers draw, the rounds and the
round charges as fractions), the write codecs of the proof phase and of the commit rounds, the
challenge readers of both, the leaf codec, and the bound on the proof phase's loads.

The laws (`OpeningTest.Transcript.Laws`), all propositions: the leaf codec within its bytes, the
verifier querying that many leaves, the oracle message having that many leaves, the readers' loads,
their grants, and the numbers of rounds. The data with their laws: `OpeningTest.Data`.
-/

namespace GordieHowe.FieldProof.OpeningTest

open IOP GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations

variable {K ι : Type} [Field K] [Fintype ι] {Q : Type} [Fintype Q]
  {products : Ligero.Routing.ProductLayout ι Q} {Lin : Type} [Fintype Lin] {np : ℕ}
  {Ctx : Type} {rows : Ctx → Lin → AffineForm K ι}
  (O : OpeningTest K ι products Lin np Ctx rows)

/-- **The transcript data of an opening test**: its numbers (`Nums`), the codecs of the proof
phase and of the commit rounds, each given a budget at least the bytes it needs, the challenge
readers of both, the leaf codec, and the bound on every load of the proof phase's readers at a
field reader. -/
structure Transcript extends Nums where
  /-- The codecs of the proof phase. -/
  writes : {fb B : ℕ} → Codec.FieldBytes K fb → writeBytes fb ≤ B →
    SpecWrites O.commitProve.spec B
  /-- The codecs of the commit rounds. -/
  commitWrites : {fb B : ℕ} → Codec.FieldBytes K fb → commitWriteBytes fb ≤ B →
    SpecWrites O.commitProve.commitRounds B
  /-- The challenge readers of the proof phase, at the program's grant `g` for its first
  challenge. -/
  readers : CReader K → ℕ → SpecReaders O.commitProve.spec
  /-- The challenge readers of the commit rounds. -/
  commitReaders : CReader K → SpecReaders O.commitProve.commitRounds
  /-- The leaf codec. -/
  leafCodec : {fb : ℕ} → Codec.FieldBytes K fb → Codec O.commitProve.Leaf
  /-- The bound on every load of the proof phase's readers at a field reader. -/
  loadBound : CReader K → Load

variable {O}

/-- **The laws of an opening test's transcript data**: a serialized leaf has at most `leafBytes`
bytes; the verifier queries `queries` leaves of the `leaves` leaves; the commit phase has `nCommit`
rounds and the proof phase `nProof`; the proof phase's readers load at most `loadBound`, the commit
rounds' readers at most `commitElems` field elements; with a field reader granting nothing, the
proof phase's largest grant is the larger of the program's grant and `proofGrant`, and the
commit rounds' is
`commitGrant`. -/
structure Transcript.Laws (Tr : O.Transcript) : Prop where
  /-- A serialized leaf has at most `leafBytes fb` bytes. -/
  length_ser_leafCodec_le : ∀ {fb : ℕ} (FB : Codec.FieldBytes K fb) (c : O.commitProve.Leaf),
    ((Tr.leafCodec FB).ser c).length ≤ Tr.leafBytes fb
  /-- The verifier queries `queries` leaves. -/
  card_queries : ∀ ch, (O.commitProve.queries ch).card = Tr.queries
  /-- The oracle message has `leaves` leaves. -/
  nLeaves_eq : O.commitProve.nLeaves = Tr.leaves
  /-- The commit phase has `nCommit` rounds. -/
  nc_eq : O.commitProve.nc = Tr.nCommit
  /-- The proof phase has `nProof` rounds. -/
  n_eq : O.commitProve.n = Tr.nProof
  /-- Every load of the proof phase's readers is at most `loadBound`. -/
  readers_allLoads : ∀ (r : CReader K) (g : ℕ), (Tr.readers r g).AllLoads (· ≤ Tr.loadBound r)
  /-- The commit rounds' readers load at most `commitElems` field elements. -/
  commitReaders_allLoads : ∀ r : CReader K,
    (Tr.commitReaders r).AllLoads (· ≤ r.load.nsmul Tr.commitElems)
  /-- With a field reader granting nothing, the proof phase's largest grant is
  `max g proofGrant`. -/
  maxGrant_readers : ∀ {r : CReader K}, r.grant = 0 → ∀ g,
    (Tr.readers r g).maxGrant = max g Tr.proofGrant
  /-- With a field reader granting nothing, the commit rounds' largest grant is `commitGrant`. -/
  maxGrant_commitReaders : ∀ {r : CReader K}, r.grant = 0 →
    (Tr.commitReaders r).maxGrant = Tr.commitGrant

variable (O) in
/-- **The transcript data of an opening test with their laws.** -/
structure Data where
  /-- The transcript data. -/
  transcript : O.Transcript
  /-- Their laws. -/
  laws : transcript.Laws

end GordieHowe.FieldProof.OpeningTest
