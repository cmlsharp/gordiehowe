-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.Transcript.PrefixCodecs
public import GordieHowe.ProofSystem.Ligero.MaskRow.Opening
public import GordieHowe.ProofSystem.FieldProof.OpeningTranscript

@[expose] public section

/-!
# The transcript data of Ligero with the prefix-row test as an opening test

The codecs, readers, leaf codec and counts of a setup of Ligero with the prefix-row test
(`Ligero.MaskRow.Setup.writes`, `readers`, `commitWrites`, `commitReaders`, `leafCodec`) as the
transcript data of its opening test (`Setup.toTranscript`), with their laws
(`Setup.transcriptLaws`), together `Setup.toData`.
-/

namespace GordieHowe.Ligero.MaskRow.Setup

open GordieHowe.QROM GordieHowe.IOP GordieHowe.SPBCS SPBCS.Configurations

variable {K ι Q Lin : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [Fintype Q]
  [Fintype Lin] {N R nQ nL np : ℕ} {C : GordieHowe.RSCode K N}
  {P : Tableau.Parameters (R := R) (nQ := nQ) C} {products : Routing.ProductLayout ι Q}
  {Ctx : Type} (S : Setup C P products Lin nL np) (rows : Ctx → Lin → AffineForm K ι)

/-- **The transcript data of the setup as an opening test**: the codecs of the masked responses,
needing `9 + N · fb` bytes twice and `9 + (2k − 1) · fb` bytes twice, and of the low-degree
responses, `9 + nrep · k · fb` bytes; the readers of the constraint challenge and the column query
and of the low-degree challenges; a column as a leaf, at most `(9 + (nrep + R) · fb) + 2 (1 + fb)`
bytes; `t` of `N` columns queried; `nL + nQ` field elements before the column query and `nrep · R`
in the commit rounds; every proof-phase load at most `nL + nQ` field elements or the `t` column
draws of `byteLen N` bytes; two commit rounds and three proof-phase rounds; the commit rounds
ungranted and the constraint challenge granted only the program's grant. -/
def toTranscript : (S.toOpening rows).Transcript where
  writeBytes fb :=
    max ((9 + N * fb) + (9 + N * fb)) ((9 + (2 * C.k - 1) * fb) + (9 + (2 * C.k - 1) * fb))
  writes FB h := S.writes rows FB ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)
  commitWriteBytes fb := 9 + S.nrep * C.k * fb
  commitWrites FB h := S.commitWrites rows FB h
  readers r g := S.readers rows r g
  commitReaders r := S.commitReaders rows r
  leafCodec FB := S.leafCodec rows FB
  leafBytes fb := (9 + (S.nrep + R) * fb) + ((1 + fb) + (1 + fb))
  queries := S.t
  leaves := N
  testElems := nL + nQ
  commitElems := S.nrep * R
  loadBound r := (r.load.nsmul (nL + nQ)).max ⟨S.t, Rejection.byteLen N⟩
  nCommit := 2
  nProof := 3
  commitGrant := 0
  proofGrant := 0

/-- **The laws of the setup's transcript data** (`length_ser_leafCodec_le`, `card_queries`,
`nLeaves_commitProve`, `nc_commitProve`, `n_commitProve`, `readers_allLoads`,
`commitReaders_allLoads`, `maxGrant_readers`, `commitReaders_ungranted`). -/
theorem transcriptLaws : (S.toTranscript rows).Laws where
  length_ser_leafCodec_le FB c := S.length_ser_leafCodec_le rows FB c
  card_queries ch := S.card_queries rows ch
  nLeaves_eq := S.nLeaves_commitProve rows
  nc_eq := S.nc_commitProve rows
  n_eq := S.n_commitProve rows
  readers_allLoads r g := S.readers_allLoads rows r g
    (le_trans (b := r.load.nsmul (nL + nQ))
      (Load.Le.mk (by simp [Load.add, Load.nsmul, add_mul]) (by simp [Load.add, Load.nsmul]))
      (Load.le_max_left _ _))
    (le_trans (b := ⟨S.t, Rejection.byteLen N⟩) (Load.Le.mk (by simp) le_rfl)
      (Load.le_max_right _ _))
  readers_last r g i hi := by
    obtain ⟨⟨v, hv⟩, hd⟩ := i
    change v + 1 = 3 at hi
    obtain rfl : v = 2 := by omega
    cases S <;> exact Load.Le.mk (Nat.mul_one _).le le_rfl
  commitReaders_allLoads r := S.commitReaders_allLoads rows r
  maxGrant_readers hr g := (S.maxGrant_readers rows hr g).trans (Nat.max_zero g).symm
  maxGrant_commitReaders hr := (S.commitReaders_ungranted rows hr).maxGrant_eq

/-- **The transcript data of the setup as an opening test with their laws.** -/
def toData : (S.toOpening rows).Data where
  transcript := S.toTranscript rows
  laws := S.transcriptLaws rows

end GordieHowe.Ligero.MaskRow.Setup
