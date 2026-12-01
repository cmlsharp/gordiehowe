-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProofParams
public import GordieHoweNative.Language.TableauNums

/-!
# GordieHowe: a domain's tableau and the parameters' opening

A domain's Ligero tableau (`TableauDesc`) is named by its opening parameters
(`OpeningParams.tableau?`); its numbers (`TableauDesc.nums`) are a library tableau's from its key
(`TableauKey.nums`) or a Johnson tableau's from its fields, with the mask test. A certificate's
numbers match the parameters' opening at a domain (`ProofParams.openingMatchesB`,
`ProofParams.OpeningMatches`) when the parameters name a Ligero tableau there with those numbers;
the comparison is field by field (`TableauNums.sameB`).
-/

@[expose] public section

namespace GordieHowe

open RealizedProgram

/-- **A domain's Ligero tableau**: one of the library's, or numbers with a Johnson certificate
(`TableauDesc.Ok` checks it, `TableauDesc.cert` builds it). -/
inductive TableauDesc where
  /-- The library's tableau `k`. -/
  | library (k : TableauKey)
  /-- A tableau with a Johnson line certificate. -/
  | johnson (j : JohnsonDesc)
  deriving DecidableEq, Repr

/-- **The Ligero tableau of opening parameters**: the library's or the Johnson descriptor's; none
for the evaluation test. -/
def OpeningParams.tableau? : OpeningParams → Option TableauDesc
  | .library k => some (.library k)
  | .johnson j => some (.johnson j)
  | .eval _ => none

/-- **The numbers of a library tableau** (`TableauKey.cert`). -/
def TableauKey.nums : TableauKey → TableauNums
  | .gf128K265R2 =>
    { rate := 12, nreq := 63, blockEnc := 3722, nrep := 2, r := 63,
      split := true, agree := 923, exceptions := 94114354793 }
  | .gf128K282R2 =>
    { rate := 12, nreq := 63, blockEnc := 3955, nrep := 2, r := 63,
      split := true, agree := 982, exceptions := 41166706213 }
  | .gf128K300R2 =>
    { rate := 12, nreq := 63, blockEnc := 4203, nrep := 2, r := 63,
      split := true, agree := 1044, exceptions := 50940304454 }
  | .gf256K339R2 =>
    { rate := 12, nreq := 128, blockEnc := 4746, nrep := 2, r := 128,
      split := true, agree := 1179, exceptions := 108518123392 }
  | .fq20K271 =>
    { rate := 12, nreq := 127, blockEnc := 3799, nrep := 1, r := 127,
      split := true, agree := 944, exceptions := 23020764629 }
  | .falconNativeROMA =>
    { rate := 5, nreq := 90, blockEnc := 2369, nrep := 2, r := 90,
      split := true, agree := 758, exceptions := 34023420758 }
  | .falconRingNativeROMA =>
    { rate := 5, nreq := 89, blockEnc := 2105, nrep := 2, r := 89,
      split := true, agree := 673, exceptions := 51456804230 }
  | .gold2K512R2 =>
    { rate := 5, nreq := 96, blockEnc := 3583, nrep := 2, r := 96,
      split := true, agree := 1147, exceptions := 101777974921 }
  | .gold4K512 =>
    { rate := 6, nreq := 201, blockEnc := 4095, nrep := 1, r := 201,
      split := true, agree := 1418, exceptions := 1030262 }
  | .gold4K512R2 =>
    { rate := 6, nreq := 175, blockEnc := 4095, nrep := 2, r := 175,
      split := true, agree := 1257, exceptions := 118174498727 }
  | .gold4K1024 =>
    { rate := 6, nreq := 214, blockEnc := 8191, nrep := 1, r := 214,
      split := true, agree := 2918, exceptions := 1020592 }

/-- **The numbers of a Johnson tableau**, with the mask test. -/
def JohnsonDesc.nums (j : JohnsonDesc) : TableauNums :=
  { rate := j.rate, nreq := j.nreq, blockEnc := j.blockEnc, nrep := j.nrep, r := j.r, split := true,
    agree := j.agree, exceptions := j.exceptions }

/-- **The numbers of a tableau descriptor.** -/
def TableauDesc.nums : TableauDesc → TableauNums
  | .library k => k.nums
  | .johnson j => j.nums

/-- **Two tableaus' numbers are equal**, compared field by field. -/
def TableauNums.sameB (t u : TableauNums) : Bool :=
  t.rate == u.rate && t.nreq == u.nreq && t.blockEnc == u.blockEnc && t.nrep == u.nrep &&
    t.r == u.r && t.split == u.split && t.agree == u.agree && t.exceptions == u.exceptions

theorem TableauNums.sameB_iff {t u : TableauNums} : t.sameB u = true ↔ t = u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := t
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := u
  simp only [sameB, Bool.and_eq_true, beq_iff_eq, TableauNums.mk.injEq, and_assoc]

/-- **The opening parameters give the tableau numbers `t`**: they name a Ligero tableau
(`OpeningParams.tableau?`) whose numbers are `t`; false for the evaluation test. -/
def OpeningParams.matchesB (o : OpeningParams) (t : TableauNums) : Bool :=
  match o.tableau? with
  | some D => D.nums.sameB t
  | none => false

/-- **The opening parameters of domain `d` give the tableau numbers `t`**: the parameters have a
domain `d` and its opening parameters give `t` (`OpeningParams.matchesB`). -/
def ProofParams.openingMatchesB (P : ProofParams) (d : Nat) (t : TableauNums) : Bool :=
  match P.domains[d]? with
  | some p => p.opening.matchesB t
  | none => false

/-- **The opening parameters of domain `d` give the tableau numbers `t`**, as statements. -/
structure ProofParams.OpeningMatches (P : ProofParams) (d : Nat) (t : TableauNums) : Prop where
  /-- The parameters have a domain `d`. -/
  domain : d < P.domains.length
  /-- Its opening parameters name a Ligero tableau with the numbers `t`. -/
  nums_eq : P.domains[d].opening.tableau?.map TableauDesc.nums = some t

theorem ProofParams.openingMatchesB_iff {P : ProofParams} {d : Nat} {t : TableauNums} :
    P.openingMatchesB d t = true ↔ P.OpeningMatches d t := by
  unfold openingMatchesB
  constructor
  · intro h
    split at h
    · rename_i p hp
      obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 hp
      refine ⟨hd, ?_⟩
      unfold OpeningParams.matchesB at h
      split at h
      · rename_i D hD
        rw [hD, Option.map_some, TableauNums.sameB_iff.1 h]
      · cases h
    · cases h
  · rintro ⟨hd, he⟩
    rw [List.getElem?_eq_getElem hd]
    show P.domains[d].opening.matchesB t = true
    unfold OpeningParams.matchesB
    split
    · rename_i D hD
      rw [hD, Option.map_some, Option.some.injEq] at he
      exact TableauNums.sameB_iff.2 he
    · rename_i hD
      rw [hD] at he
      cases he

instance (P : ProofParams) (d : Nat) (t : TableauNums) : Decidable (P.OpeningMatches d t) :=
  decidable_of_iff _ ProofParams.openingMatchesB_iff

end GordieHowe
