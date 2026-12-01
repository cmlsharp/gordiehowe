-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.FieldProof.NonzeroChallenge
public import GordieHowe.SPBCS.Sampler.AvoidTight

@[expose] public section

/-!
# The reader of a field element outside listed elements

The challenges drawn outside a listed set (`Outside`) are read by one reader: the field reader
repeated until its value is outside the set (`outsideReader`, the tight avoidance
`SPBCS.CReader.avoidTight`), under a load condition on the field reader (`OutsideLoadOk`). The
listed set is the field elements `m · 1` of a list of naturals (`outsideSet`). The nonzero
challenges are the elements outside `{0}` (`nonzeroReader`).

Used by the evaluation test's first round (outside `{1}`) and by the terminal challenges of the
batch's linear terminal and of the single-hand GKR (outside `{0}`).
-/

namespace GordieHowe.FieldProof

open GordieHowe.SPBCS

/-- **The elements a reader excludes**: the field elements `m · 1` of the listed naturals `e`. -/
def outsideSet (K : Type) [Field K] [DecidableEq K] (e : List ℕ) : Finset K :=
  (e.map (Nat.cast : ℕ → K)).toFinset

/-- The listing of `outsideSet K e`: the listed elements without repetition. -/
def outsideListing (K : Type) [Field K] [DecidableEq K] (e : List ℕ) :
    (outsideSet K e).Listing :=
  ⟨(e.map (Nat.cast : ℕ → K)).dedup, List.nodup_dedup _, fun x => by simp [outsideSet]⟩

/-- **The load condition of a field reader outside the listed elements** `e`: the tight
avoidance's side condition `2 (D + 1) (2 b + 3)^D |outsideSet K e| ≤ |K|` at the reader's `D`
draws of `b` bytes (`CReader.avoidTight`). The condition is sufficient for the reader's load
`⟨D + 1, b + 1⟩`: it bounds the retry's generating function. It is no property of the protocol,
and the implementation tests nothing like it: there a challenge point has one stream budget, and
passing it rejects. -/
def OutsideLoadOk {K : Type} [Field K] [Fintype K] [DecidableEq K] (r : CReader K)
    (e : List ℕ) : Prop :=
  2 * (r.load.draws + 1) * (2 * r.load.bytes + 3) ^ r.load.draws * (outsideSet K e).card ≤
    Fintype.card K

instance {K : Type} [Field K] [Fintype K] [DecidableEq K] (r : CReader K) (e : List ℕ) :
    Decidable (OutsideLoadOk r e) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- At most `e.length` elements are listed. -/
theorem card_outsideSet_le (K : Type) [Field K] [DecidableEq K] (e : List ℕ) :
    (outsideSet K e).card ≤ e.length :=
  (List.toFinset_card_le _).trans_eq (List.length_map _)

/-- The load condition from a bound `n` on the number of listed elements. -/
theorem OutsideLoadOk.of_length_le {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {r : CReader K} {e : List ℕ} {n : ℕ} (hn : e.length ≤ n)
    (h : 2 * (r.load.draws + 1) * (2 * r.load.bytes + 3) ^ r.load.draws * n ≤
      Fintype.card K) : OutsideLoadOk r e :=
  le_trans (Nat.mul_le_mul_left _ ((card_outsideSet_le K e).trans hn)) h

/-- **The reader of the field outside the listed elements** `e`: the rejection reader
`CReader.avoidTight` of `r` off `outsideSet K e`, reading `d` where it rejects, of load
`⟨D + 1, b + 1⟩`, uniform on the elements outside the listed ones (`outsideReader_uniform`). -/
def outsideReader {K : Type} [Field K] [Fintype K] [DecidableEq K] (r : CReader K) (e : List ℕ)
    (h : OutsideLoadOk r e) (d : Outside (outsideSet K e)) : CReader (Outside (outsideSet K e)) :=
  r.avoidTight (outsideSet K e) h (outsideListing K e) d

/-- The reader outside the listed elements has the load `⟨D + 1, b + 1⟩`. -/
@[simp] theorem outsideReader_load {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (r : CReader K) (e : List ℕ) (h : OutsideLoadOk r e) (d : Outside (outsideSet K e)) :
    (outsideReader r e h d).load = ⟨r.load.draws + 1, r.load.bytes + 1⟩ := rfl

/-- The reader outside the listed elements grants what the field reader grants. -/
@[simp] theorem outsideReader_grant {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (r : CReader K) (e : List ℕ) (h : OutsideLoadOk r e) (d : Outside (outsideSet K e)) :
    (outsideReader r e h d).grant = r.grant := rfl

/-- **The reader outside the listed elements is uniform** on the elements outside them at every
attempt bound. -/
theorem outsideReader_uniform {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (r : CReader K) (e : List ℕ) (h : OutsideLoadOk r e) (d : Outside (outsideSet K e)) (t : ℕ) :
    ((outsideReader r e h d).R t).Uniform :=
  (outsideReader r e h d).uniform' t

/-- **The first of `0, 1, …, |e|` outside the listed elements**, as a field element; `none` when
all of them are listed. -/
def outsideDefault? (K : Type) [Field K] [DecidableEq K] (e : List ℕ) :
    Option (Outside (outsideSet K e)) :=
  ((List.range (e.length + 1)).map (Nat.cast : ℕ → K)).findSome? fun x =>
    if h : x ∈ outsideSet K e then none else some ⟨x, h⟩

/-- The listed element `0` is the set `{0}`. -/
theorem outsideSet_zero (K : Type) [Field K] [DecidableEq K] : outsideSet K [0] = {0} := by
  simp [outsideSet]

/-- The listing of `{0}`. -/
def zeroListing (K : Type) [Field K] [DecidableEq K] : ({0} : Finset K).Listing :=
  ⟨[0], List.nodup_singleton _, fun x => by simp⟩

/-- **The load condition outside `{0}`** is the tight avoidance's side condition at `{0}`. -/
theorem OutsideLoadOk.zero {K : Type} [Field K] [Fintype K] [DecidableEq K] {r : CReader K}
    (h : OutsideLoadOk r [0]) :
    2 * (r.load.draws + 1) * (2 * r.load.bytes + 3) ^ r.load.draws * ({0} : Finset K).card ≤
      Fintype.card K := by
  have h' := h
  unfold OutsideLoadOk at h'
  rwa [outsideSet_zero] at h'

/-- **The reader of the nonzero field elements** (`NonzeroCh K`, the elements outside `{0}`): the
rejection reader `CReader.avoidTight` of `r` off `{0}` (the C++ `nonzero_challenge`: whole-field
draws repeated while zero), reading `1` where it rejects. -/
def nonzeroReader {K : Type} [Field K] [Fintype K] [DecidableEq K] (r : CReader K)
    (h : OutsideLoadOk r [0]) : CReader (NonzeroCh K) :=
  r.avoidTight {0} h.zero (zeroListing K) ⟨1, by simp⟩

/-- The reader of the nonzero elements has the load `⟨D + 1, b + 1⟩`. -/
@[simp] theorem nonzeroReader_load {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (r : CReader K) (h : OutsideLoadOk r [0]) :
    (nonzeroReader r h).load = ⟨r.load.draws + 1, r.load.bytes + 1⟩ := rfl

/-- The reader of the nonzero elements grants what the field reader grants. -/
@[simp] theorem nonzeroReader_grant {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (r : CReader K) (h : OutsideLoadOk r [0]) : (nonzeroReader r h).grant = r.grant := rfl

end GordieHowe.FieldProof
