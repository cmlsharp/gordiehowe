-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.EvalOpening
public import GordieHowe.ProofSystem.FieldProof.OpeningTranscript
public import GordieHowe.ProofSystem.FieldProof.OutsideReader

@[expose] public section

/-!
# The transcript data of the evaluation test

The codecs, readers, leaf codec and counts of a setup of the evaluation test
(`PolyTest.Eval.Setup`) as the transcript data of its opening test (`Setup.toTranscript`), with
their laws (`Setup.transcriptLaws`), at a reader of the first round's challenges
(`Eval.FirstRound`): the field's own reader when the first challenge is any field element
(`FirstRound.field`), the field reader avoiding the listed elements when it is a field element
outside them (`FirstRound.avoid`, from the reader of the field outside listed elements,
`FieldProof.outsideReader`).

* **The commit rounds**: the batching challenge, `R (s + 1)` field elements granted their stream
  bytes, and `H1`, one array of `k + s` field elements.
* **The proof phase**, in order: `(γ, α)`, `nW + nL` field elements, granted the larger of `g` and
  their stream bytes; `σ`, one field element; `ρ`, one field element; `ν` rounds, each the
  coefficients `(c_0, c_2)` (two field elements) and a challenge, read by the first-round reader in
  the first round and by the field reader after it; `E`, one array of `k` field elements; the
  column query, `t` of the `N` columns (`CReader.choose`).
* **The leaves**: a column of the committed rows (`fstar`, the data rows).

The model grants the batching challenge's point and the `(γ, α)` point four times their elements'
bytes (`FieldProof.OpeningTest.elemsGrant`), as the implementation extends those points'
budgets; the other points are ungranted.
-/

namespace GordieHowe.PolyTest.Eval

open IOP GordieHowe.SPBCS GordieHowe.SPBCS.SpecReaders GKR.Schedule HashCircuit.Skip
open Commit (Rows Column commitSpec TestChallenge)
open FieldProof.OpeningTest (elemsGrant)
open FieldProof (outsideSet OutsideLoadOk outsideReader)

/-! ### The reader of the first round's challenges -/

/-- **A reader of the first round's challenges** `Ch₁` that grants nothing. -/
structure FirstRound (K Ch₁ : Type) where
  /-- The reader. -/
  reader : CReader Ch₁
  /-- It grants nothing. -/
  grant_eq : reader.grant = 0

/-- **The field's own reader** `r`, granting nothing: the first round's challenges are field
elements. -/
def FirstRound.field {K : Type} (r : CReader K) (h : r.grant = 0) : FirstRound K K where
  reader := r
  grant_eq := h

/-- **The field reader avoiding the listed elements**: the first round's challenges are field
elements outside `outsideSet K e`, read by the reader of `rd` outside them (`outsideReader`,
reading `d` where it rejects). -/
def FirstRound.avoid {K : Type} [Field K] [Fintype K] [DecidableEq K] (e : List ℕ)
    (rd : CReader K) (hrd : OutsideLoadOk rd e) (hgrant : rd.grant = 0)
    (d : FieldProof.Outside (outsideSet K e)) :
    FirstRound K (FieldProof.Outside (outsideSet K e)) where
  reader := outsideReader rd e hrd d
  grant_eq := hgrant

/-- The reader avoiding the listed elements has the load `⟨D + 1, b + 1⟩` at `rd`'s `D` and
`b`. -/
theorem FirstRound.avoid_load {K : Type} [Field K] [Fintype K] [DecidableEq K] {e : List ℕ}
    {rd : CReader K} {hrd : OutsideLoadOk rd e} {hgrant : rd.grant = 0}
    {d : FieldProof.Outside (outsideSet K e)} :
    (FirstRound.avoid e rd hrd hgrant d).reader.load =
      ⟨rd.load.draws + 1, rd.load.bytes + 1⟩ := rfl

section Setup

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {N R nL : ℕ} {C : RSCode K N}
  {P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C}
  {ι Q Lin : Type} [Fintype ι] [Fintype Q] [Fintype Lin]
  {products : Ligero.Routing.ProductLayout ι Q} {np : ℕ}

end Setup

/-! ### Codecs and readers of the rounds -/

section Rounds

variable {K : Type} [Field K] {fb B : ℕ}

/-- The codecs of `k` alternating rounds of two field elements and a challenge. -/
def altWrites (FB : Codec.FieldBytes K fb) (h : 2 * (1 + fb) ≤ B) :
    (k : ℕ) → SpecWrites (alt (K × K) K k) B
  | 0 => SpecWrites.ofNone fun i => i.elim0
  | k + 1 => SpecWrites.one (WriteCodec.fieldPair FB) ((WriteCodec.fieldPair_B FB).trans_le h) ++
      (SpecWrites.oneV (M := K) (B := B) ++ altWrites FB h k)

/-- The codecs of the sumcheck rounds: each round's two coefficients. -/
def evalRoundsWrites (Ch₁ : Type) (FB : Codec.FieldBytes K fb) (h : 2 * (1 + fb) ≤ B) :
    (ν : ℕ) → SpecWrites (evalRounds K Ch₁ ν) B
  | 0 => SpecWrites.ofNone fun i => i.elim0
  | ν + 1 => SpecWrites.one (WriteCodec.fieldPair FB) ((WriteCodec.fieldPair_B FB).trans_le h) ++
      (SpecWrites.oneV (M := Ch₁) (B := B) ++ altWrites FB h ν)

variable [Fintype K] (r : CReader K)

/-- The readers of `k` alternating rounds: each challenge by the field reader. -/
def altReaders : (k : ℕ) → SpecReaders (alt (K × K) K k)
  | 0 => SpecReaders.empty
  | k + 1 => SpecReaders.oneP (K × K) ++ (SpecReaders.one K r ++ altReaders k)

/-- The readers of the sumcheck rounds: the first challenge by the first-round reader, the
others by the field reader. -/
def evalRoundsReaders {Ch₁ : Type} (FR : FirstRound K Ch₁) :
    (ν : ℕ) → SpecReaders (evalRounds K Ch₁ ν)
  | 0 => SpecReaders.empty
  | ν + 1 => SpecReaders.oneP (K × K) ++ (SpecReaders.one Ch₁ FR.reader ++ altReaders r ν)

omit [Field K] [Fintype K] in
/-- **Every reader of `k` alternating rounds has load at most `L`** when the field reader's load
is at most `L`. -/
theorem altReaders_allLoads {L : Load} (h : r.load ≤ L) :
    ∀ k, (altReaders r k).AllLoads (· ≤ L)
  | 0 => fun i => i.1.elim0
  | k + 1 => SpecReaders.append_allLoads (SpecReaders.oneP_allLoads _ _)
      (SpecReaders.append_allLoads (SpecReaders.one_allLoads _ h) (altReaders_allLoads h k))

omit [Field K] [Fintype K] in
/-- **Every reader of the sumcheck rounds has load at most `L`** when the field reader's and the
first-round reader's loads are at most `L`. -/
theorem evalRoundsReaders_allLoads {Ch₁ : Type} (FR : FirstRound K Ch₁) {L : Load}
    (h : r.load ≤ L) (hf : FR.reader.load ≤ L) :
    ∀ ν, (evalRoundsReaders r FR ν).AllLoads (· ≤ L)
  | 0 => fun i => i.1.elim0
  | ν + 1 => SpecReaders.append_allLoads (SpecReaders.oneP_allLoads _ _)
      (SpecReaders.append_allLoads (SpecReaders.one_allLoads _ hf) (altReaders_allLoads r h ν))

variable {r}

omit [Field K] [Fintype K] in
/-- **The readers of `k` alternating rounds grant nothing** when the field reader grants
nothing. -/
theorem altReaders_ungranted (hr : r.grant = 0) : ∀ k, (altReaders r k).Ungranted
  | 0 => fun i => i.1.elim0
  | k + 1 => AllGranted.append (Ungranted.oneP _)
      (AllGranted.append (AllGranted.one _ hr) (altReaders_ungranted hr k))

omit [Field K] [Fintype K] in
/-- **The readers of the sumcheck rounds grant nothing** when the field reader grants nothing (so
does the first-round reader, `FirstRound.grant_eq`). -/
theorem evalRoundsReaders_ungranted {Ch₁ : Type} (FR : FirstRound K Ch₁) (hr : r.grant = 0) :
    ∀ ν, (evalRoundsReaders r FR ν).Ungranted
  | 0 => fun i => i.1.elim0
  | _ + 1 => AllGranted.append (Ungranted.oneP _)
      (AllGranted.append (AllGranted.one _ FR.grant_eq) (altReaders_ungranted hr _))

end Rounds

/-! ### The transcript data -/

namespace Setup

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {N R nL : ℕ} {C : RSCode K N}
  {P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C}
  {ι Q Lin : Type} [Fintype ι] [Fintype Q] [Fintype Lin]
  {products : Ligero.Routing.ProductLayout ι Q} {np : ℕ} {Ch₁ : Type} [Fintype Ch₁]
  [Inhabited Ch₁] [DecidableEq Ch₁] {Ctx : Type}
  (S : Setup C P products Lin nL np Ch₁) (rows : Ctx → Lin → AffineForm K ι)
  (FR : FirstRound K Ch₁) (fb : ℕ)

/-- A column of the committed rows as `fstar` and the data rows. -/
def columnEquiv : Column K R ≃ K × (Fin R → K) where
  toFun c := (c.fstar, c.data)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The transcript data of the evaluation test** at the first-round reader `FR` and field
width `fb`.

* The codecs: `σ` one field element; each round's coefficients two; `E` one array of `k`
  elements; `H1` one array of `k + s` elements. The challenges have no codec.
* The readers: the batching challenge `R (s + 1)` field elements, its point granted the stream
  bytes of its elements (`elemsGrant`); `(γ, α)` `nW + nL` field elements, granted the larger of
  the program's grant `g` and their stream bytes; `ρ` and the later rounds' challenges one field
  element; the first round's challenge by `FR`; the column query `t` of the `N` columns.
* The leaf codec serializes the whole column, `fstar` and the data rows; an implementation may
  transmit fewer entries of an opened column, the verifier recomputing the others.
* The load bound: `nW + nL` field elements, one field element, the first-round reader's load, or
  the column query's draws.
* The numbers: `t` of `N` leaves queried, `nW + nL` and `R (s + 1)` field elements, two commit
  rounds and `3 + 2ν + 2` proof-phase rounds; the two grants. -/
def toTranscript : (S.toOpening rows).Transcript where
  writeBytes fb := max (1 + fb) (max (2 * (1 + fb)) (9 + C.k * fb))
  writes {fb B} FB h :=
    (SpecWrites.oneV (M := TestChallenge K S.nW nL) (B := B) ++
      (SpecWrites.one (WriteCodec.fieldElem FB) ((le_max_left _ _).trans h) ++
        SpecWrites.oneV (M := K) (B := B))) ++
    (evalRoundsWrites Ch₁ FB ((le_max_left _ _).trans ((le_max_right _ _).trans h)) S.ν ++
      (SpecWrites.one (WriteCodec.fieldArray FB C.k)
          (((WriteCodec.fieldArray_B FB C.k).trans_le (le_max_right _ _)).trans
            ((le_max_right _ _).trans h)) ++
        SpecWrites.oneV (M := Ligero.Tableau.Query N S.t) (B := B)))
  commitWriteBytes fb := 9 + (C.k + S.s) * fb
  commitWrites FB h :=
    { write
        | ⟨⟨0, _⟩, h0⟩ => absurd h0 (by
          change ¬(if (0 : ℕ) = 0 then Direction.V_to_P else Direction.P_to_V) = Direction.P_to_V
          decide)
        | ⟨⟨1, _⟩, _⟩ => WriteCodec.fieldArray FB (C.k + S.s)
      le
        | ⟨⟨0, _⟩, h0⟩ => absurd h0 (by
          change ¬(if (0 : ℕ) = 0 then Direction.V_to_P else Direction.P_to_V) = Direction.P_to_V
          decide)
        | ⟨⟨1, _⟩, _⟩ => (WriteCodec.fieldArray_B FB (C.k + S.s)).trans_le h }
  readers r g :=
    (SpecReaders.one (TestChallenge K S.nW nL)
        (((CReader.pi S.nW r).prod (CReader.pi nL r)).extend (max g (elemsGrant (S.nW + nL) fb))) ++
      (SpecReaders.oneP K ++ SpecReaders.one K r)) ++
    (evalRoundsReaders r FR S.ν ++
      (SpecReaders.oneP (EvalResponse K C.k) ++
        SpecReaders.one (Ligero.Tableau.Query N S.t) (CReader.choose N S.t S.t_le)))
  commitReaders r
    | ⟨⟨0, _⟩, _⟩ =>
      (CReader.pi R (CReader.pi (S.s + 1) r)).extend (elemsGrant (R * (S.s + 1)) fb)
    | ⟨⟨1, _⟩, h⟩ => absurd h (by
      change ¬(if (1 : ℕ) = 0 then Direction.V_to_P else Direction.P_to_V) = Direction.V_to_P
      decide)
  leafCodec FB :=
    ((Codec.fieldElem FB).prod (Codec.fieldArray FB R)).mapEquiv columnEquiv
  leafBytes fb := (1 + fb) + (9 + R * fb)
  queries := S.t
  leaves := N
  testElems := S.nW + nL
  commitElems := R * (S.s + 1)
  loadBound r :=
    (((r.load.nsmul (S.nW + nL)).max r.load).max FR.reader.load).max
      ⟨S.t, Rejection.byteLen N⟩
  nCommit := 2
  nProof := (1 + (1 + 1)) + (roundLength S.ν + (1 + 1))
  commitGrant := elemsGrant (R * (S.s + 1)) fb
  proofGrant := elemsGrant (S.nW + nL) fb

/-- **The laws of the evaluation test's transcript data.** -/
theorem transcriptLaws : (S.toTranscript rows FR fb).Laws where
  length_ser_leafCodec_le FB c := by
    change ((((Codec.fieldElem FB).prod (Codec.fieldArray FB R)).mapEquiv columnEquiv).ser
      c).length ≤ _
    simp only [Codec.mapEquiv, Codec.mapPartial, Codec.prod, List.length_append,
      Codec.length_ser_fieldArray, Codec.length_ser_fieldElem]
    exact le_rfl
  card_queries ch := by
    change (Finset.univ.map (chQuery ch)).card = S.t
    simp
  nLeaves_eq := rfl
  nc_eq := rfl
  n_eq := rfl
  readers_allLoads r g := by
    have h1 : r.load ≤ (S.toTranscript rows FR fb).loadBound r :=
      (((Load.le_max_right _ _).trans (Load.le_max_left _ _)).trans (Load.le_max_left _ _))
    have hf : FR.reader.load ≤ (S.toTranscript rows FR fb).loadBound r :=
      (Load.le_max_right _ _).trans (Load.le_max_left _ _)
    have ht :
        (((CReader.pi S.nW r).prod (CReader.pi nL r)).extend
          (max g (elemsGrant (S.nW + nL) fb))).load ≤
        (S.toTranscript rows FR fb).loadBound r :=
      le_trans (b := r.load.nsmul (S.nW + nL))
        (Load.Le.mk (by simp [Load.add, Load.nsmul, add_mul]) (by simp [Load.add, Load.nsmul]))
        (((Load.le_max_left _ _).trans (Load.le_max_left _ _)).trans (Load.le_max_left _ _))
    have hq : (CReader.choose N S.t S.t_le).load ≤ (S.toTranscript rows FR fb).loadBound r :=
      le_trans (b := ⟨S.t, Rejection.byteLen N⟩) (Load.Le.mk (by simp) le_rfl)
        (Load.le_max_right _ _)
    exact SpecReaders.append_allLoads
      (SpecReaders.append_allLoads (SpecReaders.one_allLoads _ ht)
        (SpecReaders.append_allLoads (SpecReaders.oneP_allLoads _ _)
          (SpecReaders.one_allLoads _ h1)))
      (SpecReaders.append_allLoads (evalRoundsReaders_allLoads r FR h1 hf S.ν)
        (SpecReaders.append_allLoads (SpecReaders.oneP_allLoads _ _)
          (SpecReaders.one_allLoads _ hq)))
  readers_last r g i hi := by
    change (i.1 : ℕ) + 1 = (1 + (1 + 1)) + (roundLength S.ν + (1 + 1)) at hi
    obtain ⟨j, hj, e⟩ := SpecReaders.append_load_of_le
      (SpecReaders.one (TestChallenge K S.nW nL)
          (((CReader.pi S.nW r).prod (CReader.pi nL r)).extend (max g (elemsGrant (S.nW + nL) fb))) ++
        (SpecReaders.oneP K ++ SpecReaders.one K r))
      (evalRoundsReaders r FR S.ν ++
        (SpecReaders.oneP (EvalResponse K C.k) ++
          SpecReaders.one (Ligero.Tableau.Query N S.t) (CReader.choose N S.t S.t_le))) i
      (by omega)
    obtain ⟨k, hk, e'⟩ := SpecReaders.append_load_of_le (evalRoundsReaders r FR S.ν)
      (SpecReaders.oneP (EvalResponse K C.k) ++
        SpecReaders.one (Ligero.Tableau.Query N S.t) (CReader.choose N S.t S.t_le)) j (by omega)
    obtain ⟨m, -, e''⟩ := SpecReaders.append_load_of_le (SpecReaders.oneP (EvalResponse K C.k))
      (SpecReaders.one (Ligero.Tableau.Query N S.t) (CReader.choose N S.t S.t_le)) k (by omega)
    refine (e.trans (e'.trans e'')).le.trans ?_
    exact Load.Le.mk (Nat.mul_one _).le le_rfl
  commitReaders_allLoads r
    | ⟨⟨0, _⟩, _⟩ => (CReader.pi_pi_load R (S.s + 1) r).le
    | ⟨⟨1, _⟩, h⟩ => absurd h (by
      change ¬(if (1 : ℕ) = 0 then Direction.V_to_P else Direction.P_to_V) = Direction.V_to_P
      decide)
  maxGrant_readers {r} hr g := by
    change ((SpecReaders.one (TestChallenge K S.nW nL)
        (((CReader.pi S.nW r).prod (CReader.pi nL r)).extend (max g (elemsGrant (S.nW + nL) fb))) ++
      (SpecReaders.oneP K ++ SpecReaders.one K r)) ++
    (evalRoundsReaders r FR S.ν ++
      (SpecReaders.oneP (EvalResponse K C.k) ++
        SpecReaders.one (Ligero.Tableau.Query N S.t) (CReader.choose N S.t S.t_le)))).maxGrant =
      max g (elemsGrant (S.nW + nL) fb)
    rw [maxGrant_append, maxGrant_append, maxGrant_append, maxGrant_append, maxGrant_append,
      maxGrant_one, maxGrant_one, maxGrant_one, (Ungranted.oneP K).maxGrant_eq,
      (Ungranted.oneP (EvalResponse K C.k)).maxGrant_eq,
      (evalRoundsReaders_ungranted FR hr S.ν).maxGrant_eq, CReader.extend_grant,
      CReader.prod_grant, CReader.pi_grant, CReader.pi_grant, CReader.choose_grant, hr]
    simp
  maxGrant_commitReaders {r} hr := by
    have hg : ((CReader.pi R (CReader.pi (S.s + 1) r)).extend
        (elemsGrant (R * (S.s + 1)) fb)).grant = elemsGrant (R * (S.s + 1)) fb := by
      rw [CReader.extend_grant, CReader.pi_grant, CReader.pi_grant, hr]
      simp
    refine le_antisymm (maxGrant_le_iff.2 fun i => ?_) ?_
    · match i with
      | ⟨⟨0, _⟩, _⟩ => exact hg.le
      | ⟨⟨1, _⟩, h⟩ => exact absurd h (by
        change ¬(if (1 : ℕ) = 0 then Direction.V_to_P else Direction.P_to_V) = Direction.V_to_P
        decide)
    · exact hg.symm.le.trans
        (grant_le_maxGrant ((S.toTranscript rows FR fb).commitReaders r)
          ⟨⟨0, by change 0 < 2; decide⟩, rfl⟩)

/-- **The transcript data of the evaluation test with their laws** at the first-round reader
`FR` and field width `fb`. -/
def toData : (S.toOpening rows).Data where
  transcript := S.toTranscript rows FR fb
  laws := S.transcriptLaws rows FR fb

end Setup

end GordieHowe.PolyTest.Eval
