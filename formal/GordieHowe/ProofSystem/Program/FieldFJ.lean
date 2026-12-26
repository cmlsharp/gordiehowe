-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldProofSystem
public import GordieHowe.ProofSystem.Program.FieldForkCodecs
public import GordieHowe.ProofSystem.Program.FieldForkSizes
public import GordieHowe.ProofSystem.Program.FieldForkFreeCodecs
public import GordieHowe.ProofSystem.Program.Transcript.TranscriptData
public import GordieHowe.Foundations.ToMathlib.FinGetElem
public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Charges
public import GordieHowe.ProofSystem.FieldProof.OutsideReader
public import GordieHowe.ProofSystem.Program.DomainCharges

@[expose] public section

/-!
# GordieHowe: the series–parallel transcript of a program on the generic per-field domain proofs

The C++ series–parallel transcript (`GordieHowe.SPBCS.ProofSystemTranscript`) of the multi-circuit IOP with forked
domains on the generic per-field domain proofs (`GordieHowe.RealizedProgram.ProofSystem.fieldBranches`), from the program's own
parts (label, statement codec, branch names, the phases' codecs and readers) and every domain's
field codec (`GordieHowe.RealizedProgram.FieldCodec`) and size bounds (`GordieHowe.RealizedProgram.ForkFits`):

* **the transcript** (`GordieHowe.RealizedProgram.ProofSystem.fieldForkTranscript`): every domain's commit rounds, branches, join
  and leaves by `FieldForkCodecs`, and a declared largest grant;
* **the largest grant** (`GordieHowe.RealizedProgram.ProofSystem.sup_fieldForkTranscript_maxGrant`):
  when the fields' readers grant nothing, the largest grant of a round is at most the application
  phase's, the joins', the Frobenius responses' points', the opening tests' and the branches' (the
  single-hand GKR's weights points) at the circuits' shapes, plus the largest test bytes of a
  grind (`GordieHowe.RealizedProgram.ProofSystem.fieldForkGrant`,
  `GordieHowe.RealizedProgram.ProofSystem.grindGrant`);
* **the loads** (`GordieHowe.RealizedProgram.ProofSystem.fieldForkLoads`,
  `GordieHowe.RealizedProgram.ProofSystem.fieldForkLoadsGranted`): every round's load within its
  domain's load figure (`FieldReady.loadFig`), or at its grant (the single-hand GKR's weights
  points, the first combination), the phases' given; a ground round's load is its load without
  grinding after one draw of the test bytes (`CReader.widen`), the column point's within the load
  figure (`FieldReady.add_le_columnLoad`) and a ground phase's given
  (`GordieHowe.RealizedProgram.ProofSystem.fieldPoints_good`);
* **the round errors** (`GordieHowe.RealizedProgram.ProofSystem.fieldForkError_le`): every
  domain's commit rounds within its opening test's commit charges, a batch branch's rounds within
  the batch's summed errors, GKR's rounds within its form's charges (`branchError_le`), and the
  join's combinations, Frobenius response, opening test and column query each within its own term,
  as `FieldRoundsLeOf` lists them;
* **the queries and the leaves** (`GordieHowe.RealizedProgram.ProofSystem.fieldIop_queries`, `GordieHowe.RealizedProgram.ProofSystem.fieldIop_nLeaves`);
* **the rounds of the branches** (`GordieHowe.RealizedProgram.colsIP_n`, `GordieHowe.RealizedProgram.mergedIP_n`,
  `GordieHowe.RealizedProgram.gkrBranch_n`).
-/

namespace GordieHowe.RealizedProgram.ProofSystem.IOP

open GordieHowe.IOP IOP.ProtocolSpec IOP.SPTerm SPBCS

variable {Stmt W : Type} {rel : Set (Stmt × W)} (C : IOP Stmt W rel)

/-- **Every component's readers without grinding at their grants** satisfy `good` when the
domains' commit rounds', the application phase's, the branches' and the join parts' do (as
`baseReadersOf_allLoads`). -/
theorem baseReadersOf_allGranted {rr : ∀ d, SpecReaders (C.circuit d).commitRounds}
    {rApp : SpecReaders C.app.spec} {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)}
    {rjn : ∀ d, SpecReaders (C.circuit d).join} {good : ℕ → SPBCS.Load → Prop}
    (hr : ∀ d, (rr d).AllGranted good) (happ : rApp.AllGranted good)
    (hbr : ∀ d b, (rbr d b).AllGranted good) (hjn : ∀ d, (rjn d).AllGranted good) :
    ∀ j, (C.baseReadersOf rr rApp rbr rjn j).AllGranted good
  | .pre => SpecReaders.AllGranted.append (r₁ := fun c => (commitSpec.not_challengeIdx c).elim)
      (fun c => (commitSpec.not_challengeIdx c).elim)
      (SpecReaders.AllGranted.append (SpecReaders.AllGranted.appendN C.m hr) happ)
  | .br d b => hbr d b
  | .jn d => hjn d

/-! ### The readers with grinding at the composite's points -/

/-- **The word readers at the composite's points** (`GrindRoles.ofPointsWordReader`): the test
bytes of a point's bits at its round (`lib/random/transcript.h:157-184`), nothing elsewhere. -/
abbrev pointWordReaders : ∀ j (i : (C.base j).ChallengeIdx), (C.grind j i.1).WordReader :=
  fun j i => GrindRoles.ofPointsWordReader C.base C.points j i.1

/-- **No challenge round carries a nonce** (`GrindRoles.WF`, `GrindRoles.ofPoints_wf`): a nonce
sits on the prover round before its check. -/
theorem grind_ne_nonce (j : C.shape.Idx) (i : (C.base j).ChallengeIdx) (nb : ℕ) :
    C.grind j i.1 ≠ .nonce nb := fun h => by
  have hwf := GrindRoles.ofPoints_wf C.base C.points j
  obtain ⟨i', c, hi', hc⟩ := hwf.nonce_before_check i.1 nb h
  obtain ⟨j', -, hj', hd, -⟩ := hwf.check_after_nonce i' c hc
  obtain rfl : j' = i.1 := Fin.ext (by omega)
  rw [i.2] at hd
  cases hd

/-- **A `check` round is the round of one of the composite's points**, and its word reader reads
the test bytes of the point's bits (`GrindRound.pointWordReader`). -/
theorem exists_point_of_check {j : C.shape.Idx} {i : Fin (C.rounds j)} {c : GrindingCheck}
    (h : C.grind j i = .check c) :
    ∃ g, (j, g) ∈ C.points ∧ g.round = i.1 ∧
      (C.grind j i).wordLen (GrindRoles.ofPointsWordReader C.base C.points j i) =
        grindTestBytes g.bits := by
  have key : ∀ (a b : Option GrindPoint),
      (a.map fun g => GrindRound.check (GrindingCheck.powBytes g.bits)).getD
          ((b.map fun g => GrindRound.nonce g.nonceBytes).getD .off) = .check c →
        ∃ g, a = some g ∧
          GrindRound.wordLen _ (GrindRound.pointWordReader a b) = grindTestBytes g.bits := by
    rintro (_ | g) (_ | g') hc
    · cases hc
    · cases hc
    · exact ⟨g, rfl, rfl⟩
    · exact ⟨g, rfl, rfl⟩
  let pts := C.points.filterMap fun p => if p.1 = j then some p.2 else none
  obtain ⟨g, ha, hw⟩ := key ((C.base j).pointAt pts i) ((C.base j).nextPoint pts i) h
  unfold ProtocolSpec.pointAt at ha
  obtain ⟨hf, -⟩ := Option.filter_eq_some_iff.mp ha
  have hr := List.find?_some hf
  have hm := List.mem_of_find?_eq_some hf
  obtain ⟨p, hp, hpg⟩ := List.mem_filterMap.1 hm
  split_ifs at hpg with hpj
  cases hpg
  exact ⟨p.2, hpj ▸ hp, by simpa using hr, hw⟩

/-- **The load of a round with role `off`** is its load without grinding. -/
theorem readersOf_load_of_off {rr : ∀ d, SpecReaders (C.circuit d).commitRounds}
    {rApp : SpecReaders C.app.spec} {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)}
    {rjn : ∀ d, SpecReaders (C.circuit d).join}
    {wr : ∀ j (i : (C.base j).ChallengeIdx), (C.grind j i.1).WordReader} {j : C.shape.Idx}
    {i : (C.P j).ChallengeIdx} (h : C.grind j i.1 = .off) :
    (C.readersOf rr rApp rbr rjn wr j i).load = (C.baseReadersOf rr rApp rbr rjn j ⟨i.1, i.2⟩).load := by
  have key : ∀ {α : Type} {_ : Fintype α} (g : GrindRound) (w : g.WordReader) (r : CReader α),
      g = .off → (CReader.widen g w r).load = r.load := by
    rintro α _ g w r rfl
    rfl
  exact key _ _ _ h

/-- **The load of a `check` round** (`CReader.widen_load_check`): one draw of the word's bytes,
then its load without grinding. -/
theorem readersOf_load_of_check {rr : ∀ d, SpecReaders (C.circuit d).commitRounds}
    {rApp : SpecReaders C.app.spec} {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)}
    {rjn : ∀ d, SpecReaders (C.circuit d).join}
    {wr : ∀ j (i : (C.base j).ChallengeIdx), (C.grind j i.1).WordReader} {j : C.shape.Idx}
    {i : (C.P j).ChallengeIdx} {c : GrindingCheck} (h : C.grind j i.1 = .check c) :
    (C.readersOf rr rApp rbr rjn wr j i).load =
      SPBCS.Load.add ⟨1, (C.grind j i.1).wordLen (wr j ⟨i.1, i.2⟩)⟩
        (C.baseReadersOf rr rApp rbr rjn j ⟨i.1, i.2⟩).load := by
  have key : ∀ {α : Type} {_ : Fintype α} (g : GrindRound) (w : g.WordReader) (r : CReader α),
      g = .check c → (CReader.widen g w r).load = SPBCS.Load.add ⟨1, g.wordLen w⟩ r.load := by
    rintro α _ g w r rfl
    rfl
  exact key _ _ _ h

/-- **The grant of a round** (`CReader.widen_grant`): its grant without grinding and the bytes of
its word. -/
theorem readersOf_grant {rr : ∀ d, SpecReaders (C.circuit d).commitRounds}
    {rApp : SpecReaders C.app.spec} {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)}
    {rjn : ∀ d, SpecReaders (C.circuit d).join}
    {wr : ∀ j (i : (C.base j).ChallengeIdx), (C.grind j i.1).WordReader} (j : C.shape.Idx)
    (i : (C.P j).ChallengeIdx) :
    (C.readersOf rr rApp rbr rjn wr j i).grant =
      (C.baseReadersOf rr rApp rbr rjn j ⟨i.1, i.2⟩).grant +
        (C.grind j i.1).wordLen (wr j ⟨i.1, i.2⟩) := by
  have key : ∀ {α : Type} {_ : Fintype α} (g : GrindRound) (w : g.WordReader) (r : CReader α),
      (CReader.widen g w r).grant = r.grant + g.wordLen w :=
    fun g w r => CReader.widen_grant g w r
  exact key _ _ _

/-- **Every component's loads satisfy `good`** when they do without grinding and every point's
round does with one more draw of the point's test bytes (`grindTestBytes`). -/
theorem readersOf_allLoads {rr : ∀ d, SpecReaders (C.circuit d).commitRounds}
    {rApp : SpecReaders C.app.spec} {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)}
    {rjn : ∀ d, SpecReaders (C.circuit d).join} {good : SPBCS.Load → Prop}
    (hbase : ∀ j, (C.baseReadersOf rr rApp rbr rjn j).AllLoads good)
    (hpoint : ∀ j g, (j, g) ∈ C.points → ∀ i : (C.base j).ChallengeIdx, (i.1 : ℕ) = g.round →
      good (SPBCS.Load.add ⟨1, grindTestBytes g.bits⟩ (C.baseReadersOf rr rApp rbr rjn j i).load)) :
    ∀ j, (C.readersOf rr rApp rbr rjn C.pointWordReaders j).AllLoads good := fun j i => by
  rcases hg : C.grind j i.1 with _ | nb | c
  · rw [C.readersOf_load_of_off hg]
    exact hbase j _
  · exact absurd hg (C.grind_ne_nonce j ⟨i.1, i.2⟩ nb)
  · obtain ⟨g, hmem, hr, hw⟩ := C.exists_point_of_check hg
    rw [C.readersOf_load_of_check hg]
    rw [show (C.grind j i.1).wordLen (C.pointWordReaders j ⟨i.1, i.2⟩) = grindTestBytes g.bits
      from hw]
    exact hpoint j g hmem ⟨i.1, i.2⟩ hr.symm

/-- **Every component's readers at their grants satisfy `good`**, a predicate larger grants keep,
when they do without grinding and every point's round does at grant `0` with one more draw of the
point's test bytes. -/
theorem readersOf_allGranted {rr : ∀ d, SpecReaders (C.circuit d).commitRounds}
    {rApp : SpecReaders C.app.spec} {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)}
    {rjn : ∀ d, SpecReaders (C.circuit d).join} {good : ℕ → SPBCS.Load → Prop}
    (hg : ∀ g L, good 0 L → good g L)
    (hbase : ∀ j, (C.baseReadersOf rr rApp rbr rjn j).AllGranted good)
    (hpoint : ∀ j g, (j, g) ∈ C.points → ∀ i : (C.base j).ChallengeIdx, (i.1 : ℕ) = g.round →
      good 0 (SPBCS.Load.add ⟨1, grindTestBytes g.bits⟩
        (C.baseReadersOf rr rApp rbr rjn j i).load)) :
    ∀ j, (C.readersOf rr rApp rbr rjn C.pointWordReaders j).AllGranted good := fun j i => by
  rcases hr : C.grind j i.1 with _ | nb | c
  · have h0 : ∀ (g : GrindRound) (w : g.WordReader), g = .off → g.wordLen w = 0 := by
      rintro g w rfl
      rfl
    rw [C.readersOf_load_of_off hr, C.readersOf_grant, h0 _ _ hr, Nat.add_zero]
    exact hbase j ⟨i.1, i.2⟩
  · exact absurd hr (C.grind_ne_nonce j ⟨i.1, i.2⟩ nb)
  · obtain ⟨g, hmem, hrd, hw⟩ := C.exists_point_of_check hr
    rw [C.readersOf_load_of_check hr]
    rw [show (C.grind j i.1).wordLen (C.pointWordReaders j ⟨i.1, i.2⟩) = grindTestBytes g.bits
      from hw]
    exact hg _ _ (hpoint j g hmem ⟨i.1, i.2⟩ hrd.symm)

/-- **A prefix round past the commit rounds is an application phase round**: its load without
grinding is the application phase's reader's at the round `1 + nc` earlier. -/
theorem baseReadersOf_pre_load {rr : ∀ d, SpecReaders (C.circuit d).commitRounds}
    {rApp : SpecReaders C.app.spec} {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)}
    {rjn : ∀ d, SpecReaders (C.circuit d).join} (i : (C.base .pre).ChallengeIdx)
    (h : 1 + C.nc ≤ (i.1 : ℕ)) :
    ∃ j : C.app.spec.ChallengeIdx, (j.1 : ℕ) = i.1 - (1 + C.nc) ∧
      (C.baseReadersOf rr rApp rbr rjn .pre i).load = (rApp j).load := by
  have hnc : C.nc = lenN C.m fun d => (C.circuit d).nc := rfl
  obtain ⟨j₁, hj₁, e₁⟩ := SpecReaders.append_load_of_le (n₁ := 1) (P₁ := commitSpec C.Com)
    (fun c => (commitSpec.not_challengeIdx c).elim) (SpecReaders.appendN C.m rr ++ rApp) i
    (by omega)
  obtain ⟨j₂, hj₂, e₂⟩ := SpecReaders.append_load_of_le (SpecReaders.appendN C.m rr) rApp j₁
    (by omega)
  exact ⟨j₂, by omega, e₁.trans e₂⟩

/-- **Reading the statements through a map keeps every round's load without grinding**
(`IOP.comap`). -/
theorem baseReadersOf_comap_load {Stmt' : Type} (f : Stmt' → Stmt)
    {rr : ∀ d, SpecReaders (C.circuit d).commitRounds} {rApp : SpecReaders C.app.spec}
    {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)} {rjn : ∀ d, SpecReaders (C.circuit d).join}
    (j : C.shape.Idx) (i : (C.base j).ChallengeIdx) :
    ((C.comap f).baseReadersOf rr rApp rbr rjn j i).load =
      (C.baseReadersOf rr rApp rbr rjn j i).load := by
  cases j <;> rfl

/-- **Reading the statements through a map and checking them keeps every round's load without
grinding** (`IOP.comapWith`). -/
theorem baseReadersOf_comapWith_load {Stmt' : Type} (f : Stmt' → Stmt) (chk : Stmt' → Bool)
    {rr : ∀ d, SpecReaders (C.circuit d).commitRounds} {rApp : SpecReaders C.app.spec}
    {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)} {rjn : ∀ d, SpecReaders (C.circuit d).join}
    (j : C.shape.Idx) (i : (C.base j).ChallengeIdx) :
    ((C.comapWith f chk).baseReadersOf rr rApp rbr rjn j i).load =
      (C.baseReadersOf rr rApp rbr rjn j i).load := by
  cases j <;> rfl

/-- **The largest grant of a round of any component** is at most the application phase's and
every domain's commit rounds', join parts' and branches', plus `b` when every point's test bytes
are at most `b` (`readersOf_grant`, `exists_point_of_check`). -/
theorem sup_readersOf_maxGrant_le {rr : ∀ d, SpecReaders (C.circuit d).commitRounds}
    {rApp : SpecReaders C.app.spec} {rbr : ∀ d b, SpecReaders ((C.circuit d).branch b)}
    {rjn : ∀ d, SpecReaders (C.circuit d).join} {b : ℕ}
    (hb : ∀ p ∈ C.points, grindTestBytes p.2.bits ≤ b) :
    Finset.univ.sup (fun q : C.term.Leaf =>
      (C.readersOf rr rApp rbr rjn C.pointWordReaders q.label).maxGrant) ≤
      max rApp.maxGrant (Finset.univ.sup fun d =>
        max (max (rr d).maxGrant (rjn d).maxGrant) (Finset.univ.sup fun b => (rbr d b).maxGrant)) +
        b := by
  set M := max rApp.maxGrant (Finset.univ.sup fun d =>
    max (max (rr d).maxGrant (rjn d).maxGrant) (Finset.univ.sup fun b => (rbr d b).maxGrant))
  have hd : ∀ d, max (max (rr d).maxGrant (rjn d).maxGrant)
      (Finset.univ.sup fun b => (rbr d b).maxGrant) ≤ M :=
    fun d => (Finset.le_sup (f := fun d => max (max (rr d).maxGrant (rjn d).maxGrant)
      (Finset.univ.sup fun b => (rbr d b).maxGrant)) (Finset.mem_univ d)).trans (le_max_right _ _)
  have hbase : ∀ j, (C.baseReadersOf rr rApp rbr rjn j).maxGrant ≤ M := fun j =>
    SpecReaders.maxGrant_le_iff.2 (C.baseReadersOf_allGranted
      (fun d => SpecReaders.maxGrant_le_iff.1
        (((le_max_left _ _).trans (le_max_left _ _)).trans (hd d)))
      (SpecReaders.maxGrant_le_iff.1 (le_max_left _ _))
      (fun d b i => (SpecReaders.grant_le_maxGrant _ i).trans
        ((Finset.le_sup (f := fun b => (rbr d b).maxGrant) (Finset.mem_univ b)).trans
          ((le_max_right _ _).trans (hd d))))
      (fun d => SpecReaders.maxGrant_le_iff.1
        (((le_max_right _ _).trans (le_max_left _ _)).trans (hd d))) j)
  refine Finset.sup_le fun q _ => SpecReaders.maxGrant_le_iff.2 fun i => ?_
  rw [C.readersOf_grant]
  refine Nat.add_le_add ((SpecReaders.grant_le_maxGrant _ _).trans (hbase _)) ?_
  obtain ⟨r, hr⟩ : ∃ r, C.grind q.label i.1 = r := ⟨_, rfl⟩
  rcases r with _ | nb | c
  · have h0 : ∀ (g : GrindRound) (w : g.WordReader), g = .off → g.wordLen w = 0 := by
      rintro g w rfl
      rfl
    exact (h0 _ _ hr).trans_le (Nat.zero_le _)
  · exact absurd hr (C.grind_ne_nonce q.label ⟨i.1, i.2⟩ nb)
  · obtain ⟨g, hmem, -, hw⟩ := C.exists_point_of_check hr
    exact hw.trans_le (hb _ hmem)

end GordieHowe.RealizedProgram.ProofSystem.IOP

namespace GordieHowe.RealizedProgram

open scoped GordieHowe.FinGetElem

open Export ProofSystem.PhaseLayout IOP GordieHowe.QROM GordieHowe.SPBCS SPBCS.Configurations
open scoped NNReal

section

/-- **The size bounds of domain `d`'s forked proof at `2^20` bytes**: the arrays at most `Mx`
elements (`ForkSizesLe`), a GKR message and the opening test's writes within `2^20` bytes, the
challenge reads at most `Lmax` elements (`ForkLoadSizesLe`). -/
structure ForkFits {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
    (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P) where
  /-- The largest array. -/
  Mx : ℕ
  /-- An array of `Mx` elements fits. -/
  mx : 9 + Mx * R.cod.fb ≤ 2 ^ 20
  /-- The arrays have at most `Mx` elements. -/
  sizes : ForkSizesLe R Mx
  /-- A GKR message fits. -/
  gkr : 9 + 2 * R.cod.fb ≤ 2 ^ 20
  /-- The opening test's proof-phase writes fit. -/
  writes : R.cert.fig.writeBytes R.cod.fb ≤ 2 ^ 20
  /-- The opening test's commit-round writes fit. -/
  commitWrites : R.cert.fig.commitWriteBytes R.cod.fb ≤ 2 ^ 20
  /-- The largest challenge read. -/
  Lmax : ℕ
  /-- The challenge reads have at most `Lmax` elements. -/
  loads : ForkLoadSizesLe src R Lmax
  /-- The stream grants of the join's challenges (none by default). -/
  grants : ForkGrants := {}

/-- **The Frobenius response's field element fits** (`ForkFits.gkr`). -/
theorem ForkFits.respFits {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
    {src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c} {R : ir.FieldReady I d P}
    (h : ForkFits src R) : 1 + R.cod.fb ≤ 2 ^ 20 := by
  have := h.gkr
  omega

/-! ## The rounds of the branches -/

section Rounds

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c)
  (F : ir.FitForms d) {Pk : (I (ir.domainField d)).Packing} (rs : List (REdge (I (ir.domainField d))
      Pk))

/-- A covered batch on columns has its terminal's rounds (`BatchedZerocheck.movesAt`;
`AffineBatch.sizeAt`). -/
theorem colsIP_n (i : Fin (ir.cbatches d Pk).length) :
    (ir.colsIP src F rs i).n = BatchedZerocheck.movesAt (F.batch (ir.cbatches d Pk)[i].idx)
      (ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).D
      (ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).n :=
  ((ir.colsBatchAt rs (ir.ClaimPads d src F Pk) (ir.cbatches d Pk)[i]).sizeAt
    (Pub := ir.DomainPub I) _ (F.fits _) (ir.colsPadCell src F rs i)
    (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).n_eq

/-- A covered merged batch on columns has its batch phase's `2 n + 5` rounds: the merging challenge
is drawn in the zerocheck point's move. -/
theorem mergedIP_n (i : Fin (ir.mbatches d Pk).length) :
    (ir.mergedIP src F rs i).n =
      2 * (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) (ir.mbatches d Pk)[i]).n + 5 := by
  change 1 + (1 + (1 + (IOP.roundLength _ + (1 + (1 + 0))))) = _
  rw [IOP.roundLength_eq]
  omega

/-- A covered batch on bits has its terminal's rounds (`BatchedZerocheck.movesAt`) and the `8`
moves of the `4` bit rounds (`AffineBatch.sizeAt`, `FieldProof.Part.Size.coordSumcheck`). -/
theorem sumIP_n (i : Fin (ir.sumBatches d Pk).length) :
    (ir.sumIP src F rs i).n =
      BatchedZerocheck.movesAt (F.batch ((ir.sumBatches d Pk)[i]).cb.idx)
      (ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).D
      (ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).n + 8 :=
  (((ir.bitsBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumBatches d Pk)[i]).cb).sizeAt
      (Pub := ir.DomainPub I) _ (F.fits _) (ir.sumBatchPadCell src F rs i)
      (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).coordSumcheck
    (ir.bitLayoutAt src F rs (ir.sumBitPadCell src F rs i) ((ir.sumBatches d Pk)[i]).nodes)).n_eq

/-- A covered merged batch on bits has its batch phase's `2 n + 5` rounds (the merging challenge
drawn in the zerocheck point's move) and the `8` moves of the `4` bit rounds. -/
theorem sumMergedIP_n (i : Fin (ir.sumMBatches d Pk).length) :
    (ir.sumMergedIP src F rs i).n =
      2 * (ir.mergedBatchAt rs (ir.ClaimPads d src F Pk) ((ir.sumMBatches d Pk)[i]).mb).n + 13 := by
  change 1 + (1 + (1 + (IOP.roundLength _ + (1 + (1 + 0))))) +
    IOP.roundLength 4 = _
  rw [IOP.roundLength_eq, IOP.roundLength_eq]
  omega

/-- GKR's branch has every circuit's moves at the GKR form (`GKR.LayeredCircuit.movesAt`;
`GKR.LayeredCircuit.sizeAt`). -/
theorem gkrBranch_n :
    (ir.branchIP src F rs (.inr ())).n = ((List.finRange (ir.circs d).length).map fun i =>
      (ir.circSource d src i).movesAt F.gkr).sum := by
  change (FieldProof.MaskedReduction.ofList (ncOf := fun _ => 1) (ir.gkrIP src F rs)
      (List.finRange _)).n = _
  rw [ofList_n]
  exact congrArg List.sum (List.map_congr_left fun i _ =>
    ((ir.circSource d src i).sizeAt (ir.circNodes d src i)
      (ir.treeInputForms rs (ir.ClaimPads d src F Pk) (ir.circAt d i) (src (ir.circAt d i)).d)
      F.gkr (ir.gkrPadCell src F rs i) (ir.treeLevel d rs (ir.ClaimPads d src F Pk))).n_eq)

end Rounds

section ForkRounds

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The rounds of domain `d`'s covered batches at its forms**: every covered batch's moves at
its terminal (`BatchedZerocheck.movesAt`; `8` more on bits for the bit sumcheck) and every merged
batch's `2 n + 5` (`8` more on bits). -/
def forkBatchRounds : ℕ :=
  ∑ i : Fin (ir.cbatches d R.Pk).length,
      BatchedZerocheck.movesAt (R.forms.batch (ir.cbatches d R.Pk)[i].idx)
        (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).D
        (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).n +
    ∑ i : Fin (ir.sumBatches d R.Pk).length,
      (BatchedZerocheck.movesAt (R.forms.batch ((ir.sumBatches d R.Pk)[i]).cb.idx)
        (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).D
        (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).n + 8) +
    ∑ i : Fin (ir.mbatches d R.Pk).length,
      (2 * (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).n + 5) +
    ∑ i : Fin (ir.sumMBatches d R.Pk).length,
      (2 * (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).n + 13)

/-- **The rounds of domain `d`'s branches and join at its forms**: the covered batches'
(`forkBatchRounds`), every circuit's GKR moves at the GKR form (`GKR.LayeredCircuit.movesAt`), the
join's at most `2 · #edges`, the Frobenius response's moves (`forkFrobRows`) and the opening
test's proof phase (`OpeningFig.nProof`). -/
def forkRoundsOf : ℕ :=
  forkBatchRounds R + ∑ i, (ir.circSource d src i).movesAt R.forms.gkr +
    (2 * R.rs.length + forkFrobRows R + R.cert.fig.nProof)

/-- **The rounds of domain `d`'s branches and join** are at most `forkRoundsOf`. -/
theorem fieldFork_roundsOf (hF : frobB R.forms.commitment R.Pk.p R.forms.chain = false) :
    ∑ b, (ir.fieldForkShape src R hF).bn b + (ir.fieldForkShape src R hF).jn ≤
      forkRoundsOf src R := by
  have hb : ∑ b, (ir.fieldForkShape src R hF).bn b =
      ((List.finRange (ir.nBranch d R.Pk)).map fun b =>
        (ir.branchIP src R.forms R.rs (ir.branchEquiv d R.Pk b)).n).sum := by
    rw [Fin.sum_univ_def]
  have hj := forkJoin_n_le src R hF
  rw [length_fieldEdges] at hj
  rw [hb, sum_branch (f := fun j => (ir.branchIP src R.forms R.rs j).n)]
  have hc : ∑ i : Fin (ir.cbatches d R.Pk).length,
      (ir.branchIP src R.forms R.rs (.inl (.inl (.inl i)))).n =
      ∑ i : Fin (ir.cbatches d R.Pk).length,
        BatchedZerocheck.movesAt (R.forms.batch (ir.cbatches d R.Pk)[i].idx)
          (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).D
          (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).n :=
    Finset.sum_congr rfl fun i _ => colsIP_n src R.forms R.rs i
  have hsb : ∑ i : Fin (ir.sumBatches d R.Pk).length,
      (ir.branchIP src R.forms R.rs (.inl (.inl (.inr i)))).n =
      ∑ i : Fin (ir.sumBatches d R.Pk).length,
        (BatchedZerocheck.movesAt (R.forms.batch ((ir.sumBatches d R.Pk)[i]).cb.idx)
          (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).D
          (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).n + 8) :=
    Finset.sum_congr rfl fun i _ => sumIP_n src R.forms R.rs i
  have hm : ∑ i : Fin (ir.mbatches d R.Pk).length,
      (ir.branchIP src R.forms R.rs (.inl (.inr (.inl i)))).n =
      ∑ i : Fin (ir.mbatches d R.Pk).length,
        (2 * (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).n + 5) :=
    Finset.sum_congr rfl fun i _ => mergedIP_n src R.forms R.rs i
  have hsm : ∑ i : Fin (ir.sumMBatches d R.Pk).length,
      (ir.branchIP src R.forms R.rs (.inl (.inr (.inr i)))).n =
      ∑ i : Fin (ir.sumMBatches d R.Pk).length,
        (2 * (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).n + 13) :=
    Finset.sum_congr rfl fun i _ => sumMergedIP_n src R.forms R.rs i
  have hg : (ir.branchIP src R.forms R.rs (.inr ())).n =
      ∑ i, (ir.circSource d src i).movesAt R.forms.gkr := by
    rw [gkrBranch_n, ← Fin.sum_univ_def]
  rw [hc, hsb, hm, hsm, hg, forkRoundsOf, forkBatchRounds]
  omega

/-- **The rounds of the product-free domain's branches and join** are at most `forkRoundsOf`: the
branches at the free edges, the join's with the Frobenius response's two moves
(`forkJoinFree_n_le`). -/
theorem fieldForkFree_roundsOf (h : R.FrobOk) :
    ∑ b, (ir.fieldForkShapeFree src R h).bn b + (ir.fieldForkShapeFree src R h).jn ≤
      forkRoundsOf src R := by
  have hb : ∑ b, (ir.fieldForkShapeFree src R h).bn b =
      ((List.finRange (ir.nBranch d R.Pk)).map fun b =>
        (ir.branchIP src R.forms R.rsFree (ir.branchEquiv d R.Pk b)).n).sum := by
    rw [Fin.sum_univ_def]
  have hj := forkJoinFree_n_le src R h
  rw [length_fieldEdges, List.length_map] at hj
  rw [hb, sum_branch (f := fun j => (ir.branchIP src R.forms R.rsFree j).n)]
  have hc : ∑ i : Fin (ir.cbatches d R.Pk).length,
      (ir.branchIP src R.forms R.rsFree (.inl (.inl (.inl i)))).n =
      ∑ i : Fin (ir.cbatches d R.Pk).length,
        BatchedZerocheck.movesAt (R.forms.batch (ir.cbatches d R.Pk)[i].idx)
          (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).D
          (ir.colsBatchAt R.rs Unit (ir.cbatches d R.Pk)[i]).n :=
    Finset.sum_congr rfl fun i _ => colsIP_n src R.forms R.rsFree i
  have hsb : ∑ i : Fin (ir.sumBatches d R.Pk).length,
      (ir.branchIP src R.forms R.rsFree (.inl (.inl (.inr i)))).n =
      ∑ i : Fin (ir.sumBatches d R.Pk).length,
        (BatchedZerocheck.movesAt (R.forms.batch ((ir.sumBatches d R.Pk)[i]).cb.idx)
          (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).D
          (ir.bitsBatchAt R.rs Unit ((ir.sumBatches d R.Pk)[i]).cb).n + 8) :=
    Finset.sum_congr rfl fun i _ => sumIP_n src R.forms R.rsFree i
  have hm : ∑ i : Fin (ir.mbatches d R.Pk).length,
      (ir.branchIP src R.forms R.rsFree (.inl (.inr (.inl i)))).n =
      ∑ i : Fin (ir.mbatches d R.Pk).length,
        (2 * (ir.mergedBatchAt R.rs Unit (ir.mbatches d R.Pk)[i]).n + 5) :=
    Finset.sum_congr rfl fun i _ => mergedIP_n src R.forms R.rsFree i
  have hsm : ∑ i : Fin (ir.sumMBatches d R.Pk).length,
      (ir.branchIP src R.forms R.rsFree (.inl (.inr (.inr i)))).n =
      ∑ i : Fin (ir.sumMBatches d R.Pk).length,
        (2 * (ir.mergedBatchAt R.rs Unit ((ir.sumMBatches d R.Pk)[i]).mb).n + 13) :=
    Finset.sum_congr rfl fun i _ => sumMergedIP_n src R.forms R.rsFree i
  have hg : (ir.branchIP src R.forms R.rsFree (.inr ())).n =
      ∑ i, (ir.circSource d src i).movesAt R.forms.gkr := by
    rw [gkrBranch_n, ← Fin.sum_univ_def]
  rw [hc, hsb, hm, hsm, hg, forkRoundsOf, forkBatchRounds, forkFrobRows_of_true h.frob]
  omega

end ForkRounds

/-! ### The forked domain at its dispatch

The forked circuit proof of domain `d` at whether it has the Frobenius response
(`fieldForkShapeOf`): at `b = false` the tree domain's (`FieldForkCodecs`), at `b = true` the
product-free domain's with the Frobenius response (`FieldForkFreeCodecs`). Each statement reads at
a domain whose dispatch does not reduce: its right side is stated on the ready data. -/

section ForkDispatch

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The forked domain has a branch per covered batch and GKR's** at both arms (`nBranch`). -/
theorem nb_fieldForkShapeOf : ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    (fieldForkShapeOf src R b hb).nb = ir.nBranch d R.Pk
  | false, _ => rfl
  | true, _ => rfl

/-- **The join's commit phase has two rounds** at both arms (`forkJoin_nc`,
`forkJoinFree_nc`). -/
theorem nc_fieldForkShapeOf :
    ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b), (fieldForkShapeOf src R b hb).nc = 2
  | false, hb => forkJoin_nc src R hb
  | true, hb => forkJoinFree_nc src R (R.frobOk hb)

/-- **The join's tree has the certificate's `N` leaves** at both arms (`forkJoin_nLeaves`,
`forkJoinFree_nLeaves`). -/
theorem nLeaves_fieldForkOracleOf :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    (fieldForkOracleOf src R b hb).nLeaves = R.cert.fig.leaves
  | false, hb => forkJoin_nLeaves src R hb
  | true, hb => forkJoinFree_nLeaves src R (R.frobOk hb)

/-- **The join's opening queries the certificate's `nreq` columns** at both arms
(`forkJoin_card_queries`, `forkJoinFree_card_queries`). -/
theorem card_queries_fieldForkOracleOf :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    ∀ ch, ((fieldForkOracleOf src R b hb).queries ch).card = R.cert.fig.queries
  | false, hb, ch => forkJoin_card_queries src R hb ch.right
  | true, hb, ch => forkJoinFree_card_queries src R (R.frobOk hb) ch.right

/-- **The rounds of the forked domain's branches and join** at both arms (`fieldFork_roundsOf`,
`fieldForkFree_roundsOf`). -/
theorem fieldForkShapeOf_rounds :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    ∑ i, (fieldForkShapeOf src R b hb).bn i + (fieldForkShapeOf src R b hb).jn ≤
      forkRoundsOf src R
  | false, hb => fieldFork_roundsOf src R hb
  | true, hb => fieldForkFree_roundsOf src R (R.frobOk hb)

/-! #### The codecs at the dispatch -/

/-- **The codecs of the join's commit rounds** (`forkCommitWrites`, `forkCommitWritesFree`). -/
def forkCommitWritesOf {fb B : ℕ}
    (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hc : R.cert.fig.commitWriteBytes fb ≤ B) : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      SpecWrites (fieldForkShapeOf src R b hb).commitRounds B
  | false, hb => forkCommitWrites src R hb FB hc
  | true, hb => forkCommitWritesFree src R (R.frobOk hb) FB hc

/-- **The codecs of the forked domain's branches** (`forkBranchWrites`,
`forkBranchWritesFree`). -/
def forkBranchWritesOf {fb B Mx : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx) (hgkr : 9 + 2 * fb ≤ B) : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      (i : Fin (fieldForkShapeOf src R b hb).nb) →
        SpecWrites ((fieldForkShapeOf src R b hb).branch i) B
  | false, hb => forkBranchWrites src R hb FB hMx hs hgkr
  | true, hb => forkBranchWritesFree src R (R.frobOk hb) FB hMx hs hgkr

/-- **The codecs of the join** (`forkJoinWrites`, `forkJoinWritesFree`; the Frobenius response's
one field element within `B`, `hr`). -/
def forkJoinWritesOf {fb B Mx : ℕ}
    (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb)
    (hMx : 9 + Mx * fb ≤ B) (hs : ForkSizesLe R Mx) (hr : 1 + fb ≤ B)
    (hw : R.cert.fig.writeBytes fb ≤ B) :
    (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      SpecWrites (fieldForkShapeOf src R b hb).join B
  | false, hb => forkJoinWrites src R hb FB hMx hs hw
  | true, hb => forkJoinWritesFree src R (R.frobOk hb) FB hMx hs hr hw

/-- **The leaf codec of the join's tree** (`forkLeafCodec`, `forkLeafCodecFree`). -/
def forkLeafCodecOf {fb : ℕ} (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb) :
    (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      Codec (fieldForkOracleOf src R b hb).Leaf
  | false, hb => forkLeafCodec src R hb FB
  | true, hb => forkLeafCodecFree src R (R.frobOk hb) FB

/-- **The challenge readers of the join's commit rounds** (`forkCommitReaders`,
`forkCommitReadersFree`). -/
def forkCommitReadersOf (rd : CReader (I (ir.domainField d)).K) : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      SpecReaders (fieldForkShapeOf src R b hb).commitRounds
  | false, hb => forkCommitReaders src R hb rd
  | true, hb => forkCommitReadersFree src R (R.frobOk hb) rd

/-- **The challenge readers of the forked domain's branches** (`forkBranchReaders`,
`forkBranchReadersFree`). -/
def forkBranchReadersOf (fb : ℕ) (r : FieldProof.FieldReaders (I (ir.domainField d)).K) :
    (b : Bool) → (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      (i : Fin (fieldForkShapeOf src R b hb).nb) →
        SpecReaders ((fieldForkShapeOf src R b hb).branch i)
  | false, hb => forkBranchReaders src R hb fb r
  | true, hb => forkBranchReadersFree src R (R.frobOk hb) fb r

/-- **The challenge readers of the join** (`forkJoinReaders`, `forkJoinReadersFree`). -/
def forkJoinReadersOf (rd : CReader (I (ir.domainField d)).K) (g : ForkGrants) : (b : Bool) →
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) →
      SpecReaders (fieldForkShapeOf src R b hb).join
  | false, hb => forkJoinReaders src R hb rd g
  | true, hb => forkJoinReadersFree src R (R.frobOk hb) rd g

/-- **A serialized leaf has at most the numbers' bytes per leaf** (`OpeningFig.leafBytesWithin`)
when the opening test's figure is at most `Lmax`, under `OpeningFig.leafOk`, given the circuits'
correspondence `T` (`forkLeafBytes_le`, `forkLeafBytesFree_le`). -/
theorem length_ser_forkLeafCodecOf_le (T : ir.CircuitsEnforce I src) {Lmax fb : ℕ}
    (hL : forkElemsFig R ≤ Lmax) (hn : R.cert.fig.leafOk = true)
    (FB : SPBCS.Codec.FieldBytes (I (ir.domainField d)).K fb) : ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b)
    (c : (fieldForkOracleOf src R b hb).Leaf),
    ((forkLeafCodecOf src R FB b hb).ser c).length ≤ R.cert.fig.leafBytesWithin fb Lmax
  | false, hb, c => (length_ser_forkLeafCodec_le src R hb FB c).trans
      (forkLeafBytes_le T hb hL hn)
  | true, hb, c => (length_ser_forkLeafCodecFree_le src R (R.frobOk hb) FB c).trans
      (forkLeafBytesFree_le src R (R.frobOk hb) T hL hn)

/-- **The join's commit rounds' largest grant is within `forkOpeningGrant`** when the field reader
grants nothing, given the circuits' correspondence `T`
(`maxGrant_forkCommitReaders`, `maxGrant_forkCommitReadersFree`, `forkOpeningGrant_le`). -/
theorem maxGrant_forkCommitReadersOf (T : ir.CircuitsEnforce I src)
    {rd : CReader (I (ir.domainField d)).K} (hrd : rd.grant = 0) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      (forkCommitReadersOf src R rd b hb).maxGrant ≤ forkOpeningGrant R
  | false, hb => (maxGrant_forkCommitReaders hrd).trans_le
      ((le_max_left _ _).trans (forkOpeningGrant_le T hb))
  | true, hb => (maxGrant_forkCommitReadersFree src R (R.frobOk hb) hrd).trans_le
      ((le_max_left _ _).trans (forkOpeningGrantFree_le R (R.frobOk hb) T))

/-- **The branches' largest grants are within `forkBranchGrant`** when neither field reader grants
(`branchReaders_maxGrant_le`, at either arm's edges), given the circuits' correspondence `T`. -/
theorem forkBranchReadersOf_maxGrant_le (T : ir.CircuitsEnforce I src) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) i,
      (forkBranchReadersOf src R R.cod.fb R.cod.readers b hb i).maxGrant ≤ forkBranchGrant R
  | false, _, _ => branchReaders_maxGrant_le T R.rs R.cod.fb R.cod.readers_ungranted _
  | true, _, _ => branchReaders_maxGrant_le T R.rsFree R.cod.fb R.cod.readers_ungranted _

/-- **The join's readers' largest grant is within `forkJoinGrant`, the Frobenius response's point's
grant and `forkOpeningGrant`** when the field reader grants nothing, given the circuits'
correspondence `T` (`maxGrant_forkJoinReaders`, `maxGrant_forkJoinReadersFree`). -/
theorem maxGrant_forkJoinReadersOf (T : ir.CircuitsEnforce I src)
    {rd : CReader (I (ir.domainField d)).K} (hrd : rd.grant = 0)
    (g : ForkGrants) : ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      (forkJoinReadersOf src R rd g b hb).maxGrant ≤
        max (forkJoinGrant R g) (max (forkFrobGrant R) (forkOpeningGrant R))
  | false, hb => (maxGrant_forkJoinReaders hrd g).trans_le (max_le_max le_rfl
      (le_max_of_le_right ((le_max_right _ _).trans (forkOpeningGrant_le T hb))))
  | true, hb => (maxGrant_forkJoinReadersFree src R (R.frobOk hb) hrd g).trans_le
      (max_le_max le_rfl (max_le_max le_rfl
        ((le_max_right _ _).trans (forkOpeningGrantFree_le R (R.frobOk hb) T))))

/-- **The commit rounds' loads are within the domain's load figure** (`FieldReady.loadFig`;
`forkCommitReaders_allLoads`, `forkCommitReadersFree_allLoads`), given the circuits'
correspondence `T`. -/
theorem forkCommitReadersOf_allLoads (T : ir.CircuitsEnforce I src) {Lmax : ℕ}
    (hL : ForkRestSizesLe src R Lmax) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      (forkCommitReadersOf src R R.cod.rd b hb).AllLoads (· ≤ R.loadFig Lmax)
  | false, hb => forkCommitReaders_allLoads T hb hL
  | true, hb => forkCommitReadersFree_allLoads src R (R.frobOk hb) T hL

/-- **The branches' loads are within the domain's load figure** at every form and either arm's
edges, when every circuit's weights points draw at most `Lmax` elements
(`branchReaders_allLoads_loadFig`). -/
theorem forkBranchReadersOf_allLoads (fb : ℕ) {Lmax : ℕ} (hL : ForkRestSizesLe src R Lmax)
    (hw : ∀ i, (ir.circSource d src i).weightsAt R.forms.gkr ≤ Lmax) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) i,
      (forkBranchReadersOf src R fb R.cod.readers b hb i).AllLoads (· ≤ R.loadFig Lmax)
  | false, _, _ => branchReaders_allLoads_loadFig R.rs fb hL hw _
  | true, _, _ => branchReaders_allLoads_loadFig R.rsFree fb hL hw _

/-- **The branches' loads at their grants satisfy `good`** at every form and either arm's edges
(`branchReaders_allGranted`), given the circuits' correspondence `T`. -/
theorem forkBranchReadersOf_allGranted (T : ir.CircuitsEnforce I src) (fb : ℕ) {Lmax : ℕ}
    (hL : ForkRestSizesLe src R Lmax) {good : ℕ → Load → Prop} (hg : ∀ g L, good 0 L → good g L)
    (hrest : ∀ L, L ≤ R.loadFig Lmax → good 0 L)
    (hw : ∀ m ≤ R.forms.gkr.weightsWithin (ir.gkrWidth d), ∀ g L,
      FieldProof.OpeningTest.elemsGrant m fb ≤ g → L ≤ R.cod.rd.load.nsmul m → good g L) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) i,
      (forkBranchReadersOf src R fb R.cod.readers b hb i).AllGranted good
  | false, _, _ => branchReaders_allGranted T R.rs fb hL hg hrest hw _
  | true, _, _ => branchReaders_allGranted T R.rsFree fb hL hg hrest hw _

/-- **The join's loads are within the domain's load figure** (`forkJoinReaders_allLoads`,
`forkJoinReadersFree_allLoads`), given the circuits' correspondence `T`. -/
theorem forkJoinReadersOf_allLoads (T : ir.CircuitsEnforce I src) (g : ForkGrants) {Lmax : ℕ}
    (hL : ForkLoadSizesLe src R Lmax) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      (forkJoinReadersOf src R R.cod.rd g b hb).AllLoads (· ≤ R.loadFig Lmax)
  | false, hb => forkJoinReaders_allLoads T hb g hL
  | true, hb => forkJoinReadersFree_allLoads src R (R.frobOk hb) T g hL

/-- **The join's readers at their grants** (`forkJoinReaders_allGranted`,
`forkJoinReadersFree_allGranted`), given the circuits' correspondence `T`. -/
theorem forkJoinReadersOf_allGranted (T : ir.CircuitsEnforce I src) (g : ForkGrants) {Lmax : ℕ}
    (hL : ForkRestSizesLe src R Lmax) {good : ℕ → Load → Prop}
    (hg : ∀ g L, good 0 L → good g L) (hrest : ∀ L, L ≤ R.loadFig Lmax → good 0 L)
    (hstage : ∀ n ≤ ir.claimCount (d := d) (Pk := R.Pk),
      good ((CReader.pi n R.cod.rd).extend (g.stage 0)).grant (R.cod.rd.load.nsmul n)) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      (forkJoinReadersOf src R R.cod.rd g b hb).AllGranted good
  | false, hb => forkJoinReaders_allGranted T hb g hL hg hrest hstage
  | true, hb => forkJoinReadersFree_allGranted src R (R.frobOk hb) T g hL hg hrest hstage

/-- **The join's last round is its opening test's column query**
(`OpeningTest.Data.append_readers_last`): its reader draws the numbers' queried leaves of the
leaves' bytes (`OpeningFig.queries`, `OpeningFig.leaves`). -/
theorem forkJoinReadersOf_last (rd : CReader (I (ir.domainField d)).K) (g : ForkGrants) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b)
      (i : (fieldForkShapeOf src R b hb).join.ChallengeIdx),
      (i.1 : ℕ) + 1 = (fieldForkShapeOf src R b hb).jn →
        (forkJoinReadersOf src R rd g b hb i).load ≤
          ⟨R.cert.fig.queries, Rejection.byteLen R.cert.fig.leaves⟩
  | false, hb, i, hi => by
    rw [← fieldFork_t src R hb, ← fieldFork_N src R hb]
    unfold forkJoinReadersOf forkJoinReaders
    apply (ir.fieldFork src R hb).join.domain.cpData.append_readers_last
    · exact hi
    · exact lt_of_lt_of_eq R.cert.fig.nProof_pos (fieldFork_nProof src R hb).symm
  | true, hb, i, hi => by
    have hq : (ir.fieldForkFree src R (R.frobOk hb)).join.domain.cpData.transcript.queries =
        R.cert.fig.queries := R.queries_numbers (R.frobJoinFree src (R.frobOk hb))
    have hN : (ir.fieldForkFree src R (R.frobOk hb)).join.domain.cpData.transcript.leaves =
        R.cert.fig.leaves := R.leaves_numbers (R.frobJoinFree src (R.frobOk hb))
    have hn : (ir.fieldForkFree src R (R.frobOk hb)).join.domain.cpData.transcript.nProof =
        R.cert.fig.nProof := R.nProof_numbers (R.frobJoinFree src (R.frobOk hb))
    rw [← hq, ← hN]
    unfold forkJoinReadersOf forkJoinReadersFree
    apply (ir.fieldForkFree src R (R.frobOk hb)).join.domain.cpData.append_readers_last
    · exact hi
    · exact lt_of_lt_of_eq R.cert.fig.nProof_pos hn.symm

/-! #### The errors at the dispatch -/

/-- **The commit rounds' errors** are each within `δ` at either arm: the join's opening test's
commit charges are the domain's opening test's (`OpeningNumbers.commitCharges_sound_congr`), within
`δ` (`FieldRoundsLeOf.opening`; `TreeFork.Sound.toFork_εc_le`). -/
theorem fieldForkFullOf_commit_le {δ : ℝ≥0} : ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    ir.FieldRoundsLeOf src R b hb δ → ∀ j, (fieldForkFullOf src R b hb).εc j ≤ δ
  | false, hb, hk, j => by
    have he : (ir.fieldForkSound src R hb).cpSound.commitCharges =
        (R.openingSound src hb).commitCharges := OpeningNumbers.commitCharges_sound_congr _ _
    exact (ir.fieldForkSound src R hb).toFork_εc_le (fun x hx => hk.opening
      (c := (R.openingSound src hb).commitCharges) (by simp [FieldReady.openingChargesOf]) x
      (he ▸ hx)) j
  | true, hb, hk, j => by
    have he : (ir.fieldForkSoundFree src R (R.frobOk hb)).cpSound.commitCharges =
        (R.openingSoundFree src (R.frobOk hb)).commitCharges :=
      OpeningNumbers.commitCharges_sound_congr _ _
    exact (ir.fieldForkSoundFree src R (R.frobOk hb)).toFork_εc_le (fun x hx => hk.opening
      (c := (R.openingSoundFree src (R.frobOk hb)).commitCharges)
      (by simp [FieldReady.openingChargesOf]) x (he ▸ hx)) j

/-- **The branches' round errors** are each within `δ` at either arm (`branchError_le`, at the
ready data's edges or the free edges) under the circuits' correspondence `T`. -/
theorem fieldForkFullOf_branch_le (T : ir.CircuitsEnforce I src) {δ : ℝ≥0} :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
      ir.FieldRoundsLeOf src R b hb δ → ∀ i j, (fieldForkFullOf src R b hb).εb i j ≤ δ
  | false, _, hk, _, j => ir.branchError_le src R.forms R.rs T hk.batchCharges hk.gkrCharges _ j
  | true, _, hk, _, j => ir.branchError_le src R.forms R.rsFree T hk.batchCharges hk.gkrCharges _ j

/-- **The run's errors at the join** are each within `δ` when the combinations' charge is: the
join's masked reduction has no challenge, and the tree combines at most once per edge
(`RingSwitching.Tree.runError_le_sum`, `combinations_treeOn_le`). -/
theorem runError_forkJoin_le (rs : List (REdge (I (ir.domainField d)) R.Pk)) (hok : ir.ClaimOk rs)
    {δ : ℝ≥0} (hl : rs.length = R.rs.length)
    (hc : (R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K ≤ δ)
    (ε : (ir.fieldJoinMaskedReductionOn src R rs).spec.ChallengeIdx → ℝ≥0) (i) :
    (treeOn src R rs hok).path.runError (ir.fieldJoinMaskedReductionOn src R rs) ε i ≤ δ := by
  refine ((treeOn src R rs hok).path.runError_le_sum _ ε i).trans ?_
  rw [Finset.sum_eq_zero fun i _ => i.1.elim0, zero_add]
  refine le_trans ?_ hc
  gcongr
  rw [← hl]
  exact_mod_cast ir.combinations_treeOn_le src R rs hok

/-- **The run's errors at the join sum to at most the combinations' charge** (as
`runError_forkJoin_le`; `RingSwitching.Tree.sum_runError`). -/
theorem sum_runError_forkJoin_le (rs : List (REdge (I (ir.domainField d)) R.Pk))
    (hok : ir.ClaimOk rs) (hl : rs.length = R.rs.length)
    (ε : (ir.fieldJoinMaskedReductionOn src R rs).spec.ChallengeIdx → ℝ≥0) :
    ∑ i, (treeOn src R rs hok).path.runError (ir.fieldJoinMaskedReductionOn src R rs) ε i ≤
      (R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K := by
  rw [RingSwitching.Tree.sum_runError, Finset.sum_eq_zero fun i _ => i.1.elim0, zero_add]
  gcongr
  rw [← hl]
  exact_mod_cast ir.combinations_treeOn_le src R rs hok

/-- **Weights for the join's rounds at the grind of the column query**: at most `1`, and at most
`2^-w` at the last round when it follows a prover round (the evaluation test's column query,
`OpeningNumbers.columnBits`). -/
structure JoinWeights (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b)
    (w : (fieldForkShapeOf src R b hb).join.ChallengeIdx → ℝ≥0) : Prop where
  /-- Every weight is at most `1`. -/
  le_one : ∀ j, w j ≤ 1
  /-- The weight at the last round, after a prover round, is at most `2^-w`. -/
  le_last : ∀ j, (j.1 : ℕ) + 1 = (fieldForkShapeOf src R b hb).jn →
    (fieldForkShapeOf src R b hb).join.AfterProver j.1 → w j ≤ (2 ^ R.numbers.columnBits)⁻¹

/-- **The join's opening test's weighted errors are within its charges with grinding**
(`OpeningNumbers.bounds_groundCharges`): the join's last round is the test's last round, after a
prover round of the test. -/
theorem fieldForkSound_groundBounds (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = false)
    {w : (fieldForkShapeOf src R false hb).join.ChallengeIdx → ℝ≥0}
    (hw : JoinWeights src R false hb w) :
    (R.numbers.groundCharges (R.npAt false)).Bounds fun i =>
      (ir.fieldForkSound src R hb).cpSound.error i *
        w (IOP.ProtocolSpec.ChallengeIdx.inr i) :=
  (ir.fieldTreeOf src R).numbersSound_groundBounds R.numbers _ _ _ _
    (fun j => hw.le_one (IOP.ProtocolSpec.ChallengeIdx.inr j))
    fun j hi ha => hw.le_last (IOP.ProtocolSpec.ChallengeIdx.inr j)
      ((Nat.add_assoc _ _ _).trans (congrArg (_ + ·) hi)) (IOP.ProtocolSpec.AfterProver.inr ha)

/-- **The product-free join's opening test's weighted errors are within its charges with
grinding** (as `fieldForkSound_groundBounds`). -/
theorem fieldForkSoundFree_groundBounds
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = true)
    {w : (fieldForkShapeOf src R true hb).join.ChallengeIdx → ℝ≥0}
    (hw : JoinWeights src R true hb w) :
    (R.numbers.groundCharges (R.npAt true)).Bounds fun i =>
      (ir.fieldForkSoundFree src R (R.frobOk hb)).cpSound.error i *
        w (IOP.ProtocolSpec.ChallengeIdx.inr i) := by
  -- the join's opening test, spelled as the join's domain (`fieldForkFree`'s `join.domain`), so
  -- that the weights' indices are elaborated once against the join
  have hone : ∀ j : (ir.fieldForkFree src R (R.frobOk hb)).join.domain.cp.commitProve.spec.ChallengeIdx,
      w (IOP.ProtocolSpec.ChallengeIdx.inr j) ≤ 1 := fun j => hw.le_one _
  have hlast : ∀ j : (ir.fieldForkFree src R (R.frobOk hb)).join.domain.cp.commitProve.spec.ChallengeIdx,
      (j.1 : ℕ) + 1 = (ir.fieldForkFree src R (R.frobOk hb)).join.domain.cp.commitProve.n →
      (ir.fieldForkFree src R (R.frobOk hb)).join.domain.cp.commitProve.spec.AfterProver j.1 →
        w (IOP.ProtocolSpec.ChallengeIdx.inr j) ≤ (2 ^ R.numbers.columnBits)⁻¹ := fun j hi ha =>
    hw.le_last _ ((Nat.add_assoc _ _ _).trans (congrArg (_ + ·) hi)) (IOP.ProtocolSpec.AfterProver.inr ha)
  exact (treeOn src R R.rsFree R.claimOk_free).frobSound_groundBounds R.numbers
    (ir.fieldJoinMaskedReductionOn src R R.rsFree) (fieldFrobCells src R (R.frobOk hb))
    (residual_of_chainsAt src R (R.frobOk hb)) (R.frobJoinFree src (R.frobOk hb)) hone hlast

/-- **The join's weighted round errors** are each within `δ` at either arm: the run's within the
combinations' charge (`runError_forkJoin_le`), the Frobenius response's within its charge
(`Frobenius.bounds_error`, `FieldRoundsLeOf.frob`), and the opening test's proof phase, weighted,
within the domain's opening test's charges with grinding
(`OpeningNumbers.bounds_groundCharges`, `FieldRoundsLeOf.opening`;
`TreeFork.Sound.toFork_εj_mul_le`). -/
theorem fieldForkFullOf_join_le {δ : ℝ≥0} : ∀ (b : Bool)
    (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b),
    ir.FieldRoundsLeOf src R b hb δ → ∀ {w}, JoinWeights src R b hb w →
      ∀ j, (fieldForkFullOf src R b hb).εj j * w j ≤ δ
  | false, hb, hk, w, hw, j => by
    have hg := fieldForkSound_groundBounds src R hb hw
    exact (ir.fieldForkSound src R hb).toFork_εj_mul_le hw.le_one
      (runError_forkJoin_le src R R.rs R.claimOk rfl hk.combinations _)
      (hg.le_of_forall fun x hx => hk.opening (c := R.numbers.groundCharges (R.npAt false))
        (by simp [FieldReady.openingChargesOf]) x hx) j
  | true, hb, hk, w, hw, j => by
    refine (ir.fieldForkSoundFree src R (R.frobOk hb)).toFork_εj_mul_le hw.le_one
      (ProtocolSpec.appendError_le
        (runError_forkJoin_le src R R.rsFree R.claimOk_free (List.length_map _) hk.combinations _)
        ((Frobenius.bounds_error _ _).le_of_forall fun x hx => ?_))
      ((fieldForkSoundFree_groundBounds src R hb hw).le_of_forall
        fun x hx => hk.opening (c := R.numbers.groundCharges (R.npAt true))
          (by simp [FieldReady.openingChargesOf]) x hx) j
    simp only [Frobenius.charges, PartCharges.diag, List.mem_singleton] at hx
    exact hx ▸ hk.frob rfl

/-- **The weighted round errors of the forked domain sum to at most `fieldSumBoundOf`** at either
arm: the commit rounds to the opening test's commit charges (`TreeFork.Sound.sum_toFork_εc_le`),
the branches to the covered batches' and GKR's charges (`sum_branchError_le`), the join to the
combinations' charge, the Frobenius response's where the domain has it and the opening test's
proof-phase charges with grinding (`TreeFork.Sound.sum_toFork_εj_mul_le`,
`OpeningNumbers.bounds_groundCharges`, `sum_runError_forkJoin_le`). -/
theorem fieldForkFullOf_sum_le (T : ir.CircuitsEnforce I src) :
    ∀ (b : Bool) (hb : frobB R.forms.commitment R.Pk.p R.forms.chain = b) {w},
      JoinWeights src R b hb w →
      ∑ j, (fieldForkFullOf src R b hb).εc j +
        ((∑ i, ∑ j, (fieldForkFullOf src R b hb).εb i j) +
          ∑ j, (fieldForkFullOf src R b hb).εj j * w j) ≤
          ir.fieldSumBoundOf I src R b hb
  | false, hb, w, hw => by
    have hc : (ir.fieldForkSound src R hb).cpSound.commitCharges =
        (R.openingSound src hb).commitCharges := OpeningNumbers.commitCharges_sound_congr _ _
    have h1 := (ir.fieldForkSound src R hb).sum_toFork_εc_le
    have h3 := (ir.fieldForkSound src R hb).sum_toFork_εj_mul_le hw.le_one
    have hg := (fieldForkSound_groundBounds src R hb hw).sum_le
    rw [hc] at h1
    calc _ ≤ (R.openingSound src hb).commitCharges.sumList.sum +
          (((PartCharges.sumOf (ir.batchCharges d R.forms R.Pk)).sum +
            (ir.gkrCharges I d src R.forms.gkr).sumList.sum) +
          ((R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K +
            (R.numbers.groundCharges (R.npAt false)).sumList.sum)) :=
        add_le_add h1 (add_le_add (ir.sum_branchError_le src R.forms R.rs T)
          (h3.trans (add_le_add (sum_runError_forkJoin_le src R R.rs R.claimOk rfl _) hg)))
      _ = ir.fieldSumBoundOf I src R false hb := by
        simp only [fieldSumBoundOf, FieldReady.partChargesOf, FieldReady.openingChargesOf,
          frobChargesAt, PartCharges.sumOf, List.flatMap_append, List.cons_append,
          List.nil_append, List.sum_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          PartCharges.pair, List.sum_cons, List.sum_nil, add_zero]
        ring
  | true, hb, w, hw => by
    have hc : (ir.fieldForkSoundFree src R (R.frobOk hb)).cpSound.commitCharges =
        (R.openingSoundFree src (R.frobOk hb)).commitCharges :=
      OpeningNumbers.commitCharges_sound_congr _ _
    have h1 := (ir.fieldForkSoundFree src R (R.frobOk hb)).sum_toFork_εc_le
    have h3 := (ir.fieldForkSoundFree src R (R.frobOk hb)).sum_toFork_εj_mul_le hw.le_one
    have hg := (fieldForkSoundFree_groundBounds src R hb hw).sum_le
    rw [hc] at h1
    calc _ ≤ (R.openingSoundFree src (R.frobOk hb)).commitCharges.sumList.sum +
          (((PartCharges.sumOf (ir.batchCharges d R.forms R.Pk)).sum +
            (ir.gkrCharges I d src R.forms.gkr).sumList.sum) +
          (((R.rs.length : ℝ≥0) / Fintype.card (I (ir.domainField d)).K +
            (Frobenius.charges (I (ir.domainField d)).K).sumList.sum) +
            (R.numbers.groundCharges (R.npAt true)).sumList.sum)) :=
        add_le_add h1 (add_le_add (ir.sum_branchError_le src R.forms R.rsFree T)
          (h3.trans (add_le_add ((ProtocolSpec.sum_appendError _ _).trans_le (add_le_add
            (sum_runError_forkJoin_le src R R.rsFree R.claimOk_free (List.length_map _) _)
            (Frobenius.bounds_error _ _).sum_le)) hg)))
      _ = ir.fieldSumBoundOf I src R true hb := by
        simp only [fieldSumBoundOf, FieldReady.partChargesOf, FieldReady.openingChargesOf,
          frobChargesAt, PartCharges.sumOf, List.flatMap_append, List.cons_append,
          List.nil_append, List.sum_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          PartCharges.pair, List.sum_cons, List.sum_nil, add_zero]
        ring

end ForkDispatch

section Grinds

variable {ir : RealizedProgram}

/-- **A ground phase's grind bits** are its grind's (`phaseBits`): the ground phases are well
formed (`GrindsOk`), so phase `k + 1` has one grind. -/
theorem phaseBits_of_mem (h : ir.GrindsOk) {k : ℕ} {g : Export.PhaseGrind}
    (hg : g ∈ ir.phaseGrinds) (hk : g.phase = k + 1) : ir.phaseBits k = g.bits := by
  have hnd : (ir.phaseGrinds.map Export.PhaseGrind.phase).Nodup := h.1.imp (ne_of_lt)
  have hl : ir.phaseGrindList k = [g] := by
    have hall : ∀ x ∈ ir.phaseGrindList k, x = g := fun x hx => by
      obtain ⟨hx, hxk⟩ := List.mem_filter.1 hx
      exact List.inj_on_of_nodup_map hnd hx hg ((beq_iff_eq.1 hxk).trans hk.symm)
    have hgl : g ∈ ir.phaseGrindList k := List.mem_filter.2 ⟨hg, beq_iff_eq.2 hk⟩
    have hnd' : (ir.phaseGrindList k).Nodup := (List.Nodup.of_map _ hnd).filter _
    generalize ir.phaseGrindList k = l at hall hgl hnd'
    match l, hall, hgl, hnd' with
    | [], _, hgl, _ => cases hgl
    | [a], hall, _, _ => rw [hall a List.mem_cons_self]
    | a :: b :: t, hall, _, hnd' =>
      have hab : a = b := (hall a List.mem_cons_self).trans (hall b (by simp)).symm
      subst hab
      exact absurd List.mem_cons_self (List.nodup_cons.1 hnd').1
  rw [phaseBits, hl]
  simp

/-- **A phase without a grind has no grind bits** (`phaseBits`). -/
theorem phaseBits_of_forall {k : ℕ} (h : ∀ g ∈ ir.phaseGrinds, g.phase ≠ k + 1) :
    ir.phaseBits k = 0 := by
  have hl : ir.phaseGrindList k = [] :=
    List.filter_eq_nil_iff.2 fun g hg => by simpa using h g hg
  rw [phaseBits, hl]
  rfl

end Grinds

namespace ProofSystem

variable {P : ProofParams} {ir : RealizedProgram} {I : Interp} (B : ir.ProofSystem P I)
  (R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P) {W Stmt : Type}
  {rel : Set (ir.Valuation I × W)}
  (Lw : Lowering (ir.layout I) (Constraint.guard (ir.stmtOk I) (Constraint.ofRel rel))
    (GordieHowe.Domain.lowered (B.withFieldProofs R).domains))
  (f : Stmt → ir.Valuation I) (fits : ∀ d : Fin ir.domains.length, ForkFits B.src (R d))

/-- **The grinding points on the generic per-field domain proofs** (`IOP.points`): every ground
phase's (`ir.phaseGrinds`, `IOP.phasePoint`) and every ground column point's (the certificate's
`OpeningCert.columnGrind`, `IOP.columnPoint`). -/
def fieldPoints : List (((B.fieldBranches R).iopOf Lw).shape.Idx × GrindPoint) :=
  (ir.phaseGrinds.map fun g => ((B.fieldBranches R).iopOf Lw).phasePoint g.phase g.bits g.nonceBytes) ++
    (List.finRange ir.domains.length).filterMap fun d =>
      (R d).cert.columnGrind.map fun n => ((B.fieldBranches R).iopOf Lw).columnPoint d n.w n.nb

/-- **A grinding point on the generic per-field domain proofs** is a ground phase's
(`IOP.phasePoint`) or a ground column point's (`IOP.columnPoint`). -/
theorem mem_fieldPoints {j : ((B.fieldBranches R).iopOf Lw).shape.Idx} {g : GrindPoint}
    (h : (j, g) ∈ B.fieldPoints R Lw) :
    (∃ p ∈ ir.phaseGrinds,
      (j, g) = ((B.fieldBranches R).iopOf Lw).phasePoint p.phase p.bits p.nonceBytes) ∨
    ∃ d n, (R d).cert.columnGrind = some n ∧
      (j, g) = ((B.fieldBranches R).iopOf Lw).columnPoint d n.w n.nb := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p, hp, he⟩ := List.mem_map.1 h
    exact .inl ⟨p, hp, he.symm⟩
  · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h
    obtain ⟨n, hn, he⟩ := Option.map_eq_some_iff.1 hd
    exact .inr ⟨d, n, hn, he.symm⟩

/-- **A value of the grinding points summed** on the generic per-field domain proofs: `u bits nb`
over every ground phase (`ir.phaseGrinds`) and every ground column point
(`OpeningCert.columnGrind`). It reads neither the proof system nor the lowering
(`sum_map_fieldPoints`). -/
def fieldGrindSum {N : Type*} [AddCommMonoid N] (u : ℕ → ℕ → N) : N :=
  (ir.phaseGrinds.map fun g => u g.bits g.nonceBytes).sum +
    ((List.finRange ir.domains.length).filterMap fun d =>
      (R d).cert.columnGrind.map fun n => u n.w n.nb).sum

/-- **A value summed over `fieldPoints` is `fieldGrindSum`.** -/
theorem sum_map_fieldPoints {N : Type*} [AddCommMonoid N] (u : ℕ → ℕ → N) :
    ((B.fieldPoints R Lw).map fun p => u p.2.bits p.2.nonceBytes).sum = fieldGrindSum R u := by
  simp only [fieldPoints, fieldGrindSum, List.map_append, List.sum_append, List.map_map,
    List.map_filterMap, Option.map_map]
  rfl

/-- **The largest test bytes of a grind** on the generic per-field domain proofs: a ground phase's
(`ir.phaseGrinds`) or a ground column point's (`OpeningCert.columnGrind`), `⌈w/8⌉` each
(`grindTestBytes`). The C++ grants a ground point its test bytes beyond its budget
(`lib/random/transcript.h:400-408`). `0` without grinds. -/
def grindGrant : ℕ :=
  max ((ir.phaseGrinds.map fun g => grindTestBytes g.bits).foldr max 0)
    (Finset.univ.sup fun d => ((R d).cert.columnGrind.map fun n => grindTestBytes n.w).getD 0)

/-- **Every grinding point's test bytes are within `grindGrant`.** -/
theorem testBytes_le_grindGrant :
    ∀ p ∈ B.fieldPoints R Lw, grindTestBytes p.2.bits ≤ grindGrant R := by
  rintro ⟨j, g⟩ hp
  rcases B.mem_fieldPoints R Lw hp with ⟨q, hq, he⟩ | ⟨d, n, hn, he⟩
  · cases he
    show grindTestBytes q.bits ≤ grindGrant R
    unfold grindGrant
    exact (List.le_foldr_max_of_mem (l := ir.phaseGrinds.map fun g => grindTestBytes g.bits)
      (List.mem_map.2 ⟨q, hq, rfl⟩)).trans (le_max_left _ _)
  · cases he
    show grindTestBytes n.w ≤ grindGrant R
    unfold grindGrant
    refine le_trans ?_ (le_trans (Finset.le_sup (f := fun d =>
      ((R d).cert.columnGrind.map fun n => grindTestBytes n.w).getD 0) (Finset.mem_univ d))
      (le_max_right _ _))
    simp [hn]

/-- **Every grinding point's round passes `good` with its test bytes**, on the readers without
grinding of the per-field domain proofs (the forked commit, branch and join readers at the joins'
grants `gr`) and the phases' readers `appReaders`: at a ground phase, when every phase's
challenge round does with its grind's test bytes (`hphase`); at a ground column point, when every
load within its domain's load figure at `Lm` does, the column query's draws after the test bytes
being the column point's load (`forkJoinReadersOf_last`, `FieldReady.add_le_columnLoad`). -/
theorem fieldPoints_good (gr : Fin ir.domains.length → ForkGrants)
    (appReaders : SpecReaders ((B.fieldBranches R).iopOf Lw).app.spec) {good : Load → Prop}
    {Lm : Fin ir.domains.length → ℕ} (hgood : ∀ d L, L ≤ (R d).loadFig (Lm d) → good L)
    (hphase : ∀ p ∈ ir.phaseGrinds, ∀ j : ((B.fieldBranches R).iopOf Lw).app.spec.ChallengeIdx,
      (j.1 : ℕ) = 2 * (p.phase - 1) →
        good (Load.add ⟨1, grindTestBytes p.bits⟩ (appReaders j).load)) :
    ∀ j g, (j, g) ∈ (((B.fieldBranches R).iopOf Lw).withPoints (B.fieldPoints R Lw)).points →
      ∀ i : ((((B.fieldBranches R).iopOf Lw).withPoints (B.fieldPoints R Lw)).base j).ChallengeIdx,
        (i.1 : ℕ) = g.round →
          good (Load.add ⟨1, grindTestBytes g.bits⟩
            ((((B.fieldBranches R).iopOf Lw).withPoints (B.fieldPoints R Lw)).baseReadersOf
              (fun d => forkCommitReadersOf B.src (R d) (R d).cod.rd _ rfl) appReaders
              (fun d => forkBranchReadersOf B.src (R d) (R d).cod.fb (R d).cod.readers _ rfl)
              (fun d => forkJoinReadersOf B.src (R d) (R d).cod.rd (gr d) _ rfl) j i).load) := by
  intro j g hmem i hi
  rcases B.mem_fieldPoints R Lw hmem with ⟨p, hp, he⟩ | ⟨d, n, hn, he⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hi' : (i.1 : ℕ) = 1 + (((B.fieldBranches R).iopOf Lw).withPoints
        (B.fieldPoints R Lw)).nc + 2 * (p.phase - 1) := hi
    obtain ⟨j', hj', e⟩ := IOP.baseReadersOf_pre_load _ i (by omega)
    exact (congrArg (fun L => good (Load.add ⟨1, grindTestBytes p.bits⟩ L)) e).mpr
      (hphase p hp j' (by omega))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hlt : (i.1 : ℕ) < (fieldForkShapeOf B.src (R d) _ rfl).jn := i.1.2
    have hi' : (i.1 : ℕ) = (fieldForkShapeOf B.src (R d) _ rfl).jn - 1 := hi
    have hlast := forkJoinReadersOf_last B.src (R d) (R d).cod.rd (gr d) _ rfl i (by omega)
    refine hgood d _ (le_trans ?_ (((R d).add_le_columnLoad hn).trans
      ((R d).columnLoad_le_loadFig _)))
    exact ⟨Nat.add_le_add_left hlast.draws 1, max_le_max le_rfl hlast.bytes⟩

/-- **The multi-circuit IOP with forked domains on the generic per-field domain proofs** at the
lowering `Lw`, ground at `fieldPoints`, the statement read through `f`. -/
abbrev fieldIop := (((B.fieldBranches R).iopOf Lw).withPoints (B.fieldPoints R Lw)).comap f

/-- **The C++ series–parallel transcript on the generic per-field domain proofs** (module docstring). -/
def fieldForkTranscript (label : List Byte) (k : ℕ) (stmt : Codec Stmt)
    (name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte)
    (appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20))
    (appReaders : SpecReaders (B.fieldIop R Lw f).app.spec) (maxGrant : ℕ) :
    ProofSystemTranscript (B.fieldIop R Lw f) where
  label := label
  k := k
  stmt := stmt
  name := name
  commitWrites d := forkCommitWritesOf B.src (R d) (R d).cod.FB (fits d).commitWrites _ rfl
  appWrites := appWrites
  branchWrites d :=
    forkBranchWritesOf B.src (R d) (R d).cod.FB (fits d).mx (fits d).sizes (fits d).gkr _ rfl
  joinWrites d :=
    forkJoinWritesOf B.src (R d) (R d).cod.FB (fits d).mx (fits d).sizes (fits d).respFits
      (fits d).writes _ rfl
  leaf d := forkLeafCodecOf B.src (R d) (R d).cod.FB _ rfl
  commitReaders d := forkCommitReadersOf B.src (R d) (R d).cod.rd _ rfl
  appReaders := appReaders
  branchReaders d := forkBranchReadersOf B.src (R d) (R d).cod.fb (R d).cod.readers _ rfl
  joinReaders d := forkJoinReadersOf B.src (R d) (R d).cod.rd (fits d).grants _ rfl
  grindReaders j i := GrindRoles.ofPointsWordReader _ _ j i.1
  maxGrant := maxGrant

/-- **The largest grant of the transcript on the generic per-field domain proofs** at the joins'
grants `g`: the application phase's readers' and every domain's join's (`forkJoinGrant`), its
Frobenius response's point's (`forkFrobGrant`, none without the response), its opening test's
(`forkOpeningGrant`) and its branches' (`forkBranchGrant`) at the circuits' shapes, and then the
largest test bytes of a grind (`grindGrant`), which the C++ grants a ground point beyond its grant
(`lib/random/transcript.h:400-408`). -/
def fieldForkGrant (g : Fin ir.domains.length → ForkGrants) {n : ℕ} {Q : ProtocolSpec n}
    (appReaders : SpecReaders Q) : ℕ :=
  max appReaders.maxGrant (Finset.univ.sup fun d =>
    max (max (forkJoinGrant (R d) (g d)) (max (forkFrobGrant (R d)) (forkOpeningGrant (R d))))
      (forkBranchGrant (R d))) + grindGrant R

/-- **A domain's commit rounds', join's and branches' largest grants are within its part of
`fieldForkGrant`** when the field reader grants nothing (`maxGrant_forkCommitReadersOf`,
`maxGrant_forkJoinReadersOf`, `forkBranchReadersOf_maxGrant_le`). -/
theorem forkReaders_maxGrant_le (d : Fin ir.domains.length) (hrd : (R d).cod.rd.grant = 0)
    (g : ForkGrants) :
    max (max (forkCommitReadersOf B.src (R d) (R d).cod.rd _ rfl).maxGrant
        (forkJoinReadersOf B.src (R d) (R d).cod.rd g _ rfl).maxGrant)
        (Finset.univ.sup fun b =>
          (forkBranchReadersOf B.src (R d) (R d).cod.fb (R d).cod.readers _ rfl b).maxGrant) ≤
      max (max (forkJoinGrant (R d) g) (max (forkFrobGrant (R d)) (forkOpeningGrant (R d))))
        (forkBranchGrant (R d)) :=
  max_le_max
    (max_le ((maxGrant_forkCommitReadersOf B.src (R d) B.enforce hrd _ rfl).trans
        (le_max_of_le_right (le_max_right _ _)))
      (maxGrant_forkJoinReadersOf B.src (R d) B.enforce hrd g _ rfl))
    (Finset.sup_le fun b _ => forkBranchReadersOf_maxGrant_le B.src (R d) B.enforce _ rfl b)

/-- **The largest grant of a round of the transcript** is at most `fieldForkGrant` when the
fields' readers grant nothing (`IOP.sup_readersOf_maxGrant_le`, `forkReaders_maxGrant_le`,
`testBytes_le_grindGrant`). -/
theorem sup_fieldForkTranscript_maxGrant (hrd : ∀ d, (R d).cod.rd.grant = 0) {label : List Byte}
    {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIop R Lw f).app.spec} {mg : ℕ} :
    Finset.univ.sup (fun q : (B.fieldIop R Lw f).term.Leaf => ((B.fieldForkTranscript R Lw f fits
      label k stmt name appWrites appReaders mg).readers q.label).maxGrant) ≤
      fieldForkGrant R (fun d => (fits d).grants) appReaders :=
  ((B.fieldIop R Lw f).sup_readersOf_maxGrant_le (B.testBytes_le_grindGrant R Lw)).trans
    (Nat.add_le_add_right (max_le_max le_rfl (Finset.sup_mono_fun fun d _ =>
      B.forkReaders_maxGrant_le R d (hrd d) _)) _)

/-- **Every round's load satisfies `good`** when every load within its domain's load figure
(`FieldReady.loadFig`) does and the phases' readers' loads do. -/
theorem fieldForkLoads {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIop R Lw f).app.spec} {mg : ℕ} {good : Load → Prop}
    (hgood : ∀ d L, L ≤ (R d).loadFig (fits d).Lmax → good L)
    (hw : ∀ (d : Fin ir.domains.length) i,
      (ir.circSource d B.src i).weightsAt (R d).forms.gkr ≤ (fits d).Lmax)
    (happ : appReaders.AllLoads good)
    (hphase : ∀ p ∈ ir.phaseGrinds, ∀ j : (B.fieldIop R Lw f).app.spec.ChallengeIdx,
      (j.1 : ℕ) = 2 * (p.phase - 1) →
        good (Load.add ⟨1, grindTestBytes p.bits⟩ (appReaders j).load)) :
    ∀ j, ((B.fieldForkTranscript R Lw f fits label k stmt name appWrites appReaders
      mg).readers j).AllLoads
      good :=
  (B.fieldIop R Lw f).readersOf_allLoads
    ((B.fieldIop R Lw f).baseReadersOf_allLoads
      (fun d => (forkCommitReadersOf_allLoads B.src (R d) B.enforce (fits d).loads.rest _ rfl).mono
        fun _ h => hgood d _ h)
      happ
      (fun d b => (forkBranchReadersOf_allLoads B.src (R d) (R d).cod.fb (fits d).loads.rest
        (hw d) _ rfl b).mono fun _ h => hgood d _ h)
      (fun d => (forkJoinReadersOf_allLoads B.src (R d) B.enforce _ (fits d).loads _ rfl).mono
        fun _ h => hgood d _ h))
    (fun j g hm i hi => (congrArg (fun L => good (Load.add ⟨1, grindTestBytes g.bits⟩ L))
      (IOP.baseReadersOf_comap_load _ f j i)).mpr
        (B.fieldPoints_good R Lw (fun d => (fits d).grants) appReaders hgood hphase j g hm i hi))

/-- **Every round's load at its grant satisfies `good`**, a predicate larger grants keep, when
every load within its domain's load figure at the rest sizes `Lr d` passes at grant `0`, every
domain's first combination passes at its grant for every number of touching claims up to the
claim count, and the phases' readers do. -/
theorem fieldForkLoadsGranted {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIop R Lw f).app.spec} {mg : ℕ} {good : ℕ → Load → Prop}
    (hg : ∀ g L, good 0 L → good g L) {Lr : Fin ir.domains.length → ℕ}
    (hLr : ∀ d, ForkRestSizesLe B.src (R d) (Lr d))
    (hrest : ∀ d L, L ≤ (R d).loadFig (Lr d) → good 0 L)
    (hw : ∀ d : Fin ir.domains.length, ∀ m ≤ (R d).forms.gkr.weightsWithin (ir.gkrWidth d), ∀ g L,
      FieldProof.OpeningTest.elemsGrant m (R d).cod.fb ≤ g → L ≤ (R d).cod.rd.load.nsmul m →
        good g L)
    (hstage : ∀ d : Fin ir.domains.length, ∀ n ≤ ir.claimCount (d := (d : ℕ)) (Pk := (R d).Pk),
      good ((CReader.pi n (R d).cod.rd).extend ((fits d).grants.stage 0)).grant
        ((R d).cod.rd.load.nsmul n))
    (happ : appReaders.AllGranted good)
    (hphase : ∀ p ∈ ir.phaseGrinds, ∀ j : (B.fieldIop R Lw f).app.spec.ChallengeIdx,
      (j.1 : ℕ) = 2 * (p.phase - 1) →
        good 0 (Load.add ⟨1, grindTestBytes p.bits⟩ (appReaders j).load)) :
    ∀ j, ((B.fieldForkTranscript R Lw f fits label k stmt name appWrites appReaders
      mg).readers j).AllGranted
      good :=
  (B.fieldIop R Lw f).readersOf_allGranted hg
    ((B.fieldIop R Lw f).baseReadersOf_allGranted
      (fun d => SpecReaders.AllGranted.of_allLoads hg
        ((forkCommitReadersOf_allLoads B.src (R d) B.enforce (hLr d) _ rfl).mono (hrest d)))
      happ
      (fun d b => forkBranchReadersOf_allGranted B.src (R d) B.enforce (R d).cod.fb (hLr d) hg
        (hrest d) (hw d) _ rfl b)
      (fun d => forkJoinReadersOf_allGranted B.src (R d) B.enforce _ (hLr d) hg (hrest d)
        (hstage d) _ rfl))
    (fun j g hm i hi => (congrArg (fun L => good 0 (Load.add ⟨1, grindTestBytes g.bits⟩ L))
      (IOP.baseReadersOf_comap_load _ f j i)).mpr
        (B.fieldPoints_good R Lw (fun d => (fits d).grants) appReaders (good := good 0) (Lm := Lr)
          hrest hphase j g hm i hi))

/-! ### Statements read through a map and checked (`comapWith`) -/

/-- **The multi-circuit IOP with forked domains on the generic per-field domain proofs** at the
lowering `Lw`, the statement read through `f` and checked by `chk`. -/
abbrev fieldIopWith (chk : Stmt → Bool) :=
  (((B.fieldBranches R).iopOf Lw).withPoints (B.fieldPoints R Lw)).comapWith f chk

/-- **The C++ series–parallel transcript of `fieldIopWith`** (as `fieldForkTranscript`). -/
def fieldForkTranscriptWith (chk : Stmt → Bool) (label : List Byte) (k : ℕ)
    (stmt : Codec Stmt)
    (name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m, Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) →
      List Byte)
    (appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20))
    (appReaders : SpecReaders (B.fieldIopWith R Lw f chk).app.spec) (maxGrant : ℕ) :
    ProofSystemTranscript (B.fieldIopWith R Lw f chk) where
  label := label
  k := k
  stmt := stmt
  name := name
  commitWrites d := forkCommitWritesOf B.src (R d) (R d).cod.FB (fits d).commitWrites _ rfl
  appWrites := appWrites
  branchWrites d :=
    forkBranchWritesOf B.src (R d) (R d).cod.FB (fits d).mx (fits d).sizes (fits d).gkr _ rfl
  joinWrites d :=
    forkJoinWritesOf B.src (R d) (R d).cod.FB (fits d).mx (fits d).sizes (fits d).respFits
      (fits d).writes _ rfl
  leaf d := forkLeafCodecOf B.src (R d) (R d).cod.FB _ rfl
  commitReaders d := forkCommitReadersOf B.src (R d) (R d).cod.rd _ rfl
  appReaders := appReaders
  branchReaders d := forkBranchReadersOf B.src (R d) (R d).cod.fb (R d).cod.readers _ rfl
  joinReaders d := forkJoinReadersOf B.src (R d) (R d).cod.rd (fits d).grants _ rfl
  grindReaders j i := GrindRoles.ofPointsWordReader _ _ j i.1
  maxGrant := maxGrant

/-- **The largest grant of a round of `fieldForkTranscriptWith`** (as
`sup_fieldForkTranscript_maxGrant`). -/
theorem sup_fieldForkTranscriptWith_maxGrant (hrd : ∀ d, (R d).cod.rd.grant = 0)
    {chk : Stmt → Bool} {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m, Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) →
      List Byte}
    {appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIopWith R Lw f chk).app.spec} {mg : ℕ} :
    Finset.univ.sup (fun q : (B.fieldIopWith R Lw f chk).term.Leaf =>
      ((B.fieldForkTranscriptWith R Lw f fits chk label k stmt name appWrites appReaders
        mg).readers q.label).maxGrant) ≤
      fieldForkGrant R (fun d => (fits d).grants) appReaders :=
  ((B.fieldIopWith R Lw f chk).sup_readersOf_maxGrant_le (B.testBytes_le_grindGrant R Lw)).trans
    (Nat.add_le_add_right (max_le_max le_rfl (Finset.sup_mono_fun fun d _ =>
      B.forkReaders_maxGrant_le R d (hrd d) _)) _)

/-- **Every round's load of `fieldForkTranscriptWith` satisfies `good`** (as `fieldForkLoads`). -/
theorem fieldForkLoadsWith {chk : Stmt → Bool} {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m, Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) →
      List Byte}
    {appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIopWith R Lw f chk).app.spec} {mg : ℕ} {good : Load → Prop}
    (hgood : ∀ d L, L ≤ (R d).loadFig (fits d).Lmax → good L)
    (hw : ∀ (d : Fin ir.domains.length) i,
      (ir.circSource d B.src i).weightsAt (R d).forms.gkr ≤ (fits d).Lmax)
    (happ : appReaders.AllLoads good)
    (hphase : ∀ p ∈ ir.phaseGrinds, ∀ j : (B.fieldIopWith R Lw f chk).app.spec.ChallengeIdx,
      (j.1 : ℕ) = 2 * (p.phase - 1) →
        good (Load.add ⟨1, grindTestBytes p.bits⟩ (appReaders j).load)) :
    ∀ j, ((B.fieldForkTranscriptWith R Lw f fits chk label k stmt name appWrites
      appReaders mg).readers j).AllLoads good :=
  (B.fieldIopWith R Lw f chk).readersOf_allLoads
    ((B.fieldIopWith R Lw f chk).baseReadersOf_allLoads
      (fun d => (forkCommitReadersOf_allLoads B.src (R d) B.enforce (fits d).loads.rest _ rfl).mono
        fun _ h => hgood d _ h)
      happ
      (fun d b => (forkBranchReadersOf_allLoads B.src (R d) (R d).cod.fb (fits d).loads.rest
        (hw d) _ rfl b).mono fun _ h => hgood d _ h)
      (fun d => (forkJoinReadersOf_allLoads B.src (R d) B.enforce _ (fits d).loads _ rfl).mono
        fun _ h => hgood d _ h))
    (fun j g hm i hi => (congrArg (fun L => good (Load.add ⟨1, grindTestBytes g.bits⟩ L))
      (IOP.baseReadersOf_comapWith_load _ f chk j i)).mpr
        (B.fieldPoints_good R Lw (fun d => (fits d).grants) appReaders hgood hphase j g hm i hi))

/-- **Every round's load of `fieldForkTranscriptWith` at its grant satisfies `good`** (as
`fieldForkLoadsGranted`). -/
theorem fieldForkLoadsGrantedWith {chk : Stmt → Bool} {label : List Byte} {k : ℕ}
    {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m, Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) →
      List Byte}
    {appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIopWith R Lw f chk).app.spec} {mg : ℕ} {good : ℕ → Load → Prop}
    (hg : ∀ g L, good 0 L → good g L) {Lr : Fin ir.domains.length → ℕ}
    (hLr : ∀ d, ForkRestSizesLe B.src (R d) (Lr d))
    (hrest : ∀ d L, L ≤ (R d).loadFig (Lr d) → good 0 L)
    (hw : ∀ d : Fin ir.domains.length, ∀ m ≤ (R d).forms.gkr.weightsWithin (ir.gkrWidth d), ∀ g L,
      FieldProof.OpeningTest.elemsGrant m (R d).cod.fb ≤ g → L ≤ (R d).cod.rd.load.nsmul m →
        good g L)
    (hstage : ∀ d : Fin ir.domains.length, ∀ n ≤ ir.claimCount (d := (d : ℕ)) (Pk := (R d).Pk),
      good ((CReader.pi n (R d).cod.rd).extend ((fits d).grants.stage 0)).grant
        ((R d).cod.rd.load.nsmul n))
    (happ : appReaders.AllGranted good)
    (hphase : ∀ p ∈ ir.phaseGrinds, ∀ j : (B.fieldIopWith R Lw f chk).app.spec.ChallengeIdx,
      (j.1 : ℕ) = 2 * (p.phase - 1) →
        good 0 (Load.add ⟨1, grindTestBytes p.bits⟩ (appReaders j).load)) :
    ∀ j, ((B.fieldForkTranscriptWith R Lw f fits chk label k stmt name appWrites
      appReaders mg).readers j).AllGranted good :=
  (B.fieldIopWith R Lw f chk).readersOf_allGranted hg
    ((B.fieldIopWith R Lw f chk).baseReadersOf_allGranted
      (fun d => SpecReaders.AllGranted.of_allLoads hg
        ((forkCommitReadersOf_allLoads B.src (R d) B.enforce (hLr d) _ rfl).mono (hrest d)))
      happ
      (fun d b => forkBranchReadersOf_allGranted B.src (R d) B.enforce (R d).cod.fb (hLr d) hg
        (hrest d) (hw d) _ rfl b)
      (fun d => forkJoinReadersOf_allGranted B.src (R d) B.enforce _ (hLr d) hg (hrest d)
        (hstage d) _ rfl))
    (fun j g hm i hi => (congrArg (fun L => good 0 (Load.add ⟨1, grindTestBytes g.bits⟩ L))
      (IOP.baseReadersOf_comapWith_load _ f chk j i)).mpr
        (B.fieldPoints_good R Lw (fun d => (fits d).grants) appReaders (good := good 0) (Lm := Lr)
          hrest hphase j g hm i hi))

/-- Domain `d` has a branch per covered batch and GKR's (`nBranch`). -/
theorem fieldForkNb (d : Fin (B.fieldIop R Lw f).m) :
    ((B.fieldIop R Lw f).circuit d).nb = ir.nBranch d (R d).Pk :=
  nb_fieldForkShapeOf B.src (R d) _ rfl

/-! ### The errors of the composite with grinding -/

/-- **The composite on the generic per-field domain proofs at its grinding points**, before its
statements are read through a map (`fieldIop`, `fieldIopWith`). -/
abbrev fieldIopPts := ((B.fieldBranches R).iopOf Lw).withPoints (B.fieldPoints R Lw)

/-- **A grinding point of a join is its domain's column point** (`fieldPoints`). -/
theorem fieldPoints_jn {d : Fin ir.domains.length} {p} (hp : p ∈ B.fieldPoints R Lw)
    (hd : p.1 = .jn d) : ∃ n, (R d).cert.columnGrind = some n ∧
      p.2 = ⟨((B.fieldBranches R).iopOf Lw).rounds (.jn d) - 1, n.w, n.nb⟩ := by
  rcases List.mem_append.1 hp with h | h
  · obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
    cases hd
  · obtain ⟨d', -, hd'⟩ := List.mem_filterMap.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hd'
    cases hd
    exact ⟨n, hn, rfl⟩

/-- **A grinding point of the prefix is a ground phase's point** (`fieldPoints`). -/
theorem fieldPoints_pre {p} (hp : p ∈ B.fieldPoints R Lw) (hd : p.1 = .pre) :
    ∃ g ∈ ir.phaseGrinds,
      p.2 = ⟨1 + ((B.fieldBranches R).iopOf Lw).nc + 2 * (g.phase - 1), g.bits, g.nonceBytes⟩ := by
  rcases List.mem_append.1 hp with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    exact ⟨g, hg, rfl⟩
  · obtain ⟨d', -, hd'⟩ := List.mem_filterMap.1 h
    obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 hd'
    cases hd

/-- **Every grinding point's nonce has at most `2^8` bytes**: a ground phase's (`GrindsOk`) and a
ground column point's (`EvalNums.Valid`, from the certificate's fit). -/
theorem fieldPoints_nonceBytes_le (hg : ir.GrindsOk) :
    ∀ p ∈ B.fieldPoints R Lw, p.2.nonceBytes ≤ 2 ^ 8 := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 h
    exact (hg.2 g hgm).2.2.2
  · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hd
    rcases hc : (R d).cert with l | n'
    · rw [hc] at hn
      cases hn
    · rw [hc] at hn
      simp only [OpeningCert.columnGrind] at hn
      split_ifs at hn
      cases hn
      exact ((R d).fits_of_cert hc).valid.nb_le

/-- **Every nonce of the composite has at most `2^8` bytes** (`fieldPoints_nonceBytes_le`). -/
theorem fieldIop_nonce_le (hg : ir.GrindsOk) :
    ∀ j i nb, (B.fieldIop R Lw f).grind j i = .nonce nb → nb ≤ 2 ^ 8 := fun _ _ _ h => by
  obtain ⟨p, hp, -, rfl⟩ := GrindRoles.exists_mem_of_ofPoints_eq_nonce h
  exact B.fieldPoints_nonceBytes_le R Lw hg p hp

/-- **Every nonce of the checked composite has at most `2^8` bytes** (`fieldPoints_nonceBytes_le`). -/
theorem fieldIopWith_nonce_le (chk : Stmt → Bool) (hg : ir.GrindsOk) :
    ∀ j i nb, (B.fieldIopWith R Lw f chk).grind j i = .nonce nb → nb ≤ 2 ^ 8 := fun _ _ _ h => by
  obtain ⟨p, hp, -, rfl⟩ := GrindRoles.exists_mem_of_ofPoints_eq_nonce h
  exact B.fieldPoints_nonceBytes_le R Lw hg p hp

/-- **The join's rounds pass with at most the column point's probability** (`JoinWeights`): at
most `1`, and at most `2^-w` at the join's last round when the certificate's column point is
ground at `w` bits (`IOP.pass_le_point`). -/
theorem fieldJoinWeights (d : Fin ir.domains.length) :
    JoinWeights B.src (R d) _ rfl fun j => (B.fieldIopPts R Lw).pass (.jn d) j where
  le_one _ := GrindRound.passProb_le_one _
  le_last j hj ha := by
    rcases hc : (R d).cert.columnGrind with _ | n
    · rw [(R d).columnBits_of_none hc, pow_zero, inv_one]
      exact GrindRound.passProb_le_one _
    · rw [(R d).columnBits_of_some hc]
      refine (B.fieldIopPts R Lw).pass_le_point (j := .jn d)
        (g := ⟨((B.fieldBranches R).iopOf Lw).rounds (.jn d) - 1, n.w, n.nb⟩)
        (List.mem_append_right _ (List.mem_filterMap.2 ⟨d, List.mem_finRange d, by rw [hc]; rfl⟩))
        (fun p hp hpd _ => ?_) ?_ ha
      · obtain ⟨n', hn', he⟩ := B.fieldPoints_jn R Lw hp hpd
        rw [hc] at hn'
        cases hn'
        exact he
      · have h : (j.1 : ℕ) + 1 = ((B.fieldBranches R).iopOf Lw).rounds (.jn d) := hj
        show (j.1 : ℕ) = _ - 1
        omega

/-- **Phase `k + 1`'s challenge passes with probability at most `2^-w`**, `w` its grind bits
(`phaseBits`; `IOP.pass_le_point` at the phase's point, which follows the previous phase's
message or the commit rounds' last response). -/
theorem fieldPhasePass_le (hg : ir.GrindsOk) (k : Fin ir.phases) :
    (B.fieldIopPts R Lw).pass .pre ((B.fieldIopPts R Lw).app.phaseIdx
      (Com := (B.fieldIopPts R Lw).Com) (B.fieldIopPts R Lw).commitRounds
        ((ir.layout I).chalIdx k)) ≤ (2 ^ ir.phaseBits k)⁻¹ := by
  by_cases h : ∃ g ∈ ir.phaseGrinds, g.phase = k.1 + 1
  · obtain ⟨g, hgm, hk⟩ := h
    rw [phaseBits_of_mem hg hgm hk]
    have hnd : (ir.phaseGrinds.map Export.PhaseGrind.phase).Nodup := hg.1.imp ne_of_lt
    refine (B.fieldIopPts R Lw).pass_le_point
      (g := ⟨1 + ((B.fieldBranches R).iopOf Lw).nc + 2 * (g.phase - 1), g.bits, g.nonceBytes⟩)
      (List.mem_append_left _ (List.mem_map.2 ⟨g, hgm, rfl⟩)) (fun p hp hpd hr => ?_) ?_ ?_
    · obtain ⟨g', hg', he⟩ := B.fieldPoints_pre R Lw hp hpd
      rw [he] at hr ⊢
      have h1 := (hg.2 g' hg').1
      have h2 := (hg.2 g hgm).1
      have hph : g'.phase = g.phase := by
        simp only at hr
        omega
      rw [List.inj_on_of_nodup_map hnd hg' hgm hph]
    · show 1 + (((B.fieldBranches R).iopOf Lw).nc + 2 * (k : ℕ)) =
        1 + ((B.fieldBranches R).iopOf Lw).nc + 2 * (g.phase - 1)
      omega
    · refine (B.fieldIopPts R Lw).afterProver_phaseIdx
        (.inr (GordieHowe.IOP.ProtocolSpec.EndsProver.appendN _ (Nat.pos_of_ne_zero (NeZero.ne _)) fun d =>
          endsProver_fieldForkShapeArm B.src (R d) _ rfl)) ?_
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk0
      · exact .inl (show 2 * (k : ℕ) = 0 by omega)
      · exact .inr ((ir.layout I).afterProver_chalIdx k hk0)
  · rw [phaseBits_of_forall fun g hg' he => h ⟨g, hg', he⟩, pow_zero, inv_one]
    exact GrindRound.passProb_le_one _

/-- **The phases' errors with their challenges' pass probabilities sum to at most every phase's
error over `2^w`**, `w` its grind bits (`fieldPhasePass_le`). -/
theorem fieldPhaseSum_le (hg : ir.GrindsOk) (ε' : Fin ir.phases → ℝ≥0) :
    ∑ j, (ir.layout I).error ε' j * (B.fieldIopPts R Lw).pass .pre ((B.fieldIopPts R Lw).app.phaseIdx
      (Com := (B.fieldIopPts R Lw).Com) (B.fieldIopPts R Lw).commitRounds j) ≤
      ∑ k, ε' k * (2 ^ ir.phaseBits k)⁻¹ := by
  rw [← (ir.layout I).chalIdxEquiv.sum_comp]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [show (ir.layout I).chalIdxEquiv k = (ir.layout I).chalIdx k from rfl,
    PhaseLayout.error_chalIdx]
  exact mul_le_mul' le_rfl (B.fieldPhasePass_le R Lw hg k)

/-- **A phase's error with its challenge's pass probability is within `δ`** when its error over
`2^w`, `w` its grind bits, is (`fieldPhasePass_le`). -/
theorem fieldPhaseError_le (hg : ir.GrindsOk) {ε' : Fin ir.phases → ℝ≥0} {δ : ℝ≥0}
    (happ : ∀ k, ε' k * (2 ^ ir.phaseBits k)⁻¹ ≤ δ) (j : (ir.layout I).spec.ChallengeIdx) :
    (ir.layout I).error ε' j * (B.fieldIopPts R Lw).pass .pre ((B.fieldIopPts R Lw).app.phaseIdx
      (Com := (B.fieldIopPts R Lw).Com) (B.fieldIopPts R Lw).commitRounds j) ≤ δ := by
  obtain ⟨k, rfl⟩ := (ir.layout I).chalIdxEquiv.surjective j
  rw [show (ir.layout I).chalIdxEquiv k = (ir.layout I).chalIdx k from rfl,
    PhaseLayout.error_chalIdx]
  exact (mul_le_mul' le_rfl (B.fieldPhasePass_le R Lw hg k)).trans (happ k)

variable {proj : ir.Valuation I → ir.Assignment I → W}
  {S : KnowledgeStateFunction (ir.sourceVerifier I)} {ε : (ir.sourceSpec I).ChallengeIdx → ℝ≥0}

/-- **The soundness data of the composite at its grinding points**, the statements read through
`f` (`FieldBranches.soundIOPSound`, `IOP.Sound.withPoints`, `IOP.Sound.comap`). -/
noncomputable abbrev fieldIopSound (hS : ir.SourceSound I rel proj S ε) :=
  (((B.fieldBranches R).soundIOPSound (B.fieldBranchesSound R) hS).withPoints
    (B.fieldPoints R (B.lowering hS.rbr))).comap f

/-- **The soundness data at the checked statements** (`IOP.Sound.comapWith`). -/
noncomputable abbrev fieldIopSoundWith (chk : Stmt → Bool) (hS : ir.SourceSound I rel proj S ε) :=
  (((B.fieldBranches R).soundIOPSound (B.fieldBranchesSound R) hS).withPoints
    (B.fieldPoints R (B.lowering hS.rbr))).comapWith f chk

/-- **Every round of the series–parallel composite on the generic per-field domain proofs, on its
own, is at most `δ`** (`IOP.Sound.error_le_of`): every domain's round charges within `δ`
(`FieldRoundsLeOf`): its commit rounds within its opening test's commit charges
(`fieldForkFullOf_commit_le`), a batch branch's rounds within the batch's summed errors, GKR's
rounds within its form's charges (`branchError_le`), the join's combinations, Frobenius response,
opening test and column query, the column query's error over `2^w`, within their own terms
(`fieldForkFullOf_join_le`, `fieldJoinWeights`); and every phase's error over `2^w`, `w` its grind
bits, within `δ` (`fieldPhasePass_le`). -/
theorem fieldForkError_le [Inhabited W] (hS : ir.SourceSound I rel proj S ε) {δ : ℝ≥0}
    (hk : ∀ d : Fin ir.domains.length, ir.FieldRoundsLeOf B.src (R d) _ rfl δ)
    (hg : ir.GrindsOk)
    (happ : ∀ k, ir.phaseError I ε k * (2 ^ ir.phaseBits k)⁻¹ ≤ δ) :
    ∀ c, (B.fieldIopSound R f hS).error c ≤ δ :=
  IOP.Sound.error_le_of _
    (fun d j => fieldForkFullOf_commit_le B.src (R d) _ rfl (hk d) j)
    (fun j => by
      rw [IOP.pass_comap]
      exact B.fieldPhaseError_le R (B.lowering hS.rbr) hg happ j)
    (fun d b j => fieldForkFullOf_branch_le B.src (R d) B.enforce _ rfl (hk d) b j)
    (fun d j => by
      rw [IOP.pass_comap]
      exact fieldForkFullOf_join_le B.src (R d) _ rfl (hk d) (B.fieldJoinWeights R (B.lowering hS.rbr) d) j)

/-- **The round errors of the series–parallel composite on the generic per-field domain proofs sum
to at most** the domains' `fieldSumBoundOf` and every phase's error over `2^w`
(`IOP.Sound.sum_error_le_of`, `fieldForkFullOf_sum_le`, `fieldPhasePass_le`). -/
theorem fieldForkError_sum_le [Inhabited W] (hS : ir.SourceSound I rel proj S ε)
    (hg : ir.GrindsOk) :
    ∑ c, (B.fieldIopSound R f hS).error c ≤
      ∑ d : Fin ir.domains.length, ir.fieldSumBoundOf I B.src (R d) _ rfl +
        ∑ k, ir.phaseError I ε k * (2 ^ ir.phaseBits k)⁻¹ := by
  refine (IOP.Sound.sum_error_le_of _ fun d => ?_).trans (add_le_add le_rfl ?_)
  · rw [IOP.pass_comap]
    exact fieldForkFullOf_sum_le B.src (R d) B.enforce _ rfl
      (B.fieldJoinWeights R (B.lowering hS.rbr) d)
  rw [IOP.pass_comap]
  exact B.fieldPhaseSum_le R (B.lowering hS.rbr) hg _

/-- **Every round of the composite read through `f` and checked** (as `fieldForkError_le`). -/
theorem fieldForkErrorWith_le [Inhabited W] {chk : Stmt → Bool}
    (hS : ir.SourceSound I rel proj S ε) {δ : ℝ≥0}
    (hk : ∀ d : Fin ir.domains.length, ir.FieldRoundsLeOf B.src (R d) _ rfl δ)
    (hg : ir.GrindsOk)
    (happ : ∀ k, ir.phaseError I ε k * (2 ^ ir.phaseBits k)⁻¹ ≤ δ) :
    ∀ c, (B.fieldIopSoundWith R f chk hS).error c ≤ δ :=
  IOP.Sound.error_le_of _
    (fun d j => fieldForkFullOf_commit_le B.src (R d) _ rfl (hk d) j)
    (fun j => by
      rw [IOP.pass_comapWith]
      exact B.fieldPhaseError_le R (B.lowering hS.rbr) hg happ j)
    (fun d b j => fieldForkFullOf_branch_le B.src (R d) B.enforce _ rfl (hk d) b j)
    (fun d j => by
      rw [IOP.pass_comapWith]
      exact fieldForkFullOf_join_le B.src (R d) _ rfl (hk d) (B.fieldJoinWeights R (B.lowering hS.rbr) d) j)

/-- **The round errors of the composite read through `f` and checked sum to at most** the
domains' `fieldSumBoundOf` and every phase's error over `2^w` (as `fieldForkError_sum_le`). -/
theorem fieldForkErrorWith_sum_le [Inhabited W] {chk : Stmt → Bool}
    (hS : ir.SourceSound I rel proj S ε) (hg : ir.GrindsOk) :
    ∑ c, (B.fieldIopSoundWith R f chk hS).error c ≤
      ∑ d : Fin ir.domains.length, ir.fieldSumBoundOf I B.src (R d) _ rfl +
        ∑ k, ir.phaseError I ε k * (2 ^ ir.phaseBits k)⁻¹ := by
  refine (IOP.Sound.sum_error_le_of _ fun d => ?_).trans (add_le_add le_rfl ?_)
  · rw [IOP.pass_comapWith]
    exact fieldForkFullOf_sum_le B.src (R d) B.enforce _ rfl
      (B.fieldJoinWeights R (B.lowering hS.rbr) d)
  rw [IOP.pass_comapWith]
  exact B.fieldPhaseSum_le R (B.lowering hS.rbr) hg _

end ProofSystem

end

end GordieHowe.RealizedProgram
