-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SimExtractGame
public import GordieHowe.SPBCS.KnowledgeROM
public import GordieHowe.Model.ROM.SimExtract

@[expose] public section

/-!
# Simulation-sound extractability of the spBCS compiler in the classical random-oracle model

Weak simulation-sound extractability with straight-line extraction (paper `thm:bcs-se`(2); Unruh
2017, ePrint 2017/398, Definition 14, p. 21, eq. (6), weak variant), against query-bounded
classical adversaries (`ROM.QueryBoundedAdversary`), for the spBCS compiler. The game is the
one of `GordieHowe/SPBCS/SEProg.lean` (the composed run `SEProg.compose` of the adversary's
tree with the simulation oracle, then the verifier's queries under the final oracle) with a
classical simulator program `sp` that assigns only at the keys of its chain inputs
(`GordieHowe.SPBCS.AssignsAtKeys`), with any responses, and a claim check `cv` refining the spBCS
verifier (`ClaimCheck.Refines`). The game objects are stated at the claim check
(`ClaimCheck.romGame`, `ClaimCheck.WinsROM`, `ClaimCheck.gameLog`); `romGame`, `WinsROM` and
`gameLog` are them at the spBCS verifier (`claimCheck`), and the sealed verifier is another such
claim check (`claimCheckSealed`).

**The extractor** reads the game's query table: the database extractor `dbExtract` on
`gameLog`. It is straight-line and makes no queries.

**The theorem** (`simulation_sound_extractability_rom_joint`, CY24 Definition 5.1.1 joint form):
`Pr_h[win ∧ the extractor fails] ≤ simExtractionErrorROM kq (max_c ε c) q tq Q`, the classical
spBCS knowledge error `knowledgeErrorROM k (tq + Q q + kq) c nJ κ`, `q` the simulator's
queries per proof query: the paper's `errse^C(t, Q)`. A win whose table the extractor fails on puts the
table in `bad ∪ P_col`: every assignment programs the `xof` point of a recorded simulator chain
input holding a queried statement (`assignInv_compose`), so a programmed verifier `xof` query
would collide two recorded chain inputs whose statements differ by freshness; without it the
verifier's run is read from the table and the spBCS cover applies (`mem_of_verify`).
`GordieHowe.SPBCS.ClaimCheck.weak_online_simulation_extractability_rom_basic_of` averages it over
the coins of a query-bounded classical adversary;
`GordieHowe.SPBCS.weak_online_simulation_extractability_rom`
(`GordieHowe/SPBCS/SimExtractROMJoint.lean`) derives from it the full `def:bcs-se` in the ROM.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped NNReal ENNReal BigOperators

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}

section Generic

/-! ### The game at a claim check -/

variable {X' : Type} (fx : X' → X) {C Pf Rs : Type} (cv : ClaimCheck k kN kS L e X Pf)
  (sp : X' → SaltedCoins (FiatShamirSalt kS) C →
    OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) Rs))
  {Q : ℕ} (c : Fin Q → SaltedCoins (FiatShamirSalt kS) C)
  (𝒜 : SEProg (Query k kN kS L) (Out k e) X' Rs (Claim X Pf))

/-- **The game at the claim check `cv` as a classical program**: the composed run of the
adversary's tree with the simulation oracle running `sp`, then `cv`'s queries on the output
under the final oracle. -/
def ClaimCheck.romGame : OracleProg (Query k kN kS L) (Out k e)
    (SEProg.Result (Query k kN kS L) (Out k e) X' (Claim X Pf)) :=
  (SEProg.compose sp c 𝒜 [] 0 []).bind fun res =>
    (SEProg.inForce res.ass (cv.prog res.out.stmt res.out.proof)).bind fun _ => .pure res

/-- **The composed run's result** against the base oracle `h`. -/
def romResultOf (h : Query k kN kS L → Out k e) :
    SEProg.Result (Query k kN kS L) (Out k e) X' (Claim X Pf) :=
  (SEProg.compose sp c 𝒜 [] 0 []).run h

/-- **The adversary wins against the claim check `cv`**: a statement none of its proof queries
was, with a proof `cv` accepts under the final oracle. -/
def ClaimCheck.WinsROM (h : Query k kN kS L → Out k e) : Prop :=
  (∀ x' ∈ (romResultOf sp c 𝒜 h).queried, fx x' ≠ (romResultOf sp c 𝒜 h).out.stmt) ∧
    cv.accepts (h.reprogram (romResultOf sp c 𝒜 h).ass) (romResultOf sp c 𝒜 h).out.stmt
      (romResultOf sp c 𝒜 h).out.proof

/-- **The game's query table at the claim check `cv`**: the base answers at the game's queries,
padded to `K`. -/
def ClaimCheck.gameLog (K : ℕ) (h : Query k kN kS L → Out k e) : DB (Query k kN kS L) (Out k e) :=
  ((SPBCS.baseAlg (k := k) (kN := kN) (kS := kS) (L := L) (e := e)).append
    (OracleProg.toExpansion (fun _ : Unit => cv.romGame sp c 𝒜)
      (.xof (fun _ => 0) fun _ => 0)) K).log h (0 + K)

/-! ### The assignments of a run -/

variable (M : SPBCS Mg P X k kN kS L e)

/-- **The invariant of the assignments in force**: each programs the `xof` point of a salt at the
base digest of a recorded `transcript` input whose merge content holds that salt and a
queried statement. -/
def AssignInv (h : Query k kN kS L → Out k e) (Tr : List (Query k kN kS L)) (qs : List X')
    (ass : List (Assignment (Query k kN kS L) (Out k e))) : Prop :=
  ∀ qa ∈ ass, ∃ (bT : Bytes L) (σ : FiatShamirSalt kS) (cont : M.MContent) (r : X'), r ∈ qs ∧
    Query.transcript bT ∈ Tr ∧ M.senc.decode bT = some cont ∧ cont.stmt = ⟨σ, fx r⟩ ∧
      qa.input = .xof (h (.transcript bT)).digest σ

variable {M fx sp}

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem AssignInv.mono {h : Query k kN kS L → Out k e} {Tr Tr' : List (Query k kN kS L)}
    {qs qs' : List X'} {ass : List (Assignment (Query k kN kS L) (Out k e))}
    (hi : M.AssignInv fx h Tr qs ass) (hT : Tr ⊆ Tr') (hq : qs ⊆ qs') :
    M.AssignInv fx h Tr' qs' ass := fun qa hqa => by
  obtain ⟨bT, σ, cont, r, hr, hb, hd, hs, he⟩ := hi qa hqa
  exact ⟨bT, σ, cont, r, hq hr, hT hb, hd, hs, he⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- Under the invariant the oracle in force answers `transcript` queries as the base oracle. -/
theorem AssignInv.reprogram_transcript {h : Query k kN kS L → Out k e}
    {Tr : List (Query k kN kS L)} {qs : List X'} {ass : List (Assignment (Query k kN kS L) (Out k e))}
    (hi : M.AssignInv fx h Tr qs ass) (b : Bytes L) :
    h.reprogram ass (.transcript b) = h (.transcript b) :=
  reprogram_apply_of_forall_ne h fun qa hqa heq => by
    obtain ⟨_bT, _σ, _cont, _r, _hr, _hb, _hd, _hs, he⟩ := hi qa hqa
    rw [he] at heq
    cases heq

omit [∀ j i, Nonempty ((P j).Challenge i)] in
variable (M fx sp) in
/-- **The assignments of a composed run keep the invariant**, for a simulator program `sp` that
assigns only at the keys of its chain inputs (`hA`), whatever its responses and the adversary's
output. -/
theorem assignInv_compose (hA : ∀ r a, M.AssignsAtKeys (sp r a) ⟨a.salt, fx r⟩) {Q : ℕ}
    (c : Fin Q → SaltedCoins (FiatShamirSalt kS) C) (h : Query k kN kS L → Out k e) {O : Type} :
    ∀ (p : SEProg (Query k kN kS L) (Out k e) X' Rs O) ass i qs Tr,
    M.AssignInv fx h Tr qs ass →
    M.AssignInv fx h (Tr ++ (SEProg.compose (sp) c p ass i qs).trace h)
      ((SEProg.compose (sp) c p ass i qs).run h).queried
      ((SEProg.compose (sp) c p ass i qs).run h).ass
  | .done o, ass, i, qs, Tr, hi => by
    simpa [SEProg.compose] using hi
  | .query a kk, ass, i, qs, Tr, hi => by
    simp only [SEProg.compose, OracleProg.trace_query, OracleProg.run_query]
    have := assignInv_compose hA c h (kk ((lastAssign ass a).getD (h a))) ass i qs (Tr ++ [a])
      (hi.mono (List.subset_append_left _ _) (List.Subset.refl _))
    simpa [List.append_assoc] using this
  | .request r kk, ass, i, qs, Tr, hi => by
    unfold SEProg.compose
    split_ifs with hiQ
    · rw [OracleProg.trace_bind, OracleProg.run_bind]
      set so := (SEProg.inForce ass (sp r (c ⟨i, hiQ⟩))).run h
      set Tr₁ := Tr ++ (SEProg.inForce ass (sp r (c ⟨i, hiQ⟩))).trace h
      have hnew : M.AssignInv fx h Tr₁ (qs ++ [r]) (ass ++ so.assignments) := by
        intro qa hqa
        rcases List.mem_append.1 hqa with hqa | hqa
        · exact hi.mono (List.subset_append_left _ _) (List.subset_append_left _ _) qa hqa
        · rw [show so = (sp r (c ⟨i, hiQ⟩)).run (h.reprogram ass) from
            SEProg.run_inForce _ _ _] at hqa
          obtain ⟨bT, cont, hT, hdec, hst, hin⟩ := hA r (c ⟨i, hiQ⟩) _ _ hqa
          refine ⟨bT, _, cont, r, List.mem_append_right _ (List.mem_singleton_self _),
            List.mem_append_right _ ?_, hdec, hst, ?_⟩
          · rw [SEProg.trace_inForce]
            exact hT
          · rw [hin, hi.reprogram_transcript]
      have := assignInv_compose hA c h (kk (some so.proof)) (ass ++ so.assignments) (i + 1)
        (qs ++ [r]) Tr₁ hnew
      simpa [Tr₁, List.append_assoc] using this
    · exact assignInv_compose hA c h (kk none) ass i qs Tr hi

/-! ### The game's trace and query table -/

variable {cv c 𝒜}

variable (cv) in
/-- **The game's queries**: the composed run's, then `cv`'s on the output under the final
oracle. -/
theorem ClaimCheck.trace_romGame (h : Query k kN kS L → Out k e) :
    (cv.romGame sp c 𝒜).trace h =
      (SEProg.compose (sp) c 𝒜 [] 0 []).trace h ++
        cv.queries (romResultOf sp c 𝒜 h).out.stmt (romResultOf sp c 𝒜 h).out.proof
          (h.reprogram (romResultOf sp c 𝒜 h).ass) := by
  rw [ClaimCheck.romGame, OracleProg.trace_bind, OracleProg.trace_bind, SEProg.trace_inForce]
  simp only [OracleProg.trace_pure, List.append_nil]
  rfl

variable (cv) in
/-- **The query table records every query of the game with its base answer**, when the padding
`K` covers the game's queries. -/
theorem ClaimCheck.lookup_gameLog {K : ℕ} {h : Query k kN kS L → Out k e}
    (hK : ((cv.romGame sp c 𝒜).trace h).length ≤ K) {q : Query k kN kS L}
    (hq : q ∈ (cv.romGame sp c 𝒜).trace h) :
    (cv.gameLog sp c 𝒜 K h).lookup q = some (h q) := by
  refine ROM.Alg.lookup_log_append_of_mem _ _ K h ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have := OracleProg.queries_toExpansion h (fun _ : Unit => cv.romGame sp c 𝒜)
    (.xof (fun _ => 0) fun _ => 0) () (⟨j, by omega⟩ : Fin K)
  rw [List.getElem?_eq_getElem hj, Option.getD_some] at this
  rw [← this]
  exact List.getElem_mem _

/-! ### Simulation-sound extractability -/

variable {Wit : Type} {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit}
  {St : CausalStateFn P t X} {ε : ChIdx P t → ℝ≥0}

variable (M) in
/-- **The classical simulation-sound extractability error of the spBCS compiler**: the
classical spBCS knowledge error at `tq + Q q + kq` queries (the adversary's, the simulator's
on `Q` proof queries of `q` queries each, and the verifier's). -/
noncomputable def simExtractionErrorROM (kq : ℕ) (κ : ℝ≥0) (q tq Q : ℕ) : ℝ≥0∞ :=
  knowledgeErrorROM k (tq + Q * q + kq) M.senc.digestsPerInput Mg.nJ κ

variable {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x} {u : Pf → M.NIProof}

variable (cv) in
/-- **A win against a claim check refining the spBCS verifier (`hcv`) whose query table the
extractor fails on puts the table in `bad ∪ P_col`.** -/
theorem ClaimCheck.gameLog_mem_bad [DecidableEq X] (hcv : cv.Refines Qs u)
    (hA : ∀ r a, M.AssignsAtKeys (sp r a) ⟨a.salt, fx r⟩)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {K : ℕ} {h : Query k kN kS L → Out k e}
    (hK : ((cv.romGame sp c 𝒜).trace h).length ≤ K)
    (hw : cv.WinsROM fx sp c 𝒜 h)
    (hn : cv.gameLog sp c 𝒜 K h ∉ M.extracts rel E (romResultOf sp c 𝒜 h).out.stmt) :
    cv.gameLog sp c 𝒜 K h ∈ M.bad rel E St ∪ digestCollision := by
  set res := romResultOf sp c 𝒜 h
  set D := cv.gameLog sp c 𝒜 K h
  set x := res.out.stmt
  set π := u res.out.proof
  set Of := h.reprogram res.ass
  have hacc : M.Accepts Of x π (Qs x) := hcv.1 _ _ _ hw.2
  have hcq : cv.queries x res.out.proof Of = M.queries x π Of (Qs x) := by
    show (cv.prog x res.out.proof).trace Of = (M.queryProg x π (Qs x)).trace Of
    rw [hcv.2]
  by_cases hcol : D ∈ digestCollision
  · exact Or.inr hcol
  have htr := cv.trace_romGame (sp := sp) (c := c) (𝒜 := 𝒜) h
  have hinv := M.assignInv_compose fx sp hA c h 𝒜 [] 0 [] []
    (fun _ h => absurd h (List.not_mem_nil))
  simp only [List.nil_append] at hinv
  have hlookup : ∀ q ∈ (cv.romGame sp c 𝒜).trace h, D.lookup q = some (h q) :=
    fun q hq => cv.lookup_gameLog hK hq
  have hver : ∀ q ∈ M.queries x π Of (Qs x), q ∈ (cv.romGame sp c 𝒜).trace h :=
    fun q hq => by
      rw [htr]
      exact List.mem_append_right _ (by rw [hcq]; exact hq)
  have hcomp : ∀ q ∈ (SEProg.compose (sp) c 𝒜 [] 0 []).trace h,
      q ∈ (cv.romGame sp c 𝒜).trace h :=
    fun q hq => by rw [htr]; exact List.mem_append_left _ hq
  -- no verifier query is programmed
  have hunprog : ∀ q ∈ M.queries x π Of (Qs x), ∀ qa ∈ res.ass, qa.input ≠ q := by
    intro q hq qa hqa heq
    obtain ⟨bT, σ, cont, r, hr, hT, hdec, hst, hin⟩ := hinv qa hqa
    rw [hin] at heq
    subst heq
    obtain ⟨-, cV, hwfV, hstV, hd, hV⟩ := exists_input_of_xof_mem_queries Of x π (Qs x) hq
    have hVO : Of (.transcript (M.senc.encode cV)) = h (.transcript (M.senc.encode cV)) :=
      hinv.reprogram_transcript _
    apply hcol
    refine ⟨Query.transcript bT, ?_, _, DB.mem_iff_lookup.2 ⟨_, hlookup _ (hver _ hV)⟩, ?_, ?_⟩
    · exact DB.mem_iff_lookup.2 ⟨_, hlookup _ (hcomp _ hT)⟩
    · intro he
      obtain rfl := Query.transcript.inj he
      rw [M.senc.decode_encode _ hwfV] at hdec
      obtain rfl := Option.some_inj.1 hdec
      exact hw.1 r hr (congrArg SaltedStatement.stmt (hst.symm.trans hstV))
    · rw [hlookup _ (hcomp _ hT), hlookup _ (hver _ hV)]
      simp only [Option.map_some, Option.some_inj]
      rw [← hVO]
      exact hd
  have hQ : RecordsQueries D Of x π (Qs x) := fun q hq => by
    show D.lookup q = some (Of q)
    rw [hlookup _ (hver _ hq), show Of q = h q from reprogram_apply_of_forall_ne h (hunprog q hq)]
  rcases mem_of_verify rel E St hrbr hacc hQ with hc | hE | hb
  · exact Or.inr hc
  · exact absurd hE hn
  · exact Or.inl hb

variable (cv) in
/-- **At a flip bound** (`hF`, as in `prob_log_bad_union_le_of`). **Simulation-sound
extractability against a claim check refining the spBCS verifier in the classical random-oracle
model, joint form** (CY24 Definition 5.1.1 with Unruh 2017 Definition 14, weak variant): for a
claim check `cv` refining the spBCS verifier on `Qs` (`hcv`) whose accepting runs make at most `kq`
queries (`hkq`), a composite causally round-by-round knowledge sound at `E` with errors `ε`
(`hrbr`), a classical simulator program `sp` with any responses that assigns only at the keys of
its chain inputs (`hA`) and makes at most `q` queries (`hqs`), every classical adversary tree with
at most `tq` queries of its own (`h𝒜`) and all simulator coins `c`, over a uniform base oracle: the
probability that the adversary outputs a statement none of its proof queries was, with a proof
`cv` accepts under the final oracle, and the straight-line extractor (`dbExtract` on the game's
query table) returns no witness for the statement, is at most
`knowledgeErrorROM k (tq + Q q + kq) cD cP (max_c ε c)`. -/
theorem ClaimCheck.simulation_sound_extractability_rom_joint_of [DecidableEq X]
    (hcv : cv.Refines Qs u) (hA : ∀ r a, M.AssignsAtKeys (sp r a) ⟨a.salt, fx r⟩) {q : ℕ}
    (hqs : ∀ r a G, ((sp r a).trace G).length ≤ q)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) (cD cP : ℕ)
    (hF : ∀ tq, condFlip (M.bad rel E St) digestCollisionᶜ tq ≤
      maxError ε + (((max 2 cD + cP) * tq : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) {kq : ℕ}
    (hkq : cv.QueriesAtMost kq) {tq : ℕ} (h𝒜 : 𝒜.QueryBound tq) :
    Pr[h ← (Query k kN kS L → Out k e) : cv.WinsROM fx sp c 𝒜 h ∧
        cv.gameLog sp c 𝒜 (tq + Q * q + kq) h ∉
          M.extracts rel E (romResultOf sp c 𝒜 h).out.stmt] ≤
      knowledgeErrorROM k (tq + Q * q + kq) cD cP (maxError ε) := by
  set K := tq + Q * q + kq
  have hlen : ∀ h, cv.WinsROM fx sp c 𝒜 h →
      ((cv.romGame sp c 𝒜).trace h).length ≤ K := fun h hw => by
    rw [cv.trace_romGame, List.length_append]
    have h1 := SEProg.length_trace_compose _ c hqs 𝒜 tq h𝒜 [] 0 [] h (Nat.zero_le _)
    have h2 := hkq _ _ _ hw.2
    simp only [Nat.sub_zero] at h1
    omega
  have hle := M.prob_log_bad_union_le_of rel E St cD cP hF
    ((SPBCS.baseAlg (k := k) (kN := kN) (kS := kS) (L := L) (e := e)).append
      (OracleProg.toExpansion (fun _ : Unit => cv.romGame sp c 𝒜)
        (.xof (fun _ => 0) fun _ => 0)) K)
  refine le_trans (QROM.probUniform_mono fun h hh => ?_)
    (hle.trans_eq (by rw [Nat.zero_add]))
  have := cv.gameLog_mem_bad hcv hA hrbr (hlen h hh.1) hh.1 hh.2
  simpa [ClaimCheck.gameLog] using this

/-! ### Query-bounded classical adversaries -/

variable (M fx cv sp c) in
/-- **The probability that the query-bounded classical adversary `𝒜` wins against the claim check
`cv` while the straight-line extractor `dbExtract` fails**, over its coins and a uniform base
oracle, with simulator coins `c`: it outputs a statement none of its proof queries was, with a proof
`cv` accepts under the final oracle, and `dbExtract E` returns no witness for the statement from
the game's query table padded to `tq + Q q + kq`. -/
noncomputable def ClaimCheck.winsNotExtractsROM [DecidableEq X] {tq : ℕ}
    (𝒜 : ROM.QueryBoundedAdversary (Query k kN kS L) (Out k e) X' (Option Rs) (Claim X Pf) tq)
    (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (kq q : ℕ) : ℝ≥0∞ :=
  ∑' r, 𝒜.coins r * Pr[h ← (Query k kN kS L → Out k e) :
    cv.WinsROM fx sp c ((𝒜.alg r).toSEProg tq) h ∧
    cv.gameLog sp c ((𝒜.alg r).toSEProg tq) (tq + Q * q + kq) h ∉
      M.extracts rel E (romResultOf sp c ((𝒜.alg r).toSEProg tq) h).out.stmt]

variable (cv) in
/-- **At a flip bound** (`hF`). **Simulation-sound extractability against a claim check refining
the spBCS verifier in the classical random-oracle model, at fixed simulator coins** (the
extraction condition of paper `thm:bcs-se`(2), from which
`SPBCS.ClaimCheck.weak_online_simulation_extractability_rom_of` derives the full statement; Unruh
2017, ePrint 2017/398, Definition 14, p. 21, weak variant, with straight-line extraction, against
classical adversaries; the event of CY24 Definition 5.1.1, p. 48, with coins independent of the
oracle, CY24 Remark 5.1.4, p. 49): `ClaimCheck.simulation_sound_extractability_rom_joint_of`
averaged over the coins of a query-bounded classical adversary (`ROM.QueryBoundedAdversary`). -/
theorem ClaimCheck.weak_online_simulation_extractability_rom_basic_of [DecidableEq X]
    (hcv : cv.Refines Qs u) (hA : ∀ r a, M.AssignsAtKeys (sp r a) ⟨a.salt, fx r⟩) {q : ℕ}
    (hqs : ∀ r a G, ((sp r a).trace G).length ≤ q)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) (cD cP : ℕ)
    (hF : ∀ tq, condFlip (M.bad rel E St) digestCollisionᶜ tq ≤
      maxError ε + (((max 2 cD + cP) * tq : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) {kq : ℕ}
    (hkq : cv.QueriesAtMost kq) {tq : ℕ}
    (𝒜 : ROM.QueryBoundedAdversary (Query k kN kS L) (Out k e) X' (Option Rs) (Claim X Pf) tq) :
    cv.winsNotExtractsROM fx sp c M 𝒜 rel E kq q ≤
      knowledgeErrorROM k (tq + Q * q + kq) cD cP (maxError ε) :=
  𝒜.tsum_le fun r => cv.simulation_sound_extractability_rom_joint_of hcv hA hqs hrbr cD cP hF hkq
    ((𝒜.alg r).queryBound_toSEProg tq)

end Generic

section

variable (M : SPBCS Mg P X k kN kS L e) (B : ℕ)

/-! ### The game at the spBCS verifier -/

variable {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) {X' : Type} (fx : X' → X)
  {C : Type}
  (sp : X' → SaltedCoins (FiatShamirSalt kS) C →
    OracleProg (Query k kN kS L) (Out k e)
      (NARG.SimOutput (Query k kN kS L) (Out k e) (M.Response B)))

variable {Q : ℕ} (c : Fin Q → SaltedCoins (FiatShamirSalt kS) C) (𝒜 : M.ROMAdversary B X')

/-- **The game as a classical program** (`ClaimCheck.romGame` at the spBCS verifier): the
composed run, then the spBCS verifier's queries on the output under the final oracle. -/
abbrev romGame : OracleProg (Query k kN kS L) (Out k e)
    (SEProg.Result (Query k kN kS L) (Out k e) X' (Claim X M.NIProof)) :=
  (M.claimCheck Qs).romGame sp c 𝒜

/-- The run's result (`romResultOf`). -/
abbrev romResult (h : Query k kN kS L → Out k e) :
    SEProg.Result (Query k kN kS L) (Out k e) X' (Claim X M.NIProof) :=
  romResultOf sp c 𝒜 h

/-- **The adversary wins** (`ClaimCheck.WinsROM` at the spBCS verifier): a statement none of its
proof queries was, with a proof the spBCS verifier accepts under the final oracle. -/
abbrev WinsROM (h : Query k kN kS L → Out k e) : Prop :=
  (M.claimCheck Qs).WinsROM fx sp c 𝒜 h

/-- **The game's query table** (`ClaimCheck.gameLog` at the spBCS verifier): the base answers at
the game's queries, padded to `K`. -/
abbrev gameLog (K : ℕ) (h : Query k kN kS L → Out k e) : DB (Query k kN kS L) (Out k e) :=
  (M.claimCheck Qs).gameLog sp c 𝒜 K h

variable {Wit : Type} {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit}
  {St : CausalStateFn P t X} {ε : ChIdx P t → ℝ≥0}

variable {M B Qs fx sp}

/-- **Simulation-sound extractability of the spBCS compiler in the classical random-oracle
model, joint form** (CY24 Definition 5.1.1 with Unruh 2017 Definition 14, weak variant): for a
composite causally round-by-round knowledge sound at `E` with errors `ε` (`hrbr`), query phases
whose accepting runs make at most `kq` spBCS verifier queries (`hkq`), digests of at least one
byte, every classical adversary tree with at most `tq` queries of its own (`h𝒜`) and all simulator
coins `c`, over a uniform base oracle: the probability that the adversary outputs a statement none
of its proof queries was, with a proof the spBCS verifier accepts under the final oracle, and the
straight-line extractor (`dbExtract` on the game's query table) returns no witness for the
statement, is at most `simExtractionErrorROM kq (max_c ε c) q tq Q`, with
`q` the queries of one run of `Sim` (`ClaimCheck.simulation_sound_extractability_rom_joint_of` at
the spBCS verifier). -/
theorem simulation_sound_extractability_rom_joint [DecidableEq X]
    (hA : ∀ r a, M.AssignsAtKeys (sp r a) ⟨a.salt, fx r⟩) {q : ℕ}
    (hqs : ∀ r a G, ((sp r a).trace G).length ≤ q)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Q tq : ℕ}
    (c : Fin Q → SaltedCoins (FiatShamirSalt kS) C) (𝒜 : M.ROMAdversary B X') (h𝒜 : 𝒜.QueryBound tq) :
    Pr[h ← (Query k kN kS L → Out k e) : M.WinsROM B Qs fx sp c 𝒜 h ∧
        M.gameLog B Qs sp c 𝒜
          (tq + Q * q + kq) h ∉
          M.extracts rel E (M.romResult B sp c 𝒜 h).out.stmt] ≤
      M.simExtractionErrorROM kq (maxError ε)
        q tq Q :=
  (M.claimCheck Qs).simulation_sound_extractability_rom_joint_of
    ⟨fun _ _ _ hv => hv, fun _ _ => rfl⟩
    hA hqs hrbr _ _ (fun _ => M.condFlip_bad_le rel E St hrbr) (fun x h π hv => hkq x h π hv) h𝒜

end

end GordieHowe.SPBCS
