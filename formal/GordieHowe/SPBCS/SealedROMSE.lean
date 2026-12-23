-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SealedQROMSE
public import GordieHowe.SPBCS.SimExtractROMJoint

@[expose] public section

/-!
# Simulation extractability of the sealed spBCS argument in the ROM

The game at the sealed verifier as a claim check (`claimCheckSealed`) runs the adversary's tree
with the simulation oracle (`SEProg.compose`), then the sealed verifier's queries under the final
oracle. Without a digest collision in the game's query table, no verifier query is programmed
(`ClaimCheck.gameLog_unprogrammed`), so the sealed verifier accepts under the base oracle and the
table is the log of the composed run, as a classical algorithm padded with an `xof` query
(`composedAlg`), followed by the sealed verifier's queries (`log_composedAlg_append`). The sealed
escape bound (`prob_sealedEscape_le`) then applies, with the padding charged one guess per query
(`prob_log_padHit_le`):

- `simulation_sound_extractability_rom_joint_sealed`: the joint bound at one adversary tree and
  the simulator's coins, `knowledgeErrorROMSealed k (tq + Q q) (kq + 1) T (max_c ε c)`;
- `weak_online_simulation_extractability_rom_sealed`: weak online simulation extractability in the
  ROM at the sealed verifier (`ClaimCheck.WeakOnlineSimulationExtractableROM`) at that error.
-/

namespace List

/-- **A list padded to `n` entries with `p`** holds the list's entries, and `p` when the list is
shorter than `n`. -/
theorem mem_map_range_getD {α : Type*} {l : List α} {n : ℕ} (hl : l.length ≤ n) {a p : α} :
    a ∈ (List.range n).map (fun i => l[i]?.getD p) ↔ a ∈ l ∨ (a = p ∧ l.length < n) := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hil : i < l.length
    · left
      rw [List.getElem?_eq_getElem hil, Option.getD_some]
      exact List.getElem_mem _
    · right
      rw [List.getElem?_eq_none (not_lt.1 hil)]
      exact ⟨rfl, by omega⟩
  · rintro (ha | ⟨rfl, hlt⟩)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact ⟨i, by omega, by rw [List.getElem?_eq_getElem hi, Option.getD_some]⟩
    · exact ⟨l.length, hlt, by rw [List.getElem?_eq_none le_rfl, Option.getD_none]⟩

end List

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum
open scoped NNReal ENNReal BigOperators

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}

section Composed

variable {X' C Rs Cl : Type}
  (sp : X' → SaltedCoins (FiatShamirSalt kS) C →
    OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) Rs))
  {Q : ℕ} (c : Fin Q → SaltedCoins (FiatShamirSalt kS) C)
  (𝒜 : SEProg (Query k kN kS L) (Out k e) X' Rs Cl)

/-- **The composed run as a classical `K`-query algorithm**: the queries of the composed run of the
adversary's tree with the simulation oracle (`SEProg.compose`), padded with an `xof` query, and the
output read from the answers (`OracleProg.runOn`), `d` when they run out. -/
def composedAlg (d : Cl) (K : ℕ) : ROM.Alg (Query k kN kS L) (Out k e) Cl K where
  next := (SEProg.compose sp c 𝒜 [] 0 []).next (.xof (fun _ => 0) fun _ => 0)
  out ans := (((SEProg.compose sp c 𝒜 [] 0 []).runOn ans).map fun res => res.out).getD d

variable {sp c 𝒜} (d : Cl) (K : ℕ) (h : Query k kN kS L → Out k e)

/-- **The queries of the composed run as an algorithm** are the composed run's padded trace. -/
theorem queries_composedAlg : ∀ i, (composedAlg sp c 𝒜 d K).queries h i =
    (List.range i).map
      ((SEProg.compose sp c 𝒜 [] 0 []).paddedTrace h (.xof (fun _ => 0) fun _ => 0))
  | 0 => rfl
  | i + 1 => by
    rw [ROM.Alg.queries_succ, queries_composedAlg i, List.range_succ, List.map_append,
      List.map_singleton, ROM.Alg.queryAt, queries_composedAlg i, List.map_map,
      OracleProg.paddedTrace_eq_next h _ _ i]
    rfl

/-- **The output of the composed run as an algorithm** is the composed run's claim, when the run
makes at most `K` queries. -/
theorem output_composedAlg (hK : ((SEProg.compose sp c 𝒜 [] 0 []).trace h).length ≤ K) :
    (composedAlg sp c 𝒜 d K).output h = ((SEProg.compose sp c 𝒜 [] 0 []).run h).out := by
  rw [ROM.Alg.output, queries_composedAlg, List.map_map]
  change ((((SEProg.compose sp c 𝒜 [] 0 []).runOn ((List.range K).map
    (h ∘ (SEProg.compose sp c 𝒜 [] 0 []).paddedTrace h _))).map fun res => res.out).getD d) = _
  rw [OracleProg.runOn_paddedTrace h _ _ K hK, Option.map_some, Option.getD_some]

end Composed

section Sealed

variable (M : SPBCS Mg P X k kN kS L e) {z : t.Leaf} {V : X → FullTr P t → Bool}
  {Qs : ∀ x, M.IOPQueries V x} {X' C Rs : Type} {fx : X' → X}
  {sp : X' → SaltedCoins (FiatShamirSalt kS) C →
    OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) Rs)}
  {Q : ℕ} {c : Fin Q → SaltedCoins (FiatShamirSalt kS) C}
  {𝒜 : SEProg (Query k kN kS L) (Out k e) X' Rs (Claim X M.SealedProof)}
  {d : Claim X M.SealedProof} {K₀ kq : ℕ} {h : Query k kN kS L → Out k e}

/-- **Without a digest collision in the game's query table, the table is the log of the composed
run as an algorithm followed by the sealed verifier's queries**, both padded with the `xof` query:
the game makes the composed run's queries, then the sealed verifier's, which no assignment
programs (`hunprog`), and the two runs make at most `K₀` and `kq` queries. -/
theorem log_composedAlg_append
    (hG : ((SEProg.compose sp c 𝒜 [] 0 []).trace h).length ≤ K₀)
    (hunprog : ((M.claimCheckSealed z Qs).queries (romResultOf sp c 𝒜 h).out.stmt
        (romResultOf sp c 𝒜 h).out.proof (h.reprogram (romResultOf sp c 𝒜 h).ass)) =
      M.queries (romResultOf sp c 𝒜 h).out.stmt (romResultOf sp c 𝒜 h).out.proof.proof h
        (Qs (romResultOf sp c 𝒜 h).out.stmt))
    (hV : (M.queries (romResultOf sp c 𝒜 h).out.stmt (romResultOf sp c 𝒜 h).out.proof.proof h
        (Qs (romResultOf sp c 𝒜 h).out.stmt)).length ≤ kq) :
    ((composedAlg sp c 𝒜 d K₀).append (M.expansionSealed Qs (.xof (fun _ => 0) fun _ => 0))
        kq).log h (K₀ + kq) = (M.claimCheckSealed z Qs).gameLog sp c 𝒜 (K₀ + kq) h := by
  classical
  have hout := output_composedAlg d K₀ h hG
  have hq := M.queries_appendSealed (Qs := Qs) (pad := .xof (fun _ => 0) fun _ => 0) (kq := kq)
    (composedAlg sp c 𝒜 d K₀) h kq
  rw [hout, queries_composedAlg] at hq
  change ROM.logOf h _ = ROM.logOf h (((SPBCS.baseAlg (k := k) (kN := kN) (kS := kS) (L := L)
    (e := e)).append (OracleProg.toExpansion
      (fun _ : Unit => (M.claimCheckSealed z Qs).romGame sp c 𝒜) _) (K₀ + kq)).queries h
        (0 + (K₀ + kq)))
  rw [hq, queries_baseAlg_append]
  refine ROM.logOf_eq_of_lookup fun a => ?_
  simp only [ROM.lookup_logOf]
  congr 1
  apply propext
  have htr := (M.claimCheckSealed z Qs).trace_romGame (sp := sp) (c := c) (𝒜 := 𝒜) h
  rw [hunprog] at htr
  rw [List.mem_append]
  change a ∈ (List.range K₀).map (fun i => ((SEProg.compose sp c 𝒜 [] 0 []).trace h)[i]?.getD _) ∨
      a ∈ (List.range kq).map (fun i => (M.queries (romResultOf sp c 𝒜 h).out.stmt
        (romResultOf sp c 𝒜 h).out.proof.proof h (Qs (romResultOf sp c 𝒜 h).out.stmt))[i]?.getD _) ↔
    a ∈ (List.range (K₀ + kq)).map
      (fun i => (((M.claimCheckSealed z Qs).romGame sp c 𝒜).trace h)[i]?.getD _)
  have hGV : (((M.claimCheckSealed z Qs).romGame sp c 𝒜).trace h).length ≤ K₀ + kq := by
    rw [htr, List.length_append]
    omega
  rw [List.mem_map_range_getD hG, List.mem_map_range_getD hV, List.mem_map_range_getD hGV, htr,
    List.mem_append, List.length_append]
  have hlt : ((SEProg.compose sp c 𝒜 [] 0 []).trace h).length +
      (M.queries (romResultOf sp c 𝒜 h).out.stmt (romResultOf sp c 𝒜 h).out.proof.proof h
        (Qs (romResultOf sp c 𝒜 h).out.stmt)).length < K₀ + kq ↔
      ((SEProg.compose sp c 𝒜 [] 0 []).trace h).length < K₀ ∨
        (M.queries (romResultOf sp c 𝒜 h).out.stmt (romResultOf sp c 𝒜 h).out.proof.proof h
          (Qs (romResultOf sp c 𝒜 h).out.stmt)).length < kq := by
    omega
  rw [hlt]
  tauto

variable {Wit : Type} {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit}
  {St : CausalStateFn P t X} {ε : ChIdx P t → ℝ≥0}

/-- **Simulation-sound extractability of the sealed spBCS argument in the classical random-oracle
model, joint form**: for a seal leaf (`hz`), query phases whose accepting runs make at most `kq`
verifier queries (`hkq`), a composite causally round-by-round knowledge sound at `E` with errors
`ε` (`hrbr`), a classical simulator program `sp` with any responses that assigns only at the keys
of its chain inputs (`hA`) and makes at most `q` queries (`hqs`), every classical adversary tree
with at most `tq` queries of its own (`h𝒜`) and all simulator coins `c`, over a uniform base oracle:
the probability that the adversary outputs a statement none of its proof queries was, with a sealed
proof the sealed verifier accepts under the final oracle, and the straight-line extractor
(`dbExtract` on the game's query table) returns no witness for the statement, is at most
`knowledgeErrorROMSealed k (tq + Q q) (kq + 1) T (max_c ε c)`,
`(tq + Q q) κ + (max 2 T + 1) C(tq + Q q + kq + 1, 2)/2^(8k) + (kq + 1)/2^(8k)`, `T` the Merkle
trees. The game's table has a digest collision (`prob_log_collision_le`), or it is the log of the
composed run followed by the sealed verifier (`log_composedAlg_append`), which accepts under the
base oracle, and the run escapes extraction (`sealedEscape_of_accepts`, `prob_sealedEscape_le`)
with the `xof` padding charged one guess per query (`prob_log_padHit_le`). -/
theorem simulation_sound_extractability_rom_joint_sealed [DecidableEq X] (hz : SealLeaf Mg P z)
    (hA : ∀ r a, M.AssignsAtKeys (sp r a) ⟨a.salt, fx r⟩) {q : ℕ}
    (hqs : ∀ r a G, ((sp r a).trace G).length ≤ q)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) (hkq : M.QueriesAtMost Qs kq) {tq : ℕ}
    (h𝒜 : 𝒜.QueryBound tq) :
    Pr[h ← (Query k kN kS L → Out k e) : (M.claimCheckSealed z Qs).WinsROM fx sp c 𝒜 h ∧
        (M.claimCheckSealed z Qs).gameLog sp c 𝒜 (tq + Q * q + kq) h ∉
          M.extracts rel E (romResultOf sp c 𝒜 h).out.stmt] ≤
      knowledgeErrorROMSealed k (tq + Q * q) (kq + 1) (Fintype.card M.TreeSig) (maxError ε) := by
  classical
  set K₀ := tq + Q * q
  set cv := M.claimCheckSealed z Qs
  set pad : Query k kN kS L := .xof (fun _ => 0) fun _ => 0
  by_cases hne : ∃ h₀, cv.WinsROM fx sp c 𝒜 h₀ ∧
      cv.gameLog sp c 𝒜 (K₀ + kq) h₀ ∉ M.extracts rel E (romResultOf sp c 𝒜 h₀).out.stmt
  swap
  · rw [probUniform_eq_zero fun h hh => hne ⟨h, hh⟩]
    exact zero_le
  obtain ⟨h₀, -⟩ := hne
  set 𝒜c := composedAlg sp c 𝒜 (romResultOf sp c 𝒜 h₀).out K₀
  set 𝒜s := 𝒜c.append (M.expansionSealed Qs pad) kq
  have hG : ∀ h, ((SEProg.compose sp c 𝒜 [] 0 []).trace h).length ≤ K₀ := fun h => by
    have := SEProg.length_trace_compose sp c hqs 𝒜 tq h𝒜 [] 0 [] h (Nat.zero_le _)
    rwa [Nat.sub_zero] at this
  -- the event is a digest collision in the game's table or an escape of the sealed run
  have hincl : Pr[h ← (Query k kN kS L → Out k e) : cv.WinsROM fx sp c 𝒜 h ∧
      cv.gameLog sp c 𝒜 (K₀ + kq) h ∉ M.extracts rel E (romResultOf sp c 𝒜 h).out.stmt] ≤
      Pr[h ← (Query k kN kS L → Out k e) : cv.gameLog sp c 𝒜 (K₀ + kq) h ∈ digestCollision ∨
        M.SealedEscape rel E St z Qs pad kq 𝒜c h] := by
    refine QROM.probUniform_mono fun h ⟨hw, hn⟩ => ?_
    by_cases hcol : cv.gameLog sp c 𝒜 (K₀ + kq) h ∈ digestCollision
    · exact Or.inl hcol
    refine Or.inr ?_
    have hV : (cv.queries (romResultOf sp c 𝒜 h).out.stmt (romResultOf sp c 𝒜 h).out.proof
        (h.reprogram (romResultOf sp c 𝒜 h).ass)).length ≤ kq :=
      (QueriesAtMost.claimCheckSealed z hkq) _ _ _ hw.2
    have hlen : ((cv.romGame sp c 𝒜).trace h).length ≤ K₀ + kq := by
      rw [cv.trace_romGame, List.length_append]
      have := hG h
      omega
    have hun := cv.gameLog_unprogrammed (claimCheckSealed_refines z Qs) hA hlen hw hcol
    have hfix : ∀ a ∈ cv.queries (romResultOf sp c 𝒜 h).out.stmt (romResultOf sp c 𝒜 h).out.proof
        (h.reprogram (romResultOf sp c 𝒜 h).ass),
        h.reprogram (romResultOf sp c 𝒜 h).ass a = h a := fun a ha =>
      reprogram_apply_of_forall_ne h (hun a ha)
    have hqv : cv.queries (romResultOf sp c 𝒜 h).out.stmt (romResultOf sp c 𝒜 h).out.proof
        (h.reprogram (romResultOf sp c 𝒜 h).ass) =
        M.queries (romResultOf sp c 𝒜 h).out.stmt (romResultOf sp c 𝒜 h).out.proof.proof h
          (Qs (romResultOf sp c 𝒜 h).out.stmt) :=
      OracleProg.trace_congr _ hfix
    have hvh : M.AcceptsSealed z h (romResultOf sp c 𝒜 h).out.stmt (romResultOf sp c 𝒜 h).out.proof
        (Qs (romResultOf sp c 𝒜 h).out.stmt) :=
      claimCheckSealed_queryDetermined z Qs hz.pos _ _ _ _ hw.2 fun a ha => (hfix a ha).symm
    have hlog : 𝒜s.log h (K₀ + kq) = cv.gameLog sp c 𝒜 (K₀ + kq) h :=
      M.log_composedAlg_append (hG h) hqv (hkq _ _ _ hvh.accepts)
    have hout : 𝒜c.output h = (romResultOf sp c 𝒜 h).out := output_composedAlg _ K₀ h (hG h)
    exact M.sealedEscape_of_accepts rel E St hrbr hkq (𝒜 := 𝒜c) (pad := pad)
      (by rw [hout]; exact hvh) (by rw [hlog]; exact hcol) (by rw [hlog, hout]; exact hn)
  have hpad : Pr[h ← (Query k kN kS L → Out k e) : PadHit pad (𝒜s.log h (K₀ + kq))] ≤
      ((K₀ + kq : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) :=
    prob_log_padHit_le 𝒜s _ _
  have hcoll : Pr[h ← (Query k kN kS L → Out k e) :
      cv.gameLog sp c 𝒜 (K₀ + kq) h ∈ digestCollision] ≤
      (((K₀ + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) :=
    (prob_log_collision_le _).trans_eq (by rw [Nat.zero_add])
  have hchoose : (K₀ + (kq + 1)).choose 2 = (K₀ + kq).choose 1 + (K₀ + kq).choose 2 :=
    Nat.choose_succ_succ (K₀ + kq) 1
  have hnat : max 2 (Fintype.card M.TreeSig) * (K₀ + kq).choose 2 + (K₀ + kq).choose 2 +
      (K₀ + kq) ≤ (max 2 (Fintype.card M.TreeSig) + 1) * (K₀ + (kq + 1)).choose 2 := by
    rw [hchoose, Nat.choose_one_right]
    calc _ ≤ max 2 (Fintype.card M.TreeSig) * (K₀ + kq).choose 2 + (K₀ + kq).choose 2 +
          (K₀ + kq) + max 2 (Fintype.card M.TreeSig) * (K₀ + kq) := Nat.le_add_right _ _
      _ = _ := by ring
  calc _ ≤ _ := hincl
    _ ≤ (((K₀ + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) + (K₀ * (maxError ε : ℝ≥0∞) +
          ((max 2 (Fintype.card M.TreeSig) * (K₀ + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) +
          ((K₀ + kq : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) + (kq : ℝ≥0∞) / 2 ^ (8 * k)) :=
        (probUniform_or_le _ _).trans (add_le_add hcoll
          ((M.prob_sealedEscape_le rel E St hz Qs pad hrbr hkq 𝒜c).trans (by gcongr)))
    _ = K₀ * (maxError ε : ℝ≥0∞) +
          (((max 2 (Fintype.card M.TreeSig) * (K₀ + kq).choose 2 : ℕ) : ℝ≥0∞) +
            (((K₀ + kq).choose 2 : ℕ) : ℝ≥0∞) + ((K₀ + kq : ℕ) : ℝ≥0∞)) / 2 ^ (8 * k) +
          (kq : ℝ≥0∞) / 2 ^ (8 * k) := by
        rw [ENNReal.add_div, ENNReal.add_div]
        ring
    _ ≤ knowledgeErrorROMSealed k K₀ (kq + 1) (Fintype.card M.TreeSig) (maxError ε) := by
        rw [knowledgeErrorROMSealed]
        refine add_le_add (add_le_add le_rfl (ENNReal.div_le_div_right ?_ _))
          (ENNReal.div_le_div_right ?_ _)
        · exact_mod_cast hnat
        · exact_mod_cast Nat.le_succ kq

/-- **Weak online simulation extractability of the sealed spBCS argument in the classical
random-oracle model** (`ClaimCheck.WeakOnlineSimulationExtractableROM` at the sealed verifier as a
claim check, `claimCheckSealed`): at the hypotheses of
`simulation_sound_extractability_rom_joint_sealed`, against every query-bounded classical adversary
with an auxiliary output, the extractor's execution has the simulated execution's law of the
claim, the auxiliary output, the queried statements and the verdict (oracle simulation error `0`),
and wins without extraction with probability at most
`knowledgeErrorROMSealed k (tq + Q q) (kq + 1) T (max_c ε c)`
(`ClaimCheck.weakOnlineSimExtractsROM_of`). -/
theorem weak_online_simulation_extractability_rom_sealed [DecidableEq X] (hz : SealLeaf Mg P z)
    [Fintype C] [Nonempty C]
    {Sim : X → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) Rs)}
    (hA : ∀ x a, M.AssignsAtKeys (Sim x a) ⟨a.salt, x⟩) {q : ℕ}
    (hqs : ∀ x a G, ((Sim x a).trace G).length ≤ q)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) (hkq : M.QueriesAtMost Qs kq) :
    (M.claimCheckSealed z Qs).WeakOnlineSimulationExtractableROM M rel E kq Sim q fun tq Q =>
      knowledgeErrorROMSealed k (tq + Q * q) (kq + 1) (Fintype.card M.TreeSig) (maxError ε) :=
  fun _ _ fx _ _ 𝒜 => ClaimCheck.weakOnlineSimExtractsROM_of (cv := M.claimCheckSealed z Qs)
    (𝒜 := 𝒜) (fun r a G => hqs (fx r) a G) fun _ _ hp =>
      M.simulation_sound_extractability_rom_joint_sealed hz (fun r a => hA (fx r) a)
        (fun r a G => hqs (fx r) a G) hrbr hkq hp

end Sealed

end GordieHowe.SPBCS
