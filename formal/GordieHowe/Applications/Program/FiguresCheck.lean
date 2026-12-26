-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Program.Conditions
public import GordieHowe.ProofSystem.Program.FiguresCheck
public import GordieHowe.Language.FiguresCheck

/-!
# Soundness of the figures part

The numeric figures checker reads finite descriptors and a shared cells reader. Its soundness
transports the checked numbers through `PackingsOk`; the full statement `FiguresOk` remains at
the ready data. Mask-query coverage, batch validity and split masking are checked by this part.
The stated figures are the computed ones (`FigCheck.figuresOf`), their default-stream flag
included, and the transcript's largest grant is `fieldForkGrant` at the choices' grants by
definition (`RuntimeInputs.grantMax`).
-/

public section

namespace GordieHowe.ProgramData

open RealizedProgram RealizedProgram.FigCheck SPBCS SPBCS.Configurations

variable (d : ProgramData)

local notation "CR" => CellsReader.ofProgram d.program
/-- **The numeric figures of domain `i`** (`figuresDomain`), at the core conditions. -/
def figX (_h : CoreConditions d) (i : Fin d.program.domains.length) : DomainFig :=
  @figuresDomain d CR i

/-- **The fields' reader loads are the registry numbers.** -/
theorem fieldReader_loadN (f : ℕ) :
    ofLoad (d.fieldReader f).load = d.fieldTable.interp.loadN f :=
  Prod.ext (d.fieldTable.interp.load_eq f).1 (d.fieldTable.interp.load_eq f).2

/-- **The fields' readers grant no bytes.** -/
theorem fieldReader_grant_zero (f : ℕ) :
    (d.fieldReader f).grant = 0 := d.fieldTable.interp.grant_eq f

/-- **The field-table index of a ready domain is its program index.** -/
theorem figures_domainField (h : CoreConditions d) (i : Fin d.program.domains.length) :
    d.program.domainField i = d.fieldTable.domainField i :=
  h.fieldTable.domainField_eq i (h.fieldTable.domains_length ▸ i.2)

/-- **The ready domain's opening figures are the numeric figures'** (`OpeningCert.fig`,
`RuntimeInputs.cert_fig`). -/
theorem figures_fig (h : CoreConditions d) (i : Fin d.program.domains.length) :
    (d.ready h.readyFacts i).cert.fig = (d.figX h i).fig :=
  RuntimeInputs.cert_fig h.params i

/-- **The grinding points' chain inputs are the numeric figures'** (`figGrindKeys`,
`FigCheck.grindKeysN`): the column points read off the opening figures (`figures_fig`). -/
theorem figGrindKeys_figX (h : CoreConditions d) :
    figGrindKeys (d.ready h.readyFacts) = grindKeysN d.program (List.ofFn (d.figX h)) := by
  simp only [figGrindKeys, ProofSystem.fieldGrindSum, grindKeysN, List.ofFn_eq_map,
    List.filterMap_map, Function.comp_def, OpeningCert.columnGrind_eq_fig, d.figures_fig h]

/-- **The numeric domain figures are one per domain**, at the core conditions. -/
theorem figuresDomains_eq (h : CoreConditions d) :
    @figuresDomains d CR = List.ofFn (d.figX h) := by
  rw [figuresDomains, ← h.fieldTable.domains_length, List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- **The numeric codec bytes are the ready domain's codec bytes.** -/
theorem figures_fb (h : CoreConditions d) (i : Fin d.program.domains.length) :
    (d.cod i).fb = (d.figX h i).fb := by
  rw [show (d.cod i).fb = d.fieldTable.interp.fbN (d.program.domainField i) from
    d.fieldTable.interp.fb_eq _, d.figures_domainField h i]
  rfl

/-- **The numeric reader load is the ready domain's reader load.** -/
theorem figures_load (h : CoreConditions d)
    (i : Fin d.program.domains.length) :
    ofLoad (d.cod i).rd.load = (d.figX h i).load := by
  change ofLoad (d.fieldReader (d.program.domainField i)).load = _
  rw [d.fieldReader_loadN, d.figures_domainField h i]
  rfl

/-- **The numeric field size is the interpretation's specification size.** -/
theorem figures_q (h : CoreConditions d) (i : Fin d.program.domains.length) :
    (d.figX h i).q = d.interp.specCard (d.program.domainField i) := by
  rw [show d.interp.specCard (d.program.domainField i) =
    d.fieldTable.interp.cardN (d.program.domainField i) from d.fieldTable.interp.specCard_eq _,
    d.figures_domainField h i]
  rfl

/-- **The checked descriptor figures imply the full figures statement**. The part, at a program
with figures, supplies their presence, batch validity and mask-query coverage; `PackingsOk`
supplies the registry's answers to those queries. -/
theorem FiguresOk.of_descs (hp : d.PackingsOk) (hfig : d.figuresPartB true = true) :
    d.FiguresOk := by
  intro h
  simp only [figuresPartB, ↓reduceIte, figuresReaderB, Bool.and_eq_true] at hfig
  obtain ⟨-, ⟨⟨hbat, hmasks⟩, -⟩, hfig⟩ := hfig
  have hb : d.program.batchesB = true := by
    rw [batchesB, batchesE_eq_reader, ← CellsReader.batchesK_eq]
    exact hbat
  have hlen := h.fieldTable.domains_length
  have hi (i : Fin d.program.domains.length) : (i : ℕ) < d.fieldTable.domainFields.length :=
    hlen ▸ i.2
  have hD (i : Fin d.program.domains.length) :
      (d.ready h.readyFacts i).Pk.desc (d.packingDesc i) = d.packingDesc i := by
    change (d.fieldTable.fieldPacking (d.program.domainField i)).desc _ = _
    rw [d.figures_domainField h i]
    exact hp i (hi i)
  have hmask (i : Fin d.program.domains.length) :
      MasksCover (d.packingDesc i) (d.params.packingOf i) := by
    apply (masksCoverB_iff _ _).1
    exact (List.all_eq_true.1 hmasks) i (List.mem_range.2 (hi i))
  have ht := d.figures_fig h
  have hN (i : Fin d.program.domains.length) :
      (d.figX h i).N = @ForkReader.domainNums d.program CR i d.params (d.packingDesc i) := rfl
  have hrload : (fun f => ofLoad (d.fieldReader f).load) = d.fieldTable.interp.loadN :=
    funext d.fieldReader_loadN
  have hcard : d.interp.specCard = d.fieldTable.interp.cardN :=
    funext d.fieldTable.interp.specCard_eq
  rw [figuresDomains_eq d h] at hfig
  change @FigCheck.figuresB d.program (List.ofFn (d.figX h))
    (CellsReader.ofProgram d.program).toPReader d.params.hash d.fieldTable.interp.loadN
    d.fieldTable.interp.cardN d.fieldTable.interp.fbN
    d.figs d.choices = true at hfig
  simp only [FigCheck.figuresB, Bool.and_eq_true, and_assoc, decide_eq_true_eq, beq_iff_eq] at hfig
  obtain ⟨hread, hfits, hmsg, hfigeq, -, hkqle, hhash, hkpos,
    hkle, hdomains, hbranches, hbytes, hroundle, hrest,
    hrestgood, hstagegood, hbranchgood, hphasegood, herrors, hphases⟩ := hfig
  have hround : d.figs.rounds =
      roundsTotal d.program (List.ofFn (d.figX h)) + d.program.sealing.rounds := by
    rw [hfigeq]
    rfl
  have hkq : d.figs.kq = kqN d.program (List.ofFn (d.figX h)) +
      d.program.sealing.queries d.program.domains.length := by
    rw [hfigeq]
    show _ + d.program.sealing.queries (List.ofFn (d.figX h)).length = _
    rw [List.length_ofFn]
  have hleaf : d.figs.N = leaves (List.ofFn (d.figX h)) := by rw [hfigeq]; rfl
  have hquery : d.figs.nq = queries (List.ofFn (d.figX h)) := by rw [hfigeq]; rfl
  have hpos : d.figs.pos = posN (List.ofFn (d.figX h)) := by rw [hfigeq]; rfl
  have herrmax : d.figs.errorMax = errorMaxN d.program (List.ofFn (d.figX h))
      d.fieldTable.interp.cardN d.choices.src d.figs.errorExp := by rw [hfigeq]; rfl
  have hall (b : DomainFig → Bool) (hs : (List.ofFn (d.figX h)).all b = true)
      (i : Fin d.program.domains.length) : b (d.figX h i) = true :=
    List.all_eq_true.1 hs _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  have readers : d.ReadersOk := by
    rw [← hrload, ← hcard, readersB_iff] at hread
    exact hread
  have fits : d.FitsOk h.readyFacts := by
    intro i
    have hf := fitsOk_of (d.ready h.readyFacts i) hb (hD i) (hmask i) (ht i) (hall _ hfits i)
    rw [← d.figures_fb h i] at hf
    exact hf
  have hf := d.figures_fig h
  have hrounds := figRounds_eq (d.ready h.readyFacts) (d.figX h) d.packingDesc hb hN hf
  have hleaves := figLeaves_eq (d.ready h.readyFacts) (d.figX h) hf
  have hqueries := figQueries_eq (d.ready h.readyFacts) (d.figX h) hf
  refine ⟨readers, fits, ?_, ?_, ?_, ?_⟩
  · intro k
    have hm := List.all_eq_true.1 hmsg k (List.mem_range.2 k.2)
    rw [decide_eq_true_eq] at hm
    rw [msgN_eq]
    have hfb : (d.fieldBytes).fb = d.fieldTable.interp.fbN :=
      funext d.fieldTable.interp.fb_eq
    rw [hfb]
    exact hm
  · refine {
      rounds_eq := hround.trans (congrArg (· + _) hrounds.symm)
      keys_eq := by
        rw [hfigeq]
        exact congrArg (_ + ·) (d.figGrindKeys_figX h).symm
      leaves_eq := hleaf.trans hleaves.symm
      queries_eq := hquery.trans hqueries.symm
      kq_eq := hkq.trans (congrArg (· + _)
        (figKq_eq (d.ready h.readyFacts) (d.figX h) d.packingDesc hb hN hf).symm)
      pos_eq := hpos.trans (figPos_eq (d.ready h.readyFacts) (d.figX h) hf).symm
      kq_le := hkqle
      k_eq := hhash
      k_pos := hkpos
      k_le := hkle
      bounds := ?_
      grant := ?_
      rest := fun i => forkRestNumbers_of (d.ready h.readyFacts i) hb (hD i) (hmask i) (ht i)
        (hall _ hrest i)
      restGood := ?_
      stageGood := ?_
      branchGood := ?_
      phaseGood := ?_
      errors := ?_
      phases := ?_
      errorMax_eq := ?_ }
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [List.length_ofFn] using hdomains
      · intro i
        have hbnd := of_decide_eq_true (hall _ hbranches i)
        rw [nBranch_eq (D := d.packingDesc i) (d.ready h.readyFacts i) hb]
        exact hbnd
      · intro i
        have hbnd := of_decide_eq_true (hall _ hbytes i)
        change (d.ready h.readyFacts i).cert.fig.leafBytesWithin (d.cod i).fb (d.maxRead i) ≤ _
        rw [ht i, d.figures_fb h i]
        exact hbnd
      · exact hrounds.trans_le hroundle
      · intro i
        exact d.fieldReader_grant_zero _
    · rfl
    · intro i
      have hg := hall _ hrestgood i
      rw [DomainFig.restGoodB,
        ← loadFig_eq (d.ready h.readyFacts i) hb _ (hN i) (hf i) (d.figures_load h i)] at hg
      exact (chernoffB_iff _ _ _ _ _).1 hg
    · intro i
      have hg := hall _ hstagegood i
      rw [DomainFig.stageGoodB, ← d.figures_load h i, nsmulL_eq, hN i,
        ← claimCount_eq (D := d.packingDesc i) (d.ready h.readyFacts i) hb] at hg
      exact (chernoffB_iff _ _ _ _ _).1 hg
    · intro i
      have hg := hall _ hbranchgood i
      rw [DomainFig.branchGoodB, ← d.figures_load h i, ← d.figures_fb h i,
        ← gkrWidth_eq (d.figX h i) (hN i), hN i,
        gkr_eq (D := d.packingDesc i) (d.ready h.readyFacts i)] at hg
      exact (chernoffRunB_iff _ _ _ _ _ _ _).1 hg
    · intro k
      have hg := List.all_eq_true.1 hphasegood k (List.mem_range.2 k.2)
      rw [← hrload, chalLoadN_eq, phaseLoadN_eq] at hg
      exact (chernoffB_iff _ _ _ _ _).1 hg
    · intro i
      rw [← d.figures_q h i]
      exact fieldRoundsOk_of (d.ready h.readyFacts i) hb (hD i) (hmask i)
        (d.figX h i) (hN i) (hf i) (hall _ herrors i)
    · rw [← hcard, phaseErrorsB_iff] at hphases
      exact hphases
    · rw [← hcard] at herrmax
      exact herrmax.trans (figErrorMax_eq (d.ready h.readyFacts) (d.figX h) d.packingDesc hb hN
        hf hD hmask (d.figures_q h) _ _).symm
  · intro hd
    have hdl : d.figs.defaultLoads = (List.ofFn (d.figX h)).all
        (fun x => x.defaultGoodB d.figs.zNum d.figs.zDen d.figs.chernoff d.figs.k) := by
      rw [hfigeq]; rfl
    rw [hdl] at hd
    intro i
    have hg := hall _ hd i
    rw [DomainFig.defaultGoodB, Bool.and_eq_true, decide_eq_true_eq,
      ← loadFig_eq (d.ready h.readyFacts i) hb _ (hN i) (hf i) (d.figures_load h i),
      ← gkrWidth_eq (d.figX h i) (hN i), hN i,
      gkr_eq (D := d.packingDesc i) (d.ready h.readyFacts i)] at hg
    exact ⟨(chernoffB_iff _ _ _ _ _).1 hg.1, hg.2⟩
  · rw [hfigeq]
    rfl

/-- **The summed round errors of the ready data are the numeric calculation** (`figErrorSum`,
`FigCheck.errorSumN` at the numeric domain figures), at a program whose figures pass the check
(`figuresPartB`) and whose packings answer the registry (`PackingsOk`). -/
theorem figErrorSum_eq_errorSumN (hp : d.PackingsOk) (hfig : d.figuresPartB true = true)
    (h : CoreConditions d) (e : ℕ) :
    figErrorSum (d.ready h.readyFacts) d.sourceErrors e =
      errorSumN d.program (@figuresDomains d CR) d.fieldTable.interp.cardN d.sourceErrors
        e := by
  simp only [figuresPartB, ↓reduceIte, figuresReaderB, Bool.and_eq_true] at hfig
  obtain ⟨-, ⟨⟨hbat, hmasks⟩, -⟩, -⟩ := hfig
  have hb : d.program.batchesB = true := by
    rw [batchesB, batchesE_eq_reader, ← CellsReader.batchesK_eq]
    exact hbat
  have hlen := h.fieldTable.domains_length
  have hi (i : Fin d.program.domains.length) : (i : ℕ) < d.fieldTable.domainFields.length :=
    hlen ▸ i.2
  have hD (i : Fin d.program.domains.length) :
      (d.ready h.readyFacts i).Pk.desc (d.packingDesc i) = d.packingDesc i := by
    change (d.fieldTable.fieldPacking (d.program.domainField i)).desc _ = _
    rw [d.figures_domainField h i]
    exact hp i (hi i)
  have hmask (i : Fin d.program.domains.length) :
      MasksCover (d.packingDesc i) (d.params.packingOf i) := by
    apply (masksCoverB_iff _ _).1
    exact (List.all_eq_true.1 hmasks) i (List.mem_range.2 (hi i))
  have hN (i : Fin d.program.domains.length) :
      (d.figX h i).N = @ForkReader.domainNums d.program CR i d.params (d.packingDesc i) := rfl
  have hcard : d.interp.specCard = d.fieldTable.interp.cardN :=
    funext d.fieldTable.interp.specCard_eq
  rw [figuresDomains_eq d h]
  rw [← hcard]
  exact figErrorSum_eq (d.ready h.readyFacts) (d.figX h) d.packingDesc hb hN (d.figures_fig h) hD hmask
    (d.figures_q h) _ _

end GordieHowe.ProgramData
