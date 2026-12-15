-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.Derivation.Basic
public import GordieHoweNative.Language.Realizations.Derivation.Mac
public import GordieHowe.Language.Realizations.RealizeMacPaper

@[expose] public section

/-!
# GordieHowe: derivations, the MAC rule

`mac ts h ivs` concludes a cross-field `equal` by the tagged statement `crossHolds_or_macBad`.
The step checks:
- the MAC's interval-free shape (`macHostedCoreB`, `macTwoCoreB`, `macModularCoreB`) and its
  blinds' fields and sizes, which give `MacRealizable`;
- its tail predicates `ts`, cited by rank (`[q]` hosted, `[qx, qy]` two-tail, the rows `[q]`
  modular), each checked against the MAC record (`macTailB`; per field `sideTailB`; the
  modular record's `rows`);
- its H predicate `h`, cited by rank, equal to the realization's;
- the facts `ivs` (`[iy, ib]` hosted, `[ix, ibx, iy, ib]` two-tail, `[iy]` modular): each
  operand and blind read within `[0, 1]` (`ivl d e 0 1`).

The cited hosted and two-tail tails and the cited bits give `MacTailHolds`. The H citation and the
modular rows' citation are checked, and the soundness reads those two predicates as field `equal`s
of the realized environment (`ValueFacts`, from `RealizedAt.equal`).

The definitions are in `GordieHoweNative/Language/Realizations/Derivation/Mac.lean`
(the compiled library `GordieHoweNative`); this module has their lemmas.
-/

namespace GordieHowe.RealizedProgram

open Export Range IOP

section Sound

variable {ir : RealizedProgram} {I : Interp} {primeNodes : ℕ → List String}

theorem bitsAtB_sound {rd : ir.Valuation I} {fs : List Fact} (hfs : ∀ f ∈ fs, f.HoldsWith ir rd)
    {k d : ℕ} {e : Expr} (h : bitsAtB fs k d e = true) : Bits01 ir rd d e := by
  unfold bitsAtB at h
  split at h
  · rename_i f hk
    have := hfs _ (List.mem_of_getElem? hk)
    rw [Fact.eq_of_beq h] at this
    intro i hi
    obtain ⟨h0, h1, hc⟩ := this i hi
    exact ⟨h0, h1, hc⟩
  · cases h

/-- **`macFact_sound`**: the MAC rule is sound, its cross-field `equal` holds or its key is
bad. -/
theorem macFact_sound (F : ir.MacFacts I primeNodes) {e : ir.Env I} (h : ir.RealizedAt e)
    {ctx : DerivCtx} {self pid : ℕ} {body : PredBody} (hown : ir.OwnBody pid body)
    (hc : CitesHold e ctx self) {fs : List Fact} (hfs : ∀ f ∈ fs, f.Holds e) {ts : List ℕ}
    {hp : Option ℕ} {ivs : List ℕ} {f : Fact}
    (hf : ir.macFact primeNodes ctx self pid body fs ts hp ivs = some f) :
    f.Holds e ∨ ∃ j, ir.RealEvent j e := by
  unfold macFact at hf
  split at hf
  · rename_i c
    split at hf
    swap
    · cases hf
    rename_i hcr
    rcases hown with ⟨hpid, hb⟩ | ⟨d, hd⟩
    swap
    · cases hd
    have hcx : ir.CrossAt pid c := ⟨hpid, hb⟩
    have hV : ir.ValueFacts (ir.reader e) :=
      { equals := fun q hq heq => h.equal _ (predicate_mem hq) heq }
    have hevent : ir.MacRealizable pid c → ir.MacTailHolds e pid c →
        (Fact.holds pid).Holds e ∨ ∃ j, ir.RealEvent j e := by
      intro hok hT
      rcases crossHolds_or_macBad F hV hcx hok hT with hres | hbad
      · refine .inl ?_
        show ir.HoldsWith (ir.reader e) (ir.predicate pid).body
        rw [hb]
        exact hres
      · exact .inr ⟨c.mac.key, .inr ⟨pid, c, hcx, by rw [hcr]; rfl, rfl, hbad⟩⟩
    split at hf
    swap
    · cases hf
    split at hf
    · rename_i t q iy ib hmt
      split at hf
      swap
      · cases hf
      rename_i hcond
      obtain ⟨hcore, hbf, hbsz, hq, hrq, htB, hiy, hib⟩ := hcond
      cases hf
      exact hevent
        (.of_hosted hmt { toMacHostedCore := MacHostedCore.of_B hmt hcore, blindField := hbf
                          blindSize := hbsz })
        (.of_hosted hmt { yBits := bitsAtB_sound hfs hiy, blindBits := bitsAtB_sound hfs hib
                          tail := ⟨q, htB, hc.1 q hq hrq⟩
                          macH := fun hn => h.macH _ (predicate_mem hpid) c hb (by rw [hcr]; rfl)
                            (by simp [MacRealization.ownH, MacRealization.hosted, hmt,
                              TailRealization.hostedByX, hn]) })
    · rename_i t qx qy ix ibx iy ib hmt
      split at hf
      swap
      · cases hf
      rename_i hcond
      obtain ⟨hcore, hbxf, hbxs, hbf, hbs, hqx, hrx, hqy, hry, htxB, htyB, hix, hibx, hiy,
        hib⟩ := hcond
      cases hf
      have hx01 := bitsAtB_sound hfs hix
      have hbx01 := bitsAtB_sound hfs hibx
      have hy01 := bitsAtB_sound hfs hiy
      have hb01 := bitsAtB_sound hfs hib
      exact hevent
        (.of_twoTail hmt { toMacTwoCore := MacTwoCore.of_B hmt hcore, blindXField := hbxf
                           blindXSize := hbxs, blindField := hbf, blindSize := hbs })
        (.of_twoTail hmt
          { x := { tail := ⟨qx, htxB, hc.1 qx hqx hrx⟩, bits := fun i hi => hx01.bit hi
                   oddBits := fun _ => ⟨hx01, hbx01⟩ }
            y := { tail := ⟨qy, htyB, hc.1 qy hqy hry⟩, bits := fun i hi => hy01.bit hi
                   oddBits := fun _ => ⟨hy01, hb01⟩ } })
    · rename_i t q iy hmt
      split at hf
      swap
      · cases hf
      rename_i hcond
      obtain ⟨hcore, rfl, -, -, hiy⟩ := hcond
      cases hf
      have hcore' := MacModularCore.of_B hmt hcore
      exact hevent (.of_modular hmt hcore')
        (.of_modular hmt { yBits := bitsAtB_sound hfs hiy
                           macH := fun hn => h.macH _ (predicate_mem hpid) c hb (by rw [hcr]; rfl)
                             (by simp [MacRealization.ownH, MacRealization.hosted, hmt,
                               TailRealization.hostedByX, hn])
                           ranges := hcore'.tailOk.ranges_lt h.ranges })
    all_goals cases hf
  all_goals cases hf

end Sound

end GordieHowe.RealizedProgram
