-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.ProofSystem.Program.FiguresCheck

/-! # Rejection tests for the figures' queried mask keys, loads and flags -/

namespace GordieHowe.Test.FiguresCheck

open RealizedProgram Export FigCheck

private def edge : PackingEdge where
  child := "prime"
  parent := "extension"
  mode := .subfieldMasks
  degree := 4
  childDegree := 1

private def masks : PackingDesc where
  masks := [(1, 4, .subfieldMasks, 80, 0)]

-- A missing query cannot be discharged by the descriptor's default answer.
example : ({} : PackingDesc).masksCoverB [edge] = false := by decide +kernel
example : masks.masksCoverB [edge] = true := by decide +kernel
example : masks.masksCoverB [{ edge with mode := .squaringChain }] = false := by decide +kernel
example : masks.masksCoverB [{ edge with childDegree := 4 }] = false := by decide +kernel

private def tab : TableauNums := {
  rate := 12, nreq := 127, blockEnc := 3799, nrep := 1, r := 254,
  split := true, agree := 700, exceptions := 1 }

private def domain : DomainFig where
  N := {
    batches := [], degrees := [4, 5], np := 180, npArm := 180, nOwn := 0, nw := 0, root := 0,
    rows := 20, rowsOff := 0, quads := 0, circuits := [], gkr := .twoHand,
    frob := false, frobRels := 0, frobRows := 0 }
  fig := .ligero tab
  fb := 35
  load := (20, 2)
  grant := 0
  grants := { stage := fun i => if i = 0 then 500 else 0, linear := 20 }
  q := 12289 ^ 20
  Mx := 1000
  Lmax := 1000
  Lr := 1000

-- The Frobenius response's two moves count.
example :
    ({ domain with N := { domain.N with frob := true, frobRels := 3, frobRows := 2 } }).rounds =
      domain.rounds + 2 := by
  decide +kernel
-- The nonzero reader's load enters the load figure only where a reader reads it: the
-- single-hand GKR or an unmerged covered batch at the linear terminal, not a merged one.
private def linBatch : ForkReader.BatchNums where
  merged := false
  bits := false
  rounds := 3
  degree := 2
  width := 2
  parts := 1
  k := 2
  pads := 0
  cells := 0
  e := 0
  terminal := .linear .oneMessage
example : domain.N.readsNonzero = false := by decide +kernel
example : ({ domain.N with gkr := .singleHand }).readsNonzero = true := by decide +kernel
example : ({ domain.N with batches := [linBatch] }).readsNonzero = true := by decide +kernel
example : ({ domain.N with
    batches := [{ linBatch with terminal := .linear .coordinates }] }).readsNonzero = true := by
  decide +kernel
example : ({ domain.N with batches := [{ linBatch with merged := true }] }).readsNonzero = false := by
  decide +kernel
example : ({ domain.N with batches := [{ linBatch with terminal := .products }] }).readsNonzero =
    false := by
  decide +kernel
example : ({ domain with N := { domain.N with gkr := .singleHand } }).loadFig 0 =
    maxL (domain.loadFig 0) (21, 3) := by
  decide +kernel
-- The Frobenius response adds its fraction to the parts' fractions.
example : ({ domain with N := { domain.N with frob := true } }).partFracs.length =
    domain.partFracs.length + 1 := by
  decide +kernel

-- The single-hand weights points at width 18 (`2 · 2^18` elements) pass on their own streams,
-- granted four bytes per element byte; the rest reads do not count them, and the default stream
-- rejects them at a largest read below `2 · 2^18`.
private def wide : DomainFig :=
  { domain with
    N := { domain.N with gkr := .singleHand, circuits := [(18, 20)] }, fb := 16, load := (1, 16) }
example : wide.N.gkr.weightsWithin wide.gkrWidth = 2 * 2 ^ 18 := by decide +kernel
example : wide.branchGoodB 65 64 64 32 = true := by decide +kernel
example : wide.N.restB wide.fig 100000 = true := by decide +kernel
example : wide.defaultGoodB 65 64 64 32 = false := by decide +kernel
-- One byte of grant per element byte does not cover a sixteen-byte draw.
example : ({ wide with fb := 1 }).branchGoodB 65 64 64 32 = false := by decide +kernel

-- The V2 probe's domain (ML-DSA-44 emulated, V2 parameters): single-hand GKR at width 18, a
-- `(2, 8)` reader of a sixteen-byte field, a linear grant only, at the Chernoff exponent 2780.
-- Its weights points pass on their granted streams; the default stream rejects them, so the
-- figures' default-stream decision is false and the program takes the granted path.
private def probe : DomainFig :=
  { domain with
    N := { domain.N with gkr := .singleHand, circuits := [(18, 20)] }, fb := 16, load := (2, 8),
    grants := { linear := 2048 }, Lmax := 2400 }
example : probe.branchGoodB 65 64 2780 32 = true := by decide +kernel
example : probe.defaultGoodB 65 64 2780 32 = false := by decide +kernel
example (ir : RealizedProgram) (c : FigureChoices) (hz : c.zNum = 65) (hd : c.zDen = 64)
    (hE : c.chernoff = 2780) :
    (figuresOf ir [probe] "SHA-256" (fun _ => 0) c).defaultLoads = false := by
  simp only [figuresOf, hz, hd, hE, List.all_cons, List.all_nil, Bool.and_true]
  decide +kernel

-- The check refuses figures whose doubled-source flag or default-stream decision is not the
-- computed one: it requires the figures to be `figuresOf`.
theorem figures_eq_of_figuresB [PReader] {ir : RealizedProgram} {ds : List DomainFig}
    {hash : String} {rdl : Nat → LoadN} {cf fb : Nat → Nat} {G : ProgramFigures}
    {c : FigureChoices} (h : figuresB ir ds hash rdl cf fb G c = true) :
    G = figuresOf ir ds hash cf c := by
  simp only [figuresB, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at h
  obtain ⟨-, -, -, hG, -⟩ := h
  exact hG

example [PReader] (ir : RealizedProgram) (ds : List DomainFig) (hash : String)
    (rdl : Nat → LoadN) (cf fb : Nat → Nat) (G : ProgramFigures) (c : FigureChoices)
    (hflip : G.doubledSources = !doubledSourcesB ir) :
    figuresB ir ds hash rdl cf fb G c = false := by
  cases h : figuresB ir ds hash rdl cf fb G c
  · rfl
  · have hG := congrArg ProgramFigures.doubledSources (figures_eq_of_figuresB h)
    rw [hflip] at hG
    cases hb : doubledSourcesB ir <;> simp [figuresOf, hb] at hG

example [PReader] (ir : RealizedProgram) (ds : List DomainFig) (hash : String)
    (rdl : Nat → LoadN) (cf fb : Nat → Nat) (G : ProgramFigures) (c : FigureChoices)
    (hflip : G.defaultLoads = !(figuresOf ir ds hash cf c).defaultLoads) :
    figuresB ir ds hash rdl cf fb G c = false := by
  cases h : figuresB ir ds hash rdl cf fb G c
  · rfl
  · have hG := congrArg ProgramFigures.defaultLoads (figures_eq_of_figuresB h)
    rw [hflip] at hG
    cases hb : (figuresOf ir ds hash cf c).defaultLoads <;> simp [hb] at hG

-- The numeric field-error check accepts split masking only.
example : domain.fieldRoundsB 100000 0 = true := by decide +kernel
example : ({ domain with fig := .ligero { tab with split := false } }).fieldRoundsB 100000 0 =
    false := by
  decide +kernel

end GordieHowe.Test.FiguresCheck
