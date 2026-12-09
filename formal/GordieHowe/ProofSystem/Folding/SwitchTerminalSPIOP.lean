-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchTerminalProtocol
public import GordieHowe.ProofSystem.Folding.SwitchSPIOP

@[expose] public section

/-!
# Merkle shape of the fixed terminal protocol

The first prover message is the N-column parent tree. The later sumcheck
messages and small child disclosure are plain, finite messages. In
particular, round 10 carries no tree or additional root.
-/

namespace GordieHowe.Folding.SwitchTerminalSPIOP

open GordieHowe.IOP GordieHowe.SPBCS
open GordieHowe.Folding.SwitchChain GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchTerminalProtocol
open scoped Classical

variable {K : Type} [Field K] (state : State K) (shape : Shape K state.O.code.k)

/-- Distinguish the only Merkle-committed message from the plain responses. -/
def messageShape (i : (spec state shape).MessageIdx) :
    MessageShape ((spec state shape).Type i.1) :=
  if h : i.1 = (0 : Fin 12) then
    let e : (spec state shape).Type i.1 ≃ SwitchSPIOP.Table K state.O.n :=
      Equiv.cast (congrArg (spec state shape).Type h)
    { NonOracle := Unit
      nTrees := 1
      nLeaves := fun _ => state.O.n
      Leaf := fun _ => SwitchSPIOP.Column K
      leafDefault := fun _ _ => 0
      parts := e.trans (SwitchSPIOP.columnShape (K := K) (N := state.O.n)).parts }
  else
    MessageShape.plain _

/-- Actual SPIOP message shape: one N-leaf parent tree and no trees in
later prover responses. -/
def component : CompIOP (spec state shape) :=
  CompIOP.ofShape (messageShape state shape)

/-- All committed trees are parent-column trees of length N. Later
prover messages have no Merkle tree. -/
theorem leaf_count_le (i : (spec state shape).MessageIdx)
    (t : Fin ((component state shape).nTrees i)) :
    (component state shape).nLeaves i t ≤ state.O.n := by
  by_cases hi : i.1 = (0 : Fin 12)
  · obtain ⟨j, hj⟩ := i
    change j = 0 at hi
    subst j
    exact le_rfl
  · have hzero : (component state shape).nTrees i = 0 := by
      change (messageShape state shape i).nTrees = 0
      simp [messageShape, hi, MessageShape.plain]
    exact (Fin.cast hzero t).elim0

/-- The verifier's last challenge is a subset of exactly `min 178 N`
parent columns. -/
def queryOf (ch : Chs (fun _ : PUnit => spec state shape)
    (IOP.SPTerm.leaf PUnit.unit)) : AdaptiveSwitchProtocol.Query state.O.n :=
  let c : (spec state shape).ChallengeIdx := ⟨(11 : Fin 12), by simp [spec]⟩
  have h : (spec state shape).Challenge c = AdaptiveSwitchProtocol.Query state.O.n := rfl
  h ▸ ch.at (.here PUnit.unit) c

/-- The typed position of parent column `j` in the terminal commitment. -/
def parentPos (j : Fin state.O.n) :
    CausalPos (t := IOP.SPTerm.leaf PUnit.unit)
      (comp := fun _ => component state shape) :=
  ⟨.here PUnit.unit, ⟨⟨0, by simp [spec]⟩,
    ⟨0, by change 0 < 1; decide⟩, j⟩⟩

/-- The terminal query phase opens only the sampled parent columns. -/
def queryPos (ch : Chs (fun _ : PUnit => spec state shape)
    (IOP.SPTerm.leaf PUnit.unit)) :
    List (CausalPos (t := IOP.SPTerm.leaf PUnit.unit)
      (comp := fun _ => component state shape)) :=
  ((queryOf state shape ch).val.sort (· ≤ ·)).map (parentPos state shape)

/-- The actual Merkle positions are exactly those in the verifier's
challenge subset. -/
theorem mem_queryPos (ch : Chs (fun _ : PUnit => spec state shape)
    (IOP.SPTerm.leaf PUnit.unit)) (j : Fin state.O.n) :
    parentPos state shape j ∈ queryPos state shape ch ↔
      j ∈ (queryOf state shape ch).val := by
  simp only [queryPos, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a = j := by cases h; rfl
    exact this ▸ ha
  · intro hj
    exact ⟨j, hj, rfl⟩

/-- The compiled terminal verifier requests exactly `min 178 N` parent
leaves, one for each distinct challenged column. -/
theorem queryPos_length (ch : Chs (fun _ : PUnit => spec state shape)
    (IOP.SPTerm.leaf PUnit.unit)) :
    (queryPos state shape ch).length = min 178 state.O.n := by
  simp [queryPos, Finset.length_sort, (queryOf state shape ch).property]

/-- Distinct challenge columns yield distinct Merkle positions. -/
theorem queryPos_nodup (ch : Chs (fun _ : PUnit => spec state shape)
    (IOP.SPTerm.leaf PUnit.unit)) : (queryPos state shape ch).Nodup := by
  unfold queryPos
  apply List.Nodup.map_on
  · intro a _ b _ h
    cases h
    rfl
  · exact Finset.sort_nodup _ _

/-- Every later prover message is plain, so equality of its non-oracle
part determines the whole message. -/
theorem plain_message_eq {i : (spec state shape).MessageIdx}
    (hi : i.1 ≠ (0 : Fin 12))
    {m m' : (spec state shape).Type i.1}
    (h : ((component state shape).parts i m).nonOracle =
      ((component state shape).parts i m').nonOracle) : m = m' := by
  let sh := messageShape state shape i
  have ht : sh.nTrees = 0 := by simp [sh, messageShape, hi, MessageShape.plain]
  exact sh.eq_of_nonOracle ht h

/-- The terminal verifier's algebraic and column equations on a full IOP
transcript. The parent word is read only at its sampled columns. -/
def terminalCheck (f : FullTr (fun _ : PUnit => spec state shape)
    (IOP.SPTerm.leaf PUnit.unit)) : Prop :=
  let tr := f (.here PUnit.unit)
  let c := SwitchLink.batch state.claim (read state shape tr 1)
  let r := pointOf state shape tr
  let M := read state shape tr 10
  let p := SwitchLink.reassemble shape.place state.O.nodes M
  ConstrainedSwitch.childClaim state.O.nodes c.weights c.target
    (roundMsgOf state shape tr) r p ∧
    ∀ j ∈ (queryOf state shape f.challenges).val,
      PolyTest.Fold.mle (fun i => (read state shape tr 0) j i) r =
        p.eval (state.O.code.D j)

/-- Agreement on challenges and every plain prover message gives equality
of all transcript rounds after the parent commitment. -/
theorem later_rounds_eq
    {f f' : FullTr (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit)}
    (hc : ∀ c : ChIdx (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit),
      f.challenges c = f'.challenges c)
    (hn : ∀ (p : (IOP.SPTerm.leaf PUnit.unit).Leaf)
        (i : (spec state shape).MessageIdx),
      ((component state shape).parts i (f p i.1)).nonOracle =
        ((component state shape).parts i (f' p i.1)).nonOracle)
    (i : Fin 12) (hi : i ≠ 0) :
    f (.here PUnit.unit) i = f' (.here PUnit.unit) i := by
  fin_cases i
  · exact (hi rfl).elim
  · exact hc ⟨.here PUnit.unit, ⟨1, by simp [spec]⟩⟩
  · exact plain_message_eq state shape (i := ⟨(2 : Fin 12), rfl⟩) (by intro h; cases h)
      (hn (.here PUnit.unit) ⟨(2 : Fin 12), rfl⟩)
  · exact hc ⟨.here PUnit.unit, ⟨3, by simp [spec]⟩⟩
  · exact plain_message_eq state shape (i := ⟨(4 : Fin 12), rfl⟩) (by intro h; cases h)
      (hn (.here PUnit.unit) ⟨(4 : Fin 12), rfl⟩)
  · exact hc ⟨.here PUnit.unit, ⟨5, by simp [spec]⟩⟩
  · exact plain_message_eq state shape (i := ⟨(6 : Fin 12), rfl⟩) (by intro h; cases h)
      (hn (.here PUnit.unit) ⟨(6 : Fin 12), rfl⟩)
  · exact hc ⟨.here PUnit.unit, ⟨7, by simp [spec]⟩⟩
  · exact plain_message_eq state shape (i := ⟨(8 : Fin 12), rfl⟩) (by intro h; cases h)
      (hn (.here PUnit.unit) ⟨(8 : Fin 12), rfl⟩)
  · exact hc ⟨.here PUnit.unit, ⟨9, by simp [spec]⟩⟩
  · exact plain_message_eq state shape (i := ⟨(10 : Fin 12), rfl⟩) (by intro h; cases h)
      (hn (.here PUnit.unit) ⟨(10 : Fin 12), rfl⟩)
  · exact hc ⟨.here PUnit.unit, ⟨11, by simp [spec]⟩⟩

/-- The actual terminal decision on the transcript. -/
noncomputable def verifier (f : FullTr (fun _ : PUnit => spec state shape)
    (IOP.SPTerm.leaf PUnit.unit)) : Bool :=
  decide (terminalCheck state shape f)

/-- Query locality for the terminal verifier: all later messages are plain;
the parent oracle is read only at the sampled columns. -/
theorem verifier_reads
    {f f' : FullTr (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit)}
    (hc : ∀ c : ChIdx (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit),
      f.challenges c = f'.challenges c)
    (hn : ∀ (p : (IOP.SPTerm.leaf PUnit.unit).Leaf)
        (i : (spec state shape).MessageIdx),
      ((component state shape).parts i (f p i.1)).nonOracle =
        ((component state shape).parts i (f' p i.1)).nonOracle)
    (hl : ∀ q ∈ queryPos state shape f.challenges,
      ((component state shape).parts q.pos.msg (f q.leaf q.pos.msg.1)).leaves
          q.pos.tree q.pos.leaf =
        ((component state shape).parts q.pos.msg (f' q.leaf q.pos.msg.1)).leaves
          q.pos.tree q.pos.leaf) :
    verifier state shape f = verifier state shape f' := by
  let tr := f (.here PUnit.unit)
  let tr' := f' (.here PUnit.unit)
  have hr (i : Fin 12) (hi : i ≠ 0) : tr i = tr' i :=
    later_rounds_eq state shape hc hn i hi
  have hw : read state shape tr 1 = read state shape tr' 1 := hr 1 (by decide)
  have hm : read state shape tr 10 = read state shape tr' 10 := hr 10 (by decide)
  have hp : pointOf state shape tr = pointOf state shape tr' := by
    unfold pointOf SwitchTerminalProtocol.read
    rw [hr 3 (by decide), hr 5 (by decide), hr 7 (by decide), hr 9 (by decide)]
  have hmsg : roundMsgOf state shape tr = roundMsgOf state shape tr' := by
    unfold roundMsgOf SwitchTerminalProtocol.read
    rw [hr 2 (by decide), hr 4 (by decide), hr 6 (by decide), hr 8 (by decide)]
  have hq : queryOf state shape f.challenges = queryOf state shape f'.challenges := by
    congr 1
    funext c
    exact hc c
  have hcol (j : Fin state.O.n) (hj : j ∈ (queryOf state shape f.challenges).val) :
      read state shape tr 0 j = read state shape tr' 0 j := by
    have h := hl (parentPos state shape j) ((mem_queryPos state shape f.challenges j).mpr hj)
    dsimp [parentPos, component, messageShape, SwitchSPIOP.columnShape,
      MessageShape.trees, SwitchTerminalProtocol.read] at h ⊢
    exact h
  have hcol' (j : Fin state.O.n)
      (hj : j ∈ (queryOf state shape f'.challenges).val) :
      read state shape tr 0 j = read state shape tr' 0 j :=
    hcol j (by rw [hq]; exact hj)
  change decide (terminalCheck state shape f) = decide (terminalCheck state shape f')
  congr 1
  dsimp only [tr, tr'] at hw hm hp hmsg
  dsimp only [terminalCheck]
  rw [hw, hm, hp, hmsg, hq]
  apply propext
  constructor
  · rintro ⟨ht, hcols⟩
    refine ⟨ht, ?_⟩
    intro j hj
    rw [← hcol' j hj]
    exact hcols j hj
  · rintro ⟨ht, hcols⟩
    refine ⟨ht, ?_⟩
    intro j hj
    rw [hcol' j hj]
    exact hcols j hj

/-- Full SPIOP instantiation of the fixed terminal schedule. -/
noncomputable def model :
    SPIOP (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit) PUnit where
  comp := fun _ => component state shape
  V := fun _ f => verifier state shape f
  pos := queryPos state shape
  pos_nodup := queryPos_nodup state shape
  reads := by
    intro _ f f' hc hn hl
    exact verifier_reads state shape hc hn hl

/-- The small child's oracle is reconstructed deterministically from the
round-10 disclosure, without another commitment root. -/
noncomputable def disclosedChild
    (f : FullTr (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit)) : Oracle K :=
  let M := read state shape (f (.here PUnit.unit)) 10
  { n := shape.n
    code := shape.code
    nodes := shape.nodes
    distinct := shape.distinct
    table := fun i j =>
      (LigeroInterpolation.interpolate shape.nodes (fun q => M q i)).eval (shape.code.D j) }

/-- The ideal switch step decoded from the terminal SPIOP transcript. -/
noncomputable def stepOfTranscript
    (f : FullTr (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit)) : Step state where
  weights := read state shape (f (.here PUnit.unit)) 1
  roundMsg := roundMsgOf state shape (f (.here PUnit.unit))
  point := pointOf state shape (f (.here PUnit.unit))
  child := disclosedChild state shape f
  place := shape.place
  queries := (queryOf state shape f.challenges).val

/-- The round-0 table has been extracted from the commitment into the
parent state. -/
def ParentExtracted
    (f : FullTr (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit)) : Prop :=
  ∀ i j, state.O.table i j = (read state shape (f (.here PUnit.unit)) 0) j i

/-- Acceptance of the concrete terminal SPIOP verifier gives a valid ideal
child state once the parent commitment has been extracted. -/
theorem valid_child_of_verifier
    (f : FullTr (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit))
    (hparent : ParentExtracted state shape f)
    (hv : verifier state shape f = true) :
    (stepOfTranscript state shape f).out.Valid := by
  let S := stepOfTranscript state shape f
  let tr := f (.here PUnit.unit)
  let M := read state shape tr 10
  have hc : terminalCheck state shape f := by
    simpa [verifier] using hv
  have hqueries : ConstrainedSwitch.queriesPass state.O.code state.O.table S.point
      (SwitchLink.reassemble S.place state.O.nodes M) S.queries := by
    intro j hj
    have h := hc.2 j hj
    have hcol : (fun i => (read state shape tr 0) j i) =
        fun i => state.O.table i j := by
      funext i
      exact (hparent i j).symm
    dsimp only [tr] at hcol
    calc
      ConstrainedSwitch.received state.O.table S.point j =
          PolyTest.Fold.mle (fun i => state.O.table i j) S.point := rfl
      _ = PolyTest.Fold.mle (fun i => (read state shape tr 0) j i) S.point :=
          congrArg (fun u : Fin 16 → K => PolyTest.Fold.mle u S.point) hcol.symm
      _ = _ := h
  have hbase : baseAccepts S.out M := by
    constructor
    · intro i j
      rfl
    · apply (S.out_claims M).mpr
      apply (SwitchLink.holds_childClaims_iff state.O.code state.O.nodes S.place
        state.O.table S.merged.weights S.merged.target S.roundMsg S.point S.queries M).mpr
      exact ⟨hc.1, hqueries⟩
  exact valid_of_base S.out M hbase

/-- The concrete terminal SPIOP verifier extracts the initial GH state
outside the four precisely enumerated stage events. -/
theorem extract_of_verifier
    (f : FullTr (fun _ : PUnit => spec state shape) (IOP.SPTerm.leaf PUnit.unit))
    (hparent : ParentExtracted state shape f)
    (hv : verifier state shape f = true)
    (hgood : ¬ (stepOfTranscript state shape f).Bad) : state.Valid := by
  exact ((stepOfTranscript state shape f).backwards
    (valid_child_of_verifier state shape f hparent hv)).resolve_right hgood

end GordieHowe.Folding.SwitchTerminalSPIOP
