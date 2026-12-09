-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatProtocol
public import GordieHowe.ProofSystem.Folding.SwitchSPIOP

@[expose] public section

/-!
# Two-tree SPIOP for the flat recursive switch

The message shape has exactly two trees: the initial parent at round 0 and
the intermediate child at round 10. Both are column-leaf Merkle trees. All
other prover messages, including the final child disclosure, are plain.
-/

namespace GordieHowe.Folding.SwitchFlatSPIOP

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal GordieHowe.Folding.SwitchFlatProtocol
open scoped Classical

variable {K : Type} [Field K]
  (state : State K)
  (middle : Shape K state.O.code.k)
  (final : Shape K middle.code.k)

abbrev term := IOP.SPTerm.leaf PUnit.unit

/-- Only rounds 0 and 10 contain committed column trees. -/
def messageShape (i : (spec state middle final).MessageIdx) :
    MessageShape ((spec state middle final).Type i.1) :=
  if h₀ : i.1 = (0 : Fin 23) then
    let e : (spec state middle final).Type i.1 ≃ SwitchSPIOP.Table K state.O.n :=
      Equiv.cast (congrArg (spec state middle final).Type h₀)
    { NonOracle := Unit
      nTrees := 1
      nLeaves := fun _ => state.O.n
      Leaf := fun _ => SwitchSPIOP.Column K
      leafDefault := fun _ _ => 0
      parts := e.trans (SwitchSPIOP.columnShape (K := K) (N := state.O.n)).parts }
  else if h₁ : i.1 = (10 : Fin 23) then
    let e : (spec state middle final).Type i.1 ≃ SwitchSPIOP.Table K middle.n :=
      Equiv.cast (congrArg (spec state middle final).Type h₁)
    { NonOracle := Unit
      nTrees := 1
      nLeaves := fun _ => middle.n
      Leaf := fun _ => SwitchSPIOP.Column K
      leafDefault := fun _ _ => 0
      parts := e.trans (SwitchSPIOP.columnShape (K := K) (N := middle.n)).parts }
  else
    MessageShape.plain _

def component : CompIOP (spec state middle final) :=
  CompIOP.ofShape (messageShape state middle final)

/-- Every non-tree message is determined by its plain part. -/
theorem plain_message_eq {i : (spec state middle final).MessageIdx}
    (h₀ : i.1 ≠ (0 : Fin 23)) (h₁ : i.1 ≠ (10 : Fin 23))
    {m m' : (spec state middle final).Type i.1}
    (h : ((component state middle final).parts i m).nonOracle =
      ((component state middle final).parts i m').nonOracle) : m = m' := by
  let sh := messageShape state middle final i
  have ht : sh.nTrees = 0 := by
    simp [sh, messageShape, h₀, h₁, MessageShape.plain]
  exact sh.eq_of_nonOracle ht h

def query₀ (ch : Chs (fun _ : PUnit => spec state middle final) term) :
    AdaptiveSwitchProtocol.Query state.O.n :=
  let c : (spec state middle final).ChallengeIdx := ⟨11, by simp [spec]⟩
  have h : (spec state middle final).Challenge c =
      AdaptiveSwitchProtocol.Query state.O.n := rfl
  h ▸ ch.at (.here PUnit.unit) c

def query₁ (ch : Chs (fun _ : PUnit => spec state middle final) term) :
    AdaptiveSwitchProtocol.Query middle.n :=
  let c : (spec state middle final).ChallengeIdx := ⟨22, by simp [spec]⟩
  have h : (spec state middle final).Challenge c =
      AdaptiveSwitchProtocol.Query middle.n := rfl
  h ▸ ch.at (.here PUnit.unit) c

theorem query₀_of_full (f : FullTr (fun _ : PUnit => spec state middle final) term) :
    query₀ state middle final f.challenges =
      SwitchFlatProtocol.query₀ state middle final (f (.here PUnit.unit)) := by
  rfl

theorem query₁_of_full (f : FullTr (fun _ : PUnit => spec state middle final) term) :
    query₁ state middle final f.challenges =
      SwitchFlatProtocol.query₁ state middle final (f (.here PUnit.unit)) := by
  rfl

def pos₀ (j : Fin state.O.n) :
    CausalPos (t := term) (comp := fun _ => component state middle final) :=
  ⟨.here PUnit.unit, ⟨⟨0, by simp [spec]⟩,
    ⟨0, by change 0 < 1; decide⟩, j⟩⟩

def pos₁ (j : Fin middle.n) :
    CausalPos (t := term) (comp := fun _ => component state middle final) :=
  ⟨.here PUnit.unit, ⟨⟨10, by simp [spec]⟩,
    ⟨0, by change 0 < 1; decide⟩, j⟩⟩

def queryPos (ch : Chs (fun _ : PUnit => spec state middle final) term) :
    List (CausalPos (t := term) (comp := fun _ => component state middle final)) :=
  ((query₀ state middle final ch).val.sort (· ≤ ·)).map (pos₀ state middle final) ++
    ((query₁ state middle final ch).val.sort (· ≤ ·)).map (pos₁ state middle final)

theorem mem_pos₀ (ch : Chs (fun _ : PUnit => spec state middle final) term)
    (j : Fin state.O.n) (hj : j ∈ (query₀ state middle final ch).val) :
    pos₀ state middle final j ∈ queryPos state middle final ch := by
  apply List.mem_append.mpr
  left
  exact List.mem_map.mpr ⟨j, by simpa using hj, rfl⟩

theorem mem_pos₁ (ch : Chs (fun _ : PUnit => spec state middle final) term)
    (j : Fin middle.n) (hj : j ∈ (query₁ state middle final ch).val) :
    pos₁ state middle final j ∈ queryPos state middle final ch := by
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr ⟨j, by simpa using hj, rfl⟩

theorem queryPos_length (ch : Chs (fun _ : PUnit => spec state middle final) term) :
    (queryPos state middle final ch).length =
      min 178 state.O.n + min 178 middle.n := by
  simp [queryPos, Finset.length_sort,
    (query₀ state middle final ch).property,
    (query₁ state middle final ch).property]

theorem queryPos_nodup (ch : Chs (fun _ : PUnit => spec state middle final) term) :
    (queryPos state middle final ch).Nodup := by
  unfold queryPos
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.Nodup.map_on
    · intro a _ b _ h
      cases h
      rfl
    · exact Finset.sort_nodup _ _
  · apply List.Nodup.map_on
    · intro a _ b _ h
      cases h
      rfl
    · exact Finset.sort_nodup _ _
  · intro a ha b hb heq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
    have hidx : (0 : Fin 23) = 10 := congrArg (fun x => x.pos.msg.1) heq
    cases hidx

noncomputable def verifier (f : FullTr (fun _ : PUnit => spec state middle final) term) : Bool :=
  decide (terminalCheck state middle final (f (.here PUnit.unit)))

/-- Equality of all challenge values, plain prover messages and opened tree
leaves determines the verifier's two sparse tables and all other rounds. -/
theorem sparse_eq_of_views
    {f f' : FullTr (fun _ : PUnit => spec state middle final) term}
    (hc : ∀ c : ChIdx (fun _ : PUnit => spec state middle final) term,
      f.challenges c = f'.challenges c)
    (hn : ∀ (p : term.Leaf) (i : (spec state middle final).MessageIdx),
      ((component state middle final).parts i (f p i.1)).nonOracle =
        ((component state middle final).parts i (f' p i.1)).nonOracle)
    (hl : ∀ q ∈ queryPos state middle final f.challenges,
      ((component state middle final).parts q.pos.msg (f q.leaf q.pos.msg.1)).leaves
          q.pos.tree q.pos.leaf =
        ((component state middle final).parts q.pos.msg (f' q.leaf q.pos.msg.1)).leaves
          q.pos.tree q.pos.leaf) :
    sparseTranscript state middle final (f (.here PUnit.unit)) =
      sparseTranscript state middle final (f' (.here PUnit.unit)) := by
  let tr := f (.here PUnit.unit)
  let tr' := f' (.here PUnit.unit)
  have hq₀ : SwitchFlatProtocol.query₀ state middle final tr =
      SwitchFlatProtocol.query₀ state middle final tr' := by
    have h := hc ⟨.here PUnit.unit, ⟨11, by simp [spec]⟩⟩
    change SwitchFlatProtocol.query₀ state middle final tr =
      SwitchFlatProtocol.query₀ state middle final tr' at h
    exact h
  have hq₁ : SwitchFlatProtocol.query₁ state middle final tr =
      SwitchFlatProtocol.query₁ state middle final tr' := by
    have h := hc ⟨.here PUnit.unit, ⟨22, by simp [spec]⟩⟩
    change SwitchFlatProtocol.query₁ state middle final tr =
      SwitchFlatProtocol.query₁ state middle final tr' at h
    exact h
  have hcol₀ (j : Fin state.O.n)
      (hj : j ∈ (SwitchFlatProtocol.query₀ state middle final tr).val) :
      parent₀ state middle final tr j = parent₀ state middle final tr' j := by
    have h := hl (pos₀ state middle final j)
      (mem_pos₀ state middle final f.challenges j (by
        rw [query₀_of_full state middle final f]; exact hj))
    dsimp [pos₀, component, messageShape, SwitchSPIOP.columnShape,
      MessageShape.trees, parent₀, SwitchFlatProtocol.read] at h ⊢
    exact h
  have hcol₁ (j : Fin middle.n)
      (hj : j ∈ (SwitchFlatProtocol.query₁ state middle final tr).val) :
      parent₁ state middle final tr j = parent₁ state middle final tr' j := by
    have h := hl (pos₁ state middle final j)
      (mem_pos₁ state middle final f.challenges j (by
        rw [query₁_of_full state middle final f]; exact hj))
    dsimp [pos₁, component, messageShape, SwitchSPIOP.columnShape,
      MessageShape.trees, parent₁, SwitchFlatProtocol.read] at h ⊢
    exact h
  have hother (i : Fin 23) (h₀ : i ≠ 0) (h₁ : i ≠ 10) : tr i = tr' i := by
    by_cases hv : (spec state middle final).dir i = .V_to_P
    · exact hc ⟨.here PUnit.unit, ⟨i, hv⟩⟩
    · have hp : (spec state middle final).dir i = .P_to_V := by
        cases hd : (spec state middle final).dir i <;> simp_all
      exact plain_message_eq state middle final h₀ h₁
        (hn (.here PUnit.unit) ⟨i, hp⟩)
  dsimp only [tr, tr'] at hq₀ hq₁ hcol₀ hcol₁
  funext i
  by_cases h₀ : i = (0 : Fin 23)
  · subst i
    funext j row
    by_cases hj : j ∈ (SwitchFlatProtocol.query₀ state middle final tr).val
    · simp [sparseTranscript, hq₀, hj, hcol₀ j hj]
    · have hj' : j ∉ (SwitchFlatProtocol.query₀ state middle final tr').val := by
        rw [← hq₀]
        exact hj
      dsimp only [tr, tr'] at hj hj'
      simp [sparseTranscript, hj, hj']
  by_cases h₁ : i = (10 : Fin 23)
  · subst i
    funext j row
    by_cases hj : j ∈ (SwitchFlatProtocol.query₁ state middle final tr).val
    · simp [sparseTranscript, hq₁, hj, hcol₁ j hj]
    · have hj' : j ∉ (SwitchFlatProtocol.query₁ state middle final tr').val := by
        rw [← hq₁]
        exact hj
      dsimp only [tr, tr'] at hj hj'
      simp [sparseTranscript, hj, hj']
  · simpa only [sparseTranscript, dif_neg h₀, dif_neg h₁] using hother i h₀ h₁

theorem verifier_reads
    {f f' : FullTr (fun _ : PUnit => spec state middle final) term}
    (hc : ∀ c : ChIdx (fun _ : PUnit => spec state middle final) term,
      f.challenges c = f'.challenges c)
    (hn : ∀ (p : term.Leaf) (i : (spec state middle final).MessageIdx),
      ((component state middle final).parts i (f p i.1)).nonOracle =
        ((component state middle final).parts i (f' p i.1)).nonOracle)
    (hl : ∀ q ∈ queryPos state middle final f.challenges,
      ((component state middle final).parts q.pos.msg (f q.leaf q.pos.msg.1)).leaves
          q.pos.tree q.pos.leaf =
        ((component state middle final).parts q.pos.msg (f' q.leaf q.pos.msg.1)).leaves
          q.pos.tree q.pos.leaf) :
    verifier state middle final f = verifier state middle final f' := by
  exact congrArg (fun tr => decide (checkSparse state middle final tr))
    (sparse_eq_of_views state middle final hc hn hl)

noncomputable def model :
    SPIOP (fun _ : PUnit => spec state middle final) term PUnit where
  comp := fun _ => component state middle final
  V := fun _ f => verifier state middle final f
  pos := queryPos state middle final
  pos_nodup := queryPos_nodup state middle final
  reads := by
    intro _ f f' hc hn hl
    exact verifier_reads state middle final hc hn hl

end GordieHowe.Folding.SwitchFlatSPIOP
