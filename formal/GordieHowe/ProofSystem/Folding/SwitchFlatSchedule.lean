-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatKnowledge
public import GordieHowe.ProofSystem.Folding.SwitchSPIOP

@[expose] public section

/-!
# Publicly pinned flat schedule at arbitrary fixed depth

The initial root appears at round zero. Each of the `d` switches then has
eleven rounds: a batch challenge, four alternating sumcheck messages and
scalar challenges, a child table commitment (or a final full disclosure),
and an exact-cardinality query challenge. The child table at a switch is
the single parent table of the next switch, with no second root message.

The dependent shape chain fixes every code, leaf count, node list, and
placement before any verifier challenge is drawn.
-/

namespace GordieHowe.Folding.SwitchFlatSchedule

open GordieHowe.IOP
open GordieHowe.SPBCS
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchTerminalProtocol

variable {K : Type} [Field K]

/-- A public sequence of child shapes. Each placement is typed against its
actual parent message dimension. -/
inductive ShapeChain (K : Type) [Field K] : ℕ → ℕ → Type where
  | nil {k} : ShapeChain K k 0
  | cons {k d} (head : Shape K k) (tail : ShapeChain K head.code.k d) :
      ShapeChain K k (d + 1)

namespace ShapeChain

def finalK {k d : ℕ} : ShapeChain K k d → ℕ
  | .nil => k
  | .cons _ tail => tail.finalK

def nodeN {k d : ℕ} (initialN : ℕ) : (sh : ShapeChain K k d) →
    Fin (d + 1) → ℕ
  | .nil => fun _ => initialN
  | .cons head tail => Fin.cases initialN (nodeN head.n tail)

def nodeK {k d : ℕ} : (sh : ShapeChain K k d) →
    Fin (d + 1) → ℕ
  | .nil => fun _ => k
  | .cons _ tail => Fin.cases k (nodeK tail)

theorem nodeN_zero {k d : ℕ} (initialN : ℕ) (sh : ShapeChain K k d) :
    sh.nodeN initialN 0 = initialN := by
  cases sh <;> rfl

theorem nodeK_zero {k d : ℕ} (sh : ShapeChain K k d) :
    sh.nodeK 0 = k := by
  cases sh <;> rfl

def childShape {k d : ℕ} : (sh : ShapeChain K k d) →
    (s : Fin d) → Shape K (sh.nodeK s.castSucc)
  | .nil, s => s.elim0
  | .cons head tail, s =>
      Fin.cases head (fun j => childShape tail j) s

theorem childShape_n {k d : ℕ} (initialN : ℕ)
    (sh : ShapeChain K k d) (s : Fin d) :
    (sh.childShape s).n = sh.nodeN initialN s.succ := by
  induction sh generalizing initialN with
  | nil => exact s.elim0
  | cons head tail ih =>
    cases s using Fin.cases with
    | zero => convert (nodeN_zero head.n tail).symm using 1 <;> rfl
    | succ j => convert ih head.n j using 1 <;> rfl

theorem childShape_k {k d : ℕ} (sh : ShapeChain K k d) (s : Fin d) :
    (sh.childShape s).code.k = sh.nodeK s.succ := by
  induction sh with
  | nil => exact s.elim0
  | cons head tail ih =>
    cases s using Fin.cases with
    | zero => convert (nodeK_zero tail).symm using 1 <;> rfl
    | succ j => convert ih j using 1 <;> rfl

theorem last_child_k {k d : ℕ} (sh : ShapeChain K k d)
    (s : Fin d) (hlast : s.val + 1 = d) :
    (sh.childShape s).code.k = sh.finalK := by
  induction sh with
  | nil => exact s.elim0
  | cons head tail ih =>
    cases s using Fin.cases with
    | zero =>
      cases tail with
      | nil => rfl
      | cons h t =>
        simp at hlast
    | succ j =>
      simp only [Fin.val_succ] at hlast
      convert ih j (by omega) using 1 <;> rfl

end ShapeChain

variable (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

/-- The number of claims entering a stage is fixed by the previous stage's
query cardinality. In particular, stage one uses `min 178 N₀ + 1`. -/
def claimCount (s : Fin d) : ℕ :=
  if s.val = 0 then state.num
  else min 178 (sh.nodeN state.O.n ⟨s.val - 1, by omega⟩) + 1

theorem claimCount_first (h : 0 < d) :
    claimCount state d sh ⟨0, h⟩ = state.num := by
  simp [claimCount]

theorem claimCount_next (s : Fin d) (h : s.val + 1 < d) :
    claimCount state d sh ⟨s.val + 1, h⟩ =
      min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩) + 1 := by
  simp [claimCount]

def stageOf (i : Fin (11 * d + 1)) : ℕ := (i.val - 1) / 11
def slotOf (i : Fin (11 * d + 1)) : ℕ := (i.val - 1) % 11

theorem stageOf_lt (i : Fin (11 * d + 1)) (hi : i.val ≠ 0) :
    stageOf d i < d := by
  unfold stageOf
  have hbound := i.isLt
  omega

def spec : ProtocolSpec (11 * d + 1) where
  dir i :=
    if i.val = 0 then .P_to_V
    else if slotOf d i = 0 ∨ slotOf d i = 2 ∨ slotOf d i = 4 ∨
        slotOf d i = 6 ∨ slotOf d i = 8 ∨ slotOf d i = 10 then .V_to_P
    else .P_to_V
  «Type» i :=
    if hroot : i.val = 0 then ParentColumns state
    else if hs : stageOf d i < d then
      let s : Fin d := ⟨stageOf d i, hs⟩
      match slotOf d i with
      | 0 => Fin (claimCount state d sh s) → K
      | 1 | 3 | 5 | 7 => K × K
      | 2 | 4 | 6 | 8 => K
      | 9 =>
        if s.val + 1 = d then SwitchLink.Message K sh.finalK 16
        else Fin (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) → Fin 16 → K
      | 10 => AdaptiveSwitchProtocol.Query (sh.nodeN state.O.n ⟨s.val, by omega⟩)
      | _ => PUnit
    else PUnit

/-- The first message of every stage is its batch challenge. -/
theorem batch_round (s : Fin d) :
    slotOf d ⟨11 * s.val + 1, by omega⟩ = 0 := by
  simp [slotOf]

/-- The final round of every stage is a query challenge over that stage's
parent table. -/
theorem query_round (s : Fin d) :
    slotOf d ⟨11 * s.val + 11, by omega⟩ = 10 := by
  simp [slotOf]

theorem query_stage (s : Fin d) :
    stageOf d ⟨11 * s.val + 11, by omega⟩ = s.val := by
  simp [stageOf]
  omega

theorem query_dir (s : Fin d) :
    (spec state d sh).dir ⟨11 * s.val + 11, by omega⟩ = .V_to_P := by
  simp [spec, slotOf]

theorem query_type (s : Fin d) :
    (spec state d sh).Type ⟨11 * s.val + 11, by omega⟩ =
      AdaptiveSwitchProtocol.Query (sh.nodeN state.O.n ⟨s.val, by omega⟩) := by
  simp [spec, query_stage, query_round]

abbrev term := SPTerm.leaf PUnit.unit

/-- The sampled subset at each stage is extracted from the typed challenge
stream and contains exactly `min 178 N` distinct addresses. -/
def queryVal (ch : Chs (fun _ : PUnit => spec state d sh) term)
    (s : Fin d) : AdaptiveSwitchProtocol.Query
      (sh.nodeN state.O.n ⟨s.val, by omega⟩) :=
  let c : (spec state d sh).ChallengeIdx :=
    ⟨⟨11 * s.val + 11, by omega⟩, query_dir state d sh s⟩
  (query_type state d sh s) ▸ ch.at (.here PUnit.unit) c

theorem queryVal_card (ch : Chs (fun _ : PUnit => spec state d sh) term)
    (s : Fin d) :
    (queryVal state d sh ch s).val.card =
      min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩) :=
  (queryVal state d sh ch s).property

/-- A stage tag makes addresses from different committed parent trees
disjoint, even when their numeric column indices coincide. -/
abbrev Address := Σ s : Fin d,
  Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩)

noncomputable def querySet (ch : Chs (fun _ : PUnit => spec state d sh) term) :
    Finset (Address state d sh) := by
  classical
  exact Finset.univ.sigma (fun s : Fin d => (queryVal state d sh ch s).val)

theorem querySet_card (ch : Chs (fun _ : PUnit => spec state d sh) term) :
    (querySet state d sh ch).card =
      ∑ s : Fin d, min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩) := by
  classical
  simp [querySet, Finset.card_sigma, queryVal_card]

/-- A parent table has exactly one message address in the flat stream.
For stage zero it is the initial root; for later stages it is the child
tree slot of the previous stage. -/
def parentRound (s : Fin d) : Fin (11 * d + 1) :=
  ⟨if s.val = 0 then 0 else 11 * s.val - 1, by split_ifs <;> omega⟩

theorem parentRound_zero (h : 0 < d) :
    parentRound d ⟨0, h⟩ = 0 := by
  rfl

theorem parentRound_next (s : Fin d) (h : s.val + 1 < d) :
    parentRound d ⟨s.val + 1, h⟩ =
      ⟨11 * s.val + 10, by omega⟩ := by
  apply Fin.ext
  simp [parentRound]
  omega

theorem parentRound_injective : Function.Injective (parentRound d) := by
  intro a b hab
  apply Fin.ext
  have hv := congrArg Fin.val hab
  simp only [parentRound, Fin.val_mk] at hv
  split_ifs at hv with ha hb <;> omega

theorem parent_slot (s : Fin d) (hs : s.val ≠ 0) :
    slotOf d (parentRound d s) = 9 := by
  simp [slotOf, parentRound, hs]
  omega

theorem parent_stage (s : Fin d) (hs : s.val ≠ 0) :
    stageOf d (parentRound d s) = s.val - 1 := by
  simp [stageOf, parentRound, hs]
  omega

theorem parent_dir (s : Fin d) :
    (spec state d sh).dir (parentRound d s) = .P_to_V := by
  by_cases hz : s.val = 0
  · simp [spec, parentRound, hz]
  · have hslot := parent_slot d s hz
    have hnonzero : (parentRound d s).val ≠ 0 := by
      simp [parentRound, hz]
      omega
    simp only [spec, hnonzero, hslot, ↓reduceIte]
    decide

def parentMessage (s : Fin d) : (spec state d sh).MessageIdx :=
  ⟨parentRound d s, parent_dir state d sh s⟩

theorem parentMessage_injective :
    Function.Injective (parentMessage state d sh) := by
  intro a b h
  apply parentRound_injective d
  exact congrArg Subtype.val h

theorem parentMessage_next (s : Fin d) (h : s.val + 1 < d) :
    (parentMessage state d sh ⟨s.val + 1, h⟩).1 =
      ⟨11 * s.val + 10, by omega⟩ :=
  parentRound_next d s h

/-- The generic compiler has one tree at round zero and one at each
nonterminal stage's child slot. Other prover messages are plain. -/
def messageShape (i : (spec state d sh).MessageIdx) :
    MessageShape ((spec state d sh).Type i.1) :=
  if hroot : i.1.val = 0 then
    let htype : (spec state d sh).Type i.1 = ParentColumns state := by
      have hzero : i.1 = 0 := Fin.ext hroot
      simp [spec, hzero]
    let e : (spec state d sh).Type i.1 ≃ SwitchSPIOP.Table K state.O.n :=
      Equiv.cast htype
    { NonOracle := Unit
      nTrees := 1
      nLeaves := fun _ => state.O.n
      Leaf := fun _ => SwitchSPIOP.Column K
      leafDefault := fun _ _ => 0
      parts := e.trans (SwitchSPIOP.columnShape (K := K) (N := state.O.n)).parts }
  else if hs : stageOf d i.1 < d then
    let s : Fin d := ⟨stageOf d i.1, hs⟩
    if hslot : slotOf d i.1 = 9 then
      if hinner : s.val + 1 ≠ d then
        let htype : (spec state d sh).Type i.1 =
            SwitchSPIOP.Table K (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) := by
          have hnonzero : i.1 ≠ 0 := by
            intro h
            exact hroot (congrArg Fin.val h)
          simp [spec, hnonzero, hs, hslot, hinner, s]
        let e : (spec state d sh).Type i.1 ≃
            SwitchSPIOP.Table K (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) :=
          Equiv.cast htype
        { NonOracle := Unit
          nTrees := 1
          nLeaves := fun _ => sh.nodeN state.O.n ⟨s.val + 1, by omega⟩
          Leaf := fun _ => SwitchSPIOP.Column K
          leafDefault := fun _ _ => 0
          parts := e.trans (SwitchSPIOP.columnShape (K := K)
            (N := sh.nodeN state.O.n ⟨s.val + 1, by omega⟩)).parts }
      else MessageShape.plain _
    else MessageShape.plain _
  else MessageShape.plain _

def component : CompIOP (spec state d sh) :=
  CompIOP.ofShape (messageShape state d sh)

theorem parent_has_one_tree (s : Fin d) :
    (component state d sh).nTrees (parentMessage state d sh s) = 1 := by
  by_cases hz : s.val = 0
  · simp [component, CompIOP.ofShape, messageShape, parentMessage, parentRound, hz]
  · have hstage : stageOf d (parentRound d s) < d := by
      rw [parent_stage d s hz]
      omega
    have hslot := parent_slot d s hz
    have hinner : (stageOf d (parentRound d s)) + 1 ≠ d := by
      rw [parent_stage d s hz]
      omega
    have hnonzero : (parentRound d s).val ≠ 0 := by
      simp [parentRound, hz]
      omega
    simp [component, CompIOP.ofShape, messageShape, parentMessage,
      hnonzero, hstage, hslot, hinner]

private theorem nLeaves_eq_of_shape_eq {α : Type}
    (S T : MessageShape α) (h : S = T) (n : ℕ)
    (hn : ∀ t : Fin T.nTrees, T.nLeaves t = n)
    (t : Fin S.nTrees) : S.nLeaves t = n := by
  cases h
  exact hn t

private theorem leafType_eq_of_shape_eq {α β : Type}
    (S T : MessageShape α) (h : S = T)
    (ht : ∀ t : Fin T.nTrees, T.Leaf t = β)
    (t : Fin S.nTrees) : S.Leaf t = β := by
  cases h
  exact ht t

theorem root_nLeaves (i : (spec state d sh).MessageIdx)
    (hroot : i.1.val = 0)
    (t : Fin ((component state d sh).nTrees i)) :
    (component state d sh).nLeaves i t = state.O.n := by
  have hshape : messageShape state d sh i =
      { NonOracle := Unit
        nTrees := 1
        nLeaves := fun _ => state.O.n
        Leaf := fun _ => SwitchSPIOP.Column K
        leafDefault := fun _ _ => 0
        parts := (Equiv.cast (by
          have hzero : i.1 = 0 := Fin.ext hroot
          simp [spec, hzero])).trans
          (SwitchSPIOP.columnShape (K := K) (N := state.O.n)).parts } := by
    unfold messageShape
    exact dif_pos hroot
  change (messageShape state d sh i).nLeaves t = state.O.n
  exact nLeaves_eq_of_shape_eq _ _ hshape state.O.n (fun _ => rfl) t

theorem root_leaf_type (i : (spec state d sh).MessageIdx)
    (hroot : i.1.val = 0)
    (t : Fin ((component state d sh).nTrees i)) :
    (component state d sh).Leaf i t = SwitchSPIOP.Column K := by
  have hshape : messageShape state d sh i =
      { NonOracle := Unit
        nTrees := 1
        nLeaves := fun _ => state.O.n
        Leaf := fun _ => SwitchSPIOP.Column K
        leafDefault := fun _ _ => 0
        parts := (Equiv.cast (by
          have hzero : i.1 = 0 := Fin.ext hroot
          simp [spec, hzero])).trans
          (SwitchSPIOP.columnShape (K := K) (N := state.O.n)).parts } := by
    unfold messageShape
    exact dif_pos hroot
  change (messageShape state d sh i).Leaf t = SwitchSPIOP.Column K
  exact leafType_eq_of_shape_eq _ _ hshape (fun _ => rfl) t

theorem inner_nLeaves (i : (spec state d sh).MessageIdx)
    (hnonzero : i.1.val ≠ 0)
    (hs : stageOf d i.1 < d)
    (hslot : slotOf d i.1 = 9)
    (hinner : stageOf d i.1 + 1 ≠ d)
    (t : Fin ((component state d sh).nTrees i)) :
    (component state d sh).nLeaves i t =
      sh.nodeN state.O.n ⟨stageOf d i.1 + 1, by omega⟩ := by
  let N := sh.nodeN state.O.n ⟨stageOf d i.1 + 1, by omega⟩
  have hshape : messageShape state d sh i =
      { NonOracle := Unit
        nTrees := 1
        nLeaves := fun _ => N
        Leaf := fun _ => SwitchSPIOP.Column K
        leafDefault := fun _ _ => 0
        parts := (Equiv.cast (by
          have hzero : i.1 ≠ 0 := by
            intro h
            exact hnonzero (congrArg Fin.val h)
          simp [spec, hzero, hs, hslot, hinner, N])).trans
          (SwitchSPIOP.columnShape (K := K) (N := N)).parts } := by
    unfold messageShape
    simp [hnonzero, hs, hslot, hinner, N]
  change (messageShape state d sh i).nLeaves t = N
  exact nLeaves_eq_of_shape_eq _ _ hshape N (fun _ => rfl) t

theorem inner_leaf_type (i : (spec state d sh).MessageIdx)
    (hnonzero : i.1.val ≠ 0)
    (hs : stageOf d i.1 < d)
    (hslot : slotOf d i.1 = 9)
    (hinner : stageOf d i.1 + 1 ≠ d)
    (t : Fin ((component state d sh).nTrees i)) :
    (component state d sh).Leaf i t = SwitchSPIOP.Column K := by
  let N := sh.nodeN state.O.n ⟨stageOf d i.1 + 1, by omega⟩
  have hshape : messageShape state d sh i =
      { NonOracle := Unit
        nTrees := 1
        nLeaves := fun _ => N
        Leaf := fun _ => SwitchSPIOP.Column K
        leafDefault := fun _ _ => 0
        parts := (Equiv.cast (by
          have hzero : i.1 ≠ 0 := by
            intro h
            exact hnonzero (congrArg Fin.val h)
          simp [spec, hzero, hs, hslot, hinner, N])).trans
          (SwitchSPIOP.columnShape (K := K) (N := N)).parts } := by
    unfold messageShape
    simp [hnonzero, hs, hslot, hinner, N]
  change (messageShape state d sh i).Leaf t = SwitchSPIOP.Column K
  exact leafType_eq_of_shape_eq _ _ hshape (fun _ => rfl) t

def parentTree (s : Fin d) :
    Fin ((component state d sh).nTrees (parentMessage state d sh s)) :=
  ⟨0, by rw [parent_has_one_tree]; decide⟩

theorem parent_leaf_count (s : Fin d) :
    (component state d sh).nLeaves (parentMessage state d sh s)
      (parentTree state d sh s) =
      sh.nodeN state.O.n ⟨s.val, by omega⟩ := by
  by_cases hz : s.val = 0
  · have hroot : (parentMessage state d sh s).1.val = 0 := by
      simp [parentMessage, parentRound, hz]
    rw [root_nLeaves state d sh _ hroot]
    have hs0 : (⟨s.val, by omega⟩ : Fin (d+1)) = 0 := Fin.ext hz
    rw [hs0, ShapeChain.nodeN_zero]
  · have hstage : stageOf d (parentRound d s) < d := by
      rw [parent_stage d s hz]
      omega
    have hslot := parent_slot d s hz
    have hinner : stageOf d (parentRound d s) + 1 ≠ d := by
      rw [parent_stage d s hz]
      omega
    have hnonzero : (parentRound d s).val ≠ 0 := by
      simp [parentRound, hz]
      omega
    rw [inner_nLeaves state d sh _ hnonzero hstage hslot hinner]
    congr 1
    apply Fin.ext
    change stageOf d (parentRound d s) + 1 = s.val
    have hp := parent_stage d s hz
    omega

theorem parent_leaf_type (s : Fin d) :
    (component state d sh).Leaf (parentMessage state d sh s)
      (parentTree state d sh s) = SwitchSPIOP.Column K := by
  by_cases hz : s.val = 0
  · have hroot : (parentMessage state d sh s).1.val = 0 := by
      simp [parentMessage, parentRound, hz]
    exact root_leaf_type state d sh _ hroot _
  · have hstage : stageOf d (parentRound d s) < d := by
      rw [parent_stage d s hz]
      omega
    have hslot := parent_slot d s hz
    have hinner : stageOf d (parentRound d s) + 1 ≠ d := by
      rw [parent_stage d s hz]
      omega
    have hnonzero : (parentRound d s).val ≠ 0 := by
      simp [parentRound, hz]
      omega
    exact inner_leaf_type state d sh _ hnonzero hstage hslot hinner _

/-- The authenticated Merkle position for one stage-tagged column. -/
def pos (a : Address state d sh) :
    CausalPos (t := term) (comp := fun _ => component state d sh) :=
  ⟨.here PUnit.unit,
    ⟨parentMessage state d sh a.1,
      parentTree state d sh a.1,
      Fin.cast (parent_leaf_count state d sh a.1).symm a.2⟩⟩

theorem pos_injective : Function.Injective (pos state d sh) := by
  intro a b h
  have hm : parentMessage state d sh a.1 = parentMessage state d sh b.1 :=
    congrArg (fun p : CausalPos (t := term)
      (comp := fun _ => component state d sh) => p.pos.msg) h
  have hs : a.1 = b.1 := parentMessage_injective state d sh hm
  cases a with
  | mk sa ja =>
    cases b with
    | mk sb jb =>
      cases hs
      have hval : ja.val = jb.val := by
        have hh := congrArg (fun p : CausalPos (t := term)
          (comp := fun _ => component state d sh) => p.pos.leaf.val) h
        exact hh
      have hj : ja = jb := Fin.ext hval
      cases hj
      rfl

/-- Query positions are the sorted tagged exact-size subsets, each mapped
to the one tree commitment that existed before its challenge. -/
noncomputable def queryPos (ch : Chs (fun _ : PUnit => spec state d sh) term) :
    List (CausalPos (t := term) (comp := fun _ => component state d sh)) :=
  (querySet state d sh ch).toList.map (pos state d sh)

theorem queryPos_nodup (ch : Chs (fun _ : PUnit => spec state d sh) term) :
    (queryPos state d sh ch).Nodup := by
  unfold queryPos
  apply List.Nodup.map_on
  · intro a _ b _ h
    exact pos_injective state d sh h
  · exact Finset.nodup_toList _

theorem queryPos_length (ch : Chs (fun _ : PUnit => spec state d sh) term) :
    (queryPos state d sh ch).length =
      ∑ s : Fin d, min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩) := by
  simp [queryPos, querySet_card]

theorem mem_queryPos (ch : Chs (fun _ : PUnit => spec state d sh) term)
    (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh ch s).val) :
    pos state d sh ⟨s, j⟩ ∈ queryPos state d sh ch := by
  unfold queryPos
  apply List.mem_map.mpr
  refine ⟨⟨s, j⟩, ?_, rfl⟩
  simp [querySet, hj]

end GordieHowe.Folding.SwitchFlatSchedule
