-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchTerminalKnowledge

@[expose] public section

/-!
# Two switches on one flat shared-tree schedule

Round 0 commits the initial parent columns. Rounds 1--9 are the first
batch and four sumcheck challenges. Round 10 commits the intermediate
child columns exactly once; round 11 samples the first parent queries.
Rounds 12--20 are the second batch and four sumcheck challenges over that
same round-10 child. Round 21 discloses the final small child; round 22
samples the intermediate-parent queries. Thus neither an intermediate
recommitment nor a final child root appears in the transcript.
-/

namespace GordieHowe.Folding.SwitchFlatProtocol

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchTerminalProtocol

variable {K : Type} [Field K]
  (state : State K)
  (middle : Shape K state.O.code.k)
  (final : Shape K middle.code.k)

/-- The two tree-bearing messages have public leaf counts `N₀` and `N₁`.
Both query types enforce the deployed number of distinct positions. -/
def spec : ProtocolSpec 23 where
  dir i := match i.val with
    | 1 | 3 | 5 | 7 | 9 | 11 | 12 | 14 | 16 | 18 | 20 | 22 => .V_to_P
    | _ => .P_to_V
  «Type» i := match i.val with
    | 0 => ParentColumns state
    | 1 => Fin state.num → K
    | 2 | 4 | 6 | 8 => K × K
    | 3 | 5 | 7 | 9 => K
    | 10 => Fin middle.n → Fin 16 → K
    | 11 => AdaptiveSwitchProtocol.Query state.O.n
    | 12 => Fin (min 178 state.O.n + 1) → K
    | 13 | 15 | 17 | 19 => K × K
    | 14 | 16 | 18 | 20 => K
    | 21 => SwitchLink.Message K final.code.k 16
    | 22 => AdaptiveSwitchProtocol.Query middle.n
    | _ => PUnit

@[instance_reducible] def typeFintype [Fintype K] :
    (i : Fin 23) → Fintype ((spec state middle final).Type i) := by
  intro i
  refine Fin.cases (show Fintype (ParentColumns state) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (Fin state.num → K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (Fin middle.n → Fin 16 → K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (AdaptiveSwitchProtocol.Query state.O.n) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (Fin (min 178 state.O.n + 1) → K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Fintype (SwitchLink.Message K final.code.k 16) from inferInstance) (fun i => ?_) i
  exact Fin.cases (show Fintype (AdaptiveSwitchProtocol.Query middle.n) from inferInstance)
    (fun i => i.elim0) i

instance [Fintype K] (i : (spec state middle final).ChallengeIdx) :
    Fintype ((spec state middle final).Challenge i) :=
  typeFintype state middle final i.1

theorem typeNonempty :
    (i : Fin 23) → Nonempty ((spec state middle final).Type i) := by
  intro i
  refine Fin.cases (show Nonempty (ParentColumns state) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (Fin state.num → K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (Fin middle.n → Fin 16 → K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (SwitchTerminalProtocol.queryNonempty state.O.n) (fun i => ?_) i
  refine Fin.cases (show Nonempty (Fin (min 178 state.O.n + 1) → K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (K × K) from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty K from inferInstance) (fun i => ?_) i
  refine Fin.cases (show Nonempty (SwitchLink.Message K final.code.k 16) from inferInstance) (fun i => ?_) i
  exact Fin.cases (SwitchTerminalProtocol.queryNonempty middle.n) (fun i => i.elim0) i

instance (i : (spec state middle final).ChallengeIdx) :
    Nonempty ((spec state middle final).Challenge i) :=
  typeNonempty state middle final i.1

noncomputable instance (i : (spec state middle final).ChallengeIdx) :
    DecidableEq ((spec state middle final).Challenge i) := Classical.decEq _

/-- First parent columns and their sampled positions. -/
def read (tr : (spec state middle final).Transcript (Fin.last 23)) (i : Fin 23) :
    (spec state middle final).Type i := tr i

def parent₀ (tr : (spec state middle final).Transcript (Fin.last 23)) :
    ParentColumns state := read state middle final tr 0

def parent₁ (tr : (spec state middle final).Transcript (Fin.last 23)) :
    Fin middle.n → Fin 16 → K := read state middle final tr 10

def query₀ (tr : (spec state middle final).Transcript (Fin.last 23)) :
    AdaptiveSwitchProtocol.Query state.O.n := read state middle final tr 11

def query₁ (tr : (spec state middle final).Transcript (Fin.last 23)) :
    AdaptiveSwitchProtocol.Query middle.n := read state middle final tr 22

theorem query₀_card (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (query₀ state middle final tr).val.card = min 178 state.O.n :=
  (query₀ state middle final tr).property

theorem query₁_card (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (query₁ state middle final tr).val.card = min 178 middle.n :=
  (query₁ state middle final tr).property

/-- The intermediate oracle is constructed from the exact round-10 tree.
There is no second parent-root field for the terminal switch. -/
def middleOracle (tr : (spec state middle final).Transcript (Fin.last 23)) : Oracle K where
  n := middle.n
  code := middle.code
  nodes := middle.nodes
  distinct := middle.distinct
  table := fun i j => (parent₁ state middle final tr) j i

def initialOracle (tr : (spec state middle final).Transcript (Fin.last 23)) : Oracle K :=
  { state.O with table := fun i j => (parent₀ state middle final tr) j i }

/-- The first ideal step's child is definitionally the middle tree of this
same flat transcript. -/
noncomputable def firstStep (tr : (spec state middle final).Transcript (Fin.last 23)) :
    Step { state with O := initialOracle state middle final tr } where
  weights := read state middle final tr 1
  roundMsg := Fin.cases (read state middle final tr 2)
    (fun i => Fin.cases (read state middle final tr 4)
      (fun i => Fin.cases (read state middle final tr 6)
        (fun i => Fin.cases (read state middle final tr 8) (fun i => i.elim0) i) i) i)
  point := Fin.cases (read state middle final tr 3)
    (fun i => Fin.cases (read state middle final tr 5)
      (fun i => Fin.cases (read state middle final tr 7)
        (fun i => Fin.cases (read state middle final tr 9) (fun i => i.elim0) i) i) i)
  child := middleOracle state middle final tr
  place := middle.place
  queries := (query₀ state middle final tr).val

theorem firstStep_child_shared (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (firstStep state middle final tr).child = middleOracle state middle final tr := rfl

/-- The second switch uses the very same round-10 tree as its parent.
Its fixed weight vector is cast along the first query's certified cardinality;
no type or tree depends on a private prover-chosen child shape. -/
noncomputable def secondStep (tr : (spec state middle final).Transcript (Fin.last 23)) :
    Step (firstStep state middle final tr).out := by
  let S₀ := firstStep state middle final tr
  let M := read state middle final tr 21
  have hnum : S₀.out.num = min 178 state.O.n + 1 :=
    congrArg (· + 1) (query₀_card state middle final tr)
  exact {
    weights := fun j => (read state middle final tr 12) (Fin.cast hnum j)
    roundMsg := Fin.cases (read state middle final tr 13)
      (fun i => Fin.cases (read state middle final tr 15)
        (fun i => Fin.cases (read state middle final tr 17)
          (fun i => Fin.cases (read state middle final tr 19) (fun i => i.elim0) i) i) i)
    point := Fin.cases (read state middle final tr 14)
      (fun i => Fin.cases (read state middle final tr 16)
        (fun i => Fin.cases (read state middle final tr 18)
          (fun i => Fin.cases (read state middle final tr 20) (fun i => i.elim0) i) i) i)
    child := {
      n := final.n
      code := final.code
      nodes := final.nodes
      distinct := final.distinct
      table := fun i j =>
        (LigeroInterpolation.interpolate final.nodes (fun q => M q i)).eval (final.code.D j) }
    place := final.place
    queries := (query₁ state middle final tr).val }

theorem secondStep_parent_shared (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (firstStep state middle final tr).out.O = middleOracle state middle final tr := rfl

/-- The verifier's algebraic computation substitutes zero at unqueried
columns. Its two synthetic tables use only the two challenged subsets;
the actual roots still authenticate the opened leaves. -/
def sparseTranscript (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (spec state middle final).Transcript (Fin.last 23) := by
  intro i
  by_cases h₀ : i = (0 : Fin 23)
  · subst i
    exact fun j row => if j ∈ (query₀ state middle final tr).val
      then (parent₀ state middle final tr) j row else 0
  by_cases h₁ : i = (10 : Fin 23)
  · subst i
    exact fun j row => if j ∈ (query₁ state middle final tr).val
      then (parent₁ state middle final tr) j row else 0
  exact tr i

theorem sparse_parent₀_on_query (tr : (spec state middle final).Transcript (Fin.last 23))
    (j : Fin state.O.n) (hj : j ∈ (query₀ state middle final tr).val) :
    (parent₀ state middle final (sparseTranscript state middle final tr)) j =
      (parent₀ state middle final tr) j := by
  simp [sparseTranscript, parent₀, read, hj]

theorem sparse_parent₁_on_query (tr : (spec state middle final).Transcript (Fin.last 23))
    (j : Fin middle.n) (hj : j ∈ (query₁ state middle final tr).val) :
    (parent₁ state middle final (sparseTranscript state middle final tr)) j =
      (parent₁ state middle final tr) j := by
  simp [sparseTranscript, parent₁, read, hj]

/-- The algebraic predicate on a transcript whose two parent tables have
already been restricted to queried columns. -/
def checkSparse (tr : (spec state middle final).Transcript (Fin.last 23)) : Prop :=
  let S₁ := secondStep state middle final tr
  let M := read state middle final tr 21
  ∀ j, (S₁.out.claim j).Holds M

/-- The flat terminal algebraic verifier checks all claims on the disclosed
small child after substituting only authenticated queried columns into the
two parent tables. -/
def terminalCheck (tr : (spec state middle final).Transcript (Fin.last 23)) : Prop :=
  checkSparse state middle final (sparseTranscript state middle final tr)

/-- If the flat terminal check accepts, the disclosed child is a valid
encoded oracle satisfying the second switch's outgoing claims. -/
theorem valid_final_of_check (tr : (spec state middle final).Transcript (Fin.last 23))
    (h : terminalCheck state middle final tr) :
    (secondStep state middle final (sparseTranscript state middle final tr)).out.Valid := by
  let sparse := sparseTranscript state middle final tr
  let S₁ := secondStep state middle final sparse
  let M := read state middle final sparse 21
  apply valid_of_base S₁.out M
  constructor
  · intro i j
    rfl
  · exact h

end GordieHowe.Folding.SwitchFlatProtocol
