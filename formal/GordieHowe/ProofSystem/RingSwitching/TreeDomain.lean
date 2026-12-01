-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.PackingTree
public import GordieHowe.ProofSystem.RingSwitching.ClosedDomain
public import GordieHowe.ProofSystem.FieldProof.OpeningTranscript
public import GordieHowe.ProofSystem.FieldProof.Basic
public import GordieHowe.Headline

@[expose] public section

/-!
# The domain proof over any packing tree

A GordieHowe domain packs its values along a tree of subfields of its field `K` (`tree.h`) and
proves its predicate in three parts (`tree_zk.h`, header):

* **the masked reduction** of the batched relations and GKR, whose claims are affine forms on the tree's
  logical coordinates (`MaskedReduction` on `V`);
* **the tree** in processing order (`GordieHowe.RingSwitching.Tree`): every non-root node's stage, deepest first,
  each combining the claims that read its region (`route`) or every claim (`cons`) and measuring
  their combination. Every stage's subfield masks are prefix cells (`masks_prefix`);
* **an opening test** (`GordieHowe.FieldProof.OpeningTest`) on the committed cells, sound on the
  prefix condition; for example Ligero with the prefix-row test (`Ligero.MaskRow.Setup.toOpening`)
  on `[prefix | root children's words | root own]`.

`GordieHowe.RingSwitching.TreeFieldProof` bundles the three; `GordieHowe.RingSwitching.TreeFieldProof.proof` is the circuit proof (`GordieHowe.FieldProof`)
of a relation read from the cells (`GordieHowe.RingSwitching.TreeFieldProof.Relation`), whose commit-and-prove system reads the
extracted cells confined to the prefix condition (`GordieHowe.FieldProof.OpeningTest.confined`), so
the masks' condition holds on them.

**The headline**, for every tree, every masked reduction sound for `sat` at the tree's logical assignment,
and every opening test:

* **soundness** (`knowledge_soundness`): knowledge sound with error the masked reduction's, `1/|K|` per
  combination (`GordieHowe.RingSwitching.Tree.combinations`: every `cons` stage and every routed stage two or more
  claims touch), and the opening test's proof-phase errors (`cpError`); the commit error is charged
  by the protocol running the commit phase (`sum_commitError`);
* **completeness** (`completeness`) and **honest-verifier zero knowledge** (`hvzk`), from the masked
  reduction's honest prover, uniform masks per stage (`GordieHowe.RingSwitching.Tree.honestRun`) and
  the opening test's honest prover (`GordieHowe.FieldProof.OpeningTest.honestConfined`).
-/

namespace GordieHowe

open IOP IOP.ProtocolSpec PackingStage RelativePacking
open scoped NNReal

/-- **A domain over a packing tree** (`tree_zk.h`): the tree in processing order with its routing
(`path`, nested: each stage's words are its parent's coordinates), the masked reduction of the
batches and GKR on the tree's logical coordinates (`maskedReduction`, with the routing obligations
`routes`), and an opening test on the committed cells with `np` prefix cells (`cp`), with its
transcript data with their laws (`cpData`); every subfield-mask stage's cells are
prefix cells, so the prefix condition gives every stage's mask condition (`masks_prefix`). -/
structure RingSwitching.TreeFieldProof (K : Type) [Field K] [Fintype K] [DecidableEq K] (p : ℕ) [ExpChar K p]
    (ι : Type) [Fintype ι] (V Pub : Type) (nc : ℕ) where
  /-- The tree in processing order. -/
  path : Tree K p ι V nc
  /-- Each stage's words are its parent's coordinates. -/
  nested : path.Nested
  /-- The masked reduction of the batches and GKR. -/
  maskedReduction : FieldProof.MaskedReduction K ι Pub (ι → K) id V nc
  /-- At every routed stage the passing claims read no child coordinate. -/
  routes : path.Routes maskedReduction
  /-- The number of prefix cells. -/
  np : ℕ
  /-- The opening test on the committed cells. -/
  cp : FieldProof.OpeningTest K ι (path.close maskedReduction).products
    (path.close maskedReduction).Lin np
    (path.close maskedReduction).Context (path.close maskedReduction).rowsAt
  /-- The transcript data of the opening test with their laws. -/
  cpData : cp.Data
  /-- The prefix condition gives every stage's mask condition. -/
  masks_prefix : ∀ x, cp.PrefixIn x → path.MasksValid x

namespace RingSwitching.TreeFieldProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [ExpChar K p] {ι : Type}
  [Fintype ι] [DecidableEq ι] {V Pub Wit : Type} {nc : ℕ} (T : TreeFieldProof K p ι V Pub nc)
  {holds : Pub → Wit → Prop}

/-- **The closed domain of a tree domain** (`ClosedDomain`): the tree's closed reduction
(`Tree.close`), its opening test with its transcript data, and the masks' condition
(`Tree.MasksValid`), which the prefix condition gives (`masks_prefix`). -/
def toClosed : ClosedDomain K ι Pub (T.path.close T.maskedReduction) where
  np := T.np
  cp := T.cp
  cpData := T.cpData
  Cond := T.path.MasksValid
  cond_prefix := T.masks_prefix

/-- **The relation a tree domain proves**: its closed domain's (`ClosedDomain.Relation`): a
relation `sat` on the cells (the masked reduction's), the witness read from the cells (`readout`),
and `holds` on the read witness from `sat` on cells whose prefix lies in `S0`
(`readout_sound`). -/
abbrev Relation (holds : Pub → Wit → Prop) := T.toClosed.Relation holds

/-- **The circuit proof of a tree domain** (`FieldProof`): the closed domain's
(`ClosedDomain.proof` at `toClosed`): the masked row reduction of the tree (`Tree.close`: the
masked reduction, then the stages), then the opening test with its extracted cells confined to the
prefix condition; the relation on the cells is "every stage's mask condition implies `sat`", which
the confined cells reduce to `sat` (`masks_prefix`). -/
def proof (Rel : T.Relation holds) : FieldProof Pub Wit holds :=
  T.toClosed.proof Rel

/-- **The soundness of a tree domain's circuit proof**: the tree's masked row reduction sound for "every
stage's mask condition implies `sat`" with the run's errors (`Tree.soundClose`), and the opening
test sound by `Hc`, confined (`FieldProof.OpeningTest.Sound.soundConfined`). -/
noncomputable def sound (Rel : T.Relation holds) (Hc : T.cp.Sound)
    {ε : T.maskedReduction.spec.ChallengeIdx → ℝ≥0}
    (H : T.maskedReduction.Sound T.path.level.view Rel.sat ε) : (T.proof Rel).Sound :=
  T.toClosed.sound Rel Hc (T.path.soundClose H T.routes)

variable {Rel : T.Relation holds} (Hc : T.cp.Sound) {ε : T.maskedReduction.spec.ChallengeIdx → ℝ≥0}
  (H : T.maskedReduction.Sound T.path.level.view Rel.sat ε)

/-- **The masked-row-reduction errors**: the masked reduction's and `1/|K|` per combination
(`Tree.sum_runError`). -/
theorem sum_ipError :
    ∑ j, (T.sound Rel Hc H).ipε j = ∑ i, ε i + T.path.combinations / Fintype.card K :=
  T.path.sum_runError T.maskedReduction ε

/-- **The commit-and-prove error of a tree domain**: the sum of the opening test's proof-phase
errors under `Hc`. -/
noncomputable def cpError : ℝ≥0 :=
  Hc.errorSum

/-- **The commit-and-prove errors** sum to `cpError`. -/
theorem sum_cpError : ∑ j, (T.sound Rel Hc H).cpε j = T.cpError Hc :=
  rfl

/-- **The proof phase's errors sum to** the masked reduction's, `1/|K|` per combination and the
commit-and-prove error (`sum_ipError`, `sum_cpError`). -/
theorem sum_error :
    ∑ j, (T.sound Rel Hc H).error j =
      ∑ i, ε i + T.path.combinations / Fintype.card K + T.cpError Hc := by
  rw [FieldProof.Sound.sum_error, T.sum_ipError Hc H, T.sum_cpError Hc H]

/-- **The commit error**: the opening test's commit error at each of its commit challenges. -/
theorem sum_commitError :
    ∑ j, (T.sound Rel Hc H).cpεc j =
      Fintype.card T.cp.commitProve.commitRounds.ChallengeIdx * Hc.commitError := by
  change ∑ _j, Hc.commitError = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

variable (Rel) in
/-- **The relation a tree domain's proof phase is knowledge sound for**: the commit phase was bad
(`commitBad` of `sound`, a challenge event of the commit phase charged by the multi-circuit IOP's
soundness as `cpεc`), or `holds` on the witness the circuit proof reads (the relation of
`FieldProof.rbr_knowledge_soundness` at `proof`). -/
abbrev relation :
    Set (FieldProof.Shape.Statement Pub (T.proof Rel).toShape.Com (T.proof Rel).toShape.Rounds × Wit) :=
  (T.proof Rel).toShape.relation holds (T.sound Rel Hc H).commitBad

variable (ε) in
/-- **The knowledge error of a tree domain's proof phase**: the masked reduction's errors `Σ ε`, `1/|K|`
per combination of the tree (`Tree.combinations`) and the commit-and-prove error `cpError`. -/
noncomputable def knowledgeError : ℝ≥0 :=
  ∑ i, ε i + T.path.combinations / Fintype.card K + T.cpError Hc

/-- **Every round error of a tree domain's proof phase is at most `δ`** when the masked-row-reduction errors
`Σ ε + c/|K|` are and every charge of the opening test is: each masked-row-reduction round is one
term of `sum_ipError`, each opening round within the opening test's charges
(`FieldProof.OpeningTest.Sound.bounds`). -/
theorem error_le_of {δ : ℝ≥0} (hip : ∑ i, ε i + T.path.combinations / Fintype.card K ≤ δ)
    (hcp : ∀ c ∈ Hc.charges.maxList, c ≤ δ)
    (j : (T.proof Rel).spec.ChallengeIdx) : (T.sound Rel Hc H).error j ≤ δ :=
  (T.sound Rel Hc H).error_le
    (fun j => (Finset.single_le_sum (f := (T.sound Rel Hc H).ipε) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans ((T.sum_ipError Hc H).trans_le hip))
    (fun j => Hc.bounds.le_of_forall hcp j) j

/-- **Knowledge soundness of a domain over any packing tree** (at `TreeFieldProof.proof`): for every
tree in processing order, every masked reduction sound for `sat` at the tree's logical assignment with round
errors `ε`, and every opening test sound by `Hc`, the proof phase is knowledge sound for
`relation` ("the commit phase was bad or `holds`") at the circuit proof's named extractor, with
error `knowledgeError`: `Σ ε + c/|K|` plus the opening test's proof-phase errors, where `c` counts
the combinations (every inner node receiving two or more rows, and the root's combination when it
has a child). -/
@[headline]
theorem knowledge_soundness :
    KnowledgeSound (T.relation Rel Hc H) (T.proof Rel).toShape.verifier
      (T.proof Rel).toShape.extractor (T.knowledgeError Hc ε) := by
  have h := FieldProof.knowledge_soundness (T.sound Rel Hc H)
  rwa [T.sum_ipError Hc H, T.sum_cpError Hc H] at h

/-! ### The honest prover -/

variable {In : Type} {dom : Pub → In → Prop}

/-- **The simulator data of a tree domain**: the masked reduction's simulator and the opening test's
simulator. -/
structure SimData where
  /-- The masked reduction's simulator. -/
  maskedReduction : T.maskedReduction.Sim
  /-- The opening test's simulator. -/
  opening : T.cp.commitProve.Sim

/-- **A tree domain's simulator data as its closed domain's**: the tree's simulator
(`Tree.simRun`) and the opening test's. -/
def SimData.toClosed (SD : T.SimData) : T.toClosed.SimData :=
  ⟨T.path.simRun SD.maskedReduction, SD.opening⟩

variable (Rel) in
/-- **The simulator data of a tree domain's circuit proof**: the tree's simulator (`Tree.simRun`:
the masked reduction's simulator, uniform measurements per stage), closed, and the opening test's
simulator, confined (`FieldProof.OpeningTest.simConfined`).

Running time: the masked reduction's simulator, a copy of each stage's challenge and measurement,
and the opening test's simulator (their docstrings). This running time is argued here, not proved
in Lean. -/
def sim (SD : T.SimData) : (T.proof Rel).Sim :=
  T.toClosed.sim Rel (SimData.toClosed T SD)

/-- **The honest data of a tree domain**, simulated by `SD`: the masked reduction's honest prover at the
tree's logical assignment (`maskedReduction`), the honest masks of every stage (`masks`), the words'
values (`val`, which the committed cells match at every word, `val_word`), and the committed cells
(`cells`) from the honest input and the pads, which commit the honest input and the pads
(`commits`). The opening test's honest prover is supplied beside it (`HonestData.Opening`). -/
structure HonestData (Rel : T.Relation holds) (SD : T.SimData) (In : Type) (dom : Pub → In → Prop) where
  /-- The masked reduction's honest prover. -/
  maskedReduction : T.maskedReduction.Honest T.path.level.view In dom SD.maskedReduction
  /-- The honest masks of every stage. -/
  masks : T.path.MaskHonest
  /-- The words' values. -/
  val : Pub → In → maskedReduction.Pads → V → K
  /-- The committed cells match `val` at every word. -/
  val_word : ∀ p x π w, maskedReduction.Commits p x π w → ∀ z, T.path.IsWord z →
    T.path.level.view w z = val p x π z
  /-- The committed cells. -/
  cells : In → (T.path.honestRun T.routes maskedReduction masks val val_word).Pads → ι → K
  /-- The cells commit the honest input and the pads. -/
  commits : ∀ p x π, dom p x → (T.path.honestRun T.routes maskedReduction masks val val_word).Commits p x π
    (cells x π)

/-- **The opening test's honest prover for honest data `Hd`**: an honest prover of the opening
test's system simulated by `SD.opening` (`cpHonest`), for which the committed cells of `Hd` are
admissible on the honest domain (`admissible`). -/
structure HonestData.Opening {Rel : T.Relation holds} {SD : T.SimData} {In : Type}
    {dom : Pub → In → Prop} (Hd : T.HonestData Rel SD In dom) where
  /-- The opening test's honest prover. -/
  cpHonest : T.cp.commitProve.Honest SD.opening
  /-- The committed cells are admissible for it. -/
  admissible : ∀ p x π, dom p x → cpHonest.Admissible (Hd.cells x π)

/-- **A tree domain's honest data as its closed domain's**: the honest run of the tree
(`Tree.honestRun`), closed, the committed cells, and the opening test's honest prover of `Ho`. -/
noncomputable def HonestData.toClosed {SD : T.SimData} (Hd : T.HonestData Rel SD In dom)
    (Ho : Hd.Opening) : T.toClosed.HonestData (SimData.toClosed T SD) In dom :=
  ⟨(T.path.honestRun T.routes Hd.maskedReduction Hd.masks Hd.val Hd.val_word).close, Hd.cells,
    Hd.commits, Ho.cpHonest, Ho.admissible⟩

/-- **The honest prover of a tree domain's circuit proof**: the honest run of the tree
(`Tree.honestRun`), closed; the opening test's honest prover of `Ho`, confined
(`FieldProof.OpeningTest.honestConfined`); the committed cells of the honest data. -/
noncomputable def honest {SD : T.SimData} (Hd : T.HonestData Rel SD In dom) (Ho : Hd.Opening) :
    (T.proof Rel).Honest (T.sim Rel SD) In dom :=
  T.toClosed.honest Rel (HonestData.toClosed T Hd Ho)

/-- **Completeness of a domain over any packing tree** (`FieldProof.completeness` at
`TreeFieldProof.honest`): on the honest domain, the verdict accepts the honest proof at every challenge
of the commit rounds and of the proof phase. -/
@[headline]
theorem completeness {SD : T.SimData} (Hd : T.HonestData Rel SD In dom) (Ho : Hd.Opening)
    {pub : Pub} {x : In} (hx : dom pub x)
    (ρ : (T.honest Hd Ho).Coins) (chc : (T.proof Rel).cp.commitRounds.Challenges)
    (ch : (T.proof Rel).spec.Challenges) :
    (T.proof Rel).verdict pub ((T.honest Hd Ho).commit x ρ) ((T.honest Hd Ho).rounds x ρ chc)
      (((T.honest Hd Ho).prove pub x ρ ((T.honest Hd Ho).rounds x ρ chc)).transcript ch) = true :=
  FieldProof.completeness (T.honest Hd Ho) hx ρ chc ch

/-- **Honest-verifier zero knowledge of a domain over any packing tree** (`FieldProof.hvzk` at
`TreeFieldProof.honest`): the simulator `FieldProof.simulator` at `sim` (the masked reduction's simulator, uniform
measurements per stage, the opening test's simulator) is perfect on the honest domain. -/
@[headline]
theorem hvzk {SD : T.SimData} (Hd : T.HonestData Rel SD In dom) (Ho : Hd.Opening) :
    (FieldProof.simulator (T.sim Rel SD)).Perfect (T.honest Hd Ho).toShape dom :=
  FieldProof.hvzk (T.honest Hd Ho)

end RingSwitching.TreeFieldProof

end GordieHowe
