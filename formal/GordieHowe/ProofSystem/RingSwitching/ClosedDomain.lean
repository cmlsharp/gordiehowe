-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.FieldProof.OpeningTranscript
public import GordieHowe.ProofSystem.FieldProof.Basic

@[expose] public section

/-!
# A domain proof from a closed row reduction

What a domain's circuit proof needs from its packing is a **closed row reduction** on the
committed cells `ι` (`ip`, a `FieldProof.MaskedRowReduction` with its product layout), an opening
test on its rows (`cp`), and a condition on the cells (`Cond`) that the opening test's prefix
condition gives (`cond_prefix`). `GordieHowe.RingSwitching.ClosedDomain` bundles the opening test
and the condition over a given closed reduction; the reduction itself is a parameter.

* `proof`: the circuit proof (`GordieHowe.FieldProof`) of a relation read from the cells
  (`Relation`), whose masked row reduction is `ip` and proves "`Cond` implies `sat`", and whose
  commit-and-prove system is the opening test confined to the prefix condition;
* `sound`, `knowledge_soundness`: from `ip` sound for "`Cond` implies `sat`" and the opening test
  sound;
* `sim`, `honest`, `completeness`, `hvzk`: from `ip`'s simulator and honest prover and the opening
  test's.

The packing tree's closed reduction (`GordieHowe.RingSwitching.Tree.close`) with the masks'
condition `Tree.MasksValid` is one instance (`GordieHowe.RingSwitching.TreeFieldProof.toClosed`).
-/

namespace GordieHowe

open IOP IOP.ProtocolSpec
open scoped NNReal

/-- **A domain proof over the closed row reduction `ip`**: an opening test on `ip`'s rows with
`np` prefix cells (`cp`), its transcript data with their laws (`cpData`), and a condition on the
cells (`Cond`) that the prefix condition gives (`cond_prefix`). -/
structure RingSwitching.ClosedDomain (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (ι : Type) [Fintype ι] (Pub : Type) (ip : FieldProof.MaskedRowReduction K ι Pub (ι → K) id)
    where
  /-- The number of prefix cells, which the opening test confines to the subfield. -/
  np : ℕ
  /-- The opening test on the closed reduction's rows, which checks them on the committed cells. -/
  cp : FieldProof.OpeningTest K ι ip.products ip.Lin np ip.Context ip.rowsAt
  /-- The transcript data of the opening test with their laws. -/
  cpData : cp.Data
  /-- The condition on the cells under which the closed reduction proves the relation. -/
  Cond : (ι → K) → Prop
  /-- The prefix condition gives `Cond`, so the confined extracted cells satisfy it. -/
  cond_prefix : ∀ x, cp.PrefixIn x → Cond x

namespace RingSwitching.ClosedDomain

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {ι : Type} [Fintype ι]
  [DecidableEq ι] {Pub Wit : Type} {ip : FieldProof.MaskedRowReduction K ι Pub (ι → K) id}
  (C : ClosedDomain K ι Pub ip) {holds : Pub → Wit → Prop}

/-- **The relation a closed domain proves**: a relation `sat` on the cells, the witness read from
the cells (`readout`), and `holds` on the read witness from `sat` on cells whose prefix lies in
`S0` (`readout_sound`). -/
structure Relation (holds : Pub → Wit → Prop) where
  /-- The relation on the cells. -/
  sat : Pub → (ι → K) → Prop
  /-- The witness read from the cells. It becomes part of the circuit proof's named extractor
  (`FieldProof.readout`), so each instance must give a computable, polynomial-time readout. -/
  readout : (ι → K) → Wit
  /-- `sat` gives `holds` on cells whose prefix lies in `S0`. -/
  readout_sound : ∀ p x, C.cp.PrefixIn x → sat p x → holds p (readout x)

/-- **The circuit proof of a closed domain** (`FieldProof`): the closed reduction, then the
opening test with its extracted cells confined to the prefix condition; the relation on the cells
is "`Cond` implies `sat`", which the confined cells reduce to `sat` (`cond_prefix`). -/
def proof (Rel : C.Relation holds) : FieldProof Pub Wit holds where
  F := K
  ι := ι
  sat p x := C.Cond x → Rel.sat p x
  ip := ip
  cp := C.cp.confined
  readout := Rel.readout
  readout_sound p O r h :=
    Rel.readout_sound p _ (C.cp.in_extract_confined O r)
      (h (C.cond_prefix _ (C.cp.in_extract_confined O r)))

/-- **The soundness of a closed domain's circuit proof**: the closed reduction sound for "`Cond`
implies `sat`" with errors `ε`, and the opening test sound by `Hc`, confined
(`FieldProof.OpeningTest.Sound.soundConfined`). -/
noncomputable def sound (Rel : C.Relation holds) (Hc : C.cp.Sound)
    {ε : ip.spec.ChallengeIdx → ℝ≥0} (H : ip.Sound (fun p w => C.Cond w → Rel.sat p w) ε) :
    (C.proof Rel).Sound where
  ipε := ε
  ipSound := H
  cpεc := fun _ => Hc.commitError
  cpε := Hc.error
  cpSound := Hc.soundConfined

/-- **The simulator data of a closed domain**: the closed reduction's simulator and the opening
test's simulator. -/
structure SimData where
  /-- The closed reduction's simulator. -/
  ip : ip.Sim
  /-- The opening test's simulator. -/
  opening : C.cp.commitProve.Sim

variable (Rel : C.Relation holds)

/-- **The simulator of a closed domain's circuit proof**: the closed reduction's simulator and the
opening test's simulator, confined (`FieldProof.OpeningTest.simConfined`).

Running time: the two simulators' (their docstrings). This running time is argued here, not
proved in Lean. -/
def sim (SD : C.SimData) : (C.proof Rel).Sim where
  ip := SD.ip
  cp := C.cp.simConfined SD.opening

variable {In : Type} {dom : Pub → In → Prop}

/-- **The honest data of a closed domain**, simulated by `SD`: the closed reduction's honest prover
(`ip`), the committed cells (`cells`) from the honest input and the pads, which commit them
(`commits`), the opening test's honest prover (`cpHonest`), for which the cells are admissible
(`admissible`). -/
structure HonestData (SD : C.SimData) (In : Type) (dom : Pub → In → Prop) where
  /-- The closed reduction's honest prover. -/
  ip : ip.Honest In dom SD.ip
  /-- The committed cells. -/
  cells : In → ip.Pads → ι → K
  /-- The cells commit the honest input and the pads. -/
  commits : ∀ p x π, dom p x → ip.Commits p x π (cells x π)
  /-- The opening test's honest prover. -/
  cpHonest : C.cp.commitProve.Honest SD.opening
  /-- The committed cells are admissible for it. -/
  admissible : ∀ p x π, dom p x → cpHonest.Admissible (cells x π)

/-- **The honest prover of a closed domain's circuit proof**: the closed reduction's honest
prover, the opening test's honest prover confined (`FieldProof.OpeningTest.honestConfined`), and
the committed cells of the honest data.

Running time: the closed reduction's honest prover's and the opening test's honest prover's
(their docstrings), and the cells' function `Hd.cells`; the definition adds no work of its own.
This running time is argued here, not proved in Lean. -/
noncomputable def honest {SD : C.SimData} (Hd : C.HonestData SD In dom) :
    (C.proof Rel).Honest (C.sim Rel SD) In dom where
  ip := Hd.ip
  cp := C.cp.honestConfined Hd.cpHonest
  cells := Hd.cells
  commits := Hd.commits
  admissible := Hd.admissible

/-- **Completeness of a closed domain** (`FieldProof.completeness` at `honest`). -/
theorem completeness {SD : C.SimData} (Hd : C.HonestData SD In dom) {pub : Pub} {x : In}
    (hx : dom pub x) (ρ : (C.honest Rel Hd).Coins)
    (chc : (C.proof Rel).cp.commitRounds.Challenges) (ch : (C.proof Rel).spec.Challenges) :
    (C.proof Rel).verdict pub ((C.honest Rel Hd).commit x ρ) ((C.honest Rel Hd).rounds x ρ chc)
      (((C.honest Rel Hd).prove pub x ρ ((C.honest Rel Hd).rounds x ρ chc)).transcript ch) =
        true :=
  FieldProof.completeness (C.honest Rel Hd) hx ρ chc ch

/-- **Honest-verifier zero knowledge of a closed domain** (`FieldProof.hvzk` at `honest`). -/
theorem hvzk {SD : C.SimData} (Hd : C.HonestData SD In dom) :
    (FieldProof.simulator (C.sim Rel SD)).Perfect (C.honest Rel Hd).toShape dom :=
  FieldProof.hvzk (C.honest Rel Hd)

end RingSwitching.ClosedDomain

end GordieHowe
